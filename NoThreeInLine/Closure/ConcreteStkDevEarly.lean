import NoThreeInLine.Closure.ConcreteStkDevEdges

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

private lemma s3_biUnion_range_subset_of_const {α : Type*} [DecidableEq α]
    (f : ℕ → Finset α) (S : Finset α) (k₀ m₁ m₂ : ℕ) (hm : m₁ ≤ m₂)
    (h0 : f k₀ = S) (h : ∀ t : Fin m₂, f (k₀ + t.1) = S) :
    (Finset.range m₁).biUnion (fun t => f (k₀ + t)) ⊆ f k₀ :=
  Finset.biUnion_subset.mpr fun t ht =>
    ((h ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hm⟩).trans h0.symm).subset

private lemma s3_sum_if_const_active_le {α : Type*} [DecidableEq α]
    (A_cur : ℕ → Finset α) (pCell : ℕ → α → ℝ) (S : Finset α) (pS : α → ℝ)
    (k₀ m₁ m₂ : ℕ) (hm : m₁ ≤ m₂)
    (h0A : A_cur k₀ = S) (h0P : pCell k₀ = pS)
    (h : ∀ t : Fin m₂, A_cur (k₀ + t.1) = S ∧ pCell (k₀ + t.1) = pS)
    (c : α) (hc : c ∈ A_cur k₀) (hp0 : 0 ≤ pCell k₀ c) :
    (∑ t : Fin m₁, if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) ≤
      (m₂ : ℝ) * pCell k₀ c := by
  have hEq : ∀ t : Fin m₁, (if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) = pCell k₀ c := fun t => by
    have htLt : t.1 < m₂ := lt_of_lt_of_le t.2 hm
    rw [(h ⟨t.1, htLt⟩).1, ← h0A, if_pos hc, (h ⟨t.1, htLt⟩).2, ← h0P]
  rw [Finset.sum_congr rfl (fun t _ => hEq t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp0

set_option maxHeartbeats 145000000 in
/-- **UNIFIED WEIGHTED EARLY-WINDOW `SeqGrid` DISCHARGE (`stkRes_weighted_early_discharge`)**:
    Works simultaneously for BOTH `Raw` (`r_tgt = r_ref`, `wt ≡ 1`) AND `TV` (`r_tgt = stkResPrefix r_ref hLen`,
    `wt f⁻ = stkResVRef (U(f⁻)) k`), at `C_stk_all = (9000000 : ℝ) ^ p.Mstk` and
    `C_stk1 = 28 * 2^(2 * D) * ((330000)^p.Mstk + 2)`, achieving exact tolerances
    `ε_mean = ε_exc = ε_D = (1/16) * G` and `dev = (1/72) * G` (`tol = (1/4) * G`)! -/
theorem stkRes_weighted_early_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_e C_ctr : ℝ) (hCwte : 1 ≤ C_wt_e) (hCctr : 1 ≤ C_ctr) :
    stkResWeightedEarlyProp hM hDiv80k hMSize q hQD D₀ C_wt_e C_ctr hCwte hCctr := by
  unfold stkResWeightedEarlyProp
  intro p d C_con C_stk1 C_stk_all
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  set δ : ℝ := γ / 2
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  set c_cube : ℝ := 1 / (64 * C_rat * (C_rat * Real.exp q.K1) ^ (2 * q.Mfac))
  set C_eq : ℝ := 4 * (2 * Real.exp q.K1) ^ q.Mfac
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hcCubePos : 0 < c_cube := by dsimp [c_cube, C_rat]; positivity
  have hCeqPos : 0 < C_eq := by dsimp [C_eq]; positivity
  obtain ⟨c_area, C_area, N_cal4, hcAreaPos, _, hNcal100, _, hCal4⟩ :=
    exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨cOpen, N_gd, hcOpenPos, _, hGD⟩ := seqGrid_goodDens_of_not_gloFull hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_opA, _, hOpA⟩ := exists_N_openCellCard_approx_qRef_of_not_egloQ hM hDiv80k hMSize q
  -- Pure `n`-independent constants:
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_tgt : ℝ := certMaxStageRate / (0.225 * certEpsDir)
  let C_b1_tot : ℝ := 17 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + C_tgt
  let K_fac : ℝ := max 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (17 * C_pt)
  let C_e0_base : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_e1_base : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_base : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk_all * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_tot
  let C_ep_base : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCwte0_e : 0 ≤ C_wt_e := by linarith
  have hCrat0_e : 0 ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hCpt0_e : 0 ≤ C_pt := by dsimp only [C_pt]; unfold certEpsDir; positivity
  have hCtgt0_e : 0 ≤ C_tgt := by dsimp only [C_tgt]; unfold certEpsDir; positivity
  have hCb10_e : 0 ≤ C_b1_tot := by dsimp only [C_b1_tot]; unfold certEpsDir; positivity
  have hKfac0_e : 0 ≤ K_fac := le_trans zero_le_one (le_max_left 1 _)
  have hCw0_e : 0 ≤ C_w := le_trans (by norm_num) (le_max_left 64 _)
  have hBpt0_e : 0 ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hCstkAll0_e : 0 ≤ C_stk_all := by dsimp only [C_stk_all]; positivity
  have hCstk10_e : 0 ≤ C_stk1 := by dsimp only [C_stk1, C_con]; positivity
  have hCe0_0_e : 0 ≤ C_e0_base := le_trans (by positivity) (le_max_left _ _)
  have hCe1_0_e : 0 ≤ C_e1_base := by dsimp only [C_e1_base]; positivity
  have hCe2_0_e : 0 ≤ C_e2_base := by dsimp only [C_e2_base]; positivity
  have hCep0_e : 0 ≤ C_ep_base := by dsimp only [C_ep_base]; positivity
  obtain ⟨C_early_tot, hCearly_def⟩ : ∃ x : ℝ, x = C_wt_e * max 1 (max (C_e0_base + C_e1_base + C_e2_base) C_ep_base) := ⟨_, rfl⟩
  have hCearlyPos : 0 < C_early_tot := hCearly_def ▸ mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCepLeEarly : C_wt_e * C_ep_base ≤ C_early_tot := hCearly_def ▸ mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
  have hCe0LeEarly : C_wt_e * C_e0_base ≤ C_early_tot := hCearly_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe1_0_e, hCe2_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))) (by linarith)
  have hCe1LeEarly : C_wt_e * C_e1_base ≤ C_early_tot := hCearly_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe0_0_e, hCe2_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))) (by linarith)
  have hCe2LeEarly : C_wt_e * C_e2_base ≤ C_early_tot := hCearly_def ▸ mul_le_mul_of_nonneg_left (le_trans (by linarith only [hCe0_0_e, hCe1_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))) (by linarith)
  clear hCearly_def
  -- Thresholds for `p_coup`, `(egloL n)^3`, and KV `1/72`:
  obtain ⟨N_mu, _, hNmu⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2))
    (δ := 1 - (31 / 100 : ℝ) * p.eta1) (by linarith [p.eta1_lt_one_div_seven]) 1
  obtain ⟨N_rej, _, hNrej⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (21 + Real.log 4) / Real.log 2 + 1) (δ := 1) zero_lt_one 1
  have hL3Ev := ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (32 * max (C_ctr / c_cube) (C_early_tot * C_eq / c_cube)))
  obtain ⟨N_l3, hNl3⟩ := Filter.eventually_atTop.mp hL3Ev
  let C_kv_e : ℝ := 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_e) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac)
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 32 * C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) + 1)
    (δ := 1 - p.eta1 / 4) (by linarith [p.eta1_lt_one_div_seven]) (4 * q.Mfac)
  let N_early : ℕ := max (max (max N_cal4 N_gd) (max N_reg N_opA))
    (max (max N_mu N_rej) (max (max N_l3 N_kv) N_e1))
  refine ⟨N_early, le_trans hNcal100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec N_hi N_lo lam p_coup rStop hQSlLo hCovGlo hCovHSPE rk r_tgt hRel wt W_max v_center pref₀ r_ref k₀ k k_act k₁ st₀ m₁ hkLe1 hW0 hWtB hWtScale1 hVctr0 hVctrLe hNotStop0 hPos0 hStk0 hStk1_0 hNotRet0
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hnL : max (max N_cal4 N_gd) (max N_reg N_opA) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_mu N_rej) (max (max N_l3 N_kv) N_e1) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL)
  have hnGd : N_gd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL)
  have hnReg : N_reg ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL)
  have hnOpA : N_opA ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL)
  have hnMu : N_mu ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnRej : N_rej ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_l3 N_kv) N_e1 ≤ n := le_trans (le_max_right _ _) hnR
  have hnL3 : N_l3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnKv : N_kv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnE1 : N_e1 ≤ n := le_trans (le_max_right _ _) hnR2
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, hRB2Graz, hRB219, hRB2955,
    hMicroSqDiv, hMomMicro, hMomBdy, hMomRB2, hSn, hnDen, hLBig, hCareaSmall, hAreaAcc, hPosNE, hBetaCap, hTgtHalf,
    hQslSmall, hRateSmall, hPCellLo, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith only [le_max_left 1 (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hElig : StkResDevEligible r_ref := rk.2.1
  have hk0Lt : k₀ < k := rk.2.2.1
  have hkLeAct : k ≤ k_act := rk.2.2.2
  rcases hReg n hnReg hn (RB2 := RB2) hm r_ref hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, hAllReg, hEarlyReg, hInvProdRef⟩
  change m_hi + 2 ≤ n / certMassDen at hmGap
  change k₀ + m_hi ≤ N at hk0AddN
  change k₀ < k₁ at hk0Lt1; change k₁ ≤ k_act at hk1LeAct; change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁]; omega
  have hm₁LeR : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) :=
    le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
  have hk0AddM1 : k₀ + m₁ ≤ N := by dsimp only [m₁]; omega
  have hk0LtN : k₀ < N := by omega
  have hk1LeN : k₁ ≤ N := le_trans hk1LeAct (le_trans hkActLe hk0AddN)
  have hk1SubLeMhi : k₁ - k₀ ≤ m_hi := by omega
  -- Grid `A_win`, single-stage constancy, and `seqGrid_upperOnly_params_discharge`:
  let A_win := (Finset.range m₁).biUnion fun t => spec.A_cur (k₀ + t)
  have hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win := fun t c hc =>
    Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_range.mpr t.2, hc⟩
  have hNotGlo0 := hCovGlo (stkResDevWinK0 rk) pref₀ (hNotStop0 (stkResDevWinK0 rk) le_rfl)
  have hGDn := hGD n hnGd hn RB2 k₀ m₁ hm₁LeR hk0AddM1 hQSlLo
  have hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty := fun c hc =>
    (hGDn.2.2.1 pref₀ hNotGlo0.2.1 c hc).2
  obtain ⟨stK0, hStK0Eq⟩ := exists_stage_of_sup_entryTick (n := n) r_ref.template.nonRootPlacedSlots
    (fun i => band3RegionResCell (r_ref.template.region i)) (fun i hi => (hElig.2.2 i hi).1)
  have hStgConst := singleStage_window_A_cur_const_and_mem (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2) (k₀ := k₀) (m₁ := k₁ - k₀)
    hn hnDen p.C0 p.uMax p.eta1 stK0 hStK0Eq (hk1SubLeMhi.trans (le_trans (Nat.le_add_right _ 2) hmGap)) (by omega)
  have hStg0A : spec.A_cur k₀ = unifiedStageActiveCells p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, by omega⟩).1; simpa only [add_zero] using this
  have hStg0P : spec.pCell k₀ = unifiedStagePCell p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, by omega⟩).2; simpa only [add_zero] using this
  have hASub : A_win ⊆ spec.A_cur k₀ :=
    s3_biUnion_range_subset_of_const spec.A_cur (unifiedStageActiveCells p.R0 M_dir stK0) k₀ m₁ (k₁ - k₀)
      (Nat.sub_le_sub_right hkLe1 k₀) hStg0A (fun t => (hStgConst.1 t).1)
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hCards := card_seqGridIdx_le_of_disjoint spec st₀ m₁ A_win hDisjCells
  have hm₁LeN : m₁ ≤ N := by omega
  have hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi :=
    le_trans hCards.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm₁LeN) _)
  have hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo :=
    le_trans hCards.2 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm₁LeN)) _)
  let pVirtLo : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun _ _ => 0
  let pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l => min 1 (max 0 (spec.targetRate (k₀ + t.1) l))
  have hVE := early_band1_virt_env_k0_pos spec k₀ m₁
  let pThinHi := concretePThinHi p.C0 p.uMax p.eta1 n m₁
  have hTE := concrete_thin_env hn3 p.R0 M_dir RB2 k₀ m₁ hk0AddM1 p.C0_pos.le (lt_of_lt_of_le zero_lt_one p.huMax_ge1).le p.eta1_pos.le
  let μ_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c => ((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c.1
  let μ_lo_min : ℝ := (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
  have hμMin2 : 2 ≤ μ_lo_min := by
    have hB := hNmu n hnMu
    have hPos : 0 < c_area / 20000 := by positivity
    have h1 : (20000 / c_area) * 2 ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) := by
      have hLn : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K_ref])
      have hP1 : (20000 / c_area) * 2 ≤ (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by
        have h20k : (0 : ℝ) ≤ 20000 / c_area := div_nonneg (by norm_num) hcAreaPos.le
        have h320 : (2 : ℝ) ≤ (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) :=
          le_trans (by linarith only [hLn]) (le_mul_of_one_le_right (by linarith only [hLn]) hLogGe1)
        exact (mul_le_mul_of_nonneg_left h320 h20k).trans_eq (by ring)
      rw [pow_one] at hB
      exact hP1.trans hB
    have h2 := mul_le_mul_of_nonneg_left h1 hPos.le
    have hEq : (c_area / 20000) * ((20000 / c_area) * 2) = 2 := by field_simp [hcAreaPos.ne']
    exact hEq.symm.trans_le h2
  have hμLo : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win}, μ_lo_min ≤ μ_hi c := fun c => by
    have hP := hPCellLo k₀ (k₁ - k₀) hk1SubLeMhi (by omega) c.1 (hASub c.2)
    dsimp only [μ_lo_min, μ_hi]
    calc (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
        = (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (c_area / 20000) := by ring
      _ ≤ ((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c.1 := mul_le_mul hk1Gap hP (by positivity) (Nat.cast_nonneg _)
  have hμDom : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ μ_hi c := fun c =>
    s3_sum_if_const_active_le spec.A_cur spec.pCell (unifiedStageActiveCells p.R0 M_dir stK0)
      (unifiedStagePCell p.R0 M_dir stK0) k₀ m₁ (k₁ - k₀) (Nat.sub_le_sub_right hkLe1 k₀)
      hStg0A hStg0P hStgConst.1 c.1 (hASub c.2) (spec.hp0 k₀ c.1 (hASub c.2))
  let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
  have hUP := seqGrid_upperOnly_params_discharge spec st₀ k₀ m₁ (N - k₀) hmLe A_win hAWin hFNe
    pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
    (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
    pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
    (by omega : 10 ≤ n) μ_hi hμMin2 hμLo hμDom n
  let L_lo : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun _ => 0
  let L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.ceil (16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ)))
  let p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c =>
    1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))
  have hpc0 : ∀ c, 0 ≤ p_c c := fun c =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg n) 100))
  have hpc1 : ∀ c, p_c c ≤ 1 := fun c => by
    dsimp only [p_c]
    have hF1 : (1 : ℝ) ≤ ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := Nat.one_le_cast.mpr (hFNe c.1 c.2).card_pos
    have hn100' : (1 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := one_le_pow₀ hn1
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hF1 hn100')
      (mul_nonneg (zero_le_one.trans hF1) (zero_le_one.trans hn100'))
  have hFailLe : (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).probOf
      (SeqGridFailEvent hmLe (1 / 2 : ℝ) (fun _ => 0) (fun c => Nat.ceil (8 * μ_hi c))) ≤ p_coup := by
    refine le_trans hUP.1 ?_
    have hT1 : (m₁ : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * p_coup := by
      have hmLe2n : (m₁ : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (m₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₁LeN
        have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
        have h3 : certMass ≤ 2 := by unfold certMass; norm_num
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hnPos.le))
      have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hExpArg : 21 * Real.log (n : ℝ) + Real.log 4 ≤ (n : ℝ) * Real.log 2 := by
        have hB := hNrej n hnRej; rw [Real.rpow_one, pow_one] at hB
        have h1 : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) ≤ (n : ℝ) := le_trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hLogPos.le) hB
        have hM := mul_le_mul_of_nonneg_right h1 hLog2Pos.le
        have hC : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) * Real.log 2 = (21 + Real.log 4) * Real.log (n : ℝ) := by
          field_simp [hLog2Pos.ne']
        have hLog4 : Real.log 4 ≤ Real.log 4 * Real.log (n : ℝ) := le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hLogGe1
        rw [hC] at hM; linarith only [hM,hLog4]
      have hHalfPow : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      have hRhs : (1 / 2 : ℝ) * p_coup / (2 * (n : ℝ)) = Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) := by
        dsimp only [p_coup]
        rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            show Real.exp (21 * Real.log (n : ℝ)) = Real.exp (20 * Real.log (n : ℝ)) * (n : ℝ) by
              rw [show 21 * Real.log (n : ℝ) = 20 * Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add, Real.exp_log hnPos],
            show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
        field_simp [(Real.exp_pos _).ne', hnPos.ne'] <;> ring
      calc (m₁ : ℝ) * (1 / 2 : ℝ) ^ n ≤ (2 * (n : ℝ)) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hmLe2n (by positivity)
        _ = (2 * (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log 2)) := by rw [hHalfPow]
        _ ≤ (2 * (n : ℝ)) * Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hExpArg)) (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by rw [← hRhs]; field_simp [hnPos.ne']
    have hT2 : 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) ≤ (1 / 2 : ℝ) * p_coup := by
      have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
        exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1
      have hArg : 20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4) ≤ μ_lo_min / 8 := by
        have hB := hNmu n hnMu; rw [pow_one] at hB
        have hM := mul_le_mul_of_nonneg_left hB (show 0 ≤ c_area / 20000 by positivity)
        have hEq : (c_area / 20000) * ((20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ)) =
            (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by field_simp [hcAreaPos.ne']
        have hLnMul : Real.log (4 * (K_ref : ℝ) + 4) ≤ Real.log (4 * (K_ref : ℝ) + 4) * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K_ref])) hLogGe1
        dsimp only [μ_lo_min]; rw [hEq] at hM
        have hk : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K_ref])
        linarith only [hM,hLnMul,hLogGe1,hk]
      have hExp : Real.exp (-(μ_lo_min / 8)) ≤ p_coup / (4 * (K_ref : ℝ) + 4) := by
        have hK4Pos : (0 : ℝ) < 4 * (K_ref : ℝ) + 4 := by linarith only [Nat.cast_nonneg (α := ℝ) K_ref]
        have hEq : p_coup / (4 * (K_ref : ℝ) + 4) = Real.exp (-(20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4))) := by
          dsimp only [p_coup]
          rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log hK4Pos,
              show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
              div_eq_mul_inv, mul_inv]
        rw [hEq]; exact Real.exp_le_exp.mpr (neg_le_neg hArg)
      calc 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8))
          ≤ (2 * (K_ref : ℝ) + 2) * (p_coup / (4 * (K_ref : ℝ) + 4)) := mul_le_mul (by linarith only [hACard]) hExp (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by
            have h2Ne : (2 * (K_ref : ℝ) + 2) ≠ 0 := by linarith only [Nat.cast_nonneg (α := ℝ) K_ref]
            rw [show 4 * (K_ref : ℝ) + 4 = 2 * (2 * (K_ref : ℝ) + 2) by ring, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h2Ne]; ring
    linarith only [hT1,hT2]
  let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel
      (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) _).1
  -- Cell open-card tracking at `k₀`:
  have hQAcc0 : ∀ c ∈ spec.A_cur k₀,
      |((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c| ≤
        (n : ℝ) ^ (-(p.eta1 / 8)) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c := fun c hc => by
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN hc
    exact hOpA n hnOpA hn RB2 k₀ hk0LtN.le pref₀ hNotGlo0.2.1 c hcP.1 hcP.2.2.1 hcP.2.1 hcP.2.2.2
  have hCellLo0 : ∀ c ∈ spec.A_cur k₀,
      (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c ≤
        ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
    have h1 := (abs_le.mp (hQAcc0 c hc)).1
    have hPowLe : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 / 2 := by
      have hExp : -(p.eta1 / 8) ≤ -δ := by
        dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
        have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
        linarith [p.eta1_pos]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (by linarith [hGDn.2.1])
    have hQ0 : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c := by
      exact concreteQRef_nonneg hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c
    linarith only [h1,mul_le_mul_of_nonneg_right hPowLe hQ0]
  -- Scaling bridges: `W_max * P_fac_tgt1 * stkResVScale r_tgt k₁ ≤ C_wt_e * (C_eq / (c_cube * L_n^3)) * G` and `v_center ≤ (1/32) * G`!
  set S1_ref := r_ref.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_ref.template.sig i d = true
  set S1_tgt := r_tgt.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = true
  set P_fac_ref1 : ℝ := (∏ i ∈ r_ref.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_ref.template.region i))) *
    (∏ e ∈ S1_ref, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_ref.template.region e.1)) e.2)
  set P_fac_tgt1 : ℝ := (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region i))) *
    (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region e.1)) e.2)
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k
  have hInvTgt1 := hRel.invProd (hInvRef := ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProdRef k₁ le_rfl hk1LeAct⟩)
  have hTgtScaleEq1 : stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁ = P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁ := by
    unfold stkResVScaleFull; dsimp only [P_fac_tgt1, S1_tgt]; rw [Finset.prod_sigma]; ring
  have hPfacTgt1VS1NN : 0 ≤ P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁ :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt1.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt1.2.1 e he).le))
      (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1)
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
        (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
        (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_ref k))
  have hVS1LeK : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ref k₁ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ref k := by
    unfold stkResVScale
    have hFl0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ref := stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ref
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ref).card])
        (Finset.prod_nonneg fun _ _ => by positivity))
    exact (concreteQSlCell_window_ratio hn3 M_dir RB2 k (k₁ - k) (by omega) _ (by
      have h1 : ((k₁ - k : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr (by omega)
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).2
  have hL3Ge : 32 * max (C_ctr / c_cube) (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 := by
    have hEq : (egloL n) ^ 3 = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      unfold egloL; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul hLogPos.le]; congr 1; norm_num
    rw [hEq]; exact hNl3 n hnL3
  have hScaleRef1ToG : stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k₁ ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G := by
    rw [(hAllReg k₁ hk0Lt1 hk1LeAct).2.2.2.2]
    have hCube1 : c_cube * (egloL n) ^ 3 ≤ stkResGV q r_ref k₁ := (hEarlyReg k₁ hk0Lt1 le_rfl).1
    have hEqK := (hEarlyReg k hk0Lt hkLe1).2
    have hPf1Pos : 0 ≤ P_fac_ref1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
    have hPf1Le : P_fac_ref1 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) *
        (stkResGV q r_ref k * ((∏ i ∈ r_ref.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_ref.template.region i))) *
          (∏ e ∈ S1_ref, concreteBeta1Cell M_dir n k (band3RegionResCell (r_ref.template.region e.1)) e.2))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc P_fac_ref1 * (c_cube * (egloL n) ^ 3) = (c_cube * (egloL n) ^ 3) * P_fac_ref1 := by ring
        _ ≤ stkResGV q r_ref k₁ * P_fac_ref1 := mul_le_mul_of_nonneg_right hCube1 hPf1Pos
        _ ≤ _ := hEqK
    calc P_fac_ref1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ref k₁
        ≤ ((C_eq / (c_cube * (egloL n) ^ 3)) *
            (stkResGV q r_ref k * ((∏ i ∈ r_ref.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_ref.template.region i))) *
              (∏ e ∈ S1_ref, concreteBeta1Cell M_dir n k (band3RegionResCell (r_ref.template.region e.1)) e.2)))) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ref k :=
          mul_le_mul hPf1Le hVS1LeK (stkResVScale_nonneg _ _ _ _ _ _ _ _)
            (mul_nonneg (by positivity) (mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1)
              (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
                (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))))
      _ = (C_eq / (c_cube * (egloL n) ^ 3)) * G := by dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]; ring
  have hWtScale1ToG : W_max * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) ≤
      (C_wt_e * C_eq / (c_cube * (egloL n) ^ 3)) * G := by
    rw [← hTgtScaleEq1]
    calc W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁
        ≤ C_wt_e * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k₁ := hWtScale1
      _ ≤ C_wt_e * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) := mul_le_mul_of_nonneg_left hScaleRef1ToG (by linarith)
      _ = (C_wt_e * C_eq / (c_cube * (egloL n) ^ 3)) * G := by ring
  have hVctrLe32 : v_center ≤ (1 / 32 : ℝ) * G := by
    have hCubeK : c_cube * (egloL n) ^ 3 ≤ stkResGV q r_ref k := (hEarlyReg k hk0Lt hkLe1).1
    have h32 : 32 * C_ctr ≤ c_cube * (egloL n) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hL3Ge) hcCubePos.le
      have hEq : c_cube * (32 * (C_ctr / c_cube)) = 32 * C_ctr := by field_simp [hcCubePos.ne']
      linarith
    have hVSF0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k := by
      rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
        (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
        (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_ref k)
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    have hM := mul_le_mul_of_nonneg_right (le_trans h32 hCubeK) hVSF0
    linarith
  have hEarly32 : (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G ≤ (1 / 32 : ℝ) * G := by
    have h32 : 32 * (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hL3Ge
    have hDiv : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ 1 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      have hM := mul_le_mul_of_nonneg_left h32 hcCubePos.le
      have hC : c_cube * (32 * (C_early_tot * C_eq / c_cube)) = 32 * (C_early_tot * C_eq) := by field_simp [hcCubePos.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hDiv hGPos
  have hQSlWin1 : ∀ c : PaperRefinedCell p.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k₁ c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ (k₁ - k₀) (by omega) c (by
      have h1 : ((k₁ - k₀ : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hk1SubLeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).1
  -- Target `P_old`, `P_new`, `hLive`, `hNewEqK0`, `hPtFac`, `hWitSumUnif`:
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
        · exact hNotO ⟨⟨i.1 / 2, by have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, by
              have hEq : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r_tgt.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
              rwa [hEq]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r_tgt.template.region i)) hG.1
      have hEntI : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_tgt.template.region i)) = k₀ := by omega
      exact ⟨hG.1, hEntI ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r_tgt.template.nonRootOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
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
  have hPtFac : ∀ (j : Fin r_tgt.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
      pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    set c := band3RegionResCell (r_tgt.template.region (midSlot j))
    have hcA : c ∈ A_win := by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c', hc'A⟩, hxC'⟩
      have hEq : c' = c := (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hxCell).2
      exact hEq ▸ hc'A
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxF hxA
    rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]; rw [hEqP]
    have hUp := hUP.2 ⟨c, hcA⟩ ⟨x, hxF⟩
    have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hcA)
    have hCardPos : 0 < (paperRefinedCellPts hn p.R0 M_dir c).card := Finset.card_pos.mpr ⟨x, hxCell⟩
    have hArea := hAreaAcc c hcProp.1 hCardPos.ne'
    have hjPl : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj).2.1⟩, by simp [midSlot]⟩
    have hConsC := (hTgtPlGood (midSlot j) hjPl).2.1
    have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) c hcProp.2.2.1
    have hEntC : paperRefinedCellEntryTick n p.R0 c = k₀ := hNewEqK0 j hj
    have hk1LeEx : k₁ ≤ paperRefinedCellExitTick n p.R0 c :=
      calc k₁ ≤ k₀ + m_hi := by omega
        _ ≤ k₀ + n / certMassDen := Nat.add_le_add_left (le_trans (Nat.le_add_right m_hi 2) hmGap) k₀
        _ = paperRefinedCellEntryTick n p.R0 c + n / certMassDen := by rw [hEntC]
        _ ≤ paperRefinedCellExitTick n p.R0 c := hGapI
    have hRat := (single_stage_pCell_ratio_approx hn hM hk1LeN hcProp.1 hArea.1 hcProp.2.2.1 hConsC
      hEntC hk0Lt1.le hk1LeEx hk0LtN (by positivity) (le_trans hCareaSmall (min_le_left _ _))
      (by positivity) (by
        have hExp : -(p.eta1 / 8) ≤ -δ := by
          dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
          have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
          linarith [p.eta1_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (le_trans hGDn.2.1 (by norm_num)))
      hArea.2 (hQAcc0 c (hASub hcA)) hCardPos).2
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have h13 : 1 + 3 * (C_area / (n : ℝ) + (n : ℝ) ^ (-(p.eta1 / 8))) ≤ 2 := by
      have h1 : C_area / (n : ℝ) ≤ 1 / 4 := le_trans hCareaSmall (min_le_left _ _)
      have h2 : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 / 16 := by
        have hExp : -(p.eta1 / 8) ≤ -δ := by
          dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
          have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
          linarith [p.eta1_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) hGDn.2.1
      linarith
    have hIdealLe : (concreteRhoCell n k₁ c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
      calc _ ≤ (concreteRhoCell n k₁ c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    have hKGe : 34 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_trans (le_max_left _ _) (le_max_right _ _)
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ 17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) := by
          dsimp only [μ_hi] at hUp; linarith [show 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) =
            17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) by ring]
      _ ≤ 17 * (2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c)) := by
          have hStep := le_trans hRat (mul_le_mul_of_nonneg_right h13 (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)))
          exact mul_le_mul_of_nonneg_left (le_trans hStep (mul_le_mul_of_nonneg_left hIdealLe (by norm_num))) (by norm_num)
      _ = (34 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  have hWitSumUnif : ∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
      C_b1_tot * (((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ)) := fun l excl => by
    let pWit : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w =>
      if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0
    have hEqS : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win), pWit w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [pWit]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqS]
    refine sum_pWit_band1Line_le hn3 hM hDiv80k hMSize hk0LtN A_win hASub hFNe hInv1_0
      (fun t d b _ ht => hBetaCap t (le_trans ht hk0AddM1) d b)
      (fun c hc hNe => ⟨(hAreaAcc c hc hNe).1, le_trans (hAreaAcc c hc hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩)
      hCellLo0
      (fun l' c hc hl => card_openCell_inter_band1Line_le_of_not_b1 hn3 hk0LtN hNotGlo0.2.2
        (fun d b => hBetaCap k₀ hk0LtN.le d b) c (hASub hc) l' hl)
      pWit (fun w => by dsimp only [pWit]; split_ifs; exact hpHi0 _; exact le_rfl)
      (K_pt := 17) (K_v := 1) (m_eff := ((k₁ - k₀ : ℕ) : ℝ)) (by norm_num) zero_le_one (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by dsimp [m₁]; omega)) ?_ ?_ l excl |> fun h => by simpa only [one_mul] using h
    · intro c hc x hx
      have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
      dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]
      rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]
      dsimp only [pHi]
      rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hc⟩ x hx hxA]
      exact hUP.2 ⟨c, hc⟩ ⟨x, hx⟩
    · intro t l'
      dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l')) from trivial)]
      dsimp only [pHi, Function.comp_apply, hiWitCoord]; rw [Equiv.symm_apply_apply]
      change 1 - (1 - 0) * (1 - min 1 (max 0 (spec.targetRate (k₀ + t.1) l'))) ≤ 1 * spec.targetRate (k₀ + t.1) l'
      have hTgt0 : 0 ≤ spec.targetRate (k₀ + t.1) l' := by
        change 0 ≤ concreteTargetRateGen _ _ _ M_dir n p.R0 (k₀ + t.1) l'
        unfold concreteTargetRateGen band1BlockTargetRateGen
        exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le (mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le hnPos.le)
      rw [sub_zero, one_mul, sub_sub_cancel, one_mul, max_eq_right hTgt0]; exact min_le_right _ _
  -- Empty lower polynomials `H_lo ≡ ∅`, `E_lo ≡ 0`, `E'_lo ≡ 0`:
  let H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) := fun _ => ∅
  let w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ := fun _ _ => 0
  let E_lo : Fin (8 + 1) → ℝ := fun _ => 0
  let E'_lo : Fin (8 + 1) → ℝ := fun _ => 0
  have hLoSand : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
        (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
        pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
      ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
      ¬ SeqGridFailEvent hmLe (1 / 2 : ℝ) (fun _ => 0) (fun c => Nat.ceil (8 * μ_hi c)) s →
      hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
        (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f := fun s _ _ _ _ => by
    simp only [H_lo, hypergraphPoly, Finset.sum_empty, Finset.sum_const_zero, sub_zero]
    exact Finset.sum_nonneg fun f hf => (hWtB f (Finset.mem_filter.mp hf).1).1
  have hKvEarly : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' →
      E ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G →
      E' ≤ (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 72 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hL3Ge1 : (1 : ℝ) ≤ (egloL n) ^ 3 := one_le_pow₀ hLGe1
    have hC1 : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ C_early_tot * C_eq / c_cube :=
      div_le_div_of_nonneg_left (by positivity) hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
    have hC2 : (C_wt_e * C_ep_base) * (C_eq / (c_cube * (egloL n) ^ 3)) ≤ C_early_tot * C_eq / c_cube := by
      have hEpLe : C_wt_e * C_ep_base ≤ C_early_tot := hCepLeEarly
      have h1 : C_eq / (c_cube * (egloL n) ^ 3) ≤ C_eq / c_cube :=
        div_le_div_of_nonneg_left hCeqPos.le hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
      have := mul_le_mul hEpLe h1 (by positivity) hCearlyPos.le; exact this.trans_eq (by ring)
    have hLog7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (16 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
    have hProd : E * E' ≤ ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(p.eta1 / 24))) ^ 2 = (n : ℝ) ^ (-(p.eta1 / 12)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p.eta1 / 24))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
      have hE'Step : E' ≤ (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by
        have hA : ((C_wt_e * C_ep_base) * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) ≤
            (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC2 hLog7 (pow_nonneg hLPos.le _) (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) hcCubePos.le))
            (mul_nonneg (Real.rpow_nonneg hnPos.le _) hGPos)
        calc E' ≤ (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G := hE'B
          _ = ((C_wt_e * C_ep_base) * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) := by ring
          _ ≤ (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) := hA
          _ = (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by ring
      calc E * E' ≤ ((C_early_tot * C_eq / c_cube) * G) *
              ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
            mul_le_mul (le_trans hEB (mul_le_mul_of_nonneg_right hC1 hGPos)) hE'Step hE'0
              (mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) hcCubePos.le) hGPos)
        _ = ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]; ring
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKvB := hNkv n hnKv
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) *
            (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 72 : ℝ) * ((72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) *
            (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac)) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by rw [pow_add]; ring
      _ ≤ (1 / 72 : ℝ) * (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          have h1 : (72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤
              C_kv_e * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by
            dsimp only [C_kv_e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 hKvB) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 72 : ℝ) * G := by rw [mul_assoc ((1 / 72 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hHSPE0 := hCovHSPE (stkResDevWinK0 rk) pref₀ (hNotStop0 (stkResDevWinK0 rk) le_rfl)
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hEpToEarly : (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_early_tot := by
    have hEpLe : C_wt_e * C_ep_base ≤ C_early_tot := hCepLeEarly
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
    have hCkv1 : (1 : ℝ) ≤ C_kv_e := by
      dsimp only [C_kv_e]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ C_early_tot * C_eq / c_cube + 1 := by linarith [show 0 ≤ C_early_tot * C_eq / c_cube by positivity]
      have h12 : (1 : ℝ) ≤ 72 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := by have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
      exact one_le_mul_of_one_le_of_one_le h12 h3
    have hRpowLe1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 24) := le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = (C_wt_e * C_ep_base) * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ (C_wt_e * C_ep_base) * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hRpowLe1)
          (by positivity)
      _ = C_wt_e * C_ep_base := mul_one _
      _ ≤ C_early_tot := hEpLe
  have hMidInj : Function.Injective (midSlot (m := r_tgt.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r_tgt.template.nonRootPlacedSlots = (P_old ∪ P_new).image (midSlot (m := r_tgt.pathLen)) :=
    stkDev_placed_slots r_tgt k₀






  have hCardPlS1 : r_tgt.template.nonRootPlacedSlots.card + S1_tgt.card ≤ q.Mfac := by
    have hPlLe : r_tgt.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r_tgt.template.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r_tgt.template.placedSlots_card_le (r_tgt.len.2)
    have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1)
    have hS1B : S1_tgt.card ≤ r_tgt.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S1_tgt]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    exact stkDev_card_factors hPlLe hOpLe hS1B



  have hGoodOfStop : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
        (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
        pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
      SeqGridGoodDensAll hmLe (1 / 2 : ℝ) s := fun s hPosS hStop => by
    have hG := hGDn.2.2.2 pref₀ n (N - k₀) hmLe hAWin hFNe L_lo L_mid p_c hpc0 hpc1
      pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) s hPosS
      (fun t => by
        have hNotR : ¬ rStop ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩
            (pathPrefix (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st))
              ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩) :=
          stkDev_not_rule_of_lt_prefixStop rStop _ (by have := t.2; omega) (lt_of_lt_of_le (by change k₀ + t.1 < k; dsimp [m₁] at t; omega) hStop)
        have hGlo := hCovGlo ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩ _ hNotR
        exact ⟨hGlo.1, hGlo.2.1⟩)
      hNotGlo0.2.1 hPos0
      (fun j hj => (hCovGlo j _ (hNotStop0 j (Fin.le_iff_val_le_val.mpr hj))).1)
    intro t
    have hGt := hG t
    exact ⟨hGt.1, hGt.2.1, fun c hc => ⟨(hGt.2.2 c hc).1,
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hGDn.2.1]) (Nat.cast_nonneg _)) (hGt.2.2 c hc).2⟩⟩
  -- Split on `k₀ = 0` vs `k₀ > 0`!
  by_cases hk0Z : k₀ = 0
  · as_aux_lemma => -- **CASE 1: `k₀ = 0`** (`st₀ = initFullState`, `P_old = ∅`, `m_l1 = S1_tgt.card`, `I_prom = ∅`)!
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := (Finset.mem_filter.mp hj).2.2; omega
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
    let placedNewPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) :=
      fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 :=
      fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) :=
      fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r_tgt.template.nonRootPlacedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]; exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin m_l1 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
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
    have hWitSumK1 : ∀ (e : Fin m_l1) (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n), f ∈ Base →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter
            (seqGridWitActive spec st₀ A_win)).attach,
          pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := fun e f _ => by
      have hU := hWitSumUnif (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      rw [hk0Z, Nat.sub_zero] at hU
      have hB1Lo := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN
        (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e)).1
      have hKGe : C_b1_tot / certBeta1LoConst ≤ K_fac := le_trans (le_max_right _ _) (le_max_right _ _)
      have hLoPos := certBeta1LoConst_pos
      calc _ ≤ C_b1_tot * ((k₁ : ℝ) / (n : ℝ)) := hU
        _ = (C_b1_tot / certBeta1LoConst) * (certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ))) := by field_simp [hLoPos.ne']
        _ ≤ K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) :=
            mul_le_mul hKGe hB1Lo (by positivity) (by linarith [le_max_left 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))])
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤
        W_max * (C_e0_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
      rw [hCompPE0 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_dist.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_dist, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      refine le_trans hWtStrip (mul_le_mul_of_nonneg_left ?_ hW0)
      have hPerFW : ∀ fw ∈ I_dist,
          (∏ i ∈ edgeFW fw, pHi i) =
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
            · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩
              have huEq' := Sum.inl.inj huEq; subst huEq'
              have hOn := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
              have hSlotNe : midSlot j.1 ≠ s1Slot e := fun h => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hF; cases hF
              exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j.1))
                ((Finset.mem_filter.mp hfG).2.2.2.2.1 _ _ hSlotNe.symm) hOn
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
        rcases Finset.mem_filter.mp hfw with ⟨hSig, _, hWA⟩
        rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        exact Finset.mem_sigma.mpr ⟨hfB, Fintype.mem_piFinset.mpr fun e => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1 e, hWA e⟩⟩
      have hPerF : ∀ f ∈ Base,
          (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) *
          (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
            ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) ≤
          (K_fac ^ q.Mfac) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := fun f hf => by
        have hP : (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) ≤
            (K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) := by
          rw [hPlEq, hPoldEmp, Finset.empty_union]
          erw [Finset.prod_image (fun a _ b _ h => hMidInj h)]
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_attach P_new]
          refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun j _ => ?_
          split_ifs with hA
          · have h1 := hPtFac j.1 j.2 (f (midSlot j.1)) hA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j.1) (by simp [midSlot])))
            rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1; exact h1
          · exact mul_nonneg (by dsimp [K_fac]; linarith [le_max_left 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))]) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
        have hW : (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
              ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) ≤
            (K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region e.1)) e.2) := by
          rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
            (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0)).symm]
          have hRe : (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region e.1)) e.2) =
              ∏ e : Fin m_l1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e) := by
            rw [← Finset.prod_attach S1_tgt]; exact (Fintype.prod_equiv eS1 _ _ (fun _ => rfl)).symm
          have hCard : S1_tgt.card = (Finset.univ : Finset (Fin m_l1)).card := by simp [m_l1]
          rw [hRe, hCard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun e _ => ?_
          rw [← Finset.sum_attach ((candWit f e).filter (seqGridWitActive spec st₀ A_win))]
          have hA := hWitSumK1 e f hf
          refine le_trans ?_ hA
          exact le_of_eq (Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2)
        have hKPow : K_fac ^ P_new.card * K_fac ^ S1_tgt.card ≤ K_fac ^ q.Mfac := by
          rw [← pow_add]; refine pow_le_pow_right₀ (le_max_left _ _) ?_
          rw [show P_new.card = r_tgt.template.nonRootPlacedSlots.card by rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]]
          exact hCardPlS1
        have hPlSplit : (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ)) =
            (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region i))) *
            (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        calc _ ≤ ((K_fac ^ P_new.card) * (∏ i ∈ r_tgt.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region i)) / (n : ℝ))) *
              ((K_fac ^ S1_tgt.card) * (∏ e ∈ S1_tgt, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region e.1)) e.2)) :=
            mul_le_mul hP hW (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
              (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
          _ = (K_fac ^ P_new.card * K_fac ^ S1_tgt.card) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [hPlSplit]; dsimp [P_fac_tgt1]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hKPow (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt1.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt1.2.1 e he).le)) (Finset.prod_nonneg fun _ _ => by positivity))
      have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r_tgt.template.region i)) := by
        have hOpLe : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1)
        have hHalf : (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card ≤
            ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r_tgt.template.region i)) := by
          rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
            have := hQSlWin1 (band3RegionResCell (r_tgt.template.region i)); rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at this; exact this
        have hM := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hOpLe) hHalf (by positivity) (by positivity)
        have hEq : (2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card * (1 / 2 : ℝ) ^ r_tgt.template.nonRootOpenSlots.card = 1 := by
          rw [← mul_pow]; norm_num
        exact hEq.symm.trans_le hM
      calc (∑ fw ∈ I_dist, _)
          ≤ ∑ fw ∈ Base.sigma (fun f => Fintype.piFinset fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
              (∏ j ∈ P_new.attach, if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) h) else 0) *
              (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubS fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
        _ = ∑ f ∈ Base, (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) *
              (∑ w ∈ Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
                ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            rw [Finset.mul_sum]
        _ ≤ ∑ _f ∈ Base, (K_fac ^ q.Mfac) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := Finset.sum_le_sum hPerF
        _ = (Base.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := by
            have hM := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ (Base.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) by
              have hP0 : 0 ≤ P_fac_tgt1 := mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt1.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt1.2.1 e he).le)
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hKfac0_e _)) (mul_nonneg hP0 (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)))
            have hEnv0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt := stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt
            have hStep : (Base.card : ℝ) * (K_fac ^ q.Mfac) * (P_fac_tgt1 * (∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r_tgt.template.region i))) ≤
                ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := by
              unfold stkResVScale; dsimp only [Base]
              have hRest0 : 0 ≤ ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * P_fac_tgt1 *
                  ((∏ _i ∈ r_tgt.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                    ∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r_tgt.template.region i))) :=
                mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_e _)) (mul_nonneg (Finset.prod_nonneg fun i hi => (hInvTgt1.1 i hi).le) (Finset.prod_nonneg fun e he => (hInvTgt1.2.1 e he).le)))
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
              have hAdd := mul_le_mul_of_nonneg_right (show ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) ≤
                ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt from le_add_of_nonneg_right hEnv0) hRest0
              linarith only [hAdd]
            linarith only [hM, hStep]
        _ ≤ C_e0_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := mul_le_mul_of_nonneg_right (le_max_left _ _) hPfacTgt1VS1NN
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        W_max * (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg hW0 (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacTgt1VS1NN)
      · have hWtStrip : (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        refine le_trans hWtStrip (mul_le_mul_of_nonneg_left ?_ hW0)
        have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 (by positivity) q hQD hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by
            dsimp only [IsSlotActiveAt]; rw [if_neg (by simp [hPoldEmp])]
            change f i ∈ st₀.openSet
            rw [hSt0Eq]; simp [initFullState]⟩)
          pHi hpHi0 (K_fac := K_fac) (le_max_left _ _) hPtFac hWitSumK1 hBinv1 hInvTgt1 A hANE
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

        rw [hSumEq]; refine le_trans hB ?_
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_e _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) h2 (pow_nonneg hCw0_e r_tgt.pathLen) (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_e p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_e : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_e _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e) hPfacTgt1VS1NN
        dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    -- `H_hi 1` (`I_diag`) bounds via `stk_diag_partialExpect_le`:
    have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
        pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
      rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]
      rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxC hxA]
      have hUp := hUP.2 ⟨c, hcA⟩ ⟨x, hxC⟩
      have hPtB := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN
        (fun c' hc' hNe => ⟨(hAreaAcc c' hc' hNe).1, le_trans (hAreaAcc c' hc' hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩)
        (fun d b => hBetaCap k₀ hk0LtN.le d b) hCellLo0 (by norm_num : (0 : ℝ) ≤ 17) (Nat.cast_nonneg (k₁ - k₀)) c (hASub hcA) (hFNe c hcA)
      dsimp only at hPtB
      rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hPtB
      change 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ (17 * C_pt * ((k₁ - k₀ : ℕ) : ℝ)) / ((n : ℝ) ^ 2) at hPtB
      have hk1LeN' : ((k₁ - k₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith)
            _ = (n : ℝ) := Real.rpow_one _
        exact le_trans (Nat.cast_le.mpr hk1SubLeMhi) (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _)) h1)
      calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxC⟩⟩)
          ≤ 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) := hUp
        _ ≤ (17 * C_pt * ((k₁ - k₀ : ℕ) : ℝ)) / ((n : ℝ) ^ 2) := hPtB
        _ ≤ (17 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1LeN' (by positivity)) (sq_nonneg _)
        _ = (17 * C_pt) / (n : ℝ) := by field_simp [hnPos.ne']
        _ ≤ B_pt / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le
    have hDiagGen : ∀ (st' : FullProcessState n (PaperBand1LineIdx n p.R0)) (hEqSt : st' = initFullState n (PaperBand1LineIdx n p.R0))
        (pHi' : Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)) → ℝ) (hpHi0' : ∀ i, 0 ≤ pHi' i)
        (hPtMax' : ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win), pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
        (hPtFac' : ∀ j : Fin r_tgt.pathLen, r_tgt.template.midPlaced j = true → ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win),
          x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_tgt.template.region (midSlot j))) →
          pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)))
        (hWitSum' : ∀ (e : Fin m_l1) f, f ∈ Base →
          (∑ w ∈ ((seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st' A_win)).attach,
            pHi' (hiWitCoord spec st' m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
          K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region (s1Slot e))) (s1Dir e))
        (A' : Finset (Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)))),
        let candWit' := fun (f : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_diag' := (Base.sigma fun f => (Fintype.piFinset (candWit' f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ (Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st' A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st' A_win (fw.2 e))
        let edgeFW' := fun fw : (Σ _ : Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
          seqGridHiEdge spec st' m₁ A_win ((Finset.univ.filter fun j : Fin r_tgt.pathLen => r_tgt.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
        (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) ∧
        (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
            (C_w ^ r_tgt.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
      intro st' hEqSt; subst hEqSt; intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A'
      have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hHSPE0.1; change HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hStk1_0; change StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hHSPE0.2; change PreExtBoundAt hn M_dir RB2 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hD := stk_diag_partialExpect_le (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 (by positivity) q hQD
        (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy (fun c => by have := hQSlWin1 c; rwa [hk0Z] at this)
        hHS0' hStk1_0' hPre0' r_tgt (fun i hi => by have := hLive i hi (by simp [hPoldEmp]); rwa [hk0Z] at this)
        A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
        (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_max_left _ _) (le_max_left _ _)
        hPtMax' hPtFac' hWitSum' hBinv1 hInvTgt1 A'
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
      constructor
      · intro hA0
        have hS : (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) = ∑ fw ∈ S_R, ∏ i ∈ eR fw, pHi' i :=
          Finset.sum_congr hIeq' fun fw _ => Finset.prod_congr (hEdEq' fw) fun _ _ => rfl
        change (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) ≤ _
        rw [hS]; exact hD.1 hA0
      · intro hANE
        have hS : (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) =
            ∑ fw ∈ S_R.filter (fun fw => A' ⊆ eR fw), ∏ i ∈ eR fw \ A', pHi' i :=
          stkDev_edges_sum pHi' A' (f := eL) (g := eR) (s := S_L) (t := S_R) hIeq' (fun fw _ => hEdEq' fw)
        change (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) ≤ _
        rw [hS]; exact hD.2 hANE
    have hDiag0 : (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤
        C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := by
      have hCall := (hDiagGen st₀ hSt0Eq pHi hpHi0 hPtMax0
        (fun j hjT x hxA hxC => by
          have hjN : j ∈ P_new := by rw [hPnewEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩
          have h1 := hPtFac j hjN x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1)
        hWitSumK1 ∅).1 rfl
      simpa only [I_diag, edgeFW, pairAct, placedNewPts, candWit, reqLine1, exclPts, hPnewEq] using hCall
    have hE1Empty : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (1 / 32 : ℝ) * G := by
      rw [hCompPE1 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      refine le_trans hWtStrip ?_
      have hInvLe : C_wt_e * C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / c_cube) ≤ 1 / 32 := by
        have hB := hNe1 n hnE1
        have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by
          calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (8 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
            _ = ((egloL n) ^ 2) ^ (4 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
            _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
        have hNum : 32 * C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) * (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (1 - p.eta1 / 4) :=
          le_trans (mul_le_mul (by linarith : 32 * C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) ≤ 32 * C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) + 1) hL7 (by positivity) (by positivity)) hB
        have hEqN : (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) := by rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one]
        have hM := mul_le_mul_of_nonneg_right hNum (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
        rw [hEqN] at hM
        rw [show C_wt_e * C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / c_cube) =
            (C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) / (n : ℝ) by dsimp [B_inv]; ring,
            div_le_iff₀ hnPos]; linarith only [hM]
      have hL3Ge1 : (1 : ℝ) ≤ (egloL n) ^ 3 := one_le_pow₀ hLGe1
      calc W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i)
          ≤ (C_e1_base * (1 / (n : ℝ)) * B_inv) * (W_max * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
            have := mul_le_mul_of_nonneg_left hDiag0 hW0; exact this.trans_eq (by ring)
        _ ≤ (C_e1_base * (1 / (n : ℝ)) * B_inv) * ((C_wt_e * C_eq / (c_cube * (egloL n) ^ 3)) * G) :=
            mul_le_mul_of_nonneg_left hWtScale1ToG (by positivity)
        _ ≤ (C_wt_e * C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / c_cube)) * G := by
            have hD : C_wt_e * C_eq / (c_cube * (egloL n) ^ 3) ≤ C_wt_e * C_eq / c_cube :=
              div_le_div_of_nonneg_left (by have : 0 ≤ C_wt_e := (by linarith); positivity) hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
            have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hGPos) (show 0 ≤ C_e1_base * (1 / (n : ℝ)) * B_inv by positivity)
            exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
        _ ≤ (1 / 32 : ℝ) * G := mul_le_mul_of_nonneg_right hInvLe hGPos
    have hE1NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
        W_max * (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := fun A hANE => by
      rw [hCompPE1 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg hW0 (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacTgt1VS1NN)
      · have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        refine le_trans hWtStrip (mul_le_mul_of_nonneg_left ?_ hW0)
        have hD : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
              (C_w ^ r_tgt.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := by
          have hCall := (hDiagGen st₀ hSt0Eq pHi hpHi0 hPtMax0
            (fun j hjT x hxA hxC => by
              have hjN : j ∈ P_new := by rw [hPnewEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩
              have h1 := hPtFac j hjN x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1)
            hWitSumK1 A).2 hANE
          simpa only [I_diag, edgeFW, pairAct, placedNewPts, candWit, reqLine1, exclPts, hPnewEq] using hCall
        refine le_trans hD ?_
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
        have hStep1 : ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + C_b1_tot) := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hCb1
          have hQ2K0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ2K0) h2 (pow_nonneg hCw0_e r_tgt.pathLen) (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_e p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_e1 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_e _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e1) hPfacTgt1VS1NN
        dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwte0_e hCep0_e) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _)))) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
      rw [show (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        ((C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, eHiVal, 0]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, e'HiVal, 0]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact he'Hi0; exact le_rfl
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact he'HiLe; exact le_rfl
    have hCe0Le : C_wt_e * C_e0_base ≤ C_early_tot := hCe0LeEarly
    have hE0Le32 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 32 : ℝ) * G :=
      le_trans (by
        have h1 : W_max * (C_e0_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) ≤
            C_e0_base * ((C_wt_e * C_eq / (c_cube * (egloL n) ^ 3)) * G) := by
          have := mul_le_mul_of_nonneg_left hWtScale1ToG hCe0_0_e; exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
        have h2 := mul_le_mul_of_nonneg_right hCe0Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hE0Empty.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))) hEarly32
    have hE1LeE : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G := by
      rw [hCompPE1 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hBinvN1 : (1 / (n : ℝ)) * B_inv ≤ 1 := by
        have hB := hNe1 n hnE1
        have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by
          calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (8 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
            _ = ((egloL n) ^ 2) ^ (4 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
            _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
        have hCGe : (2 * C_rat) ^ q.Mfac ≤ 32 * C_wt_e * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) + 1 := by
          have h1 : (1 : ℝ) ≤ 32 * C_wt_e * C_e1_base * (C_eq / c_cube) := by
            have hC1 : (1 : ℝ) ≤ C_e1_base := by
              dsimp only [C_e1_base]
              have ha : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
              have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) := one_le_pow₀ (by norm_num)
              have hc : (1 : ℝ) ≤ K_fac ^ q.Mfac := one_le_pow₀ (le_max_left _ _)
              have hd : (1 : ℝ) ≤ B_pt := le_max_left _ _
              exact one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd
            have hC2 : (1 : ℝ) ≤ C_eq / c_cube := by
              rw [one_le_div hcCubePos]
              have h1 : c_cube ≤ 1 := by
                dsimp only [c_cube]; rw [one_div_le (by dsimp [C_rat]; positivity) zero_lt_one, div_one]
                have hR1 : (1 : ℝ) ≤ C_rat := le_max_left _ _
                have hE1 : (1 : ℝ) ≤ (C_rat * Real.exp q.K1) ^ (2 * q.Mfac) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hR1 (Real.one_le_exp q.K1_pos.le))
                exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hR1) hE1
              have h2 : (1 : ℝ) ≤ C_eq := by dsimp [C_eq]; linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 * Real.exp q.K1 by linarith only [Real.one_le_exp q.K1_pos.le]) (n := q.Mfac)]
              exact h1.trans h2
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hCwte) hC1) hC2
          have hh := le_mul_of_one_le_left (show (0 : ℝ) ≤ (2 * C_rat) ^ q.Mfac by dsimp [C_rat]; positivity) h1
          linarith only [hh]
        have h1 : (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (1 - p.eta1 / 4) :=
          le_trans (mul_le_mul hCGe hL7 (by positivity) (by positivity)) hB
        have hM := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
        rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one] at hM
        rw [one_div_mul_eq_div, div_le_one hnPos]; dsimp [B_inv]; exact (le_of_eq (by ring)).trans hM
      have hCe1Le : C_wt_e * C_e1_base ≤ C_early_tot := hCe1LeEarly
      have h1 : W_max * (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤
          C_e1_base * (W_max * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
        have hA := mul_le_mul_of_nonneg_left hDiag0 hW0
        have hB := mul_le_mul_of_nonneg_left hBinvN1 (show 0 ≤ C_e1_base * (W_max * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) from mul_nonneg hCe1_0_e (mul_nonneg hW0 hPfacTgt1VS1NN))
        exact hA.trans ((le_of_eq (by ring)).trans (hB.trans_eq (by ring)))
      have h2 := le_trans hWtStrip (le_trans h1 (mul_le_mul_of_nonneg_left hWtScale1ToG hCe1_0_e))
      have h3 := mul_le_mul_of_nonneg_right hCe1Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
      exact h2.trans ((le_of_eq (by ring)).trans (h3.trans_eq (by ring)))
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo, ?_⟩
    intro _ _ _ _ _
    refine ⟨hFailLe, hCompW0, hCompDeg,
      (fun _ _ h => absurd h (Finset.notMem_empty _)), (fun _ _ h => absurd h (Finset.notMem_empty _)),
      hE'Hi0, hE'HiLe, (fun _ => le_rfl), (fun _ => le_rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLoSand⟩
    · intro j; fin_cases j
      · change _ ≤ eHiVal
        dsimp only [eHiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG hCe0_0_e
        have h2 := mul_le_mul_of_nonneg_right hCe0Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hE0Empty.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))
      · exact hE1LeE
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · change _ ≤ e'HiVal
        dsimp only [e'HiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG (show 0 ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) from mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))
        exact ((hE0NE A hANE).trans ((le_of_eq (by ring)).trans h1)).trans_eq (by ring)
      · change _ ≤ e'HiVal
        dsimp only [e'HiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG (show 0 ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) from mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))
        exact ((hE1NE A hANE).trans ((le_of_eq (by ring)).trans h1)).trans_eq (by ring)
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; simp [H_lo, E_lo, partialExpect]
    · intro j A _; simp [H_lo, E'_lo, partialExpect]
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 72 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · intro j; change kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 72 : ℝ) * G
      have hZ : kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d = 0 := by simp [E_lo, E'_lo]
      rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · have hPE0NN : 0 ≤ partialExpect pHi (H_hi 0) (w_hi 0) ∅ := by
        rw [hCompPE0 pHi ∅]; exact Finset.sum_nonneg fun fw hfw => mul_nonneg (hWtB fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).1 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      rw [abs_le]; constructor <;> linarith only [hPE0NN,hE0Le32,hVctrLe32,hVctr0,hGPos]
    · rw [hEHi2Z ∅, add_zero]; linarith only [hE1Empty,hGPos]
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg hVctr0]; linarith only [hVctrLe32,hGPos]
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]; positivity
    · intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hSand := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS
        (fun t l hl => hVE.2.2 t l _ hl) (fun t v => hTE.2.1 t v _) m₁ le_rfl
        Base wt (fun f hf => (hWtB f hf).1) placedNewPts
        (fun _ _ u _ => by rw [hSt0Eq]; simp [initFullState])
        reqLine1 exclPts (fun f _ e => by rw [hSt0Eq]; simp [initFullState])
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
      unfold stkResValidSet; rw [← hC.1, ← hC.2.1]; linarith
  · as_aux_lemma => -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base_k0` at `st₀` + promotion polynomial `H_hi 2 := I_prom`)!
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlRefNE : r_ref.template.nonRootPlacedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r_ref.template.nonRootPlacedSlots hPlRefNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hPos : 0 < paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r_ref.template.region iStar)) := by
        rw [← hSup]; exact hk0Pos
      exact (stage_entryTick_ge_div_of_pos (n := n) _ (hElig.2.2 iStar hiStar).1 hPos).trans_eq hSup.symm

    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_tgt.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjLt := (Finset.mem_filter.mp hj).2.2
      have hjPl : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
      have hG := hTgtPlGood (midSlot j) hjPl
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen hG.1 (hElig.2.2 iStar hiStar).1 hG.2.1 (by rw [← hSup]; exact hjLt)
      exact ⟨(by have h := hFr.1; rwa [← hSup] at h), hFr.2 k₁ (by rw [← hSup]; exact hk0Lt1.le) hk1LeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0, r_tgt.template.sig i d = true →
        c_old ≤ concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r_tgt.template.region i)) d := fun i _ d _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN (band3RegionResCell (r_tgt.template.region i)) d).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; rw [mul_comm] at hDM; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
          rw [← hSub]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (by unfold certMassDen; positivity)]; linarith only [hnGe2, h2]
      have hk1Frac : 1 / (2 * (certMassDen : ℝ)) ≤ (k₁ : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by unfold certMassDen; positivity) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ _ (show (2 * (certMassDen : ℝ)) ≠ 0 by unfold certMassDen; positivity)
        rw [one_mul]
        exact hEq.symm.trans_le (hM.trans (mul_le_mul_of_nonneg_right hLe (by positivity)))
      have hLo : certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hk1Frac certBeta1LoConst_pos.le
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans hLo hB1)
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
    let placedNewPts : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) :=
      fun f => P_new.image fun j => f (midSlot j)
    have hPNewLePl : P_new.card ≤ r_tgt.template.nonRootPlacedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by
      have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      calc _ ≤ (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card +
              ((P_new.attach.filter _).image _).card := Finset.card_union_le _ _
        _ ≤ 1 + P_new.card := Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (le_trans Finset.card_image_le (by simpa using Finset.card_filter_le P_new.attach _))
        _ ≤ d := by dsimp only [d]; omega
    let candWit0 : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → Fin 0 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f e => seqGridCandWit spec st₀ m₁ ((fun _ => Fin.elim0) f e) ((fun _ => Fin.elim0) f e)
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
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤
        W_max * (C_e0_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
      rw [hCompPE0 pHi ∅]
      have hWtStrip : (∑ fw ∈ I_dist0.filter (fun fw => ∅ ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ ∅, pHi i) ≤
          W_max * (∑ fw ∈ I_dist0, ∏ i ∈ edgeFW0 fw, pHi i) := by
        rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
        exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
          (hWtB fw.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      refine le_trans hWtStrip (mul_le_mul_of_nonneg_left ?_ hW0)
      have hUnp := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k₁) hn3 hm (by positivity) q hQD
        hStk0 hQSlWin1 r_tgt hGoodTgt.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_max_left _ _) hcOldPos (min_le_left _ _) hOldGe hS1Ge
      have hPerFW : ∀ fw ∈ I_dist0, (∏ i ∈ edgeFW0 fw, pHi i) ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun fw hfw => by
        have hfB : fw.1 ∈ Base_k0 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfB).1).1
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
        have hPA : ∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win := (Finset.mem_filter.mp hfw).2.1
        have hEdEq : edgeFW0 fw = P_new.attach.image (fun j =>
            hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))) := by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
            rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_le_prod₀ (fun _ _ => hpHi0 _) fun j _ =>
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
      have hProdNN : 0 ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r_tgt.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region (midSlot j))) :=
        Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by dsimp [K_fac]; linarith [le_max_left 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))])
          (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
      calc (∑ fw ∈ I_dist0, ∏ i ∈ edgeFW0 fw, pHi i) ≤ ∑ _fw ∈ I_dist0, _ := Finset.sum_le_sum hPerFW
        _ = (I_dist0.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Base_k0.card : ℝ) * _ := mul_le_mul_of_nonneg_right hCardLe hProdNN
        _ ≤ _ := hUnp
        _ ≤ C_e0_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁) := mul_le_mul_of_nonneg_right (le_max_right _ _) hPfacTgt1VS1NN
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        W_max * (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1); omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg hW0 (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacTgt1VS1NN)
      · have hWtStrip : (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), wt fw.1 * ∏ i ∈ edgeFW0 fw \ A, pHi i) ≤
            W_max * (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), ∏ i ∈ edgeFW0 fw \ A, pHi i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun fw hfw => mul_le_mul_of_nonneg_right
            (hWtB fw.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).1).1).2
            (Finset.prod_nonneg fun _ _ => hpHi0 _)
        refine le_trans hWtStrip (mul_le_mul_of_nonneg_left ?_ hW0)
        have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 (by positivity) q hQD hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 r_tgt hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (K_fac := K_fac) (le_max_left _ _) hPtFac (fun e => Fin.elim0 e) hBinv1 hInvTgt1 A hANE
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

        rw [hSumEq]; refine le_trans hB ?_
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
          have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
          have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_e _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) h2 (pow_nonneg hCw0_e r_tgt.pathLen) (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) (pow_nonneg hCw0_e p.Mstk)) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_e : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_e _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e) hPfacTgt1VS1NN
        dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    -- `H_hi 2` (`I_prom`) bounds via `stk_prom_partialExpect_le`:
    have hK1SubLeN : ((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]
      have h1 : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith)
          _ = (n : ℝ) := Real.rpow_one _
      exact le_trans (Nat.cast_le.mpr hk1SubLeMhi) (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _)) h1)
    have hPromB : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ W_max * (C_e2_base * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) ∧
        ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
          W_max * (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac_tgt1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_tgt k₁)) := by
      have hCall := fun A => stk_prom_partialExpect_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 (by positivity) (by positivity) q hQD
        hInv0 hDisj0 hHSPE0.1 hStk0 hStk1_0 hHSPE0.2 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1
        r_tgt hGoodTgt.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        Base_all Finset.Subset.rfl pHi hpHi0 (K_fac := K_fac) (B_wit := C_b1_tot) (le_max_left _ _)
        hCb10_e
        hPtFac (fun l excl => le_trans (hWitSumUnif l excl) (mul_le_of_le_one_right hCb10_e hK1SubLeN))
        hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge hInvTgt1 A
      constructor
      · rw [hCompPE2 pHi ∅]
        have hWtStrip : (∑ a ∈ I_prom.filter (fun a => ∅ ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ ∅, pHi i) ≤
            W_max * (∑ a ∈ I_prom, ∏ i ∈ edge_prom a, pHi i) := by
          rw [Finset.mul_sum]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
          exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
            (hWtB a.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp ha).1).2).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
        have hP0 := (hCall ∅).1 rfl; try dsimp only at hP0
        exact le_trans hWtStrip (mul_le_mul_of_nonneg_left (hP0.trans_eq (by dsimp only [C_e2_base])) hW0)
      · intro A hANE; rw [hCompPE2 pHi A]
        by_cases hAd : d < A.card
        · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := Finset.card_le_card (Finset.mem_filter.mp hx).2; have := hDegProm x (Finset.mem_filter.mp hx).1; omega
          rw [hEmp, Finset.sum_empty]; exact mul_nonneg hW0 (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacTgt1VS1NN)
        · have hWtStrip : (∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt a.1.2 * ∏ i ∈ edge_prom a \ A, pHi i) ≤
              W_max * (∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), ∏ i ∈ edge_prom a \ A, pHi i) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
              (hWtB a.1.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ha).1).1).2).1).1).2 (Finset.prod_nonneg fun _ _ => hpHi0 _)
          have hPA := (hCall A).2 hANE; try dsimp only at hPA
          refine le_trans hWtStrip (mul_le_mul_of_nonneg_left (le_trans hPA ?_) hW0)
          have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
          have hPathLe : r_tgt.pathLen ≤ p.Mstk := r_tgt.len.2
          have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
          have hMfacLe : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
          have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r_tgt.pathLen) ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
            have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
            have h2 : C_w ^ r_tgt.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
            have h3 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) :=
              mul_le_mul hMfacLe (add_le_add hACard (le_refl 1)) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)
            have h4 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) ≤
                (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
                (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)
            have h40 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)
            exact mul_le_mul (mul_le_mul h4 h1 (pow_nonneg (Nat.cast_nonneg _) _) h40)
              h2 (pow_nonneg hCw0_e _) (mul_nonneg h40 (pow_nonneg (Nat.cast_nonneg _) _))
          have hRhs0_e2 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0_e _)
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e2) hPfacTgt1VS1NN
          dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCwte0_e hCep0_e) (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _)))) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
      rw [show (C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        ((C_wt_e * C_ep_base) * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, 0, eHiVal]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, 0, e'HiVal]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact le_rfl; exact he'Hi0
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact le_rfl; exact he'HiLe
    have hCe0Le : C_wt_e * C_e0_base ≤ C_early_tot := hCe0LeEarly
    have hCe2Le : C_wt_e * C_e2_base ≤ C_early_tot := hCe2LeEarly
    have hE0Le32 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 32 : ℝ) * G :=
      le_trans (by
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG hCe0_0_e
        have h2 := mul_le_mul_of_nonneg_right hCe0Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hE0Empty.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))) hEarly32
    have hE2Le32 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 32 : ℝ) * G :=
      le_trans (by
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG hCe2_0_e
        have h2 := mul_le_mul_of_nonneg_right hCe2Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hPromB.1.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))) hEarly32
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo, ?_⟩
    intro _ _ _ _ _
    refine ⟨hFailLe, hCompW0, hCompDeg,
      (fun _ _ h => absurd h (Finset.notMem_empty _)), (fun _ _ h => absurd h (Finset.notMem_empty _)),
      hE'Hi0, hE'HiLe, (fun _ => le_rfl), (fun _ => le_rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLoSand⟩
    · intro j; fin_cases j
      · change _ ≤ eHiVal
        dsimp only [eHiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG hCe0_0_e
        have h2 := mul_le_mul_of_nonneg_right hCe0Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hE0Empty.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · change _ ≤ eHiVal
        dsimp only [eHiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG hCe2_0_e
        have h2 := mul_le_mul_of_nonneg_right hCe2Le (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G from mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos)
        exact (hPromB.1.trans ((le_of_eq (by ring)).trans h1)).trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))
    · intro j A hANE; fin_cases j
      · change _ ≤ e'HiVal
        dsimp only [e'HiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG (show 0 ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) from mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))
        exact ((hE0NE A hANE).trans ((le_of_eq (by ring)).trans h1)).trans_eq (by ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · change _ ≤ e'HiVal
        dsimp only [e'HiVal]
        have h1 := mul_le_mul_of_nonneg_left hWtScale1ToG (show 0 ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) from mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _))
        exact ((hPromB.2 A hANE).trans ((le_of_eq (by ring)).trans h1)).trans_eq (by ring)
    · intro j; simp [H_lo, E_lo, partialExpect]
    · intro j A _; simp [H_lo, E'_lo, partialExpect]
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 72 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
    · intro j; change kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 72 : ℝ) * G
      have hZ : kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d = 0 := by simp [E_lo, E'_lo]
      rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · have hPE0NN : 0 ≤ partialExpect pHi (H_hi 0) (w_hi 0) ∅ := by
        rw [hCompPE0 pHi ∅]; exact Finset.sum_nonneg fun fw hfw => mul_nonneg (hWtB fw.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1).1).1).1 (Finset.prod_nonneg fun _ _ => hpHi0 _)
      rw [abs_le]; constructor <;> linarith only [hPE0NN,hE0Le32,hVctrLe32,hVctr0,hGPos]
    · rw [hEHi1Z ∅, zero_add]; linarith only [hE2Le32,hGPos]
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg hVctr0]; linarith only [hVctrLe32,hGPos]
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]; positivity
    · -- Weighted upper sandwich `hSandHi` at `k₀ > 0` (`Base_k0` + `I_prom`)!
      intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hVE_s : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) :=
        fun t l hl => hVE.2.2 t l _ hl
      have hTE_s : ∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v := fun t v => hTE.2.1 t v _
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
              · have hjN : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r_tgt.pathLen) ∈ P_new :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, fun hInO => hO ⟨⟨i.1 / 2, by have := i.2; omega⟩, hInO, Fin.ext (by dsimp [midSlot]; omega)⟩⟩
                have hEqI : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r_tgt.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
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
          _ = ∑ x ∈ PromF.image pickX, wt x.1.2 * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) := by
              rw [Finset.sum_image (fun a ha b hb h => hPickInj a ha b hb h)]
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
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith

/-! ### 3b. Unified Weighted Late-Window (`k₁ < k ≤ k_act`) Upper Polynomial Discharge -/


end NoThreeInLine.Closure
