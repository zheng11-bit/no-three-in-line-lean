import NoThreeInLine.Closure.ConcreteConSeqCore

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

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

set_option maxHeartbeats 3200000 in
/-- **POLYMORPHIC EARLY-WINDOW (`k₀ < k ≤ k₁`) UPPER `SeqGrid` DISCHARGE FOR `ConResIdx` (`conRes_early_hi_discharge`)**:
    Works uniformly for EVERY `M ∈ [p.Maux, p.Mstk]`, discharging BOTH `E_con^+` (`M < p.Mstk`) AND
    `E_con` (`M = p.Mstk`, with `H_lo ≡ ∅` since `conResVRef r k ≤ (1 / 16) * G`) in ONE theorem! -/
theorem conRes_early_hi_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) :
    conResEarlyHiProp hM hDiv80k hMSize q hQD D₀ := by
  unfold conResEarlyHiProp
  intro p d C_con C_stk C_stk1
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
  obtain ⟨c_area, C_area, N_cal4, hcAreaPos, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := conRes_window_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨cOpen, N_gd, _, _, hGD⟩ := seqGrid_goodDens_of_not_gloFull hM hDiv80k hMSize q
  obtain ⟨N_opA, _, hOpA⟩ := exists_N_openCellCard_approx_qRef_of_not_egloQ hM hDiv80k hMSize q
  -- Uniform `n, M`-independent constants (`M ≤ p.Mstk`):
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_tgt : ℝ := certMaxStageRate / (0.225 * certEpsDir)
  let C_b1_tot : ℝ := 17 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + C_tgt
  let K_fac : ℝ := max 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_pin_max : ℝ := max
    ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2)
    (40000 * (max 64 C_stk1) ^ p.Mstk)
  let B_pt : ℝ := max 1 (17 * C_pt)
  let C_e0_base : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_e1_base : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_base : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_tot
  let C_ep_base : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    C_pin_max * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCpinMax0 : 0 ≤ C_pin_max := le_trans (by have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
  have hCrat0_e : 0 ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hCpt0_e : 0 ≤ C_pt := by dsimp only [C_pt]; unfold certEpsDir; positivity
  have hCtgt0_e : 0 ≤ C_tgt := by dsimp only [C_tgt]; unfold certEpsDir; positivity
  have hCb10_e : 0 ≤ C_b1_tot := by dsimp only [C_b1_tot]; unfold certEpsDir; positivity
  have hKfac0_e : 0 ≤ K_fac := le_trans zero_le_one (le_max_left 1 _)
  have hBpt0_e : 0 ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hCcon0_e : 0 ≤ C_con := by dsimp only [C_con]; positivity
  have hCstk10_e : 0 ≤ C_stk1 := by dsimp only [C_stk1, C_stk]; positivity
  have hCe0_0_e : 0 ≤ C_e0_base := le_trans (by positivity) (le_max_left _ _)
  have hCe1_0_e : 0 ≤ C_e1_base := by dsimp only [C_e1_base]; positivity
  have hCe2_0_e : 0 ≤ C_e2_base := by dsimp only [C_e2_base]; positivity
  have hCep0_e : 0 ≤ C_ep_base := by dsimp only [C_ep_base]; positivity
  obtain ⟨C_early_tot, hCearly_def⟩ : ∃ x : ℝ, x = max 1 (max (C_e0_base + C_e1_base + C_e2_base) C_ep_base) := ⟨_, rfl⟩
  have hCearlyPos : 0 < C_early_tot := hCearly_def ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCepLeEarly : C_ep_base ≤ C_early_tot := hCearly_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hCe0LeEarly : C_e0_base ≤ C_early_tot := hCearly_def ▸ le_trans (by linarith only [hCe1_0_e, hCe2_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCe1LeEarly : C_e1_base ≤ C_early_tot := hCearly_def ▸ le_trans (by linarith only [hCe0_0_e, hCe2_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCe2LeEarly : C_e2_base ≤ C_early_tot := hCearly_def ▸ le_trans (by linarith only [hCe0_0_e, hCe1_0_e]) (le_trans (le_max_left _ _) (le_max_right _ _))
  clear hCearly_def
  -- Asymptotic thresholds:
  obtain ⟨N_rej, _, hNrej⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (21 + Real.log 4) / Real.log 2 + 1) (δ := 1) zero_lt_one 1
  obtain ⟨N_mu, _, hNmu⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2))
    (δ := 1 - (31 / 100 : ℝ) * p.eta1) (by linarith [p.eta1_lt_one_div_seven]) 1
  have hL3Ev := ((tendsto_rpow_atTop (show (0 : ℝ) < (3 : ℝ) / 2 by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (16 * max (1 / c_cube) (C_early_tot * C_eq / c_cube)))
  obtain ⟨N_l3, hNl3⟩ := Filter.eventually_atTop.mp hL3Ev
  let C_kv_e : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_e) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac)
  obtain ⟨N_binv, _, hNbinv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (2 * C_rat) ^ q.Mfac + 1) (δ := 1 - p.eta1 / 4) (by linarith [p.eta1_lt_one_div_seven]) (4 * q.Mfac)
  let N_early : ℕ := max (max (max N_cal4 N_reg) (max N_gd N_opA)) (max (max N_rej N_mu) (max N_l3 (max N_kv N_binv)))
  refine ⟨N_early, le_trans hNcal100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec N_hi N_lo lam p_coup rStop hQSlLo hCovGlo hCovHSPE M hMLo hMHi r hElig kFin hk0Lt hkLeAct hkLe1 k₀ k₀Fin pref₀ st₀ m₁ hmLe hPos0 hNotStop0 hCon0 hStk1_0 hNotRet0
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hnL : max (max N_cal4 N_reg) (max N_gd N_opA) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_rej N_mu) (max N_l3 (max N_kv N_binv)) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL)
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL)
  have hnGd : N_gd ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL)
  have hnOpA : N_opA ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL)
  have hnRej : N_rej ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnMu : N_mu ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnL3 : N_l3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR)
  have hnKv : N_kv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR))
  have hnBinv : N_binv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR))
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, _, hRB219, _,
    hMicroSqDiv, hMomMicro, hMomBdy, _, hSn, hnDen, _, hCareaSmall, hAreaAcc, _, hBetaCap, _,
    hQslSmall, _, hPCellLo, hRbdyLo, hRbdyHi, _⟩
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith [le_max_left 1 (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  set k := kFin.1
  set k_act := conResKAct (N := N) q r
  set k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
  rcases hReg n hnReg hn hm hMHi r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, hAllReg, hEarlyReg, hInvProd1⟩
  change k₀ < k₁ at hk0Lt1; change k₁ ≤ k_act at hk1LeAct; change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁, m_hi]; omega
  have hm₁LeR : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) :=
    le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
  have hk0AddM1 : k₀ + m₁ ≤ N := by dsimp only [m₁]; omega
  have hk0LtN : k₀ < N := by omega
  have hk1LeN : k₁ ≤ N := le_trans hk1LeAct (le_trans hkActLe hk0AddN)
  have hk1SubLeMhi : k₁ - k₀ ≤ m_hi := by omega
  -- `C_pin(M) ≤ C_pin_max` and `C_pin0(M) ≤ C_pin_max`:
  have hCpinLeMax : max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤ C_pin_max := by
    refine max_le_max ?_ ?_
    · have h1 : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
      have h2 : (24 : ℝ) ^ M ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hMHi
      have hC0 : 0 ≤ C_con := by positivity
      have hM1 := mul_le_mul_of_nonneg_right h1 hC0
      have hM2 := mul_le_mul hM1 (show 600 * (24 : ℝ) ^ M + 1 ≤ 600 * (24 : ℝ) ^ p.Mstk + 1 by linarith) (by positivity) (by positivity)
      linarith
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi) (by norm_num)
  have hCpin0LeMax : max ((2 : ℝ) ^ (D * (2 * M + 1)) * 1 * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤ C_pin_max := by
    refine le_trans (max_le_max ?_ le_rfl) hCpinLeMax
    have h1LeC : (1 : ℝ) ≤ C_con := by dsimp [C_con]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 330000) p.Mstk]
    have hM := mul_le_mul_of_nonneg_left h1LeC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)))
    have hM2 := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ (600 * (24 : ℝ) ^ M + 1) * 2)
    exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
  -- Extract `A_win`, `hAWin`, `hFNe`, `SeqGridGoodDensAll`:
  let A_win := (Finset.range m₁).biUnion fun t => spec.A_cur (k₀ + t)
  have hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win := fun t c hc =>
    Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_range.mpr t.2, hc⟩
  have hNotGlo0 := hCovGlo k₀Fin pref₀ (hNotStop0 k₀Fin le_rfl)
  have hGDn := hGD n hnGd hn RB2 k₀ m₁ hm₁LeR hk0AddM1 hQSlLo
  have hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty := fun c hc =>
    (hGDn.2.2.1 pref₀ hNotGlo0.2.1 c hc).2
  obtain ⟨stK0, hStK0Eq⟩ := exists_stage_of_sup_entryTick (n := n) r.template.placedSlots
    (fun i => band3RegionResCell (r.template.region i)) hElig.2.2
  have hStgConst := singleStage_window_A_cur_const_and_mem (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2) (k₀ := k₀) (m₁ := k₁ - k₀)
    hn hnDen p.C0 p.uMax p.eta1 stK0 hStK0Eq (by dsimp only [m_hi, γ, p] at hk1SubLeMhi; exact le_trans (le_trans hk1SubLeMhi (Nat.le_add_right _ 2)) hmGap) (by omega)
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
  have hTE := concrete_thin_env hn3 p.R0 M_dir RB2 k₀ m₁ hk0AddM1 p.C0_pos.le p.uMax_pos.le p.eta1_pos.le
  let μ_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c => ((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c.1
  let μ_lo_min : ℝ := (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
  have hμMin2 : 2 ≤ μ_lo_min := by
    have hB := hNmu n hnMu
    have h1 : (20000 / c_area) * 2 ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) := by
      have hLn : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
      have hP1 : (20000 / c_area) * 2 ≤ (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by
        have hPos : 0 < 20000 / c_area := div_pos (by norm_num) hcAreaPos
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hLn]) hPos.le) (le_mul_of_one_le_right (mul_nonneg hPos.le (by linarith only [hLn])) hLogGe1)
      linarith [pow_one (Real.log (n : ℝ)) ▸ hB]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_area / 20000)
    have hEq : (c_area / 20000) * ((20000 / c_area) * 2) = 2 := by field_simp [hcAreaPos.ne']
    dsimp only [μ_lo_min]; linarith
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
        nlinarith only [h1, h2, h3, hnPos]
      have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hExpArg : 21 * Real.log (n : ℝ) + Real.log 4 ≤ (n : ℝ) * Real.log 2 := by
        have hB := hNrej n hnRej; rw [Real.rpow_one, pow_one] at hB
        have h1 : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) ≤ (n : ℝ) := by linarith only [hB, hLogPos]
        have hM := mul_le_mul_of_nonneg_right h1 hLog2Pos.le
        have hC : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) * Real.log 2 = (21 + Real.log 4) * Real.log (n : ℝ) := by field_simp [hLog2Pos.ne']
        have hLog4 : Real.log 4 ≤ Real.log 4 * Real.log (n : ℝ) := le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hLogGe1
        linarith
      have hHalfPow : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      have hRhs : (1 / 2 : ℝ) * p_coup / (2 * (n : ℝ)) = Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) := by
        dsimp only [p_coup]
        rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            show Real.exp (21 * Real.log (n : ℝ)) = Real.exp (20 * Real.log (n : ℝ)) * (n : ℝ) by
              rw [show 21 * Real.log (n : ℝ) = 20 * Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add, Real.exp_log hnPos],
            show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
        field_simp [(Real.exp_pos _).ne', hnPos.ne'] <;> ring
      calc (m₁ : ℝ) * (1 / 2 : ℝ) ^ n ≤ (2 * (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log 2)) := by
            rw [← hHalfPow]; exact mul_le_mul_of_nonneg_right hmLe2n (by positivity)
        _ ≤ (2 * (n : ℝ)) * Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by rw [← hRhs]; field_simp [hnPos.ne']
    have hT2 : 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) ≤ (1 / 2 : ℝ) * p_coup := by
      have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
        exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1
      have hArg : 20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4) ≤ μ_lo_min / 8 := by
        have hB := hNmu n hnMu; rw [pow_one] at hB
        have hM := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ c_area / 20000)
        have hEq : (c_area / 20000) * ((20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ)) =
            (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by field_simp [hcAreaPos.ne']
        have hLnMul : Real.log (4 * (K_ref : ℝ) + 4) ≤ Real.log (4 * (K_ref : ℝ) + 4) * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])) hLogGe1
        have hM' : (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) ≤ μ_lo_min := by
          dsimp only [μ_lo_min]; rw [← hEq]; exact le_trans (le_of_eq (by ring)) hM
        have hM'' : 322 * Real.log (n : ℝ) + 16 * (Real.log (4 * (K_ref : ℝ) + 4) * Real.log (n : ℝ)) ≤ μ_lo_min :=
          le_trans (le_of_eq (by ring)) hM'
        have hLn0 : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
        linarith only [hM'', hLnMul, hLogPos, hLn0]
      have hExp : Real.exp (-(μ_lo_min / 8)) ≤ p_coup / (4 * (K_ref : ℝ) + 4) := by
        have hK4Pos : (0 : ℝ) < 4 * (K_ref : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
        have hEq : p_coup / (4 * (K_ref : ℝ) + 4) = Real.exp (-(20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4))) := by
          dsimp only [p_coup]
          rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log hK4Pos,
              show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
              div_eq_mul_inv, mul_inv]
        rw [hEq]; exact Real.exp_le_exp.mpr (by linarith)
      calc 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8))
          ≤ (2 * (K_ref : ℝ) + 2) * (p_coup / (4 * (K_ref : ℝ) + 4)) :=
            mul_le_mul (by linarith) hExp (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by
            have h2Ne : (2 * (K_ref : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
            rw [show 4 * (K_ref : ℝ) + 4 = 2 * (2 * (K_ref : ℝ) + 2) by ring, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h2Ne]; ring
    linarith
  let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel
      (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) _).1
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
    nlinarith only [h1, hPowLe, hQ0]
  set S1 := r.freeOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set P_fac1 : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region e.1)) e.2)
  set G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hGV0 : 0 ≤ conResGV q r k := le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1
    have hPf0 : 0 ≤ (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) :=
      mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
        (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
    have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
      unfold conResVScale; exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    positivity
  have hVS1LeK : conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁ ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScale
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity))
    exact (concreteQSlCell_window_ratio hn3 M_dir RB2 k (k₁ - k) (by omega) _ (by
      have h1 : ((k₁ - k : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr (by omega)
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).2
  have hL3Ge : 16 * max (1 / c_cube) (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 := by
    have hEq : (egloL n) ^ 3 = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      unfold egloL; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hLogPos.le]; congr 1; norm_num
    rw [hEq]; exact hNl3 n hnL3
  have hScale1ToG : P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁ ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G := by
    have hCube1 : c_cube * (egloL n) ^ 3 ≤ conResGV q r k₁ := (hEarlyReg k₁ hk0Lt1 le_rfl).1
    have hEqK := (hEarlyReg k hk0Lt hkLe1).2
    have hPf1Pos : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
    have hPf1Le : P_fac1 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) *
        (conResGV q r k * ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c_cube * (egloL n) ^ 3)]
      calc P_fac1 * (c_cube * (egloL n) ^ 3) = (c_cube * (egloL n) ^ 3) * P_fac1 := by ring
        _ ≤ conResGV q r k₁ * P_fac1 := mul_le_mul_of_nonneg_right hCube1 hPf1Pos
        _ ≤ _ := hEqK
    have hVS1NN : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁ := by
      unfold conResVScale; exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁
        ≤ ((C_eq / (c_cube * (egloL n) ^ 3)) * (conResGV q r k * ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)))) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k :=
          mul_le_mul hPf1Le hVS1LeK hVS1NN
            (mul_nonneg (by positivity) (mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1)
              (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
                (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))))
      _ = (C_eq / (c_cube * (egloL n) ^ 3)) * G := by
          dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]; ring
  have hVRefLe16 : conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 16 : ℝ) * G := by
    have hLeFull := (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).2
    have hCubeK : c_cube * (egloL n) ^ 3 ≤ conResGV q r k := (hEarlyReg k hk0Lt hkLe1).1
    have h16 : (16 : ℝ) ≤ c_cube * (egloL n) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hL3Ge) hcCubePos.le
      have hEq : c_cube * (16 * (1 / c_cube)) = 16 := by field_simp [hcCubePos.ne']
      linarith
    have hVSF0 : 0 ≤ conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
      le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1 hLeFull
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    have hM := mul_le_mul_of_nonneg_right (le_trans h16 hCubeK) hVSF0
    linarith
  have hQSlWin1 : ∀ c : PaperRefinedCell p.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k₁ c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ (k₁ - k₀) (by omega) c (by
      have h1 : ((k₁ - k₀ : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hk1SubLeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).1
  let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
    r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
  let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact (Finset.mem_filter.mp h).2.1; exact (Finset.mem_filter.mp h).2.1
    · intro h; by_cases hO : j ∈ P_old
      · exact Or.inl hO
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hO⟩)
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hNotRetInfo := conRes_bdyLive_of_not_retired r k st₀ hNotRet0
  have hBdyLive0 : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2 := by
    cases r <;> exact hNotRetInfo.2
  have hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := by
    intro i hi hNotO
    have hNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r.template.isPlaced i = true
    · have hiMem : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
      have hL := hElig.2.2 i hiMem
      have hEnt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) = k₀ := by
        have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) ≤ k₀ :=
          Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hiMem
        have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) < k₀ := fun hLt => by
          unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · exact hNotO ⟨⟨i.1 / 2, by have := i.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, by
                have hEq : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
                rwa [hEq]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · cases hPl
        omega
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r.template.region i)) hL
      have hEntI : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) = k₀ := by omega
      exact ⟨hL, hEntI ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r.freeOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
      have hL := hNotRetInfo.1 i hiOp
      exact ⟨hL.1, le_trans hk0Lt.le hL.2⟩
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hT, Fin.ext (by dsimp [midSlot]; omega)⟩
      · cases hT
    · rintro ⟨j, hjT, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT
  have hNewEqK0 : ∀ j ∈ P_new, paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ := fun j hj => by
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjMem : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
    have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hjMem
    have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := fun hLt =>
      (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    omega
  have hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    set c := band3RegionResCell (r.template.region (midSlot j))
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
    have hConsC := conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (hMidNP j)
    have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) c hcProp.2.2.1
    have hEntC : paperRefinedCellEntryTick n p.R0 c = k₀ := hNewEqK0 j hj
    have hk1LeEx : k₁ ≤ paperRefinedCellExitTick n p.R0 c :=
      calc k₁ ≤ k₀ + (k₁ - k₀) := by omega
        _ ≤ k₀ + m_hi := Nat.add_le_add_left hk1SubLeMhi k₀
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
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    have hKGe : 34 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_trans (le_max_left _ _) (le_max_right _ _)
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ 17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) := by
          dsimp only [μ_hi] at hUp; linarith [show 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) =
            17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) by ring]
      _ ≤ 17 * (2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c)) := by
          have hStep := le_trans hRat (mul_le_mul_of_nonneg_right h13 (by
            have : 0 < ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _
            exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg this.le hQPos.le)))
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
  have hKvEarly : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' →
      E ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G →
      E' ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 36 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hL3Ge1 : (1 : ℝ) ≤ (egloL n) ^ 3 := one_le_pow₀ hLGe1
    have hC1 : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ C_early_tot * C_eq / c_cube :=
      div_le_div_of_nonneg_left (by positivity) hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
    have hC2 : C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3)) ≤ C_early_tot * C_eq / c_cube := by
      have hEpLe : C_ep_base ≤ C_early_tot := hCepLeEarly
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
        have hA : (C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) ≤
            (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC2 hLog7 (pow_nonneg hLPos.le _) (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) hcCubePos.le))
            (mul_nonneg (Real.rpow_nonneg hnPos.le _) hGPos)
        calc E' ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G := hE'B
          _ = (C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) := by ring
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
      _ = (1 / 36 : ℝ) * ((36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) *
            (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac)) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by rw [pow_add]; ring
      _ ≤ (1 / 36 : ℝ) * (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          have h1 : (36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤
              C_kv_e * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by
            dsimp only [C_kv_e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 hKvB) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 36 : ℝ) * G := by rw [mul_assoc ((1 / 36 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hHSPE0 := hCovHSPE k₀Fin pref₀ (hNotStop0 k₀Fin le_rfl)
  have hInvRB2Binv : (1 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have h1LeM : (1 : ℝ) / (RB2 : ℝ) ≤ (m_micro : ℝ) ^ 2 / (RB2 : ℝ) :=
      div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast hm)) (Nat.cast_nonneg _)
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc (1 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv :=
          mul_le_mul_of_nonneg_right (le_trans h1LeM hMicroSqDiv) (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hPfac1VS1NN : 0 ≤ P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁ := by
    have hPf10 : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
    unfold conResVScale
    exact mul_nonneg hPf10 (mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  have hEarly16 : (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G ≤ (1 / 16 : ℝ) * G := by
    have h16 : 16 * (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hL3Ge
    have hDiv : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have hM := mul_le_mul_of_nonneg_left h16 hcCubePos.le
      have hC : c_cube * (16 * (C_early_tot * C_eq / c_cube)) = 16 * (C_early_tot * C_eq) := by field_simp [hcCubePos.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hDiv hGPos
  have hEpToEarly : C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_early_tot := by
    have hEpLe : C_ep_base ≤ C_early_tot := hCepLeEarly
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
      have h12 : (1 : ℝ) ≤ 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := by have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
      exact one_le_mul_of_one_le_of_one_le h12 h3
    have hRpowLe1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 24) :=
        le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = C_ep_base * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ C_ep_base * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hRpowLe1)
          hCep0_e
      _ ≤ C_early_tot := by rw [mul_one]; exact hEpLe
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMHi r
  have hGoodOfStop : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
        (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
        pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
      SeqGridGoodDensAll hmLe (1 / 2 : ℝ) s := fun s hPosS hStop => by
    have hG := hGDn.2.2.2 pref₀ n (N - k₀) hmLe hAWin hFNe L_lo L_mid p_c hpc0 hpc1
      pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) s hPosS
      (fun t => by
        have hNotR : ¬ rStop ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩
            (pathPrefix (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st))
              ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩) :=
          conSeq_not_rule_of_lt_prefixStop rStop _ (by have := t.2; omega) (lt_of_lt_of_le (by change k₀ + t.1 < k; dsimp [m₁] at t; omega) hStop)
        have hGlo := hCovGlo ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩ _ hNotR
        exact ⟨hGlo.1, hGlo.2.1⟩)
      hNotGlo0.2.1 hPos0
      (fun j hj => (hCovGlo j _ (hNotStop0 j (Fin.le_iff_val_le_val.mpr hj))).1)
    intro t
    have hGt := hG t
    exact ⟨hGt.1, hGt.2.1, fun c hc => ⟨(hGt.2.2 c hc).1,
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hGDn.2.1]) (Nat.cast_nonneg _)) (hGt.2.2 c hc).2⟩⟩
  by_cases hk0Z : k₀ = 0
  · as_aux_lemma => -- **CASE 1: `k₀ = 0`** (`st₀ = initFullState`, `P_old = ∅`, `m_l1 = S1.card`, `I_prom = ∅`)!
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true := by
      rw [← hPartP, hPoldEmp, Finset.empty_union]
    let m_l1 : ℕ := S1.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1} := S1.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)))
    let Base := conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r.template.placedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]; exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw => pairAct (fw.1, fw.2)
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct (fw.1, fw.2)
    let edgeFW := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases conSeq_compile_seqGrid_upper_polys_ex (PromIdx := Unit) spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := m_l1) (d_base := d) Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      placedNewPts hCardP reqLine1 exclPts (∅ : Finset Unit) (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun _ => ∅) (fun _ h => absurd h (Finset.notMem_empty _)) with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist edgeFW (fun fw => by
        simp only [I_dist, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag edgeFW (fun fw => by
        simp only [I_diag, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hWitSumK : ∀ (e : Fin m_l1) f, f ∈ Base →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := fun e f _ => by
      have hB1Lo := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)).1
      have hk1SubEq : ((k₁ - k₀ : ℕ) : ℝ) = (k₁ : ℝ) := by rw [hk0Z, Nat.sub_zero]
      have hKGe : C_b1_tot / certBeta1LoConst ≤ K_fac := le_trans (le_max_right _ _) (le_max_right _ _)
      calc _ ≤ C_b1_tot * (((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ)) := hWitSumUnif _ _
        _ = (C_b1_tot / certBeta1LoConst) * (certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ))) := by
            rw [hk1SubEq]; field_simp [certBeta1LoConst_pos.ne']
        _ ≤ K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) :=
            mul_le_mul hKGe hB1Lo (by have := certBeta1LoConst_pos; positivity) (le_trans zero_le_one (le_max_left _ _))
    have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
        pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
      rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]
      rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxC hxA]
      have hUp := hUP.2 ⟨c, hcA⟩ ⟨x, hxC⟩
      have hPtU := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN
        (fun c' hc' hNe => ⟨(hAreaAcc c' hc' hNe).1, le_trans (hAreaAcc c' hc' hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩)
        (fun d b => hBetaCap k₀ hk0LtN.le d b) hCellLo0 (K_mul := 17) (m_eff := ((k₁ - k₀ : ℕ) : ℝ)) (by norm_num) (Nat.cast_nonneg _) c (hASub hcA) (hFNe c hcA)
      dsimp only at hPtU
      have hQ0 : concreteQSlCell hn M_dir RB2 k₀ c = 1 := by rw [hk0Z]; exact concreteQSlCell_zero_eq_one hn M_dir RB2 c
      have hk1LeN' : ((k₁ - k₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : k₁ - k₀ ≤ m_hi := hk1SubLeMhi
        have h2 : (m_hi : ℝ) ≤ (n : ℝ) := le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (show 1 - γ ≤ 1 by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; linarith [div_pos p.eta1_pos (show (0 : ℝ) < 16 * (q.Mfac : ℝ) by positivity)])) (by rw [Real.rpow_one]))
        exact le_trans (Nat.cast_le.mpr h1) h2
      calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxC⟩⟩)
          ≤ (17 * C_pt * ((k₁ - k₀ : ℕ) : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := le_trans hUp hPtU
        _ = (17 * C_pt) * (((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ)) / (n : ℝ) := by rw [hQ0, mul_one]; field_simp [hnPos.ne'] <;> ring
        _ ≤ (17 * C_pt) * 1 / (n : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hnPos).mpr hk1LeN') (by positivity)) hnPos.le
        _ ≤ B_pt / (n : ℝ) := by rw [mul_one]; exact div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_base * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
      rw [hCompPE0 pHi ∅]
      have hPerF : ∀ f ∈ Base,
          (∑ fw ∈ I_dist.filter (fun fw => fw.1 = f), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) ≤
          (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
          (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := fun f hf => by
        have hfReg := (Finset.mem_filter.mp hf).2.2.2.1
        have hInjF := (Finset.mem_filter.mp hf).2.1
        set cPt : ℝ := ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))
        have hcPt0 : 0 ≤ cPt := Finset.prod_nonneg fun _ _ => mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
        let actCand : Fin m_l1 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)
        let W_all : Finset ((e : Fin m_l1) → {w // w ∈ actCand e}) := Finset.univ
        by_cases hFibEmp : I_dist.filter (fun fw => fw.1 = f) = ∅
        · rw [hFibEmp, Finset.sum_empty]
          exact mul_nonneg hcPt0 (Finset.prod_nonneg fun e _ => mul_nonneg (le_trans zero_le_one (le_max_left _ _)) ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
        · obtain ⟨fw₁, hfw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFibEmp
          have hCand1 : ∀ e : Fin m_l1, fw₁.2 e ∈ actCand e := fun e => by
            rcases Finset.mem_filter.mp hfw₁ with ⟨hI, hEq⟩
            exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e; rwa [hEq] at this, (Finset.mem_filter.mp hI).2.2 e⟩
          let proj : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
              (e : Fin m_l1) → {w // w ∈ actCand e} := fun fw e =>
            if h : fw ∈ I_dist.filter (fun fw => fw.1 = f) then
              ⟨fw.2 e, Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2).1) e; rwa [(Finset.mem_filter.mp h).2] at this,
                (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 e⟩⟩
            else ⟨fw₁.2 e, hCand1 e⟩
          have hProjInj : Set.InjOn proj (I_dist.filter (fun fw => fw.1 = f)) := fun a ha b hb hPEq => by
            have ha' : a ∈ I_dist.filter (fun fw => fw.1 = f) := ha
            have hb' : b ∈ I_dist.filter (fun fw => fw.1 = f) := hb
            refine Sigma.ext ((Finset.mem_filter.mp ha').2.trans (Finset.mem_filter.mp hb').2.symm) (heq_of_eq (funext fun e => ?_))
            have hE := congrArg (fun g => (g e).1) hPEq; dsimp only [proj] at hE; rwa [dif_pos ha', dif_pos hb'] at hE
          have hTermLe : ∀ fw ∈ I_dist.filter (fun fw => fw.1 = f),
              (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i ≤ cPt * ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
            intro fw hfw
            rw [one_mul, Finset.sdiff_empty]
            rcases Finset.mem_filter.mp hfw with ⟨hI, hEq⟩
            rcases (Finset.mem_filter.mp hI).2 with ⟨hPAct, hWAct⟩
            have hInjW := (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).2
            let imgP := P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct _ (Finset.mem_image_of_mem _ j.2))
            let imgE := (Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWAct e)
            have hEdEq : edgeFW fw = imgP ∪ imgE := by
              ext a; unfold edgeFW seqGridHiEdge; simp only [Finset.mem_union, imgP, imgE, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
              constructor
              · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
                · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                  refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]; rfl
                · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
              · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
                · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPAct _ (Finset.mem_image_of_mem _ j.2), ?_⟩
                  rw [dif_pos (hPAct _ (Finset.mem_image_of_mem _ j.2))]; rfl
                · right; refine ⟨e, hWAct e, ?_⟩; rw [dif_pos (hWAct e)]
            have hDisjPE : Disjoint imgP imgE := Finset.disjoint_left.mpr fun a h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨e, _, hEq'⟩
              have hEqW := hiWitCoord_injective _ _ hEq'
              have hwM := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e
              rw [hEq, hEqW] at hwM
              rcases Finset.mem_union.mp hwM with hR | hV
              · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩; rw [Sum.inl.inj hxEq, hEq] at hx
                have hSlotNe : midSlot j.1 ≠ s1Slot e := fun h => by
                  have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                  rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hF; cases hF
                exact conGeo_band1Line_ne_of_ne hn hm r hf hSlotNe (fun ⟨h1', _⟩ => hMidNP j.1 h1') (s1Dir e) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
              · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
            rw [hEdEq, Finset.prod_union hDisjPE]
            rw [Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hInjF (by rw [← hEq]; exact Sum.inl.inj (hiWitCoord_injective _ _ h)))))]
            rw [Finset.prod_image (fun a _ b _ h => hInjW (hiWitCoord_injective _ _ h))]
            have hP1 : (∏ j ∈ P_new.attach, pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) (hPAct (fw.1 (midSlot j.1)) (Finset.mem_image_of_mem (fun j => fw.1 (midSlot j)) j.2)))) ≤ cPt := by
              dsimp only [cPt]; rw [← Finset.prod_attach P_new]
              refine Finset.prod_le_prod₀ (fun _ _ => hpHi0 _) fun j _ => by
                have hP := hPtFac j.1 j.2 (fw.1 (midSlot j.1)) (hPAct (fw.1 (midSlot j.1)) (Finset.mem_image_of_mem (fun j => fw.1 (midSlot j)) j.2))
                  (by rw [hEq]; exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
                rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hP; exact hP
            have hE2 : (∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWAct e))) =
                ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) :=
              Finset.prod_congr rfl fun e _ => by
                have hEqP' : (proj fw e).1 = fw.2 e := by dsimp only [proj]; rw [dif_pos hfw]
                congr 1; exact coordOf_congr (hiWitCoord spec st₀ m₁ A_win) _ _ hEqP'.symm
            rw [hE2]; exact mul_le_mul_of_nonneg_right hP1 (Finset.prod_nonneg fun _ _ => hpHi0 _)
          calc ∑ fw ∈ I_dist.filter (fun fw => fw.1 = f), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i
              ≤ cPt * ∑ fw ∈ I_dist.filter (fun fw => fw.1 = f), ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hTermLe
            _ = cPt * ∑ g ∈ (I_dist.filter (fun fw => fw.1 = f)).image proj, ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
                rw [Finset.sum_image (fun a ha b hb h => hProjInj ha hb h)]
            _ ≤ cPt * ∑ g ∈ W_all, ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => hpHi0 _)) hcPt0
                intro g _; exact Finset.mem_univ g
            _ = cPt * ∏ e : Fin m_l1, ∑ w ∈ (actCand e).attach, pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2) := by
                congr 1
                exact (Fintype.prod_sum (fun (e : Fin m_l1) (w : {w // w ∈ actCand e}) =>
                  pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2))).symm
            _ ≤ cPt * ∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) :=
                mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hpHi0 _) fun e _ => hWitSumK e f hf) hcPt0
      have hCov : I_dist.filter (fun fw => ∅ ⊆ edgeFW fw) ⊆ Base.biUnion fun f => I_dist.filter (fun fw => fw.1 = f) := fun fw hfw =>
        Finset.mem_biUnion.mpr ⟨fw.1, (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfw).1, rfl⟩⟩
      have hProdP : (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
            (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
          K_fac ^ (r.template.placedSlots.card + S1.card) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_fac1 := by
        have h1 : (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) =
            K_fac ^ r.template.placedSlots.card * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i))) := by
          rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_image (fun a _ b _ h => hMidInj h),
              Finset.card_image_of_injective _ hMidInj, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
          congr 1; refine Finset.prod_congr rfl fun _ _ => by ring
        have h2 : (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
            K_fac ^ S1.card * ∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region e.1)) e.2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          have hE := Equiv.prod_comp eS1 (fun x : {x // x ∈ S1} => concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region x.1.1)) x.1.2)
          rw [Finset.prod_coe_sort S1 (fun x => concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region x.1)) x.2)] at hE
          exact hE
        rw [h1, h2, pow_add]; dsimp only [P_fac1]; ring
      have hQOp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i)) := by
        have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
        have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
        calc (1 : ℝ) = ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) :=
              (Finset.prod_eq_one fun i _ => by rw [hk0Z]; exact concreteQSlCell_zero_eq_one hn M_dir RB2 _).symm
          _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i))) :=
              Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
                have hW := mul_le_mul_of_nonneg_left (hQSlWin1 (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
                rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
          _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      calc ∑ fw ∈ I_dist.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i
          ≤ (Base.card : ℝ) * ((∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
              (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCov fun _ _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => hpHi0 _)) ?_
            refine le_trans (Finset.sum_biUnion_le fun _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => hpHi0 _)) ?_
            calc _ ≤ ∑ _f ∈ Base, _ := Finset.sum_le_sum hPerF
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = K_fac ^ (r.template.placedSlots.card + S1.card) *
              (((Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) * 1) * P_fac1 := by rw [hProdP]; ring
        _ ≤ K_fac ^ q.Mfac *
              ((((Base.card : ℝ) + conResGeoFloor r) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i)))) * P_fac1 := by
            have hKPow : K_fac ^ (r.template.placedSlots.card + S1.card) ≤ K_fac ^ q.Mfac := pow_le_pow_right₀ (le_max_left (1 : ℝ) _) hCardPlS1
            have hP1n0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
            have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
            have hA := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hFl0 : (Base.card : ℝ) ≤ (Base.card : ℝ) + conResGeoFloor r) hP1n0
            have hB := mul_le_mul hA hQOp zero_le_one (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hP1n0)
            have hPf0 : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
              (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
            exact mul_le_mul_of_nonneg_right (mul_le_mul hKPow hB (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP1n0) zero_le_one) (pow_nonneg hKfac0_e _)) hPf0
        _ ≤ C_e0_base * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
            have hCe : (2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac ≤ C_e0_base := le_max_left _ _
            unfold conResVScale; dsimp only [Base]
            have hM := mul_le_mul_of_nonneg_right hCe hPfac1VS1NN; unfold conResVScale at hM; linarith only [hM]
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := fun A hANE => by
      by_cases hABig : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro fw hfw
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hCompPE0 pHi A, hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · push Not at hABig
        rw [hCompPE0 pHi A]
        have hB := con_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
          hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2 hCon0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 hMLo hMHi
          r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win (hiWitCoord spec st₀ m₁ A_win)
          (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base
          (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by unfold IsSlotActiveAt; rw [if_neg (by rintro ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j))]; change f i ∈ st₀.openSet; rw [hSt0Eq]; exact Finset.mem_univ _⟩)
          pHi hpHi0 (le_max_left 1 _) hPtFac hWitSumK hBinv1
          ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A hANE
        have hEdEq : ∀ fw ∈ I_dist,
            edgeFW fw =
              (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose) := fun fw _ => by
          ext a; unfold edgeFW seqGridHiEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        let edgeR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
              (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)
        have hSumEq : (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i) =
            ∑ fw ∈ ((Base.sigma fun f => distinctWitTuples (candWit f)).filter
              (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          have hIeq : I_dist = (Base.sigma fun f => distinctWitTuples (candWit f)).filter
              (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) := by
            ext fw; simp only [I_dist, Finset.mem_filter, pairAct, placedNewPts, Finset.mem_image]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj => h2 (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, h3⟩,
                   fun ⟨h1, h2, h3⟩ => ⟨h1, by rintro u ⟨j, hj, rfl⟩; exact h2 j hj, h3⟩⟩
          refine Finset.sum_congr ?_ fun fw hfw => by rw [one_mul, hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          rw [← hIeq]; exact and_congr_right fun h1 => by rw [hEdEq fw h1]
        rw [hSumEq]
        refine le_trans hB ?_
        have hAPow : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hABig) _
        have hPrefLe : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) *
            ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
          have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          have hB1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
          have h1 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hD1) hB1
          have h2K0 : (0 : ℝ) ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_e _)
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have hStep := mul_le_mul (mul_le_mul_of_nonneg_left hAPow h2K0) hCpinLeMax hMaxL0 (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have hStep2 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) h1
          exact (le_of_eq (by ring)).trans ((le_trans hStep hStep2).trans_eq (by ring))
        have hRhs0_e : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hPrefLe hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e) hPfac1VS1NN
        dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    -- `H_hi 1` (`I_diag`) bounds via `con_diag_partialExpect_le`:
    have hDiagB :
        (partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (1 / 16 : ℝ) * G ∧
          partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G) ∧
        (∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
          C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁)) := by
      have hDiagGen : ∀ (st' : FullProcessState n (PaperBand1LineIdx n p.R0)) (hEqSt : st' = initFullState n (PaperBand1LineIdx n p.R0))
          (pHi' : Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)) → ℝ) (hpHi0' : ∀ i, 0 ≤ pHi' i)
          (hPtMax' : ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win), pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
          (hPtFac' : ∀ j : Fin r.pathLen, r.template.midPlaced j = true → ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win),
            x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
            pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
          (hWitSum' : ∀ (e : Fin m_l1) f, f ∈ Base →
            (∑ w ∈ ((seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st' A_win)).attach,
              pHi' (hiWitCoord spec st' m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
            K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
          (A' : Finset (Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)))),
          let candWit' := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
            seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
          let I_diag' := (Base.sigma fun f => (Fintype.piFinset (candWit' f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st' A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec st' A_win (fw.2 e))
          let edgeFW' := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            seqGridHiEdge spec st' m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
          (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁)) ∧
          (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
              C_pin_max * (1 / (RB2 : ℝ)) * B_inv * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁)) := by
        intro st' hEqSt; subst hEqSt; intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A'
        have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hHSPE0.1; change HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
        have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hStk1_0; change StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
        have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hHSPE0.2; change PreExtBoundAt hn M_dir RB2 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
        have hD := con_diag_partialExpect_le (k_eval := k₁) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) q hQD
          (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy
          (fun c => by have := hQSlWin1 c; rwa [hk0Z] at this)
          hHS0' hStk1_0' hPre0' hMLo hMHi r
          (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (hPoldEmp ▸ Finset.notMem_empty j)); rwa [hk0Z] at this)
          A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
          (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_max_left 1 _) (le_max_left 1 _)
          hPtMax' hPtFac' hWitSum' hBinv1
          ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A'
        have hUNe' : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
          ⟨seqGridHiEquivFin spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
        have hIeq' : (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
            (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
              (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) =
            (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
            (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
              (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) := by
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hEdEq' : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) →
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) →
            seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
              ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2 =
            if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
              ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
            else ∅ := fun fw _ _ => by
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
          (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
        let S_R := (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
          (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
        let eL := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
          seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
        let eR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
          if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
              (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
              (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
          else ∅
        have hEdLR : ∀ fw ∈ S_R, eL fw = eR fw := fun fw hfw => by
          rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
          exact hEdEq' fw (fun u hu => by rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩; exact hPA j hj) hWA
        constructor
        · intro hAE
          have hEqSum : (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) = ∑ fw ∈ S_R, ∏ i ∈ eR fw, pHi' i :=
            Finset.sum_congr hIeq' fun fw hfw => by rw [hEdLR fw hfw]
          dsimp only [C_e1_base]; change (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) ≤ _; rw [hEqSum]; exact hD.1 hAE
        · intro hANE
          have hEqSum : (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) =
              ∑ fw ∈ S_R.filter (fun fw => A' ⊆ eR fw), ∏ i ∈ eR fw \ A', pHi' i := by
            refine Finset.sum_congr ?_ fun fw hfw => by rw [hEdLR fw (Finset.mem_filter.mp hfw).1]
            have hIeqSLR : S_L = S_R := hIeq'
            ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩; have h1R : fw ∈ S_R := hIeqSLR ▸ h1; exact ⟨h1R, hEdLR fw h1R ▸ h2⟩
            · rintro ⟨h1R, h2⟩; exact ⟨hIeqSLR.symm ▸ h1R, (hEdLR fw h1R).symm ▸ h2⟩
          change (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) ≤ _
          rw [hEqSum]
          have hStep := hD.2 hANE
          have hMono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpin0LeMax
            (show 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) by positivity))
            (show 0 ≤ (1 / (RB2 : ℝ)) * B_inv * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) by positivity)
          exact le_trans hStep ((le_of_eq (by ring)).trans (hMono.trans_eq (by ring)))
      have hBinvLeN : (1 / (n : ℝ)) * B_inv ≤ 1 := by
        have hB := hNbinv n hnBinv
        have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by
          calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (8 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
            _ = ((egloL n) ^ 2) ^ (4 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
            _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
        have hNsp : (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := by rw [← Real.rpow_add hnPos]; simp
        have hBLN : B_inv ≤ (n : ℝ) := by
          calc B_inv = (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := rfl
            _ ≤ ((2 * C_rat) ^ q.Mfac + 1) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hL7 (by positivity) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnPos.le _)
            _ = (n : ℝ) := hNsp.symm
        rw [one_div, inv_mul_le_one₀ hnPos]; exact hBLN
      constructor
      · rw [hCompPE1 pHi ∅]
        have hEq : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) = ∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i := by rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
        rw [hEq]
        have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 hPtMax0
          (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
          hWitSumK ∅).1 rfl
        have hB1 : (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤ C_e1_base * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
          have h1 : (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤ C_e1_base * ((1 / (n : ℝ)) * B_inv) * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
            have hR' : (∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i) ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
              simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
            linarith only [hR']
          have h2 : C_e1_base * ((1 / (n : ℝ)) * B_inv) ≤ C_e1_base * 1 := mul_le_mul_of_nonneg_left hBinvLeN hCe1_0_e
          have h3 := mul_le_mul_of_nonneg_right h2 hPfac1VS1NN; linarith only [h1, h3]
        have hCe1Le : C_e1_base ≤ C_early_tot := hCe1LeEarly
        have hToE := le_trans hB1 (mul_le_mul hCe1Le hScale1ToG hPfac1VS1NN hCearlyPos.le)
        exact ⟨le_trans (hToE.trans_eq (by ring)) hEarly16, hToE.trans_eq (by ring)⟩
      · intro A hANE
        by_cases hABig : d < A.card
        · have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro fw hfw
            have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
            have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
            omega
          rw [hCompPE1 pHi A, hEmp, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
        · push Not at hABig
          rw [hCompPE1 pHi A]
          simp only [one_mul]
          have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 hPtMax0
            (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
            hWitSumK A).2 hANE
          have hAPow : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hABig) _
          have hStep1 : ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * C_pin_max ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) *
              ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
            have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + C_b1_tot) := by
              have hB1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
              exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hB1
            have hQ2K0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac :=
              mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)
            have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAPow hQ2K0) hCpinMax0
            have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) hD1
            exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
          have hRhs0_e2 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e2) hPfac1VS1NN
          have hRes' : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
                C_pin_max * (1 / (RB2 : ℝ)) * B_inv * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
            simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
          dsimp only [C_ep_base]; exact hRes'.trans ((le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _)))) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G by positivity)
      rw [show C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, eHiVal, 0]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, e'HiVal, 0]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact he'Hi0; exact le_rfl
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact he'HiLe; exact le_rfl
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    have hCe0Le : C_e0_base ≤ C_early_tot := hCe0LeEarly
    have hE0Le16 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 16 : ℝ) * G := by
      have h1 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, E_hi, E'_hi, ?_⟩
    intro _ _ _
    refine ⟨hFailLe, hCompW0, hCompDeg, hE'Hi0, hE'HiLe, ?_, ?_, ?_, hE0Le16, hVRefLe16, ?_, ?_⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ eHiVal
        exact (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ eHiVal; exact hDiagB.1.2
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ e'HiVal
        exact (le_trans (hE0NE A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ e'HiVal
        exact (le_trans (hDiagB.2 A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · rw [hEHi2Z ∅, add_zero]; linarith [hDiagB.1.1]
    · intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hVE_s : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) :=
        fun t l hl => hVE.2.2 t l _ hl
      have hTE_s : ∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v :=
        fun t v => hTE.2.1 t v _
      have hUS := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun _ _ u _ => by rw [hSt0Eq]; exact Finset.notMem_empty u) reqLine1 exclPts
        (fun _ _ _ => by rw [hSt0Eq]; rfl) stEnd rfl (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
        (fun f _ hV u hu => by
          have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun f _ hV e => ((conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV).2.2.1 (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2)
        (fun f _ hV e x hx => by
          rw [Finset.mem_singleton.mp hx]
          exact Finset.disjoint_left.mp hInvEnd.1 (((conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV).1 _ (Finset.mem_image_of_mem _ (hS1Mem e).1)))
      have hC := hCompEval s
      have hH2NN : 0 ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        rw [← hC.2.2]; exact Finset.sum_nonneg fun _ h => absurd h (Finset.notMem_empty _)
      rw [conResRawCount_eq_sum_filter hn hm r stEnd, ← hC.1, ← hC.2.1]; linarith
  · as_aux_lemma => -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base = Base_k0`, `H_hi 1 = ∅`, `H_hi 2 = I_prom` over `Base_all`)!
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlNE : r.template.placedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold conResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hEqS : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
      rw [← hEqS]; exact stage_entryTick_ge_div_of_pos _ (hElig.2.2 iStar hiStar) (by omega)
    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjPl : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2 (midSlot j) hjPl) (hElig.2.2 iStar hiStar)
        (conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (hMidNP j))
        (by rw [← hSup]; exact (Finset.mem_filter.mp hj).2.2)
      exact ⟨(by have h := hFr.1; rwa [← hSup] at h), hFr.2 k₁ (by rw [← hSup]; exact hk0Lt1.le) hk1LeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
        c_old ≤ concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region i)) d_i := fun i _ d_i _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN (band3RegionResCell (r.template.region i)) d_i).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); rw [mul_comm] at hDM; omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          rw [← Nat.cast_sub (by omega : certMassDen ≤ n)]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (by unfold certMassDen; positivity)]; linarith only [h2, hnGe2]
      have hkFrac : 1 / (2 * (certMassDen : ℝ)) ≤ (k₁ : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by unfold certMassDen; positivity) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        have hD0 : (0 : ℝ) ≤ 2 * (certMassDen : ℝ) := by unfold certMassDen; positivity
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) (by unfold certMassDen; positivity)
        linarith only [hM, hEq, mul_le_mul_of_nonneg_right hLe hD0]
      have hLo : certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hkFrac certBeta1LoConst_pos.le
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans hLo hB1)
    let Base_all := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
    let BaseAct := Base_all.filter fun f => ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win
    let I_prom := (S1 ×ˢ BaseAct).sigma fun ef =>
      (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir ef.1.2 (ef.2 ef.1.1)) {ef.2 ef.1.1}).filter (seqGridWitActive spec st₀ A_win)
    have hUFin : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty :=
      ⟨seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
    let edge_prom : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
        SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) := fun x =>
      if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty then
        (if hw : seqGridWitActive spec st₀ A_win x.2 then {hiWitCoord spec st₀ m₁ A_win x.2 hw} else ∅) ∪
        (P_new.attach.filter (fun j => x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hU.choose)
      else ∅
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    have hPNewLePl : P_new.card ≤ r.template.placedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by
      have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card ≤ 1 := by
        by_cases hw : seqGridWitActive spec st₀ A_win x.2
        · rw [dif_pos hw, Finset.card_singleton]
        · rw [dif_neg hw, Finset.card_empty]; exact Nat.zero_le 1
      have h2 : ((P_new.attach.filter (fun j => x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hUFin.choose)).card ≤ P_new.card :=
        le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_attach]))
      dsimp only [d]; omega
    let candWit0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin 0 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ ((fun _ => Fin.elim0) f e) ((fun _ => Fin.elim0) f e)
    let pairAct0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw => pairAct0 (fw.1, fw.2)
    let I_diag0 := (Base_k0.sigma fun f => (Fintype.piFinset (candWit0 f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct0 (fw.1, fw.2)
    let edgeFW0 := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases conSeq_compile_seqGrid_upper_polys_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := 0) (d_base := d) Base_k0 (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      placedNewPts hCardP (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      I_prom (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) edge_prom hDegProm with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2_raw, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist0 edgeFW0 (fun fw => by
        simp only [I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag0 edgeFW0 (fun fw => by
        simp only [I_diag0, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE2 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 2) (w_hi 2) A =
          ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), (1 : ℝ) * ∏ i ∈ edge_prom a \ A, pHi i := fun pHi A =>
      (hCompPE2_raw pHi A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hDiag0Emp : I_diag0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw =>
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).2 (fun a => Fin.elim0 a)
    have hEHi1Z : ∀ A, partialExpect pHi (H_hi 1) (w_hi 1) A = 0 := fun A => by rw [hCompPE1 pHi A, hDiag0Emp]; simp
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_base * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
      rw [hCompPE0 pHi ∅]
      have hUnp := con_base_unpinned_expect_le hn3 hm hMHi (by positivity) q hQD hCon0 hQSlWin1 r (by cases r <;> exact hBdyLive0)
        P_old P_new hPartP hDisjP (fun i hNP hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNO)
        Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_max_left 1 _) hcOldPos (min_le_left _ _) hOldGe hS1Ge
      have hPerFW : ∀ fw ∈ I_dist0,
          (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ ∅, pHi i ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun fw hfw => by
        rw [one_mul, Finset.sdiff_empty]
        have hfK0 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfK0).1).1
        have hInjF' := (Finset.mem_filter.mp hfG).2.1; have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
        have hPAct := (Finset.mem_filter.mp hfw).2.1
        have hEdEq : edgeFW0 fw = P_new.attach.image (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct (fw.1 (midSlot (m := r.pathLen) j.1)) (Finset.mem_image_of_mem (fun j => fw.1 (midSlot (m := r.pathLen) j)) j.2))) := by
          ext a; unfold edgeFW0 seqGridHiEdge; simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]; rfl
          · rintro ⟨j, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPAct _ (Finset.mem_image_of_mem _ j.2), ?_⟩
            rw [dif_pos (hPAct _ (Finset.mem_image_of_mem _ j.2))]; rfl
        rw [hEdEq, Finset.prod_image (g := fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct (fw.1 (midSlot (m := r.pathLen) j.1)) (Finset.mem_image_of_mem (fun j => fw.1 (midSlot (m := r.pathLen) j)) j.2))) (fun a _ b _ h => Subtype.ext (hMidInj (hInjF' (Sum.inl.inj (hiWitCoord_injective _ _ h)))))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_le_prod₀ (fun _ _ => hpHi0 _) fun j _ =>
          hPtFac j.1 j.2 (fw.1 (midSlot j.1)) _ (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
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
      have hStep : (∑ fw ∈ I_dist0.filter (fun fw => ∅ ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ ∅, pHi i) ≤
          (Base_k0.card : ℝ) * (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
        let P0 : ℝ := ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))
        calc _ = ∑ fw ∈ I_dist0, (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ ∅, pHi i := by rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]
          _ ≤ ∑ _fw ∈ I_dist0, P0 := Finset.sum_le_sum hPerFW
          _ = (I_dist0.card : ℝ) * P0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Base_k0.card : ℝ) * P0 := mul_le_mul_of_nonneg_right hCardLe (Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le)
      exact le_trans (le_trans hStep hUnp) (mul_le_mul_of_nonneg_right (le_max_right _ _) hPfac1VS1NN)
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := fun A hANE => by
      by_cases hABig : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro fw hfw
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hCompPE0 pHi A, hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · push Not at hABig
        rw [hCompPE0 pHi A]
        have hB := con_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
          hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2 hCon0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 hMLo hMHi
          r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win (hiWitCoord spec st₀ m₁ A_win)
          (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (le_max_left 1 _) hPtFac (fun e => Fin.elim0 e) hBinv1
          ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A hANE
        have hEdEq : ∀ fw ∈ I_dist0,
            edgeFW0 fw =
              (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose) := fun fw _ => by
          ext a; unfold edgeFW0 seqGridHiEdge; simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · rintro ⟨j, hjA, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        let edgeR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
            ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
              (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)
        have hSumEq : (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i) =
            ∑ fw ∈ ((Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter
              (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          have hIeq : I_dist0 = (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter
              (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))) := by
            ext fw; simp only [I_dist0, Finset.mem_filter, pairAct0, placedNewPts, Finset.mem_image]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj => h2 (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, h3⟩,
                   fun ⟨h1, h2, h3⟩ => ⟨h1, by rintro u ⟨j, hj, rfl⟩; exact h2 j hj, h3⟩⟩
          refine Finset.sum_congr ?_ fun fw hfw => by rw [one_mul, hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          rw [← hIeq]; exact and_congr_right fun h1 => by rw [hEdEq fw h1]
        rw [hSumEq]
        refine le_trans hB ?_
        have hAPow : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hABig) _
        have hPrefLe : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) *
            ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
          have hB1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10_e]
          have h1 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith [Nat.cast_nonneg (α := ℝ) d])) hB1
          have h2K0 : (0 : ℝ) ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_e _)
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have hStep := mul_le_mul (mul_le_mul_of_nonneg_left hAPow h2K0) hCpinLeMax hMaxL0 (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have hStep2 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) h1
          exact (le_of_eq (by ring)).trans ((le_trans hStep hStep2).trans_eq (by ring))
        have hRhs0_e : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hPrefLe hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e) hPfac1VS1NN
        dsimp only [C_ep_base]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    -- `H_hi 2` (`I_prom`) bounds via `con_prom_partialExpect_le`:
    have hk1DivLe1 : ((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 : ((k₁ - k₀ : ℕ) : ℝ) ≤ (n : ℝ) := le_trans (Nat.cast_le.mpr hk1SubLeMhi)
        (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (show 1 - γ ≤ 1 by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; linarith [div_pos p.eta1_pos (show (0 : ℝ) < 16 * (q.Mfac : ℝ) by positivity)])) (by rw [Real.rpow_one])))
      exact (div_le_one hnPos).mpr h1
    have hPromB := fun A => con_prom_partialExpect_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
      hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
      hInv0 hDisj0 hHSPE0.1 hCon0 hStk1_0 hHSPE0.2 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 hMLo hMHi
      r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP
      (fun i hNP hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNO)
      A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
      Base_all Finset.Subset.rfl pHi hpHi0 (le_max_left 1 _) hCb10_e
      hPtFac (fun l excl => le_trans (hWitSumUnif l excl) (by linarith only [mul_le_mul_of_nonneg_left hk1DivLe1 hCb10_e]))
      hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge
      ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A
    have hE2Empty : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_e2_base * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := by
      rw [hCompPE2 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
      have hP := (hPromB ∅).1 rfl; dsimp only at hP; exact hP.trans_eq (by dsimp only [C_e2_base])
    have hE2NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
        C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k₁) := fun A hANE => by
      by_cases hABig : d < A.card
      · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hx).2
          have h2 : (edge_prom x).card ≤ d := hDegProm x (Finset.mem_filter.mp hx).1
          omega
        rw [hCompPE2 pHi A, hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · push Not at hABig
        rw [hCompPE2 pHi A]; simp only [one_mul]
        have hP := (hPromB A).2 hANE; dsimp only at hP
        have hAPow : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hABig) _
        have hALeD : (A.card : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hABig 1
        have hM1 : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
        have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have hB2K0 : 0 ≤ (1 + C_b1_tot) * (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac :=
            mul_nonneg (mul_nonneg (add_nonneg zero_le_one hCb10_e) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)
          have hA := mul_le_mul hM1 hALeD (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)
          have hB := mul_le_mul_of_nonneg_right hA hB2K0
          have hB0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * ((1 + C_b1_tot) * (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac) :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hB2K0
          have hC := mul_le_mul hB hAPow (pow_nonneg (Nat.cast_nonneg _) _) hB0
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have hD' := mul_le_mul hC hCpinLeMax hMaxL0 (mul_nonneg hB0 (pow_nonneg (Nat.cast_nonneg _) _))
          exact (le_of_eq (by ring)).trans (hD'.trans_eq (by ring))
        have hRhs0_e4 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_e)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_e _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_e4) hPfac1VS1NN
        dsimp only [C_ep_base]; exact hP.trans ((le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le _)))) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (show 0 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) * G by positivity)
      rw [show C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, 0, eHiVal]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, 0, e'HiVal]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact le_rfl; exact he'Hi0
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact le_rfl; exact he'HiLe
    have hCe0Le : C_e0_base ≤ C_early_tot := hCe0LeEarly
    have hCe2Le : C_e2_base ≤ C_early_tot := hCe2LeEarly
    have hE0Le16 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 16 : ℝ) * G := by
      have h1 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    have hE2Le16 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 16 : ℝ) * G := by
      have h1 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hE2Empty (mul_le_mul hCe2Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, E_hi, E'_hi, ?_⟩
    intro _ _ _
    refine ⟨hFailLe, hCompW0, hCompDeg, hE'Hi0, hE'HiLe, ?_, ?_, ?_, hE0Le16, hVRefLe16, ?_, ?_⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ eHiVal
        exact (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ eHiVal
        exact (le_trans hE2Empty (mul_le_mul hCe2Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ e'HiVal
        exact (le_trans (hE0NE A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ e'HiVal
        exact (le_trans (hE2NE A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0_e (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
    · rw [hEHi1Z ∅, zero_add]; linarith
    · intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hVE_s : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) :=
        fun t l hl => hVE.2.2 t l _ hl
      have hTE_s : ∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v :=
        fun t v => hTE.2.1 t v _
      rcases seqGridSample_deterministic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s with
        ⟨hGoal1, hGoal2, _, hGoal4, _, _, _⟩
      have hValidInAll : ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
          IsBand3StateValidRes r.template r.isPinnedSlot stEnd f → f ∈ Base_all ∧ f ∈ BaseAct := fun f hfG hV => by
        have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
        have hNewAct : ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win ∧ f (midSlot j) ∈ SeqGridPlacedHi s := fun j hj => by
          have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
          have hNot0 : f (midSlot j) ∉ st₀.placed := fun hIn0 =>
            Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hInHi : f (midSlot j) ∈ SeqGridPlacedHi s := (Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0
          have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
          have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
          exact ⟨hAct, hInHi⟩
        have hfAll : f ∈ Base_all := Finset.mem_filter.mpr ⟨hfG, fun i hNP => by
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
              have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
              have hEqC : c' = band3RegionResCell (r.template.region (midSlot j)) :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hCell).2
              exact notMem_activeCells_of_ge_exitTick hk0LtN (hOldFrozen j hjO).1 (hEqC ▸ hASub hc'A)
          · by_cases hPl : r.template.isPlaced i = true
            · unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
              · have hjN : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) ∈ P_new :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, fun hInO => hO ⟨⟨i.1 / 2, by have := i.2; omega⟩, hInO, Fin.ext (by dsimp [midSlot]; omega)⟩⟩
                have hEqI : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
                have hAct := (hNewAct _ hjN).1; rw [hEqI] at hAct
                rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨_, hxC⟩
                exact (Finset.mem_inter.mp hxC).1
              · cases hPl
            · have hiOp : i ∈ r.freeOpenSlots :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
              have hOpEnd := hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)
              have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
              have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
                congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
              dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 hOpEnd⟩
        exact ⟨hfAll, Finset.mem_filter.mpr ⟨hfAll, fun j hj => (hNewAct j hj).1⟩⟩
      have hPartA := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base_k0 (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun f hf u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
          exact fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩))
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ _ e => Fin.elim0 e)
        stEnd rfl (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
        (fun f _ hV u hu => by
          have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun _ _ _ e => Fin.elim0 e) (fun _ _ _ e => Fin.elim0 e)
      let PromF := (Base_all \ Base_k0).filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
      have hPromEx : ∀ f ∈ PromF, ∃ x ∈ I_prom, x.1.2 = f ∧ (∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i)) = 1 := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfSD, hV⟩
        rcases Finset.mem_sdiff.mp hfSD with ⟨hfAll, hfNotK0⟩
        have hfG := (Finset.mem_filter.mp hfAll).1
        have hfAct : f ∈ BaseAct := (hValidInAll f hfG hV).2
        have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
        have hExDiff : ∃ i ∈ r.freeOpenSlots, ∃ d : PaperBand1DirIdx p.R0, siteStateSig st₀ (f i) d ≠ r.template.sig i d := by
          by_contra hAll; push Not at hAll
          exact hfNotK0 (Finset.mem_filter.mpr ⟨hfAll, fun i hi => funext fun d => hAll i hi d⟩)
        rcases hExDiff with ⟨i, hiOp, d, hNeSig⟩
        set l := band1LineOfPtDir d (f i)
        have hOp0 : f i ∈ st₀.openSet := by
          have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
          have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
            congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
          dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))
        have hSt0Le1 : (st₀.lineState l).1 ≤ 1 := by
          by_contra hGt; have hLt3 := (st₀.lineState l).2
          have hEq2 : st₀.lineState l = 2 := Fin.ext (show (st₀.lineState l).1 = 2 by omega)
          exact Finset.disjoint_left.mp (hInv1_0.1 l hEq2) hOp0 (mem_latticeLinePts_band1LineOfPtDir d (f i))
        have hMonoL : (st₀.lineState l).1 ≤ (stEnd.lineState l).1 := (hGoal4 l).1 m₁ le_rfl
        have hSigT : r.template.sig i d = true := by
          cases hTd : r.template.sig i d
          · exfalso
            have hEnd0 : (stEnd.lineState l).1 = 0 := hMic.2.2.2 i hiOp d hTd
            have hSt0Z : (st₀.lineState l).1 = 0 := by omega
            have hSig0 : siteStateSig st₀ (f i) d = false := by
              unfold siteStateSig; rw [decide_eq_false_iff_not]; intro h; have h1V : (st₀.lineState l).1 = 1 := congrArg Fin.val h; omega
            exact hNeSig (hSig0.trans hTd.symm)
          · rfl
        have hEnd1 : (stEnd.lineState l).1 = 1 := hMic.2.2.1 i hiOp d hSigT
        have hSt0Z : (st₀.lineState l).1 = 0 := by
          have hNe1 : st₀.lineState l ≠ 1 := fun h1 => hNeSig (by unfold siteStateSig; rw [decide_eq_true_eq.mpr h1, hSigT])
          have : (st₀.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h)
          omega
        rcases (hGoal4 l).2.2.1 m₁ le_rfl (show (st₀.lineState l).1 < (stEnd.lineState l).1 by omega) with ⟨a, hWa, hWaPl⟩
        have hNotEx : ∀ u, a = Sum.inl u → u ∉ ({f i} : Finset (Fin n × Fin n)) := fun u hu hMem => by
          rw [Finset.mem_singleton.mp hMem] at hu
          exact Finset.disjoint_left.mp hInvEnd.1 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)) (hWaPl (f i) hu)
        have hCW := mem_seqGridCandWit_of_lineWitnessHi hWa hNotEx
        have hwAct : seqGridWitActive spec st₀ A_win (seqGridToWit l a) := by
          by_contra hNA; rw [seqGridWitHi_eq_false_of_not_active s hNA] at hCW; cases hCW.2
        let x : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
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
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (hMidNP j.1))
          have hNot0 : f (midSlot j.1) ∉ st₀.placed := fun hIn0 =>
            Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j.1 j.2).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hPtT := (mem_seqGridPlacedHi_iff_ptHi s _).mp ((Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0)
          rw [hPtT]; rfl
      have hPartB : (∑ _f ∈ PromF, (1 : ℝ)) ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        let pickX : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) →
            (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
              SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f =>
          if h : f ∈ PromF then Classical.choose (hPromEx f h) else ⟨(⟨0, ⟨(paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose, (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose_spec⟩⟩, f), Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
        have hPickInj : ∀ f₁ ∈ PromF, ∀ f₂ ∈ PromF, pickX f₁ = pickX f₂ → f₁ = f₂ := fun f₁ h1 f₂ h2 hEq => by
          dsimp only [pickX] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
          have hF1 := (Classical.choose_spec (hPromEx f₁ h1)).2.1
          have hF2 := (Classical.choose_spec (hPromEx f₂ h2)).2.1
          rw [← hF1, ← hF2, hEq]
        have hPickSub : PromF.image pickX ⊆ I_prom := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          dsimp only [pickX]; rw [dif_pos hf]; exact (Classical.choose_spec (hPromEx f hf)).1
        rw [← (hCompEval s).2.2]
        calc (∑ _f ∈ PromF, (1 : ℝ))
            = ∑ f ∈ PromF, (1 : ℝ) * ∏ i ∈ edge_prom (pickX f), bitReal (seqGridPiHiFin s i) :=
              Finset.sum_congr rfl fun f hf => by dsimp only [pickX]; rw [dif_pos hf, (Classical.choose_spec (hPromEx f hf)).2.2, mul_one]
          _ = ∑ x ∈ PromF.image pickX, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) := by
              rw [Finset.sum_image (fun a ha b hb h => hPickInj a ha b hb h)]
          _ ≤ ∑ x ∈ I_prom, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPickSub fun _ _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
      have hSubSplit : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd) ⊆
          Base_k0.filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd) ∪ PromF := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfG, hV⟩
        have hfAll := (hValidInAll f hfG hV).1
        by_cases hfK0 : f ∈ Base_k0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfK0, hV⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfAll, hfK0⟩, hV⟩)
      have hCountLe : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r stEnd ≤
          (∑ _f ∈ Base_k0.filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd), (1 : ℝ)) + (∑ _f ∈ PromF, (1 : ℝ)) := by
        rw [conResRawCount_eq_sum_filter hn hm r stEnd]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubSplit fun _ _ _ => zero_le_one) (Finset.sum_union_le fun _ _ => zero_le_one)
      have hC := hCompEval s
      rw [← hC.1, ← hC.2.1]; linarith



end NoThreeInLine.Closure
