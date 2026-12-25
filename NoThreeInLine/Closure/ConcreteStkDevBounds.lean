import NoThreeInLine.Closure.ConcreteStkDevProducts
import NoThreeInLine.Closure.ConcreteStkDevScale

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx

private lemma stk_pow_sum {ι : Type*} [DecidableEq ι] (a : ℝ) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

private lemma stkDev_complete_scale {a b p q x y u C : ℝ}
    (hs : a ≤ 2 * b) (hb : 0 ≤ b) (hr : 0 ≤ p) (hp : p ≤ C * q)
    (hu : 0 < u) (hv : u ≤ x * y) :
    a * p ≤ 2 * C * (1 / u) * (b * (x * q) * y) := by
  have h := mul_le_mul hs hp hr (mul_nonneg (by norm_num) hb)
  have hinv := (one_div_mul_cancel hu.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hv (one_div_nonneg.mpr hu.le))
  have h1 := le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) (hr.trans hp)) hinv
  exact (h.trans h1).trans_eq (by ring)

set_option maxHeartbeats 11500000 in
/-- **BRIDGE LEMMA 3 (`stkRes_winCenters_early_le`)**:
    Bounds BOTH `stkResRawWinCenter r k st₀` and `stkResTVWinCenter r k st₀` cleanly in
    `[0, C_ctr * stkResVScaleFull r k]` for all `k₀ < k ≤ k_act` under `StkResBoundAt ... C_stk_all k₀ st₀`! -/
theorem stkRes_winCenters_early_le
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_stk_all : ℝ := (9000000 : ℝ) ^ certScheduleBaseActual.Mstk
    let c_bt : ℝ := 0.225 * certEpsDir
    let c_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
    let cM : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) c_b1)
    let C_ctr : ℝ := max 1 (((24 : ℝ) ^ certScheduleBaseActual.Mstk + 24) * (2 : ℝ) ^ (D * certScheduleBaseActual.Mstk) * C_stk_all *
      (2 * ((1 / c_bt) ^ (D * certScheduleBaseActual.Mstk)) * (1 / cM ^ q.Mfac)))
    ∃ N_ce : ℕ, 100 ≤ N_ce ∧ ∀ n ≥ N_ce, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m_micro := egloMicroGridM_pos certScheduleBaseActual n
      let RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ (D₀ : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk),
        StkResDevEligible r →
        let k₀ := stkResK0 r
        ∀ k : ℕ, k₀ < k → k ≤ stkResKAct (N := N) q r →
          ∀ st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0),
            StkResBoundAt hn M_dir RB2 m_micro D₀ certScheduleBaseActual.Mstk hm C_stk_all k₀ st₀ →
            ¬ stkResRetired r k st₀ →
            0 ≤ stkResRawWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀ ∧
            stkResRawWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k ∧
            0 ≤ stkResTVWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀ ∧
            stkResTVWinCenter hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st₀ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k := by
  intro D C_stk_all c_bt c_b1 cM C_ctr
  let p := certScheduleBaseActual
  let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
  have hcBtPos : 0 < c_bt := by dsimp [c_bt]; unfold certEpsDir; norm_num
  have hcMPos : 0 < cM := by dsimp [cM, c_b1]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + 1
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_sm, _, hNsm⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 8 * (2 * (p.Mstk : ℝ) + 1) * C_qsl_b + 4) (δ := γ) hγPos 1
  refine ⟨max (max N_cal4 N_reg) N_sm, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 D₀ r hElig k₀ k hk0Lt hkLeAct st₀ hStk0 hNotRet
  have hnCal : N_cal4 ≤ n := by omega
  have hnReg : N_reg ≤ n := by omega
  have hnSm : N_sm ≤ n := by omega
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, _, _, _, _, _, _, _, _, _, _, hnSize, hnDen, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hReg n hnReg hn (RB2 := RB2) hm r hElig with ⟨_, hk0AddN, _, _, hkActLe, _, _, _, _⟩
  have hkLeN : k ≤ N := le_trans (le_trans hkLeAct hkActLe) hk0AddN
  have hVRefLe : 0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ∧
      stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
    have hPF := stkResFullPFac_mul_geo_le_vScaleFull hn M_dir RB2 hm D₀ p.Mstk r k
    have hEq : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k =
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) * stkResFullPFac hn M_dir RB2 r k := by
      unfold stkResVRef stkResFullPFac; exact mul_assoc _ _ _
    rw [hEq]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hPF.1, le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) hPF.1) hPF.2⟩
  have hCctr1 : (1 : ℝ) ≤ C_ctr := le_max_left _ _
  by_cases hk0Z : k₀ = 0
  · unfold stkResRawWinCenter stkResTVWinCenter; dsimp only; rw [if_pos hk0Z, if_pos hk0Z]
    have hLe : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k :=
      le_trans hVRefLe.2 (le_mul_of_one_le_left (le_trans hVRefLe.1 hVRefLe.2) hCctr1)
    exact ⟨hVRefLe.1, hLe, hVRefLe.1, hLe⟩
  -- `k₀ > 0`: prove the unified parent-sum bound for any `r_tgt` with `StkResTargetRel r r_tgt`!
  have hPlNE : r.template.nonRootPlacedSlots.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    exact hk0Z (by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp)
  obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
    (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
  have hk0GeDiv : n / certMassDen ≤ k₀ := by
    have he : k₀ = paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) := hSup
    exact (stage_entryTick_ge_div_of_pos _ (hElig.2.2 iStar hiStar).1 (he ▸ Nat.pos_of_ne_zero hk0Z)).trans_eq he.symm
  have hSubLeR : ((k - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have hi : k ≤ k₀ + Nat.floor ((n : ℝ) ^ (1 - γ)) := hkLeAct.trans hkActLe
    have h1 : k - k₀ ≤ Nat.floor ((n : ℝ) ^ (1 - γ)) := by omega
    have h2 : ((k - k₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne', show -γ + 1 = 1 - γ by ring]; exact h2
  have hQStepSm : ∀ c : PaperRefinedCell p.R0,
      concreteQSlCell hn M_dir RB2 k₀ c ≤ (1 + 1 / (4 * (2 * (p.Mstk : ℝ) + 1))) * concreteQSlCell hn M_dir RB2 k c := fun c => by

    set η := (1 : ℝ) / (8 * (2 * (p.Mstk : ℝ) + 1))
    have hBsm := hNsm n hnSm; rw [pow_one] at hBsm
    have hArgLe : ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ η := by
      have hCoeff : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
        dsimp [C_qsl_b]; have h1 : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
          div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith only [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3])
        linarith only [h1]
      have hC1 : 8 * (2 * (p.Mstk : ℝ) + 1) * C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ γ :=
        le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (zero_le_one.trans hLogGe1)) hBsm
      have hM := mul_le_mul hC1 hSubLeR (by positivity) (Real.rpow_nonneg hnPos.le _)
      rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM
      have h1 : (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) * (C_qsl_b * Real.log (n : ℝ)) ≤ η := by
        dsimp [η]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * (p.Mstk : ℝ) + 1))]; linarith only [hM]
      calc _ = (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ)) := by ring
        _ ≤ (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) * (C_qsl_b * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeff (zero_le_one.trans hLogGe1)) (by positivity)
        _ ≤ η := h1
    have hQLo : (1 - η) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c :=
      stkDev_survival_lower hn3 hk0Lt.le hkLeN c hArgLe
    have hηHalf : η ≤ 1 / 2 := by
      dsimp [η]; rw [div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) p.Mstk]

    have hEq2 : 2 * η = 1 / (4 * (2 * (p.Mstk : ℝ) + 1)) := by dsimp [η]; field_simp <;> ring
    rw [← hEq2]

    exact stkDev_survival_upper (by dsimp [η]; positivity) hηHalf (Real.exp_pos _).le hQLo
  -- Unified parent-sum bound for any `r_tgt` with `StkResTargetRel r r_tgt`:
  have hParSum : ∀ (r_tgt : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) (hRel : StkResTargetRel r r_tgt),
      (∑ τ : ({j : Fin r_tgt.pathLen // j ∈ stkResPNew r_tgt k₀} → Band1StateSig p.R0),
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_tgt k₀ τ) st₀) *
        (∏ j ∈ stkResPNew r_tgt k₀, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤
      ((2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
        stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k := fun r_tgt hRel => by
    set P_oldT := stkResPOld r_tgt k₀
    set P_newT := stkResPNew r_tgt k₀
    have hMidInjT : Function.Injective (midSlot (m := r_tgt.pathLen)) := stkDev_inj_mid
    have hIdealNN : ∀ j ∈ P_newT, 0 ≤ stkResIdealFac hn M_dir RB2 r_tgt k₀ k j :=
      fun j _ => stkDevIdeal_nonneg hn r_tgt k₀ k j
    have hEachTau : ∀ τ : ({j : Fin r_tgt.pathLen // j ∈ P_newT} → Band1StateSig p.R0),
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_tgt k₀ τ) st₀ *
          (∏ j ∈ P_newT, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤
        (C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k := fun τ => by
      have hNotRetT := stkDev_parent_not_retired hElig hRel hk0Lt.le hNotRet τ
      have hRawBd := stkDev_raw_bound hStk0 (stkResParentIdx_isGood (hRel.isGood hElig.1) k₀ τ) hNotRetT
      have hPlSplitT := stkDev_placed_slots r_tgt k₀

      have hDisjPNT : Disjoint P_oldT P_newT := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
      have hOldRhoGe : ∀ j ∈ P_oldT, cM ≤ concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j))) := fun j hj => by
        have hjPl : midSlot j ∈ r_tgt.template.nonRootPlacedSlots :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj).2.1⟩, by simp [midSlot]⟩
        have hPlRef := hRel.placed_mem_ref hjPl
        have hF := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2 _ hPlRef).1 (hElig.2.2 iStar hiStar).1 (hElig.2.2 _ hPlRef).2
          (by rw [← hRel.hRegEq (midSlot j)]; exact hSup.symm ▸ (Finset.mem_filter.mp hj).2.2)
        rw [hRel.hRegEq (midSlot j)]
        exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hF.2 k (hSup.symm ▸ hk0Lt.le) hkLeN)
      have hB1Ge : ∀ i ∈ r_tgt.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0, r_tgt.template.sig i d = true →
          cM ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region i)) d := fun i _ d _ =>
        le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
          ((band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkLeN _ (r_tgt.template.sig i)).2.1 d).2.2.1
      let ρ := fun j : Fin r_tgt.pathLen => concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j)))
      have hRatioNew : (∏ j ∈ P_newT, stkDevRatio r_tgt k₀ k j) ≤
          ((1 / c_bt) ^ (D * p.Mstk)) * (∏ j ∈ P_newT, ρ j) := by
        have h1 : (∏ j ∈ P_newT, stkDevRatio r_tgt k₀ k j) ≤
            ((1 / c_bt) ^ D) ^ P_newT.card * (∏ j ∈ P_newT, ρ j) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun j _ => stkDevRatio_nonneg _ _ _ _) fun j _ => ?_
          let c := band3RegionResCell (r_tgt.template.region (midSlot j))
          have hb := stkDev_beta_prod_lower hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkLeN c
          have h := div_le_div_of_nonneg_left (concreteRhoCell_nonneg (n := n) k c) (pow_pos hcBtPos D) hb
          exact h.trans_eq (by dsimp only [c,ρ]; rw [div_pow, one_pow]; ring)
        have hPow : ((1 / c_bt) ^ D) ^ P_newT.card ≤ (1 / c_bt) ^ (D * p.Mstk) := by
          rw [← pow_mul]
          have h1c : 1 ≤ 1 / c_bt := (one_le_div hcBtPos).mpr (by dsimp [c_bt]; unfold certEpsDir; norm_num)
          have hC : P_newT.card ≤ p.Mstk := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r_tgt.len.2)
          exact pow_le_pow_right₀ h1c (Nat.mul_le_mul_left D hC)
        exact h1.trans (mul_le_mul_of_nonneg_right hPow (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
      have hQProd2 : (∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r_tgt.template.region i))) ≤
          2 * (∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i))) := by
        have hOpC : r_tgt.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1)
        have hP1 : (1 + 1 / (4 * (2 * (p.Mstk : ℝ) + 1))) ^ r_tgt.template.nonRootOpenSlots.card ≤ 2 := by
          refine le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hOpC) ?_
          have hPert := (one_pm_pow_pert (M := 2 * p.Mstk + 1) (δ := 1 / (4 * (2 * (p.Mstk : ℝ) + 1))) (by positivity)
            (by push_cast; field_simp [(show (0 : ℝ) < 2 * (p.Mstk : ℝ) + 1 by positivity).ne']; norm_num)).2
          have hEq : 2 * ((2 * p.Mstk + 1 : ℕ) : ℝ) * (1 / (4 * (2 * (p.Mstk : ℝ) + 1))) = 1 / 2 := by
            push_cast; field_simp [(show (0 : ℝ) < 2 * (p.Mstk : ℝ) + 1 by positivity).ne'] <;> ring
          linarith only [hEq,hPert]
        calc _ ≤ ∏ i ∈ r_tgt.template.nonRootOpenSlots, (1 + 1 / (4 * (2 * (p.Mstk : ℝ) + 1))) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i)) :=
              Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => hQStepSm _
          _ = (1 + 1 / (4 * (2 * (p.Mstk : ℝ) + 1))) ^ r_tgt.template.nonRootOpenSlots.card *
              (∏ i ∈ r_tgt.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_tgt.template.region i))) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ 2 * _ := mul_le_mul_of_nonneg_right hP1 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      have hOldB1 : cM ^ q.Mfac ≤
          (∏ j ∈ P_oldT, concreteRhoCell n k (band3RegionResCell (r_tgt.template.region (midSlot j)))) *
          (∏ i ∈ r_tgt.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region i)) d) := by
        have hCardSum : P_oldT.card + r_tgt.template.nonRootState1Count ≤ q.Mfac := by
          have h1 : P_oldT.card ≤ p.Mstk := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r_tgt.len.2)
          have h2 : r_tgt.template.nonRootState1Count ≤ (2 * p.Mstk + 1) * q.D := by
            unfold Band3PathTemplateRes.nonRootState1Count
            calc _ ≤ ∑ _i ∈ r_tgt.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
              _ = r_tgt.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r_tgt.len.2) 1))
          exact stkDev_card_factors h1 (le_refl _) h2

        refine le_trans (pow_le_pow_of_le_one hcMPos.le (min_le_left _ _) hCardSum) ?_
        rw [pow_add]
        refine mul_le_mul ?_ ?_ (pow_nonneg hcMPos.le _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)
        · rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hcMPos.le) hOldRhoGe
        · unfold Band3PathTemplateRes.nonRootState1Count; rw [stk_pow_sum]
          exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hcMPos.le _) fun i hi => by
            rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hcMPos.le) fun d hd => hB1Ge i hi d (Finset.mem_filter.mp hd).2
      have hScComp : stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_tgt k₀ τ) k₀ *
          (∏ j ∈ P_newT, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) ≤
          (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac)) *
            stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k := by
        have hp : (∏ i ∈ r_tgt.template.nonRootPlacedSlots,
            concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) =
            (∏ j ∈ P_oldT, ρ j) * (∏ j ∈ P_newT, ρ j) := by
          rw [hPlSplitT]
          erw [Finset.prod_image (fun _ _ _ _ h => hMidInjT h), Finset.prod_union hDisjPNT]
        unfold stkResVScaleFull
        rw [hp]
        erw [stkDev_ideal_scale hn hm r_tgt k₀ k τ]
        exact stkDev_complete_scale (stkDev_scale_change hn hm r_tgt hQProd2)
          (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_tgt k)
          (Finset.prod_nonneg fun _ _ => stkDevRatio_nonneg _ _ _ _)
          hRatioNew (pow_pos hcMPos q.Mfac) hOldB1
      calc _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_tgt k₀ τ) k₀) *
              (∏ j ∈ P_newT, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) :=
            mul_le_mul_of_nonneg_right hRawBd (Finset.prod_nonneg hIdealNN)
        _ = C_stk_all * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_tgt k₀ τ) k₀ *
              (∏ j ∈ P_newT, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j)) := by ring
        _ ≤ C_stk_all * ((2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac)) *
              stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k) := mul_le_mul_of_nonneg_left hScComp (by dsimp [C_stk_all]; positivity)
        _ = _ := by ring
    have hCardSig : (Fintype.card ({j : Fin r_tgt.pathLen // j ∈ P_newT} → Band1StateSig p.R0) : ℝ) ≤ (2 : ℝ) ^ (D * p.Mstk) := by
      exact stkDev_card_sig r_tgt k₀
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _τ : ({j : Fin r_tgt.pathLen // j ∈ P_newT} → Band1StateSig p.R0),
            (C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
              stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k := Finset.sum_le_sum fun τ _ => hEachTau τ
      _ = (Fintype.card ({j : Fin r_tgt.pathLen // j ∈ P_newT} → Band1StateSig p.R0) : ℝ) *
            ((C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
              stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * p.Mstk) * ((C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
            stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k) :=
          mul_le_mul_of_nonneg_right hCardSig (mul_nonneg (by dsimp [C_stk_all]; positivity) (by
            unfold stkResVScaleFull; exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)))
      _ = _ := by ring
  -- Raw center bounds:
  have hRawNN : 0 ≤ stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ := by
    unfold stkResRawWinCenter; dsimp only; rw [if_neg hk0Z]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold stkResRawCount; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ => by unfold stkResIdealFac; exact div_nonneg (div_nonneg (concreteRhoCell_nonneg k _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le))
  have hRawLe : stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResRawWinCenter; dsimp only; rw [if_neg hk0Z]
    have hP := hParSum r (stkResTargetRel_refl r)
    have hV0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
      unfold stkResVScaleFull; exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
    have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ p.Mstk + 24 := by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) p.Mstk]
    have hCLe : (2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac)) ≤ C_ctr :=
      le_trans (le_mul_of_one_le_left (by dsimp [C_stk_all]; positivity) h24) ((le_of_eq (by ring)).trans (le_max_right _ _))
    exact le_trans hP (mul_le_mul_of_nonneg_right hCLe hV0)
  -- TV center bounds:
  have hTVB : 0 ≤ stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ ∧
      stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResTVWinCenter; dsimp only; rw [if_neg hk0Z]
    by_cases hLen : 1 ≤ r.len.1
    · rw [dif_pos hLen]
      set r_pre := stkResPrefix r hLen
      have hW := stkRes_tailPFac_mul_prefix_vScaleFull_le hn3 hR0RB2 hRB2Pos hm r hLen k
      set W_max := 24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k
      have hW0 : 0 ≤ W_max := mul_nonneg (by positivity) (stkResTailPFac_nonneg hn M_dir RB2 r hLen k)
      have hIdealNN_pre : 0 ≤ ∏ j ∈ stkResPNew r_pre k₀, stkResIdealFac hn M_dir RB2 r_pre k₀ k j :=
        Finset.prod_nonneg fun j _ => stkDevIdeal_nonneg hn r_pre k₀ k j

      refine ⟨mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        rw [stkResVRef_tail1_eq]; exact mul_nonneg (Nat.cast_nonneg _) (stkResTailPFac_nonneg hn M_dir RB2 r hLen k)) hIdealNN_pre, ?_⟩
      have hSumLe : (∑ τ_pre : ({j : Fin r_pre.pathLen // j ∈ stkResPNew r_pre k₀} → Band1StateSig p.R0),
            ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀,
              stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k) ≤
          W_max * ∑ τ_pre : ({j : Fin r_pre.pathLen // j ∈ stkResPNew r_pre k₀} → Band1StateSig p.R0),
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun τ_pre _ => ?_
        calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀, W_max :=
              Finset.sum_le_sum fun f_pre _ => hW.1 _
          _ = W_max * stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← stkResRawCount_eq_card_validSet]
      have hP := hParSum r_pre (stkResTargetRel_prefix r hLen)
      calc _ ≤ (W_max * ∑ τ_pre : ({j : Fin r_pre.pathLen // j ∈ stkResPNew r_pre k₀} → Band1StateSig p.R0),
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀) *
              (∏ j ∈ stkResPNew r_pre k₀, stkResIdealFac hn M_dir RB2 r_pre k₀ k j) :=
            mul_le_mul_of_nonneg_right hSumLe hIdealNN_pre
        _ = W_max * ((∑ τ_pre : ({j : Fin r_pre.pathLen // j ∈ stkResPNew r_pre k₀} → Band1StateSig p.R0),
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResParentIdx r_pre k₀ τ_pre) st₀) *
              (∏ j ∈ stkResPNew r_pre k₀, stkResIdealFac hn M_dir RB2 r_pre k₀ k j)) := by ring
        _ ≤ W_max * (((2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
              stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_pre k) := mul_le_mul_of_nonneg_left hP hW0
        _ = ((2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
              (W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_pre k) := by ring
        _ ≤ ((2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
              (((24 : ℝ) ^ p.Mstk + 24) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) :=
            mul_le_mul_of_nonneg_left hW.2 (by dsimp [C_stk_all]; positivity)
        _ ≤ C_ctr * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
            have hV0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
              unfold stkResVScaleFull; exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _)
            have hEq : ((2 : ℝ) ^ (D * p.Mstk) * C_stk_all * (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) *
                (((24 : ℝ) ^ p.Mstk + 24) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k) =
                (((24 : ℝ) ^ p.Mstk + 24) * (2 : ℝ) ^ (D * p.Mstk) * C_stk_all *
                  (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac))) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hV0
    · rw [dif_neg hLen]
      exact ⟨hVRefLe.1, le_trans hVRefLe.2 (le_mul_of_one_le_left (le_trans hVRefLe.1 hVRefLe.2) hCctr1)⟩
  exact ⟨hRawNN, hRawLe, hTVB.1, hTVB.2⟩

/-- Explicit `O(n^{-16}) → 0` tail bound for `ruleStkResDevWinActual`. -/
noncomputable def stkResDevWinActualTailBound (M_dir D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams) (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let d : ℕ := q.Mfac + 2
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let C_win : ℝ := 3 * (p.Mstk : ℝ) *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  let C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  2 * (C_win * (1 + 24 * C_N ^ d)) / ((n : ℝ) ^ (16 : ℕ))

lemma stkResDevWinActualTailBound_tendsto_zero (M_dir D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams) :
    Tendsto (stkResDevWinActualTailBound M_dir D₀ q) atTop (nhds 0) := by
  unfold stkResDevWinActualTailBound
  dsimp only
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ) ^ (16 : ℕ))⁻¹) atTop (nhds 0) :=
    (tendsto_pow_atTop (by norm_num : 16 ≠ 0)).comp tendsto_natCast_atTop_atTop
      |> tendsto_inv_atTop_zero.comp
  have hMul := hInv.const_mul
    (2 * ((3 * (certScheduleBaseActual.Mstk : ℝ) *
      ((2 : ℝ) ^ certScheduleBaseActual.Mstk * (((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) *
        (1 + (D₀ : ℝ) ^ 2) * (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (5 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (1 + 24 * (5 + 20 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * (certScheduleBaseActual.R0 : ℝ)) ^ (q.Mfac + 2))))
  rw [mul_zero] at hMul
  exact hMul.congr fun n => by rw [← div_eq_mul_inv]

end NoThreeInLine.Closure
