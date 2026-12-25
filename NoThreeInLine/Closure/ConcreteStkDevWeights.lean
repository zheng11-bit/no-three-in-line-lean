import NoThreeInLine.Closure.ConcreteStkDevTail

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 2600000

/-- **BRIDGE LEMMA 2 (`stkRes_tv_early_weight_scale_le`)**:
    For `k₀ < k ≤ k₁` (both `k₀ = 0` and `k₀ > 0`!) and `1 ≤ r.len.1`, proves
    `W_max(k) * stkResVScaleFull r⁻ k₁ ≤ 2^(2 D + 2) * (24^M_stk + 24) * stkResVScaleFull r k₁`
    via `band1ParamOfLoad_lip` + `concreteQSlHat_window_lower` + `concreteRhoCell_mono`! -/
theorem stkRes_tv_early_weight_scale_le
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
    let C_wt_e_tv : ℝ := (2 : ℝ) ^ (2 * D + 2) * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 24)
    ∃ N_etv : ℕ, 100 ≤ N_etv ∧ ∀ n ≥ N_etv, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m_micro := egloMicroGridM_pos certScheduleBaseActual n
      let RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ (D₀ : ℕ) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) (hLen : 1 ≤ r.len.1),
        StkResDevEligible r →
        let k₀ := stkResK0 r
        let k_act := stkResKAct (N := N) q r
        let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
        ∀ k : ℕ, k₀ < k → k ≤ k₁ →
          (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k) *
            stkResVScaleFull hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk (stkResPrefix r hLen) k₁ ≤
          C_wt_e_tv * stkResVScaleFull hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k₁ := by
  intro D C_wt_e_tv
  let p := certScheduleBaseActual
  let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  have hγPos : 0 < γ := by
    have hMfac : 0 < q.Mfac := (by have := q.Mfac_ge_66; omega)
    exact div_pos p.eta1_pos (by positivity)
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + 1
  have hCal := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := hCal
  obtain ⟨N_reg, _, hReg⟩ := stkRes_devWindow_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_sm, _, hNsm⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 10 / certEpsDir * certMaxStageRate + 2 * C_qsl_b + 4) (δ := γ) hγPos 1
  refine ⟨max (max N_cal4 N_reg) N_sm, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 D₀ r hLen hElig k₀ k_act k₁ k hk0Lt hkLe1
  have hnCal : N_cal4 ≤ n := by omega
  have hnReg : N_reg ≤ n := by omega
  have hnSm : N_sm ≤ n := by omega
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBetaCap, _, _, _, _, _, _, _⟩
  rcases hReg n hnReg hn (RB2 := RB2) hm r hElig with ⟨_, hk0AddN, _, hk1LeAct, hkActLe, _, _, _, _⟩
  have hk1LeN : k₁ ≤ N := le_trans hk1LeAct (le_trans hkActLe hk0AddN)
  have hSubLeR : ((k₁ - k : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have h1 : k₁ - k ≤ Nat.floor ((n : ℝ) ^ (1 - γ)) := by
      have hi : k₁ ≤ k₀ + Nat.floor ((n : ℝ) ^ (1 - γ)) := hk1LeAct.trans hkActLe
      omega
    have h2 : ((k₁ - k : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne', show -γ + 1 = 1 - γ by ring]; exact h2
  have hExpHalfLe2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hSq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith only [hSq, Real.exp_pos (1 / 2 : ℝ)]
  have hBsm := hNsm n hnSm; rw [pow_one] at hBsm
  have hSigComp : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0),
      band1SigProbStep M_dir n k c σ ≤ (2 : ℝ) ^ D * band1SigProbStep M_dir n k₁ c σ := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen
    rw [show (2 : ℝ) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (2 : ℝ) by rw [Finset.prod_const, Finset.card_univ],
        ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun d _ => by split_ifs <;> [exact concreteBeta1Cell_nonneg M_dir n k c d; exact (Real.exp_pos _).le]) fun d _ => ?_
    set Λ₁ := band1CumLoadStep M_dir n k d.1 (c.band1Band d)
    set Λ₂ := band1CumLoadStep M_dir n k₁ d.1 (c.band1Band d)
    have hL0 : 0 ≤ Λ₁ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hL12 : Λ₁ ≤ Λ₂ := by
      unfold Λ₁ Λ₂ band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkLe1) fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
    have hCap2 : Λ₂ ≤ 2 - 0.45 * certEpsDir := hBetaCap k₁ hk1LeN d (c.band1Band d)
    have hDiffL : Λ₂ - Λ₁ ≤ certMaxStageRate * (((k₁ - k : ℕ) : ℝ) / (n : ℝ)) := by
      unfold Λ₁ Λ₂ band1CumLoadStep band1CumLoadStepGen
      rw [← mul_sub]
      have hU : Finset.range k₁ = Finset.range k ∪ Finset.Ico k k₁ := by ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range k) (Finset.Ico k k₁) := Finset.disjoint_left.mpr fun t h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hU, Finset.sum_union hD, add_sub_cancel_left]
      have hS : (∑ t ∈ Finset.Ico k k₁, band1TildeLambdaGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n t) d.1 (c.band1Band d)) ≤
          ((k₁ - k : ℕ) : ℝ) * certMaxStageRate := by
        calc _ ≤ ∑ _t ∈ Finset.Ico k k₁, certMaxStageRate := Finset.sum_le_sum fun t _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n t) d.1 (c.band1Band d)
          _ = ((k₁ - k : ℕ) : ℝ) * certMaxStageRate := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * (((k₁ - k : ℕ) : ℝ) * certMaxStageRate) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = certMaxStageRate * (((k₁ - k : ℕ) : ℝ) / (n : ℝ)) := by ring
    have hLip := band1ParamOfLoad_lip hL0 hL12 hCap2
    set u₁ := band1ParamOfLoad Λ₁; set u₂ := band1ParamOfLoad Λ₂
    have huDiff : u₂ - u₁ ≤ 1 / 2 := by
      have hC1 : 10 / certEpsDir * certMaxStageRate ≤ (n : ℝ) ^ γ :=
        le_trans (le_mul_of_one_le_right (by unfold certEpsDir; have := certMaxStageRate_pos; positivity) hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by
            have h20 : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := by
              have := p.C0_pos; have := (lt_of_lt_of_le zero_lt_one p.huMax_ge1); have := p.eta1_pos; positivity
            dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; linarith only [h20]) (by linarith)) hBsm)
      have hM := mul_le_mul hC1 hSubLeR (by positivity) (Real.rpow_nonneg hnPos.le _)
      rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM
      have h1 : (5 / certEpsDir) * (Λ₂ - Λ₁) ≤ (5 / certEpsDir) * (certMaxStageRate * (((k₁ - k : ℕ) : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hDiffL (by unfold certEpsDir; positivity)
      linarith [hLip.2.1, h1, show (5 / certEpsDir) * (certMaxStageRate * (((k₁ - k : ℕ) : ℝ) / (n : ℝ))) = (1 / 2 : ℝ) * (10 / certEpsDir * certMaxStageRate * (((k₁ - k : ℕ) : ℝ) / (n : ℝ))) by ring]
    have hExpComp : Real.exp (-u₁) ≤ 2 * Real.exp (-u₂) := by
      have hEq : Real.exp (-u₁) = Real.exp (u₂ - u₁) * Real.exp (-u₂) := by rw [← Real.exp_add]; congr 1; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr huDiff) hExpHalfLe2) (Real.exp_pos _).le
    split_ifs
    · change beta1Of u₁ ≤ 2 * beta1Of u₂; unfold beta1Of
      have hu10 : 0 ≤ u₁ := band1ParamOfLoad_nonneg Λ₁
      calc u₁ * Real.exp (-u₁) ≤ u₂ * (2 * Real.exp (-u₂)) := mul_le_mul hLip.1 hExpComp (Real.exp_pos _).le (le_trans hu10 hLip.1)
        _ = 2 * (u₂ * Real.exp (-u₂)) := by ring
    · change beta0Of u₁ ≤ 2 * beta0Of u₂; unfold beta0Of; exact hExpComp
  have hQComp : ∀ c : PaperRefinedCell p.R0, concreteQSlCell hn M_dir RB2 k c ≤ 2 * concreteQSlCell hn M_dir RB2 k₁ c := fun c => by
    have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k (k₁ - k) (by omega) c
    rw [show k + (k₁ - k) = k₁ by omega] at hW
    have hArgLe : ((k₁ - k : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 2 := by
      have hCoeff : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
        dsimp [C_qsl_b]; have h1 : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
          div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3])
        linarith
      have hC2 : 2 * C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ γ :=
        le_trans (mul_le_mul_of_nonneg_right (by unfold certEpsDir; have := certMaxStageRate_pos; linarith) (by linarith)) hBsm
      have hM := mul_le_mul hC2 hSubLeR (by positivity) (Real.rpow_nonneg hnPos.le _)
      rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM
      calc _ ≤ (((k₁ - k : ℕ) : ℝ) / (n : ℝ)) * (C_qsl_b * Real.log (n : ℝ)) := by
            have hEq : ((k₁ - k : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) =
                (((k₁ - k : ℕ) : ℝ) / (n : ℝ)) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ)) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeff (by linarith)) (by positivity)
        _ ≤ 1 / 2 := by linarith
    let B := ((k₁ - k : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
    have hE : 1 / 2 ≤ Real.exp (-B) :=
      le_trans (by dsimp only [B]; linarith only [hArgLe]) (Real.add_one_le_exp (-B))
    change Real.exp (-B) * concreteQSlCell hn M_dir RB2 k c ≤ concreteQSlCell hn M_dir RB2 k₁ c at hW
    have hQ0NN : 0 ≤ concreteQSlCell hn M_dir RB2 k c := (Real.exp_pos _).le
    linarith only [(mul_le_mul_of_nonneg_right hE hQ0NN).trans hW]
  have hTailComp : stkResTailPFac hn M_dir RB2 r hLen k ≤ (2 : ℝ) ^ (2 * D + 2) * stkResTailPFac hn M_dir RB2 r hLen k₁ := by
    let mid : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 1, by omega⟩
    let last : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 2, by omega⟩
    let F := fun t (i : Fin (2 * (r.len.1 + 1) + 1)) =>
      band1SigProbStep M_dir n t (band3RegionResCell (r.template.region i)) (r.template.sig i) *
      concreteQSlCell hn M_dir RB2 t (band3RegionResCell (r.template.region i))
    have hNN : ∀ t (i : Fin (2 * (r.len.1 + 1) + 1)), 0 ≤ band1SigProbStep M_dir n t
        (band3RegionResCell (r.template.region i)) (r.template.sig i) := by
      intro t i
      unfold band1SigProbStep band1SigProbStepGen
      refine Finset.prod_nonneg fun d _ => ?_
      split_ifs
      · exact concreteBeta1Cell_nonneg M_dir n t _ d
      · exact (Real.exp_pos _).le
    have hF0 : ∀ t i, 0 ≤ F t i := fun t i => mul_nonneg (hNN t i) (Real.exp_pos _).le
    have hF : ∀ i, F k i ≤ (2 : ℝ) ^ (D + 1) * F k₁ i := by
      intro i
      let c := band3RegionResCell (r.template.region i)
      have he := mul_le_mul (hSigComp c (r.template.sig i)) (hQComp c)
        (show 0 ≤ concreteQSlCell hn M_dir RB2 k c from (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (hNN k₁ i))
      refine he.trans_eq ?_
      dsimp only [F,c]; rw [pow_succ]; ring
    have hPow2 : (2 : ℝ) ^ (2 * D + 2) = (2 : ℝ) ^ (D + 1) * (2 : ℝ) ^ (D + 1) := by
      rw [← pow_add]; congr 1; omega
    let R := fun t => concreteRhoCell n t (band3RegionResCell (r.template.region mid)) / (n : ℝ)
    have hR0 : ∀ t, 0 ≤ R t := fun t => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le
    have hR : R k ≤ (2 : ℝ) ^ (D + 1) * R k₁ :=
      le_trans (div_le_div_of_nonneg_right (concreteRhoCell_mono (n := n) (band3RegionResCell (r.template.region mid)) hkLe1) hnPos.le)
        (le_mul_of_one_le_left (hR0 k₁) (one_le_pow₀ (by norm_num)))
    dsimp only [stkResTailPFac]
    rw [hPow2]
    split_ifs
    · change R k * F k last ≤ _ * (R k₁ * F k₁ last)
      exact (mul_le_mul hR (hF last) (hF0 k last) (mul_nonneg (by positivity) (hR0 k₁))).trans_eq (by ring)
    · change F k mid * F k last ≤ _ * (F k₁ mid * F k₁ last)
      exact (mul_le_mul (hF mid) (hF last) (hF0 k last) (mul_nonneg (by positivity) (hF0 k₁ mid))).trans_eq (by ring)
  have hW1 := (stkRes_tailPFac_mul_prefix_vScaleFull_le hn3 hR0RB2 hRB2Pos hm r hLen k₁).2
  have hVSc0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) k₁ := by
    unfold stkResVScaleFull
    exact mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k₁ _ _)
  calc (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) k₁
      ≤ (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * ((2 : ℝ) ^ (2 * D + 2) * stkResTailPFac hn M_dir RB2 r hLen k₁)) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) k₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTailComp (by positivity)) hVSc0
    _ = (2 : ℝ) ^ (2 * D + 2) * ((24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k₁) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) k₁) := by ring
    _ ≤ (2 : ℝ) ^ (2 * D + 2) * (((24 : ℝ) ^ p.Mstk + 24) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k₁) :=
        mul_le_mul_of_nonneg_left hW1 (by positivity)
    _ = C_wt_e_tv * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k₁ := by dsimp [C_wt_e_tv]; ring

end NoThreeInLine.Closure
