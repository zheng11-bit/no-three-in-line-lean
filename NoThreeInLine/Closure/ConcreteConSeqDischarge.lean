import NoThreeInLine.Closure.ConcreteConSeqEarlyHi
import NoThreeInLine.Closure.ConcreteConSeqLateHi
import NoThreeInLine.Closure.ConcreteConSeqLateGrid
import NoThreeInLine.Closure.ConcreteConSeqLoCore
import NoThreeInLine.Closure.ConcreteConSeqLateLo

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

noncomputable def conResWinActualTailBound (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let d : ℕ := q.Mfac + 2
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  let C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  C_con_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (10 : ℕ))

/-- `conResWinActualTailBound M_dir D₀ q n → 0` as `n → ∞`. -/
theorem conResWinActualTailBound_tendsto_zero (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    Filter.Tendsto (conResWinActualTailBound M_dir D₀ q) Filter.atTop (nhds 0) := by
  unfold conResWinActualTailBound
  dsimp only
  have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (10 : ℕ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hMul := hInv.const_mul
    ((9 * ((2 : ℝ) ^ certScheduleBaseActual.Mstk * (((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) *
      (1 + (D₀ : ℝ) ^ 2) * (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
    (5 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (1 + 24 * (5 + 20 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * (certScheduleBaseActual.R0 : ℝ)) ^ (q.Mfac + 2)))
  rw [mul_zero] at hMul
  exact hMul.congr fun n => by rw [← div_eq_mul_inv]

set_option maxHeartbeats 1200000 in
/-- **MAIN `E_con` EXPORT (`concretePaperSpecFull_conResWinActual_tail_discharged`)**:
    Discharges the FULL two-sided activation-window stopping rule `ruleConResWinActual` at top
    path length `M = p.Mstk` across ALL 3 tiers (`tier0`, `tier1`, `tier2`) with `O(n^{-10}) → 0` tail!
    Uses:
    - early window `(k₀, k₁]`: `conRes_early_hi_discharge` (`M = p.Mstk`) + empty `H_lo ≡ 0`;
    - late window `(k₁, k_act]`: shared `conRes_late_grid_setup` + `conRes_late_hi_discharge`
      (two-sided mean match!) + `conRes_late_lo_discharge` (all 8 lower losses + pinning!). -/
theorem concretePaperSpecFull_conResWinActual_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_con
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleExtBand1LineEarlyLower p.R0 γ j pref ∧
          ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 j pref ∧
          ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1)) ∧
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j.1 (pref (Fin.last j.1)) ∧
          (∀ M', p.Maux ≤ M' → M' < p.Mstk →
            ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con j.1 (pref (Fin.last j.1)))) →
        ∀ {M : ℕ} (hMLo : p.Maux + 1 ≤ M) (hMHi : M ≤ p.Mstk),
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ∀ r : ConResIdx n p.R0 M_dir m_micro D₀ M,
            3 * p.Maux + 4 ≤ r.pathLen →
            conResKAct (N := N) q r < j.1 → ¬ conResRetired r j.1 (pref (Fin.last j.1)) →
            |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last j.1)) -
              conResVRef hn M_dir RB2 R_bdy hm D₀ r j.1| ≤
              conResFV n j.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r j.1 +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r j.1) →
        μ.probOf (fun ω =>
          prefixStop (ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q M) ω ≤ N ∧
          prefixStop (ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q M) ω ≤ prefixStop rStop ω) ≤
        conResWinActualTailBound M_dir D₀ q n := by
  intro p γ C_con C_stk1
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, _⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_bd, _, hBd⟩ := conResBoundAt_of_not_win_and_post hM hDiv80k hMSize q hQD C_g hCg
  have hEarlyRaw := conRes_early_hi_discharge hM hDiv80k hMSize q hQD D₀
  unfold conResEarlyHiProp at hEarlyRaw
  obtain ⟨N_early, _, hEarly⟩ := hEarlyRaw
  have hSetupRaw := conRes_late_grid_setup hM hDiv80k hMSize q hQD
  unfold conResLateGridSetupProp at hSetupRaw
  obtain ⟨N_setup, _, hSetup⟩ := hSetupRaw
  have hLHiRaw := conRes_late_hi_discharge hM hDiv80k hMSize q hQD D₀ C_g hCg
  unfold conResLateHiProp at hLHiRaw
  obtain ⟨N_lhi, _, hLHi⟩ := hLHiRaw
  have hLLoRaw := conRes_late_lo_discharge hM hDiv80k hMSize q hQD D₀ C_g hCg
  unfold conResLateLoProp at hLLoRaw
  obtain ⟨N_llo, _, hLLo⟩ := hLLoRaw
  refine ⟨max (max N_cal4 N_bd) (max (max N_early N_setup) (max N_lhi N_llo)), le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec μ rStop hQSlLo hCovGlo hCovExt M hMLo hMHi hCovPost
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnBd : N_bd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnR : max (max N_early N_setup) (max N_lhi N_llo) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnEarly : N_early ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnSetup : N_setup ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnLHi : N_lhi ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR)
  have hnLLo : N_llo ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  set d : ℕ := q.Mfac + 2
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set N_hi : ℕ := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
  set N_lo : ℕ := 3 * (n * n) + 2 * (N * Fintype.card (PaperBand1LineIdx n p.R0))
  set lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
  set p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
  let G_fn : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M → ℝ := fun rk =>
    conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rk.1.1 rk.1.2.1
  let ε_mean : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M → ℝ := fun rk => (1 / 8 : ℝ) * G_fn rk
  let ε_exc : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M → ℝ := fun rk => (1 / 8 : ℝ) * G_fn rk
  let ε_D : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M → ℝ := fun rk => (1 / 8 : ℝ) * G_fn rk
  let dev : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M → ℝ := fun rk => (1 / 36 : ℝ) * G_fn rk
  have hTolEq : (fun rk => ε_mean rk + max (ε_exc rk) (ε_D rk) + max 3 ((8 : ℝ) + 1) * dev rk) =
      conResWinTol (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q := by
    funext rk; dsimp only [ε_mean, ε_exc, ε_D, dev, G_fn, conResWinTol]
    rw [max_self, show max (3 : ℝ) ((8 : ℝ) + 1) = 9 by norm_num]; ring
  have hRuleEq : ruleFrozenWindowActive (conResWinK1 (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
      (conResWinRetired (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q) (conResWinVPref (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
      (conResWinVRef (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
      (fun rk => ε_mean rk + max (ε_exc rk) (ε_D rk) + max 3 ((8 : ℝ) + 1) * dev rk) =
      ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q M := by rw [hTolEq]; rfl
  have hTail := concretePaperSpecFull_seqGrid_frozenWindow_tail_active (N := N) hn p.R0 M_dir RB2
    p.C0 p.uMax p.eta1 rStop
    (conResWinK0 (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q) (conResWinK1 (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (fun rk => Fin.lt_def.mpr rk.2.2.2.1)
    (conResWinRetired (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (fun rk ω hPosω hRet0 => conResRetired_mono hn rk.1.1 ω hPosω (Fin.le_iff_val_le_val.mpr rk.2.2.2.1.le) le_rfl hRet0)
    (conResWinVPref (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q) (conResWinVRef (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (N_hi := N_hi) (N_lo := N_lo) (K_loss := 8) (d := d) (lam := lam) (p_coup := p_coup)
    (by dsimp [lam]; have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
          have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith only [hd0, hLog1])
    (by dsimp [p_coup]; positivity)
    ε_mean ε_exc ε_D dev
    (fun rk pref₀ hNotStop0 hNotWin0 hNotRet0 hPos0 => by
      have hNotWinAt0 : ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q M (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ := by
        have hW := hNotWin0 (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) le_rfl; simp only [Nat.cast_ofNat] at hW; rw [hRuleEq] at hW; exact hW
      have hPostAt0 := hCovPost (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀
        (hNotStop0 (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) le_rfl)
      have hGlo0 := hCovGlo (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀
        (hNotStop0 (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) le_rfl)
      have hExt0 := hCovExt (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀
        (hNotStop0 (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) le_rfl)
      set r := rk.1.1
      have hCon0 : ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm C_con (conResK0 r) (pref₀ (Fin.last (conResK0 r))) := by
        by_cases hTop : M = p.Mstk
        · subst hTop
          exact hBd n hnBd hn3 RB2 R_bdy m_micro D₀ hm (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ hPos0 hNotWinAt0
            (fun r' h1 h2 => hPostAt0 r' (by have : p.Mstk = 3 * p.Maux + 6 := rfl; cases r' <;> dsimp [ConResIdx.pathLen] <;> omega) h1 h2)
        · exact hExt0.2.2.2.2.2.2.2 M (by omega) (lt_of_le_of_ne hMHi hTop)
      have hGPos : 0 ≤ G_fn rk := by
        unfold G_fn conResGVVScaleFull
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := by
          unfold conResVScale; exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
            (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hBeta0 : ∀ (c : PaperRefinedCell p.R0) (d_i : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n rk.1.2.1 c d_i := fun c d_i => by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
          (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
          (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) rk.1.2.1 (band3RegionResCell (r.template.region i))])))
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d_i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d_i]))) hVS0
      let k₀ := conResK0 r
      let k := rk.1.2.1
      let k_act := conResKAct (N := N) q r
      let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
      by_cases hkLe1 : k ≤ k₁
      · rcases hEarly n hnEarly hn rStop hQSlLo hCovGlo
            (fun j pref hNS => ⟨(hCovExt j pref hNS).2.2.2.2.1, (hCovExt j pref hNS).2.2.2.2.2.1⟩)
            (Nat.le_of_succ_le hMLo) hMHi r rk.2.2.1 rk.1.2 rk.2.2.2.1 rk.2.2.2.2 hkLe1 pref₀ hPos0 hNotStop0 hCon0
            hExt0.2.2.2.2.2.2.1 hNotRet0 with
          ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
           pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
           H_hi, w_hi, E_hi, E'_hi, hFailLe, hwHi, hDegHi, hE'0, hE'Le, hPE0, hPENE, hKv, hE0Le16, hVRefLe16, hExc, hSandHi⟩
        have hVRef0 : 0 ≤ conResWinVRef hn M_dir RB2 R_bdy m_micro D₀ hm q rk :=
          (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1
        have hE0NN : 0 ≤ partialExpect (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
            (seqGridHiEquivFin spec (pref₀ (Fin.last k₀)) (k - k₀) A_win).symm) (H_hi 0) (w_hi 0) ∅ :=
          Finset.sum_nonneg fun e he => mul_nonneg (hwHi 0 e (Finset.mem_filter.mp he).1)
            (Finset.prod_nonneg fun _ _ => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1)
        refine ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
          pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
          H_hi, w_hi, (fun _ => ∅), (fun _ _ => 0), E_hi, E'_hi, (fun _ => 0), (fun _ => 0),
          hFailLe, hwHi, hDegHi, (fun _ _ h => (Finset.notMem_empty _ h).elim), (fun _ _ h => (Finset.notMem_empty _ h).elim),
          hE'0, hE'Le, (fun _ => le_rfl), (fun _ => le_rfl), hPE0, hPENE,
          (fun _ => by simp [partialExpect]), (fun _ _ _ => by simp [partialExpect]),
          hKv, (fun _ => by simp only [mul_zero, Real.sqrt_zero, zero_mul]; dsimp [dev]; positivity),
          by change |partialExpect (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
                 (seqGridHiEquivFin spec (pref₀ (Fin.last (conResK0 r))) (rk.1.2.1 - conResK0 r) A_win).symm) (H_hi 0) (w_hi 0) ∅ -
                 conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1| ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1
             have hV0 : 0 ≤ conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := hVRef0
             have hE0 : 0 ≤ partialExpect (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
                 (seqGridHiEquivFin spec (pref₀ (Fin.last (conResK0 r))) (rk.1.2.1 - conResK0 r) A_win).symm) (H_hi 0) (w_hi 0) ∅ := hE0NN
             have hE0' : partialExpect (seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
                 (seqGridHiEquivFin spec (pref₀ (Fin.last (conResK0 r))) (rk.1.2.1 - conResK0 r) A_win).symm) (H_hi 0) (w_hi 0) ∅ ≤
                 (1 / 16 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := hE0Le16
             have hV16' : conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 ≤
                 (1 / 16 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := hVRefLe16
             rw [abs_le]; constructor <;> linarith only [hE0', hV16', hV0, hE0],
          hExc,
          by simp only [partialExpect, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg hVRef0]
             change conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1
             have hV0 : 0 ≤ conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := hVRef0
             have hV16' : conResVRef hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 ≤
                 (1 / 16 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r rk.1.2.1 := hVRefLe16
             linarith only [hV0, hV16'],
          by simp only [partialExpect, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]; dsimp [ε_D]; positivity,
          ?_, ?_⟩
        · intro s hPosS hStop hNotRetS hNotFailS
          have hGlueAtK : pathPrefix (gluePrefixSuffix (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk)
              (Fin.last (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk).1) =
              (s.ω_seq ⟨k - k₀, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀)⟩).st := by
            dsimp only [pathPrefix, gluePrefixSuffix, conResWinK1, conResWinK0]
            have hNotLe : ¬ rk.1.2.1 ≤ conResK0 rk.1.1 := by have := rk.2.2.2.1; omega
            simp only [Fin.val_last]; rw [dif_neg hNotLe]
          unfold conResWinVPref; rw [hGlueAtK]; exact hSandHi s hPosS hStop hNotRetS hNotFailS
        · intro s _ _ _ _
          simp only [hypergraphPoly, Finset.sum_empty, Finset.sum_const_zero, sub_self]
          unfold conResWinVPref conResRawCount band3PathCountRes
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rcases hSetup n hnSetup hn rStop hQSlLo hCovGlo (fun j pref hNS => (hCovExt j pref hNS).1)
            (Nat.le_of_succ_le hMLo) hMHi r rk.2.2.1 rk.1.2 rk.2.2.2.1 rk.2.2.2.2 (not_le.mp hkLe1) pref₀ hNotStop0 hPos0 with
          ⟨A_win, hAWin, hASub, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
           pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
           hFailLe, hPtApproxHi, hPtApproxLo, hPtMaxHi0, hPtWtSumLo, hWitApprox0Both, hWitSumUnifHi, hWitSumUnifLo, hThinMax, hEnvS⟩
        have hParTrack : 0 < k₀ → ∀ τ,
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            let rPar := conResMkParent r P_old P_new τ
            |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar (pref₀ (Fin.last k₀)) -
              conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀| ≤
              conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀ := fun _ τ =>
          conResTrackAt_of_not_win_and_post hn3 hm q hCg (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ hPos0 hNotWinAt0 hPostAt0
            (conResMkParent r _ _ τ) (by rw [conResMkParent_pathLen]; exact rk.2.1)
            (conResMkParent_not_retired hn hm r rk.2.2.1 rk.2.2.2.1 _ hNotRet0 τ)
        have hParUp : 0 < k₀ → ∀ τ,
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            let rPar := conResMkParent r P_old P_new τ
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar (pref₀ (Fin.last k₀)) ≤
              conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
              conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀ := fun hkP τ => by
          have h := (abs_le.mp (hParTrack hkP τ)).2; linarith
        rcases hLHi n hnLHi hn rStop hQSlLo (Nat.le_of_succ_le hMLo) hMHi r rk.2.2.1 rk.1.2 rk.2.2.2.1 rk.2.2.2.2 (not_le.mp hkLe1) pref₀
            hPos0 hExt0.2.2.2.2.1 hExt0.2.2.2.2.2.1 hCon0 hExt0.2.2.2.2.2.2.1 hParUp hNotRet0
            A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
            hPtApproxHi hPtMaxHi0 (fun hkZ i hi d_i hS f hf => (hWitApprox0Both hkZ i hi d_i hS f hf).1) hWitSumUnifHi hEnvS with
          ⟨H_hi, w_hi, E_hi, E'_hi, hwHi, hDegHi, hE'Hi0, hE'HiLe, hPEHi0, hPEHiNE, hKvHi, _, hMeanTwo, hExcHi, hSandHi⟩
        rcases hLLo n hnLLo hn rStop hQSlLo hMLo hMHi r rk.2.1 rk.2.2.1 rk.1.2 rk.2.2.2.1 rk.2.2.2.2 (not_le.mp hkLe1) pref₀
            hPos0 hGlo0.2.2 hExt0.2.1 hExt0.2.2.1 hExt0.2.2.2.1 hExt0.2.2.2.2.1 hExt0.2.2.2.2.2.1
            hCon0 hExt0.2.2.2.2.2.2.2 hExt0.2.2.2.2.2.2.1 hParTrack hNotRet0
            A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
            hPtApproxLo hPtWtSumLo (fun hkZ i hi d_i hS f hf => (hWitApprox0Both hkZ i hi d_i hS f hf).2) hWitSumUnifLo hThinMax hEnvS with
          ⟨H_lo, w_lo, E_lo, E'_lo, hwLo, hDegLo, hE'Lo0, hE'LoLe, hPELo0, hPELoNE, hKvLo, hMeanLo, hDLo, hSandLo⟩
        refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
          pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
          H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
          hFailLe, hwHi, hDegHi, hwLo, hDegLo, hE'Hi0, hE'HiLe, hE'Lo0, hE'LoLe,
          hPEHi0, hPEHiNE, hPELo0, hPELoNE, hKvHi, hKvLo, hMeanTwo hParTrack, hExcHi, hMeanLo, hDLo, ?_, ?_⟩
        · intro s hPosS hStop hNotRetS hNotFailS
          have hGlueAtK : pathPrefix (gluePrefixSuffix (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk)
              (Fin.last (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk).1) =
              (s.ω_seq ⟨k - k₀, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀)⟩).st := by
            dsimp only [pathPrefix, gluePrefixSuffix, conResWinK1, conResWinK0]
            have hNotLe : ¬ rk.1.2.1 ≤ conResK0 rk.1.1 := by have := rk.2.2.2.1; omega
            simp only [Fin.val_last]; rw [dif_neg hNotLe]
          unfold conResWinVPref; rw [hGlueAtK]; exact hSandHi s hPosS hStop hNotRetS hNotFailS
        · intro s hPosS hStop hNotRetS hNotFailS
          have hGlueAtK : pathPrefix (gluePrefixSuffix (conResWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk)
              (Fin.last (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk).1) =
              (s.ω_seq ⟨k - k₀, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀)⟩).st := by
            dsimp only [pathPrefix, gluePrefixSuffix, conResWinK1, conResWinK0]
            have hNotLe : ¬ rk.1.2.1 ≤ conResK0 rk.1.1 := by have := rk.2.2.2.1; omega
            simp only [Fin.val_last]; rw [dif_neg hNotLe]
          unfold conResWinVPref; rw [hGlueAtK]; exact hSandLo s hPosS hStop hNotRetS hNotFailS)
  dsimp only at hTail
  simp only [Nat.cast_ofNat] at hTail
  rw [hRuleEq] at hTail
  refine le_trans hTail ?_
  set C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  set C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  have hCardW : (Fintype.card (ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ) ≤ C_con_win * (n : ℝ) ^ (10 : ℕ) :=
    (card_conResWinIdx_and_up_le M_dir D₀ q hn3).1 M hMHi
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := le_trans (Nat.floor_le (by unfold certMass; positivity))
    (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
  have hB1Card : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) := by
    have h1 := card_paperBand1LineIdx_le n p.R0
    have hR1 : (1 : ℝ) ≤ (p.R0 : ℝ) := by exact_mod_cast p.R0_pos
    have hM := mul_le_mul_of_nonneg_left (by nlinarith only [hR1, hn1] : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ 5 * (p.R0 : ℝ) * (n : ℝ)) (Nat.cast_nonneg D)
    linarith [h1, hM]
  have hNloLe : (N_lo + 2 : ℝ) ≤ C_N * (n : ℝ) ^ (2 : ℕ) := by
    have h1 : (N_lo + 2 : ℝ) = 3 * (n : ℝ) ^ (2 : ℕ) + 2 * (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) + 2 := by dsimp only [N_lo]; push_cast; ring
    have h2 : 2 * (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 20 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hNLe2n (by norm_num : (0 : ℝ) ≤ 2)) hB1Card (Nat.cast_nonneg _) (by positivity)
      linarith [show 2 * (2 * (n : ℝ)) * (5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ)) = 20 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) by ring]
    have h3 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn1]
    rw [h1]; dsimp only [C_N]; linarith
  have hNhiLe : (N_hi + 2 : ℝ) ≤ C_N * (n : ℝ) ^ (2 : ℕ) := le_trans (by
    have : N_hi ≤ N_lo := by dsimp only [N_hi, N_lo]; omega
    have : (N_hi : ℝ) ≤ (N_lo : ℝ) := Nat.cast_le.mpr this
    linarith) hNloLe
  have hExpEq : Real.exp (-lam) = 1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ)) := by
    dsimp only [lam]
    rw [show -((2 * (d : ℝ) + 20) * Real.log (n : ℝ)) = -(((2 * d + 20 : ℕ) : ℝ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hnPos, Real.rpow_natCast, ← inv_eq_one_div, pow_add]
  have hPcEq : p_coup = 1 / ((n : ℝ) ^ (20 : ℕ)) := by
    dsimp only [p_coup]; rw [Real.rpow_neg hnPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hPowHi : ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) ≤ C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by
    have hP : (N_hi + 2 : ℝ) ^ d ≤ C_N ^ d * (n : ℝ) ^ (2 * d) := by
      calc (N_hi + 2 : ℝ) ^ d ≤ (C_N * (n : ℝ) ^ (2 : ℕ)) ^ d := pow_le_pow_left₀ (by positivity) hNhiLe d
        _ = C_N ^ d * ((n : ℝ) ^ (2 : ℕ)) ^ d := mul_pow _ _ _
        _ = C_N ^ d * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
    rw [hExpEq]
    calc (N_hi + 2 : ℝ) ^ d * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ)))
        ≤ (C_N ^ d * (n : ℝ) ^ (2 * d)) * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ))) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by field_simp [(pow_pos hnPos (2 * d)).ne', (pow_pos hnPos 20).ne']
  have hPowLo : ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) ≤ C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by
    have hP : (N_lo + 2 : ℝ) ^ d ≤ C_N ^ d * (n : ℝ) ^ (2 * d) := by
      calc (N_lo + 2 : ℝ) ^ d ≤ (C_N * (n : ℝ) ^ (2 : ℕ)) ^ d := pow_le_pow_left₀ (by positivity) hNloLe d
        _ = C_N ^ d * ((n : ℝ) ^ (2 : ℕ)) ^ d := mul_pow _ _ _
        _ = C_N ^ d * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
    rw [hExpEq]
    calc (N_lo + 2 : ℝ) ^ d * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ)))
        ≤ (C_N ^ d * (n : ℝ) ^ (2 * d)) * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ))) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by field_simp [(pow_pos hnPos (2 * d)).ne', (pow_pos hnPos 20).ne']
  have hBracket : p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) + 2 * ((8 : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) ≤
      (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_left hPowHi (by norm_num : (0 : ℝ) ≤ 6)
    have h2 := mul_le_mul_of_nonneg_left hPowLo (by norm_num : (0 : ℝ) ≤ 2 * ((8 : ℝ) + 1))
    rw [hPcEq, mul_assoc 6, mul_assoc (2 * ((8 : ℝ) + 1))]; linarith [show 1 / (n : ℝ) ^ (20 : ℕ) + 6 * (C_N ^ d / (n : ℝ) ^ (20 : ℕ)) +
      2 * ((8 : ℝ) + 1) * (C_N ^ d / (n : ℝ) ^ (20 : ℕ)) = (1 + 24 * C_N ^ d) / (n : ℝ) ^ (20 : ℕ) by ring]
  have hBr0 : 0 ≤ p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) + 2 * ((8 : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) := by
    dsimp [p_coup]; positivity
  unfold conResWinActualTailBound; dsimp only
  calc (Fintype.card (ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ) *
          (p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) + 2 * ((8 : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam))
      ≤ (C_con_win * (n : ℝ) ^ (10 : ℕ)) * ((1 + 24 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ))) :=
        mul_le_mul hCardW hBracket hBr0 (by dsimp [C_con_win]; positivity)
    _ = C_con_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (10 : ℕ)) := by
        rw [show (n : ℝ) ^ (20 : ℕ) = (n : ℝ) ^ (10 : ℕ) * (n : ℝ) ^ (10 : ℕ) by ring]
        field_simp [(pow_pos hnPos 10).ne']

end NoThreeInLine.Closure
