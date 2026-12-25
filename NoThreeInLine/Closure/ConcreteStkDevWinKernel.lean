import NoThreeInLine.Closure.ConcreteStkDevCore
import NoThreeInLine.Closure.ConcreteStkDevLateGrid
import NoThreeInLine.Closure.ConcreteStkDevJoin
import NoThreeInLine.Closure.ConcreteStkDevWeights
import NoThreeInLine.Closure.ConcreteStkDevBounds

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 11500000 in
/-- **MASTER `ruleStkResDevWinActual` TAIL DISCHARGE (`concretePaperSpecFull_stkResDevWinActual_tail_discharged`)**:
    For ALL sufficiently large `n`, EVERY stopping rule `rStop` covering:
    - `rGlo` (`ruleGloCore`, `ruleGloEgloQ`, `ruleGloBand1LineOpenTrack`),
    - `rExt` (`ruleExtBand1LineEarlyLower p.R0 γ`, `ruleExtBand2Hazard`, `ruleExtBand2SubstOpen`,
      `ruleExtBand2CornerGrazing`, `HighSlopeLineResBoundAt`, `PreExtBoundAt`), AND
    - post-activation `stkResDev` tracking (`stkResKAct q r < j → |stkResDev| ≤ stkResBarrierExact`),
    the FULL prefix-centered activation-window failure rule `ruleStkResDevWinActual` fails before
    `rStop` with probability at most `stkResDevWinActualTailBound M_dir D₀ q n = O(n^{-16}) → 0`! -/
theorem concretePaperSpecFull_stkResDevWinActual_tail_discharged_of_windows
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ)
    (hEarly : ∀ (w c : ℝ) (hw : 1 ≤ w) (hc : 1 ≤ c),
      stkResWeightedEarlyProp hM hDiv80k hMSize q hQD D₀ w c hw hc)
    (hLate : ∀ (w c : ℝ) (hw : 1 ≤ w) (hc : 0 ≤ c),
      stkResWeightedLateProp hM hDiv80k hMSize q hQD D₀ w c hw hc) :
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    ∃ N_win : ℕ, 100 ≤ N_win ∧ ∀ n ≥ N_win, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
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
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1))) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
            stkResKAct (N := N) q r < j.1 → ¬ stkResRetired r j.1 (pref (Fin.last j.1)) →
            |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j.1 (pref (Fin.last j.1))| ≤
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j.1) →
        μ.probOf (fun ω =>
          prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ N ∧
          prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
        stkResDevWinActualTailBound M_dir D₀ q n := by
  intro p γ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
  set c_bt : ℝ := 0.225 * certEpsDir
  set c_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  set cM : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) c_b1)
  set C_ctr : ℝ := max 1 (((24 : ℝ) ^ p.Mstk + 24) * (2 : ℝ) ^ (D * p.Mstk) * C_stk_all *
    (2 * ((1 / c_bt) ^ (D * p.Mstk)) * (1 / cM ^ q.Mfac)))
  set C_wt_e_tv : ℝ := (2 : ℝ) ^ (2 * D + 2) * ((24 : ℝ) ^ p.Mstk + 24)
  set C_wt_l_tv : ℝ := (24 : ℝ) ^ p.Mstk + 24
  set C_join0 : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * 64) + (p.Mstk : ℝ) * 4096) * 1 * ((24 : ℝ) ^ p.Mstk + 1)
  have hCctr1 : (1 : ℝ) ≤ C_ctr := le_max_left _ _
  have hCwtETv1 : (1 : ℝ) ≤ C_wt_e_tv := by
    dsimp [C_wt_e_tv]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * D + 2), pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) p.Mstk]
  have hCwtLTv1 : (1 : ℝ) ≤ C_wt_l_tv := by
    dsimp [C_wt_l_tv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) p.Mstk]
  have hCjoin0 : 0 ≤ C_join0 := by dsimp [C_join0]; positivity
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_tr, _, hTr⟩ := stkTrackAt_and_init_of_not_devWin_and_post hM hDiv80k hMSize q hQD
  obtain ⟨N_bd, _, hBd⟩ := stkResBoundAt_and_depth1_of_stkTrackAt q hQD hM hDiv80k hMSize
  obtain ⟨N_etv, _, hEtv⟩ := stkRes_tv_early_weight_scale_le hM hDiv80k hMSize q hQD
  obtain ⟨N_ce, _, hCe⟩ := stkRes_winCenters_early_le hM hDiv80k hMSize q hQD
  have hERaw0 := hEarly 1 C_ctr le_rfl hCctr1
  unfold stkResWeightedEarlyProp at hERaw0
  obtain ⟨N_eRaw, _, hERaw⟩ := hERaw0
  have hLRaw0 := hLate 1 0 le_rfl le_rfl
  unfold stkResWeightedLateProp at hLRaw0
  obtain ⟨N_lRaw, _, hLRaw⟩ := hLRaw0
  have hETV0 := hEarly C_wt_e_tv C_ctr hCwtETv1 hCctr1
  unfold stkResWeightedEarlyProp at hETV0
  obtain ⟨N_eTV, _, hETV⟩ := hETV0
  have hLTV0 := hLate C_wt_l_tv C_join0 hCwtLTv1 hCjoin0
  unfold stkResWeightedLateProp at hLTV0
  obtain ⟨N_lTV, _, hLTV⟩ := hLTV0
  let N_win : ℕ := max (max (max N_cal4 N_tr) (max N_bd (max N_etv N_ce))) (max (max N_eRaw N_lRaw) (max N_eTV N_lTV))
  refine ⟨N_win, le_trans hNcal100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec μ rStop hQSlLo hCovGlo hCovExt hCovPost
  have hnL : max (max N_cal4 N_tr) (max N_bd (max N_etv N_ce)) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_eRaw N_lRaw) (max N_eTV N_lTV) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL)
  have hnTr : N_tr ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL)
  have hnBd : N_bd ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL)
  have hnEtv : N_etv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL))
  have hnCe : N_ce ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL))
  have hnERaw : N_eRaw ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnLRaw : N_lRaw ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnETV : N_eTV ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR)
  have hnLTV : N_lTV ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeR, hRLeN, hmRB2LeN, _, hRB219, hRB2955, hRatio4,
    hMomMicro, hMomBdy, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hMicroRB2Eps := stk_micro_sq_mul_RB2_bound hn hR0RB2 hRB219 hRatio4
  have hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
    le_trans hRB2955 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by unfold certEps0; norm_num))
  set rRaw := ruleStkResRawWinActual hn M_dir RB2 m_micro D₀ hm q
  set rTV := ruleStkResTVWinActual hn M_dir RB2 m_micro D₀ hm q
  set rStop1 := orFailureRule rStop rTV
  set rStop2 := orFailureRule rStop rRaw
  -- Symmetric cross-stopping union bound:
  -- `{prefixStop (or rRaw rTV) ≤ N ∧ ≤ prefixStop rStop}` ⊆
  -- `{prefixStop rRaw ≤ N ∧ ≤ prefixStop (or rStop rTV)} ∪ {prefixStop rTV ≤ N ∧ ≤ prefixStop (or rStop rRaw)}`!
  have hCrossUnion :
      μ.probOf (fun ω =>
        prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ N ∧
        prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop rRaw ω ≤ N ∧ prefixStop rRaw ω ≤ prefixStop rStop1 ω) +
      μ.probOf (fun ω => prefixStop rTV ω ≤ N ∧ prefixStop rTV ω ≤ prefixStop rStop2 ω) := by
    refine le_trans (μ.probOf_mono (fun ω ⟨hLeN, hLeStop⟩ => ?_)) (μ.probOf_or_le _ _)
    set t := prefixStop (ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q) ω
    let tFin : Fin (N + 1) := ⟨t, Nat.lt_succ_of_le hLeN⟩
    have hEqT := (firstFailure_eq_iff (fun k => ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q k (pathPrefix ω k)) tFin).mp rfl
    rcases hEqT.1 with hFireRaw | hFireTV
    · left
      have htRaw : prefixStop rRaw ω = t :=
        (firstFailure_eq_iff (fun k => rRaw k (pathPrefix ω k)) tFin).mpr ⟨hFireRaw, fun j hj hB => hEqT.2 j hj (Or.inl hB)⟩
      rw [htRaw]; refine ⟨hLeN, ?_⟩
      by_contra hGt; push Not at hGt
      have hS1N : prefixStop rStop1 ω ≤ N := by omega
      have hEx := (firstFailure_le_iff (fun k => rStop1 k (pathPrefix ω k)) ⟨prefixStop rStop1 ω, Nat.lt_succ_of_le hS1N⟩).mp le_rfl
      rcases hEx with ⟨j, hjLe, hS | hB⟩
      · have hjStop : prefixStop rStop ω ≤ j.1 := (firstFailure_le_iff (fun k => rStop k (pathPrefix ω k)) j).mpr ⟨j, le_rfl, hS⟩
        have : j.1 ≤ prefixStop rStop1 ω := Fin.le_iff_val_le_val.mp hjLe; omega
      · exact hEqT.2 j (Fin.lt_def.mpr (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjLe) hGt)) (Or.inr hB)
    · right
      have htTV : prefixStop rTV ω = t :=
        (firstFailure_eq_iff (fun k => rTV k (pathPrefix ω k)) tFin).mpr ⟨hFireTV, fun j hj hA => hEqT.2 j hj (Or.inr hA)⟩
      rw [htTV]; refine ⟨hLeN, ?_⟩
      by_contra hGt; push Not at hGt
      have hS2N : prefixStop rStop2 ω ≤ N := by omega
      have hEx := (firstFailure_le_iff (fun k => rStop2 k (pathPrefix ω k)) ⟨prefixStop rStop2 ω, Nat.lt_succ_of_le hS2N⟩).mp le_rfl
      rcases hEx with ⟨j, hjLe, hS | hA⟩
      · have hjStop : prefixStop rStop ω ≤ j.1 := (firstFailure_le_iff (fun k => rStop k (pathPrefix ω k)) j).mpr ⟨j, le_rfl, hS⟩
        have : j.1 ≤ prefixStop rStop2 ω := Fin.le_iff_val_le_val.mp hjLe; omega
      · exact hEqT.2 j (Fin.lt_def.mpr (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjLe) hGt)) (Or.inl hA)
  -- Common KV / bracket constants for BOTH `Raw` and `TV`:
  set d : ℕ := q.Mfac + 2
  set N_hi : ℕ := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
  set N_lo : ℕ := 3 * (n * n) + 2 * (N * Fintype.card (PaperBand1LineIdx n p.R0))
  set lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
  set p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
  set B_kv : ℝ := p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) + 2 * ((8 : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)
  set C_win : ℝ := 3 * (p.Mstk : ℝ) *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  set C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  have hEachTail : C_win * (n : ℝ) ^ (4 : ℕ) * B_kv ≤ C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) := by
    have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := le_trans (Nat.floor_le (by unfold certMass; positivity))
      (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
    have hB1Card : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) := by
      have h1 : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ (D : ℝ) * (4 * (p.R0 : ℝ) * (n : ℝ) + 1) :=
        card_paperBand1LineIdx_le n p.R0
      have hR1 : (1 : ℝ) ≤ (p.R0 : ℝ) := by exact_mod_cast p.R0_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h4 : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ 5 * (p.R0 : ℝ) * (n : ℝ) := by nlinarith only [hR1, hn1]
      exact h1.trans ((mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg D)).trans_eq (by ring))
    have hNloLe : (N_lo + 2 : ℝ) ≤ C_N * (n : ℝ) ^ (2 : ℕ) := by
      have h1 : (N_lo + 2 : ℝ) = 3 * (n : ℝ) ^ (2 : ℕ) + 2 * (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) + 2 := by
        dsimp only [N_lo]; push_cast; ring
      have h2 : 2 * (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 20 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
        have hMul := mul_le_mul (mul_le_mul_of_nonneg_left hNLe2n (by norm_num : (0 : ℝ) ≤ 2)) hB1Card (Nat.cast_nonneg _) (by positivity)
        exact hMul.trans_eq (by ring)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn1]
      rw [h1]; dsimp only [C_N]
      have hExp : (5 + 20 * (D : ℝ) * (p.R0 : ℝ)) * (n : ℝ) ^ (2 : ℕ) =
          3 * (n : ℝ) ^ (2 : ℕ) + 20 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) + 2 * (n : ℝ) ^ (2 : ℕ) := by ring
      rw [hExp]; linarith only [h2, h3]
    have hNhiLe : (N_hi + 2 : ℝ) ≤ C_N * (n : ℝ) ^ (2 : ℕ) := le_trans (by
      have : N_hi ≤ N_lo := by dsimp [N_hi, N_lo]; nlinarith
      have : (N_hi : ℝ) ≤ (N_lo : ℝ) := Nat.cast_le.mpr this; linarith) hNloLe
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
      calc _ ≤ (C_N ^ d * (n : ℝ) ^ (2 * d)) * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ))) := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by field_simp [(pow_pos hnPos (2 * d)).ne', (pow_pos hnPos 20).ne']
    have hPowLo : ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam) ≤ C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by
      have hP : (N_lo + 2 : ℝ) ^ d ≤ C_N ^ d * (n : ℝ) ^ (2 * d) := by
        calc (N_lo + 2 : ℝ) ^ d ≤ (C_N * (n : ℝ) ^ (2 : ℕ)) ^ d := pow_le_pow_left₀ (by positivity) hNloLe d
          _ = C_N ^ d * ((n : ℝ) ^ (2 : ℕ)) ^ d := mul_pow _ _ _
          _ = C_N ^ d * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
      rw [hExpEq]
      calc _ ≤ (C_N ^ d * (n : ℝ) ^ (2 * d)) * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ))) := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by field_simp [(pow_pos hnPos (2 * d)).ne', (pow_pos hnPos 20).ne']
    have hBr : B_kv ≤ (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ)) := by
      dsimp only [B_kv]; rw [hPcEq, mul_assoc 6, mul_assoc (2 * ((8 : ℝ) + 1))]
      have h1 := mul_le_mul_of_nonneg_left hPowHi (by norm_num : (0 : ℝ) ≤ 6)
      have h2 := mul_le_mul_of_nonneg_left hPowLo (by norm_num : (0 : ℝ) ≤ 2 * ((8 : ℝ) + 1))
      linarith [show 1 / (n : ℝ) ^ (20 : ℕ) + 6 * (C_N ^ d / (n : ℝ) ^ (20 : ℕ)) +
        2 * ((8 : ℝ) + 1) * (C_N ^ d / (n : ℝ) ^ (20 : ℕ)) = (1 + 24 * C_N ^ d) / (n : ℝ) ^ (20 : ℕ) by ring]
    calc C_win * (n : ℝ) ^ (4 : ℕ) * B_kv
        ≤ (C_win * (n : ℝ) ^ (4 : ℕ)) * ((1 + 24 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ))) :=
          mul_le_mul_of_nonneg_left hBr (by dsimp [C_win]; positivity)
      _ = C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) := by
          rw [show (n : ℝ) ^ (20 : ℕ) = (n : ℝ) ^ (4 : ℕ) * (n : ℝ) ^ (16 : ℕ) by ring]
          field_simp [(pow_pos hnPos 4).ne', (pow_pos hnPos 16).ne']
  -- Common `pref₀` extraction of `StkResBoundAt`, `StkDepth1BoundAt`, and `pref₀ 0 = initFullState`:
  have hExtract0 : ∀ (k₀ : Fin (N + 1)) (pref₀ : Fin (k₀.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      0 < prefixFiberProb μ k₀ pref₀ →
      (∀ j : Fin (N + 1), (hj : j ≤ k₀) → ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      (∀ j : Fin (N + 1), (hj : j ≤ k₀) → ¬ ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q j
        (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      pref₀ 0 = initFullState n (PaperBand1LineIdx n p.R0) ∧
      PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) ∧
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm (28 * (2 : ℝ) ^ (2 * D) * ((330000 : ℝ) ^ p.Mstk + 2)) k₀.1 (pref₀ (Fin.last k₀.1)) ∧
      StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k₀.1 (pref₀ (Fin.last k₀.1)) := fun k₀ pref₀ hPos0 hNS0 hNW0 => by
    have hInitEq : pref₀ 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
      have hExW : ∃ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0), pathPrefix ω k₀ = pref₀ ∧ 0 < μ.prob ω := by
        unfold prefixFiberProb prefixFiber at hPos0; by_contra hNone; push Not at hNone
        have hZ : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k₀ = pref₀), μ.prob ω = 0 :=
          Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
        linarith only [hPos0, hZ]
      rcases hExW with ⟨ω, hPEq, hWPos⟩
      have hω0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
        by_contra hne
        have h0 : pathWeight (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N ω = 0 := by
          unfold pathWeight; rw [if_neg hne, zero_mul]
        have hWPos' : 0 < pathWeight (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N ω := hWPos
        rw [h0] at hWPos'; exact lt_irrefl 0 hWPos'
      have hP0 := congrFun hPEq 0; simpa [pathPrefix, hω0] using hP0.symm
    have hPre0 : PreExtBoundAt hn M_dir RB2 0 (pref₀ 0) :=
      (hCovExt 0 (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Nat.zero_le _))⟩)
        (hNS0 0 (Fin.zero_le _))).2.2.2.2.2
    have hTrack0 := (hTr n hnTr hn D₀ k₀ pref₀ hPos0 hPre0
      (fun c hcL hEx => hQSlLo c hcL 0 hEx) hNW0
      (fun j hj r hGood hAct hNR =>
        hCovPost j _ (hNS0 j hj) r hGood hAct hNR)).1 k₀.1 le_rfl
    have hBd0 := hBd n hnBd hn RB2 m_micro D₀ k₀.1 hm hR0RB2 hRB2Pos (Nat.le_of_lt_succ k₀.2) (pref₀ (Fin.last k₀.1)) hTrack0
    exact ⟨hInitEq, hInitEq ▸ hPre0, hBd0.1, hBd0.2⟩
  -- Helper: glue end-state equality for `V_pref` on `SeqGridSample`:
  have hEndSt : ∀ (rk : StkResDevWinIdx n M_dir m_micro D₀ q)
      (pref₀ : Fin ((stkResDevWinK0 rk).1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
      (R_rej : ℕ) (A_win : Finset (PaperRefinedCell p.R0))
      (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
      (s : SeqGridSample spec (pref₀ (Fin.last (stkResDevWinK0 rk).1)) R_rej (stkResDevWinK0 rk).1 (rk.1.2.1 - stkResK0 rk.1.1) (N - stkResK0 rk.1.1) A_win L_lo L_mid),
      pathPrefix (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) (stkResDevWinK1 rk) (Fin.last rk.1.2.1) =
        (s.ω_seq ⟨rk.1.2.1 - stkResK0 rk.1.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) (stkResK0 rk.1.1))⟩).st := fun rk pref₀ _ _ _ _ s => by
    unfold pathPrefix gluePrefixSuffix; dsimp only [stkResDevWinK0, stkResDevWinK1]
    simp only [Fin.val_last]
    apply dif_neg
    have := rk.2.2.1; omega
  have hQSl0 : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      0 ≤ paperRefinedCellExitTick n p.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c := fun c hcL hEx => hQSlLo c hcL 0 hEx
  have hCards := card_stkResDevWinIdx_le M_dir D₀ q hn3
  -- (A) `rRaw` tail via `concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef` with `rStop1`:
  have hRawTail : μ.probOf (fun ω => prefixStop rRaw ω ≤ N ∧ prefixStop rRaw ω ≤ prefixStop rStop1 ω) ≤
      C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) := by
    let G_fn : StkResDevWinIdx n M_dir m_micro D₀ q → ℝ := fun rk =>
      stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk rk.1.1 rk.1.2.1
    let ε_m : StkResDevWinIdx n M_dir m_micro D₀ q → ℝ := fun rk => (1 / 16 : ℝ) * G_fn rk
    let dev : StkResDevWinIdx n M_dir m_micro D₀ q → ℝ := fun rk => (1 / 72 : ℝ) * G_fn rk
    have hTolEq : (fun rk => ε_m rk + max (ε_m rk) (ε_m rk) + max 3 ((8 : ℝ) + 1) * dev rk) =
        stkResDevWinTol hn M_dir RB2 hm D₀ q := by
      funext rk; dsimp only [ε_m, dev, G_fn, stkResDevWinTol]
      rw [max_self, show max (3 : ℝ) ((8 : ℝ) + 1) = 9 by norm_num]; ring
    have hRuleEq : ruleFrozenWindowActivePrefRef
        (stkResDevWinK0 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
        (stkResDevWinK1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
        (stkResDevWinK0_lt_k1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
        stkResDevWinRetired
        (fun rk pref => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk rk.1.1 (pref (Fin.last rk.1.2.1)))
        (fun rk pref₀ => stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk rk.1.1 rk.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk).1)))
        (fun rk => ε_m rk + max (ε_m rk) (ε_m rk) + max 3 ((8 : ℝ) + 1) * dev rk) = rRaw := by
      rw [hTolEq]; rfl
    have hT := concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef (N := N) hn p.R0 M_dir RB2
      p.C0 p.uMax p.eta1 rStop1
      (stkResDevWinK0 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
      (stkResDevWinK1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
      (stkResDevWinK0_lt_k1 (n := n) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (q := q))
      stkResDevWinRetired
      (fun rk ω hPosω hRet0 => by
        rcases hRet0 with hR | hEx
        · exact Or.inl (fullThreeBandKernel_placed_mono_fin_of_prob_pos spec ω hPosω (Fin.le_iff_val_le_val.mpr rk.2.2.1.le) hR)
        · exact Or.inr hEx)
      (fun rk pref => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk rk.1.1 (pref (Fin.last rk.1.2.1)))
      (fun rk pref₀ => stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk rk.1.1 rk.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk).1)))
      (N_hi := N_hi) (N_lo := N_lo) (K_loss := 8) (d := d) (lam := lam) (p_coup := p_coup)
      (by dsimp [lam]; have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith only [hd0, hLogGe1])
      (by dsimp [p_coup]; positivity)
      ε_m ε_m ε_m dev
      (fun rk pref₀ hNS1 hNRaw hNotRet0 hPos0 => by
        have hNS0 : ∀ j : Fin (N + 1), (hj : j ≤ stkResDevWinK0 rk) → ¬ rStop j _ := fun j hj h => hNS1 j hj (Or.inl h)
        have hNW0 : ∀ j : Fin (N + 1), (hj : j ≤ stkResDevWinK0 rk) → ¬ ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q j _ := fun j hj h => by
          rcases h with hA | hB
          · exact hNRaw j hj (by simp only [Nat.cast_ofNat]; rw [hRuleEq]; exact hA)
          · exact hNS1 j hj (Or.inr hB)
        rcases hExtract0 (stkResDevWinK0 rk) pref₀ hPos0 hNS0 hNW0 with ⟨_, _, hStk1_0, hStk0⟩
        let r := rk.1.1; let k₀ := stkResK0 r; let k := rk.1.2.1
        let k_act := stkResKAct (N := N) q r
        let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
        let st₀ := pref₀ (Fin.last k₀)
        have hCtr := hCe n hnCe hn D₀ r rk.2.1 k rk.2.2.1 rk.2.2.2 st₀ hStk0 hNotRet0
        have hVEq : ∀ st, (∑ _f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, (1 : ℝ)) =
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st := fun st => by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← stkResRawCount_eq_card_validSet]
        by_cases hkLe1 : k ≤ k₁
        · rcases hERaw n hnERaw hn rStop1 hQSlLo
              (fun j pref hNS => hCovGlo j pref (fun h => hNS (Or.inl h)))
              (fun j pref hNS => let hE := hCovExt j pref (fun h => hNS (Or.inl h)); ⟨hE.2.2.2.2.1, hE.2.2.2.2.2⟩)
              rk r (stkResTargetRel_refl r) (fun _ => 1) 1 (stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀) pref₀
              hkLe1 zero_le_one (fun _ _ => ⟨zero_le_one, le_rfl⟩) le_rfl hCtr.1 hCtr.2.1
              hNS1 hPos0 hStk0 hStk1_0 hNotRet0 with
            ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
              ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
              hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL, hSH, hSL⟩
          exact ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
            ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
            hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL,
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSH s hP hSt hNR hNF),
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSL s hP hSt hNR hNF)⟩
        · rcases hLRaw n hnLRaw hn rStop1 hQSlLo
              (fun j pref hNS => hCovGlo j pref (fun h => hNS (Or.inl h)))
              (fun j pref hNS => hCovExt j pref (fun h => hNS (Or.inl h)))
              rk r (stkResTargetRel_refl r) (fun _ => 1) 1 (stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀) pref₀
              (not_le.mp hkLe1) zero_le_one (fun _ _ => ⟨zero_le_one, le_rfl⟩) le_rfl
              (fun hkZ => by
                have hC : stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ = stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k := by
                  unfold stkResRawWinCenter; dsimp only; rw [if_pos hkZ]
                rw [hC, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hEqV : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
                    stkResFullPFac hn M_dir RB2 r k = stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k := by
                  unfold stkResVRef stkResFullPFac; ring
                rw [hEqV, sub_self, abs_zero, zero_mul, zero_mul])
              (fun hkNZ => by
                unfold stkResRawWinCenter; dsimp only; rw [if_neg hkNZ]
                rw [← stkRes_parent_base_partition hn M_dir RB2 hm D₀ p.Mstk r k₀ st₀ (fun _ => 1)]
                congr 1; exact Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← stkResRawCount_eq_card_validSet])
              hNS1 hPos0 hStk0 hStk1_0 hNotRet0 with
            ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
              ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
              hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL, hSH, hSL⟩
          exact ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo,
            L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
            ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
            hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL,
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSH s hP hSt hNR hNF),
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSL s hP hSt hNR hNF)⟩)
    simp only [Nat.cast_ofNat] at hT; rw [hRuleEq] at hT
    exact le_trans hT (le_trans (mul_le_mul_of_nonneg_right hCards.1 (by dsimp [B_kv, p_coup]; positivity)) hEachTail)
  -- (B) `rTV` tail via `concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef` with `rStop2`:
  have hTVTail : μ.probOf (fun ω => prefixStop rTV ω ≤ N ∧ prefixStop rTV ω ≤ prefixStop rStop2 ω) ≤
      C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) := by
    let G_fn : StkResTVWinIdx n M_dir m_micro D₀ q → ℝ := fun rk =>
      stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk rk.1.1.1 rk.1.1.2.1
    let ε_m : StkResTVWinIdx n M_dir m_micro D₀ q → ℝ := fun rk => (1 / 16 : ℝ) * G_fn rk
    let dev : StkResTVWinIdx n M_dir m_micro D₀ q → ℝ := fun rk => (1 / 72 : ℝ) * G_fn rk
    have hTolEq : (fun rk => ε_m rk + max (ε_m rk) (ε_m rk) + max 3 ((8 : ℝ) + 1) * dev rk) =
        (fun rk => stkResDevWinTol hn M_dir RB2 hm D₀ q rk.1) := by
      funext rk; dsimp only [ε_m, dev, G_fn, stkResDevWinTol]
      rw [max_self, show max (3 : ℝ) ((8 : ℝ) + 1) = 9 by norm_num]; ring
    have hRuleEq : ruleFrozenWindowActivePrefRef
        (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0 rk.1)
        (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK1 rk.1)
        (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0_lt_k1 rk.1)
        (fun rk => stkResDevWinRetired rk.1)
        (fun rk pref => stkResTV hn M_dir RB2 hm D₀ p.Mstk rk.1.1.1 rk.1.1.2.1 (pref (Fin.last rk.1.1.2.1)))
        (fun rk pref₀ => stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk rk.1.1.1 rk.1.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk.1).1)))
        (fun rk => ε_m rk + max (ε_m rk) (ε_m rk) + max 3 ((8 : ℝ) + 1) * dev rk) = rTV := by
      rw [hTolEq]; rfl
    have hT := concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef (N := N) hn p.R0 M_dir RB2
      p.C0 p.uMax p.eta1 rStop2
      (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0 rk.1)
      (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK1 rk.1)
      (fun rk : StkResTVWinIdx n M_dir m_micro D₀ q => stkResDevWinK0_lt_k1 rk.1)
      (fun rk => stkResDevWinRetired rk.1)
      (fun rk ω hPosω hRet0 => by
        rcases hRet0 with hR | hEx
        · exact Or.inl (fullThreeBandKernel_placed_mono_fin_of_prob_pos spec ω hPosω (Fin.le_iff_val_le_val.mpr rk.1.2.2.1.le) hR)
        · exact Or.inr hEx)
      (fun rk pref => stkResTV hn M_dir RB2 hm D₀ p.Mstk rk.1.1.1 rk.1.1.2.1 (pref (Fin.last rk.1.1.2.1)))
      (fun rk pref₀ => stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk rk.1.1.1 rk.1.1.2.1 (pref₀ (Fin.last (stkResDevWinK0 rk.1).1)))
      (N_hi := N_hi) (N_lo := N_lo) (K_loss := 8) (d := d) (lam := lam) (p_coup := p_coup)
      (by dsimp [lam]; have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith only [hd0, hLogGe1])
      (by dsimp [p_coup]; positivity)
      ε_m ε_m ε_m dev
      (fun rkTV pref₀ hNS2 hNTV hNotRet0 hPos0 => by
        let rk := rkTV.1; have hLen : 1 ≤ rk.1.1.len.1 := rkTV.2
        have hNS0 : ∀ j : Fin (N + 1), (hj : j ≤ stkResDevWinK0 rk) → ¬ rStop j _ := fun j hj h => hNS2 j hj (Or.inl h)
        have hNW0 : ∀ j : Fin (N + 1), (hj : j ≤ stkResDevWinK0 rk) → ¬ ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q j _ := fun j hj h => by
          rcases h with hA | hB
          · exact hNS2 j hj (Or.inr hA)
          · exact hNTV j hj (by simp only [Nat.cast_ofNat]; rw [hRuleEq]; exact hB)
        rcases hExtract0 (stkResDevWinK0 rk) pref₀ hPos0 hNS0 hNW0 with ⟨_, hPre0Init, hStk1_0, hStk0⟩
        let r := rk.1.1; let r_pre := stkResPrefix r hLen; let k₀ := stkResK0 r; let k := rk.1.2.1
        let k_act := stkResKAct (N := N) q r
        let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
        let st₀ := pref₀ (Fin.last k₀)
        let wt : (Fin (2 * r_pre.pathLen + 1) → Fin n × Fin n) → ℝ := fun f_pre =>
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k
        set W_max : ℝ := 24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k
        have hW0 : 0 ≤ W_max := mul_nonneg (by positivity) (stkResTailPFac_nonneg hn M_dir RB2 r hLen k)
        have hW := stkRes_tailPFac_mul_prefix_vScaleFull_le hn3 hR0RB2 hRB2Pos hm r hLen k
        have hWtB : ∀ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre, 0 ≤ wt f_pre ∧ wt f_pre ≤ W_max := fun f_pre _ =>
          ⟨by dsimp [wt]; rw [stkResVRef_tail1_eq]; exact mul_nonneg (Nat.cast_nonneg _) (stkResTailPFac_nonneg hn M_dir RB2 r hLen k), hW.1 _⟩
        have hCtr := hCe n hnCe hn D₀ r rk.2.1 k rk.2.2.1 rk.2.2.2 st₀ hStk0 hNotRet0
        have hVEq : ∀ st, (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, wt f_pre) =
            stkResTV hn M_dir RB2 hm D₀ p.Mstk r k st := fun st => by unfold stkResTV; rw [dif_pos hLen]
        by_cases hkLe1 : k ≤ k₁
        · rcases hETV n hnETV hn rStop2 hQSlLo
              (fun j pref hNS => hCovGlo j pref (fun h => hNS (Or.inl h)))
              (fun j pref hNS => let hE := hCovExt j pref (fun h => hNS (Or.inl h)); ⟨hE.2.2.2.2.1, hE.2.2.2.2.2⟩)
              rk r_pre (stkResTargetRel_prefix r hLen) wt W_max (stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀) pref₀
              hkLe1 hW0 hWtB (hEtv n hnEtv hn D₀ r hLen rk.2.1 k rk.2.2.1 hkLe1) hCtr.2.2.1 hCtr.2.2.2
              hNS2 hPos0 hStk0 hStk1_0 hNotRet0 with
            ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
              ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
              hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL, hSH, hSL⟩
          exact ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
            ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
            hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL,
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSH s hP hSt hNR hNF),
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSL s hP hSt hNR hNF)⟩
        · rcases hLTV n hnLTV hn rStop2 hQSlLo
              (fun j pref hNS => hCovGlo j pref (fun h => hNS (Or.inl h)))
              (fun j pref hNS => hCovExt j pref (fun h => hNS (Or.inl h)))
              rk r_pre (stkResTargetRel_prefix r hLen) wt W_max (stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀) pref₀
              (not_le.mp hkLe1) hW0 hWtB hW.2
              (fun hkZ => stkRes_tv_k0_zero_badJoin_le hn3 hR0RB2 hRB2Pos hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps
                hPre0Init hQSl0 hMomMicro hMomBdy r rk.2.1 hLen st₀ hNotRet0 hkZ)
              (fun hkNZ => by
                unfold stkResTVWinCenter; dsimp only; rw [if_neg hkNZ, dif_pos hLen]
                rw [← stkRes_parent_base_partition hn M_dir RB2 hm D₀ p.Mstk r_pre k₀ st₀ wt])
              hNS2 hPos0 hStk0 hStk1_0 hNotRet0 with
            ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
              ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
              hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL, hSH, hSL⟩
          exact ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo,
            L_lo, L_mid, p_c, hpc0, hpc1, pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1,
            ρ_min, D_lo, D_hi, H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
            hFail, hwH0, hdH, hwL0, hdL, hE'H0, hE'HL, hE'L0, hE'LL, hPH0, hPHN, hPL0, hPLN, hKvH, hKvL, hMH, hEx, hML, hDL,
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSH s hP hSt hNR hNF),
            (fun s hP hSt hNR hNF => by rw [hEndSt rk pref₀ R_rej A_win L_lo L_mid s, ← hVEq]; exact hSL s hP hSt hNR hNF)⟩)
    simp only [Nat.cast_ofNat] at hT; rw [hRuleEq] at hT
    exact le_trans hT (le_trans (mul_le_mul_of_nonneg_right hCards.2 (by dsimp [B_kv, p_coup]; positivity)) hEachTail)
  unfold stkResDevWinActualTailBound; dsimp only
  linarith [hCrossUnion, hRawTail, hTVTail, show C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) +
    C_win * (1 + 24 * C_N ^ d) / ((n : ℝ) ^ (16 : ℕ)) =
    2 * (C_win * (1 + 24 * C_N ^ d)) / ((n : ℝ) ^ (16 : ℕ)) by ring]

end NoThreeInLine.Closure
