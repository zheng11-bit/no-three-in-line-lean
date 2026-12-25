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
import NoThreeInLine.Closure.ConcreteStkDevTail
import NoThreeInLine.Closure.ConcreteStkDriftPart2

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

/-! ### 2d. Tick-0 Bounds, Pre-Window / Ineligible Vanishing & Strong-Induction `StkTrackAt` + `hInit` -/

/-- Unconditional `StkDepth1BoundAt` at tick `0` (`initFullState`) with constant `24` (ZERO circularity!). -/
lemma stkDepth1BoundAt_init {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro) :
    StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm 24 0
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) := by
  have hn : 0 < n := by omega
  refine ⟨fun v _ reg₁ reg₂ _ _ _ _ => ?_, fun v _ c₁ _ reg₂ _ _ => ?_⟩
  · rw [concreteQSlCell_zero_eq_one hn M_dir RB2, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one, mul_one]
    rw [← mul_assoc]
    exact band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
  · have hEmp : (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)).placed ∩
        paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁ = ∅ := by simp [initFullState]
    rw [hEmp]; unfold band3CollinearPairs
    simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hQ0 : 0 ≤ concreteQSlCell hn M_dir RB2 0 (band3RegionResCell reg₂) := (Real.exp_pos _).le
    positivity

/-- Unconditional `HighSlopeLineResBoundAt` at tick `0` (`initFullState`). -/
lemma highSlopeLineResBoundAt_init {n M_dir RB2 m_micro D₀ : ℕ} (hn : 0 < n) (hm : 0 < m_micro) :
    HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) := by
  intro u v _ _ reg _ _
  rw [concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one]
  have hEq : (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)).openSet ∩ primLinePts u v ∩
      band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg =
      primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg := by
    simp [initFullState]
  rw [hEq]
  have h1 : (0 : ℝ) ≤ ((primLinePts u v ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg).card : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (extMomentOrder n : ℝ) := Nat.cast_nonneg _
  linarith


/-- The calibration for the quotient of the two spatial resolutions also
controls the product. We spend three powers of the coarse resolution. -/
lemma stk_micro_sq_mul_RB2_bound {n m R : ℕ} (hn : 0 < n)
    (hr : certScheduleBaseActual.R0 ≤ R)
    (hR : (R : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hm : (m : ℝ) ^ 2 / (R : ℝ) ≤ 8 * (n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 3))) :
    (m : ℝ) ^ 2 * (R : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr8 : (8 : ℝ) ≤ R :=
    le_trans (by norm_num : (8 : ℝ) ≤ 2 * 10 ^ 12)
      (certScheduleBaseActual_R0_ge.trans (Nat.cast_le.mpr hr))
  have hr0 : (0 : ℝ) < R := by linarith only [hr8]
  have hd : (m : ℝ) ^ 2 / (R : ℝ) ≤ R :=
    hm.trans ((mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 8)
      (Real.rpow_le_one_of_one_le_of_nonpos hn1
        (neg_nonpos.mpr (div_nonneg certScheduleBaseActual.eta1_pos.le (by norm_num))))).trans hr8)
  calc
    _ ≤ ((R : ℝ) * R) * R := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr0).mp hd) hr0.le
    _ = (R : ℝ) ^ 3 := by ring
    _ ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) ^ 3 := pow_le_pow_left₀ hr0.le hR _
    _ = (n : ℝ) ^ (((19 / 100 : ℝ) * certEps0) * (3 : ℕ)) := by rw [Real.rpow_mul_natCast (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)

set_option maxHeartbeats 3500000 in
/-- Pre-window (`k ≤ stkResK0 r`) AND ineligible (`¬ StkResDevEligible r`) bound for `stkResDev`:
    - If `r` has any non-live or Phase-1-inconsistent placed slot, OR `k ≤ stkResK0 r` with
      `0 < stkResK0 r ∨ 1 ≤ s_pl + s_1`: `stkResDev r k (ω k) = 0` IDENTICALLY!
    - If `r` is all-open all-state-0 (`k = 0 = stkResK0 r = stkResKAct q r`): `|stkResDev r 0 (ω 0)| ≤ (1/8) * stkResWCrit q r 0`
      via `stkRes_badJoin_card_le` at `j = 0`! -/
theorem stkResDev_le_k0_or_ineligible_bound
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    ∃ N_pre : ℕ, 100 ≤ N_pre ∧ ∀ n ≥ N_pre, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (D₀ : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
        0 < μ.prob ω →
        PreExtBoundAt hn M_dir RB2 0 (ω 0) →
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          0 ≤ paperRefinedCellExitTick n p.R0 c →
          (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c) →
        ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk), IsGoodStkIdx r →
        ∀ (k : Fin (N + 1)), ¬ stkResRetired r k.1 (ω k) →
          (¬ StkResDevEligible r ∨ k.1 ≤ stkResK0 r) →
          (k.1 ≤ stkResKAct (N := N) q r ∨ ¬ (r.template.nonRootPlacedSlots.card = 0 ∧ r.template.nonRootState1Count = 0)) →
          |stkResDev hn M_dir RB2 hm D₀ p.Mstk r k.1 (ω k)| ≤
            (1 / 8 : ℝ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k.1 := by
  intro p
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set C_join0 : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * 64) + (p.Mstk : ℝ) * 4096) * 1 * ((24 : ℝ) ^ p.Mstk + 1)
  obtain ⟨_, _, N_cal4, _, _, _, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  -- Threshold so `C_join0 * (1 / RB2) ≤ (1 / 8) * L^{-3 Mfac} * n^{-eta1 / 4}` (since `RB2 ≥ (1/2) n^{eta1}`!):
  obtain ⟨N_bj, _, hNbj⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_join0 + 1) (δ := (3 / 4 : ℝ) * p.eta1) (by have := p.eta1_pos; positivity) (2 * q.Mfac + 1)
  refine ⟨max (max 100 N_cal4) N_bj, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec μ D₀ ω hProb hPre0 hQSl0 r hGood k hNotRet hCase hGuard
  have hn100 : 100 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnCal : N_cal4 ≤ n := by omega
  have hnBj : N_bj ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  rcases hCal4 n hnCal hn with
    ⟨hR0RB2, hRB2Pos, hRB2LeR, hRLeN, hmRB2LeN, _, hRB219, hRB2955, hRat, hMomMicro, hMomBdy, _, hnSize, _⟩
  have hMicroRB2Eps := stk_micro_sq_mul_RB2_bound hn hR0RB2 hRB219 hRat
  have hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
    le_trans hRB2955 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by unfold certEps0; norm_num))
  have hWC := stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm (Nat.le_of_lt_succ k.2) r
  have hWC0 : 0 ≤ (1 / 8 : ℝ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r k.1 := mul_nonneg (by norm_num) hWC.1.le
  have hPath := fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb
  have hInitω := hPath.1
  by_cases hkZ : k.1 = 0
  · -- At tick zero the raw count agrees with VRef for every template, even
    -- those with an inconsistent placed slot, since both values vanish there.
    have hInitEq : ∀ s : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk s (initFullState n (PaperBand1LineIdx n p.R0)) =
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk s 0 := by
      intro s
      by_cases hPl : s.template.nonRootPlacedSlots.Nonempty
      · obtain ⟨i,hi⟩ := hPl
        have hRaw := stkRes_eq_zero_of_le_k0 hn M_dir RB2 hm D₀ p.Mstk le_rfl s ⟨i,hi⟩ ω hProb 0 (Nat.zero_le _)
        rw [hInitω] at hRaw
        rw [hRaw]
        have hρ : concreteRhoCell n 0 (band3RegionResCell (s.template.region i)) = 0 := by
          unfold concreteRhoCell unifiedStepCellDensityGen; simp
        unfold stkResVRef
        rw [Finset.prod_eq_zero hi (by rw [hρ, zero_div]), mul_zero, zero_mul]
      · have hv := stkRes_eq_vRef_of_le_k0 hn M_dir RB2 hm D₀ p.Mstk le_rfl s
          (fun i hi => (hPl ⟨i,hi⟩).elim) ω hProb 0 (Nat.zero_le _)
        rw [hInitω] at hv
        exact hv
    have hkEq0 : k = 0 := Fin.ext hkZ
    rw [hkEq0, hInitω]
    change |stkResDev hn M_dir RB2 hm D₀ p.Mstk r 0 (initFullState n (PaperBand1LineIdx n p.R0))| ≤
      (1 / 8 : ℝ) * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r 0
    have hWCz := stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm (Nat.zero_le _) r
    by_cases hLen : 1 ≤ r.len.1
    · have hInv0 : StateInvariant 0 (initFullState n (PaperBand1LineIdx n p.R0)).toProcessState := by
        have hi : StateInvariant 0 (ω 0).toProcessState := hPath.2.2 0 (Nat.zero_le _)
        rwa [hInitω] at hi
      have hDisj0 : Disjoint (initFullState n (PaperBand1LineIdx n p.R0)).openSet (initFullState n (PaperBand1LineIdx n p.R0)).placed := by
        simp [initFullState]
      have hPreBd0 : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) (initFullState n (PaperBand1LineIdx n p.R0)) ≤
          1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) 0 := by
        rw [one_mul]
        by_cases hPl : (stkResPrefix r hLen).template.nonRootPlacedSlots.Nonempty
        · have hRaw := stkRes_eq_zero_of_le_k0 hn M_dir RB2 hm D₀ p.Mstk le_rfl (stkResPrefix r hLen)
            hPl ω hProb 0 (Nat.zero_le _)
          rw [hInitω] at hRaw
          rw [hRaw]
          exact stkResVScale_nonneg _ _ _ _ _ _ _ _
        have hPl_preE := Finset.not_nonempty_iff_eq_empty.mp hPl
        unfold stkResRawCount stkResVScale
        rw [hPl_preE, Finset.prod_empty, mul_one]
        have hQ1 : (∏ i ∈ (stkResPrefix r hLen).template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 0 (band3RegionResCell ((stkResPrefix r hLen).template.region i))) = 1 :=
          Finset.prod_eq_one fun _ _ => concreteQSlCell_zero_eq_one hn M_dir RB2 _
        rw [hQ1, mul_one]
        have hSumLe : (∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen),
              if IsStkStateValidRes (stkResPrefix r hLen).template (initFullState n (PaperBand1LineIdx n p.R0)) f then (1 : ℝ) else 0) ≤
            ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen)).card : ℝ) := by
          calc _ ≤ ∑ _f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hSumLe.trans (le_add_of_nonneg_right (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen)))
      have hBJ := stkRes_badJoin_card_le hn3 hR0RB2 hRB2Pos hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps
        (Nat.zero_le _) (by norm_num : (0 : ℝ) ≤ 24) zero_le_one hInv0 hDisj0
        (highSlopeLineResBoundAt_init hn hm) (stkDepth1BoundAt_init hn3 hRB2Pos hm) (hInitω ▸ hPre0)
        hQSl0 hMomMicro hMomBdy r hLen hGood (by simpa [hkEq0, hInitω] using hNotRet) hPreBd0
      have hDevEqNeg : -stkResDev hn M_dir RB2 hm D₀ p.Mstk r 0 (initFullState n (PaperBand1LineIdx n p.R0)) =
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) (initFullState n (PaperBand1LineIdx n p.R0)),
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1)))))
              (initFullState n (PaperBand1LineIdx n p.R0))) -
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (initFullState n (PaperBand1LineIdx n p.R0)) := by
        unfold stkResDev stkResTV; rw [dif_pos hLen]
        have hEq : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) (initFullState n (PaperBand1LineIdx n p.R0)),
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1)))))
                (initFullState n (PaperBand1LineIdx n p.R0))) =
            ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r hLen) (initFullState n (PaperBand1LineIdx n p.R0)),
              stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1))))) 0 :=
          Finset.sum_congr rfl fun f_pre _ => hInitEq _
        rw [hEq]; ring
      have hAbsLe : |stkResDev hn M_dir RB2 hm D₀ p.Mstk r 0 (initFullState n (PaperBand1LineIdx n p.R0))| ≤
          C_join0 * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r 0 := by
        rw [← abs_neg, hDevEqNeg, abs_of_nonneg hBJ.1]
        have hb := hBJ.2
        rw [max_eq_left (by norm_num : (24 : ℝ) ≤ 64)] at hb
        exact hb
      have hVS := stkResVScale_le_wCrit_mul (RB2 := RB2) q hn3 hM hDiv80k hMSize hnSize hm (Nat.zero_le _) r
      have hR1 : (1 : ℝ) ≤ RB2 := by exact_mod_cast hRB2Pos
      have hRp : (0 : ℝ) < RB2 := lt_of_lt_of_le zero_lt_one hR1
      have hRB2Ge : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
        have hF : (n : ℝ) ^ p.eta1 < (RB2 : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith only [hF, hR1]
      have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
      have hC0 : 0 ≤ C_join0 := by dsimp [C_join0]; positivity
      have hB := hNbj n hnBj
      have hLPow : (egloL n) ^ (3 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) := by
        calc (egloL n) ^ (3 * q.Mfac) ≤ (egloL n) ^ (4 * q.Mfac + 2) := pow_le_pow_right₀ hLGe1 (by omega)
          _ = ((egloL n) ^ 2) ^ (2 * q.Mfac + 1) := by rw [← pow_mul]; congr 1; ring
          _ = (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
      have h1 : 16 * C_join0 * (egloL n) ^ (3 * q.Mfac) ≤ (n : ℝ) ^ ((3 / 4 : ℝ) * p.eta1) :=
        le_trans (mul_le_mul (by linarith : 16 * C_join0 ≤ 16 * C_join0 + 1) hLPow (by positivity) (by dsimp [C_join0]; positivity)) hB
      have hScaled := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
      rw [← Real.rpow_add hnPos, show (3 / 4 : ℝ) * p.eta1 + p.eta1 / 4 = p.eta1 by ring] at hScaled
      have hFactor : C_join0 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ (p.eta1 / 4) * (egloL n) ^ (3 * q.Mfac)) ≤ 1 / 8 := by
        rw [show C_join0 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ (p.eta1 / 4) * (egloL n) ^ (3 * q.Mfac)) =
          (C_join0 * (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) / RB2 by ring, div_le_iff₀ hRp]
        linarith only [hScaled, hRB2Ge]
      refine hAbsLe.trans ((mul_le_mul_of_nonneg_left hVS (mul_nonneg hC0 (by positivity))).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hFactor hWCz.1.le
    · rw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r (by omega), hInitEq, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) hWCz.1.le
  -- Positive ticks with a placed slot that cannot be occupied.
  by_cases hPlGood : ∀ i ∈ r.template.nonRootPlacedSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      ∀ j₁ : Fin 10000, (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150
  · have hNotZero : ¬ (r.template.nonRootPlacedSlots.card = 0 ∧ r.template.nonRootState1Count = 0) := by
      intro hZero
      have he := Finset.card_eq_zero.mp hZero.1
      have hz : stkResK0 r = 0 := by unfold stkResK0; rw [he]; simp
      have ha : stkResKAct (N := N) q r = 0 := by unfold stkResKAct; rw [if_pos ⟨hz,hZero⟩]
      exact hkZ (Nat.eq_zero_of_le_zero ((hGuard.resolve_right (fun nh => nh hZero)).trans ha.le))
    have hElig : StkResDevEligible r := ⟨hGood, by omega, hPlGood⟩
    have hkLe0 : k.1 ≤ stkResK0 r := hCase.resolve_left (fun h => h hElig)
    have hPl : r.template.nonRootPlacedSlots.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      unfold stkResK0 at hkLe0
      rw [hEmp, Finset.sup_empty] at hkLe0
      exact hkZ (Nat.eq_zero_of_le_zero hkLe0)
    obtain ⟨i₀, hi0, heq⟩ := Finset.exists_mem_eq_sup _ hPl
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
    have hEnt : k.1 ≤ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i₀)) :=
      hkLe0.trans heq.le
    have hRho0 := concreteRhoCell_eq_zero_of_le_entryTick (Nat.le_of_lt_succ k.2) (hPlGood i₀ hi0).2 hEnt
    have hDev : stkResDev hn M_dir RB2 hm D₀ p.Mstk r k.1 (ω k) = 0 := by
      apply stkResDev_vanish_of_placed hn hm r hi0
      intro s i hi he
      have hkLe : k.1 ≤ stkResK0 s := by
        unfold stkResK0
        refine le_trans ?_ (Finset.le_sup (f := fun u =>
          paperRefinedCellEntryTick n p.R0 (band3RegionResCell (s.template.region u))) hi)
        rw [he]; exact hEnt
      refine ⟨stkRes_eq_zero_of_le_k0 hn M_dir RB2 hm D₀ p.Mstk le_rfl s ⟨i,hi⟩ ω hProb k hkLe, ?_⟩
      unfold stkResVRef
      rw [Finset.prod_eq_zero hi (by rw [he,hRho0,zero_div]), mul_zero, zero_mul]
    rw [hDev, abs_zero]; exact hWC0
  · rw [not_forall] at hPlGood
    obtain ⟨i₀, hi⟩ := hPlGood
    obtain ⟨hi0,hBad⟩ := not_imp.mp hi
    have hDev : stkResDev hn M_dir RB2 hm D₀ p.Mstk r k.1 (ω k) = 0 := by
      by_cases hl : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i₀))
      · apply stkResDev_vanish_of_placed hn hm r hi0
        intro s i hi' he
        exact stkRes_eq_zero_of_not_phase1Consistent hn M_dir RB2 hm D₀ p.Mstk s i
          (Finset.mem_filter.mp hi').2 (by rw [he]; exact fun hc => hBad ⟨hl,hc⟩) (ω k) k.1
      · exact stkResDev_eq_zero_of_nonlive_placed hn hm r hi0 hl ω hProb k
    rw [hDev, abs_zero]; exact hWC0

end NoThreeInLine.Closure
