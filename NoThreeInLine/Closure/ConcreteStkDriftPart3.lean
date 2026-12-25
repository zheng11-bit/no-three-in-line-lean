import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics
import NoThreeInLine.Closure.ConcreteStkDriftOuterSimple
import NoThreeInLine.Closure.ConcreteStkDriftOuterResidue
import NoThreeInLine.Closure.ConcreteStkDriftOuterSmooth
import NoThreeInLine.Closure.ConcreteStkDriftOuterSuffix
import NoThreeInLine.Closure.ConcreteStkDriftOuterEdge
import NoThreeInLine.Closure.ConcreteStkDriftOuterGlue
import NoThreeInLine.Closure.ConcreteStkDriftOuterFactors
import NoThreeInLine.Closure.ConcreteStkDriftOuterPieces

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 64000000 in
/-- **OUTER-LEAF SINGLE-SLOT LEMMA 6.6 BAND-3 RESIDUAL BOUND (`stkRes_lastSlot_b3Res_outer_le`)**:
    For maximal-depth `r.len.1 + 1 = p.Mstk` (`IsGoodStkIdx r`, `¬ stkResRetired r j st`), combines:
    - Piece A: `stkRes_outer_badGlue_weighted_le` (depth-1 / Tier-0 gluing error, saving `1 / RB2`);
    - Piece B: two-sided `ConTrackAt ... (p.Mstk - 1) ... true` (saving `e(j)^{1/100} * tauMax(4n²) * ln n`);
    - Piece C: `conResGeo_tier0_smooth_of_arithP18` at `ε_arith ≤ stkOuterEpsArithMax q M_dir` (exact `c₀` margin);
    - Piece D: `stkRes_microCell_resClass_b3Res_sum_le` (residue-class Fourier + `E_glo`, saving `1 / m + e(j)^{1/5}`);
    yielding `|∑ f ∈ Valid(r, st), Δ_B3(f lastSlot)| ≤ (1 / 32) * p.c0 * (ln n / n) * stkResBarrierExact q r j`! -/
theorem stkRes_lastSlot_b3Res_outer_le
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {D₀ N_arith : ℕ} (hD₀ : 0 < D₀)
    {ε_arith C_stk1 C_stk_all : ℝ}
    (hε0 : 0 ≤ ε_arith) (hεLe : ε_arith ≤ stkOuterEpsArithMax q M_dir)
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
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
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)) :
    let p := certScheduleBaseActual
    ∃ N_outer : ℕ, 100 ≤ N_outer ∧ ∀ n ≥ N_outer, ∀ (hn : 0 < n) (RB2 R_bdy m_micro j : ℕ)
      (hRB2Eq : RB2 = Nat.floor ((n : ℝ) ^ p.eta1))
      (hR0RB2 : p.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
      (hm : 0 < m_micro) (hmEq : m_micro = egloMicroGridM p n)
      (hmLeN : m_micro ≤ n) (hmRB2LeN : m_micro * RB2 ≤ n)
      (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ))
      (hScaleRatio : egloScaleB n m_micro ≤ 2 * (((n / m_micro) ^ 2 : ℕ) : ℝ))
      (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
      (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
      (hj : j < Nat.floor (certMass * (n : ℝ)))
      (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt hn p.R0 M_dir u ∈ paperRefinedCellFinset p.R0 M_dir)
      (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
        (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
        0 < polyArea p.R0 M_dir c ∧
        |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
          certAreaErrConst M_dir / (n : ℝ))
      (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
        let nonEmptySq := (Finset.univ : Finset (Fin m_micro × Fin m_micro)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
        (nonEmptySq.card : ℝ) * egloScaleB n m_micro ≤ 3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))
      (hQSlLo : ∀ t ≤ Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
        paperRefinedCellIsLive p.R0 c → t ≤ paperRefinedCellExitTick n p.R0 c →
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 t c)
      (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
      (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
      (pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := pref (Fin.last j)
      FullBand1Invariant spec st →
      StateInvariant j st.toProcessState →
      Disjoint st.openSet st.placed →
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2))) →
      (∀ t : Fin (j + 1), ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n) ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩ (restrictPref pref (Nat.le_of_lt_succ t.2))) →
      ¬ ruleGloEgloS p hn M_dir RB2 (egloCS p q n) ⟨j, Nat.lt_succ_of_le hj.le⟩ pref →
      ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) ⟨j, Nat.lt_succ_of_le hj.le⟩ pref →
      HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j st →
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j st →
      PreExtBoundAt hn M_dir RB2 j st →
      StkTrackAt q hn M_dir RB2 m_micro D₀ hm j st →
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true j st →
      ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) (hMax : r.len.1 + 1 = p.Mstk),
        IsGoodStkIdx r → ¬ stkResRetired r j st →
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDepth1Prefix r) st ≤
          C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResDepth1Prefix r) j →
        |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          (band3DelProb spec j st (f (Fin.last (2 * r.pathLen))) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (Fin.last (2 * r.pathLen))) *
              (Real.log (n : ℝ) / (n : ℝ)))| ≤
          (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
            stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p
  have hMstkGe : 186 ≤ p.Mstk := by have := p.Maux_ge_60; have : p.Mstk = 3 * p.Maux + 6 := rfl; omega
  set L : ℕ := p.Mstk - 1
  have hL19 : 19 ≤ L := by omega
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  set c_beta : ℝ := (0.225 * certEpsDir) ^ D
  have hcBetaPos : 0 < c_beta := pow_pos (by unfold certEpsDir; norm_num) D
  have h2D0 : (0 : ℝ) ≤ (2 : ℝ) ^ D := pow_nonneg (by norm_num) D
  set C_B3 : ℝ := (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25 + 2
  have hCB3Pos : 0 < C_B3 := by dsimp only [C_B3]; have : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1; positivity
  set C_w : ℝ := max 64 C_stk1
  have hCwPos : 0 < C_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Collect uniform `O(1)` `StripPoly` path constant `C_sp` across ALL `r ∈ {8..18}`:
  obtain ⟨C8, N8, hC8, _, hB8⟩ := stripPolyPathCount_O1_upper_bound (r := 8) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C9, N9, hC9, _, hB9⟩ := stripPolyPathCount_O1_upper_bound (r := 9) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C10, N10, hC10, _, hB10⟩ := stripPolyPathCount_O1_upper_bound (r := 10) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C11, N11, hC11, _, hB11⟩ := stripPolyPathCount_O1_upper_bound (r := 11) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C12, N12, hC12, _, hB12⟩ := stripPolyPathCount_O1_upper_bound (r := 12) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C13, N13, hC13, _, hB13⟩ := stripPolyPathCount_O1_upper_bound (r := 13) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C14, N14, hC14, _, hB14⟩ := stripPolyPathCount_O1_upper_bound (r := 14) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C15, N15, hC15, _, hB15⟩ := stripPolyPathCount_O1_upper_bound (r := 15) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C16, N16, hC16, _, hB16⟩ := stripPolyPathCount_O1_upper_bound (r := 16) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C17, N17, hC17, _, hB17⟩ := stripPolyPathCount_O1_upper_bound (r := 17) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  obtain ⟨C18, N18, hC18, _, hB18⟩ := stripPolyPathCount_O1_upper_bound (r := 18) (by omega) p.eta1_pos p.eta1_lt_one_div_seven
  set C_sp : ℝ := max (max (max C8 C9) (max C10 C11)) (max (max (max C12 C13) (max C14 C15)) (max (max C16 C17) C18))
  have hCspPos : 0 < C_sp := lt_of_lt_of_le hC8 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  set N_sp : ℕ := max (max (max N8 N9) (max N10 N11)) (max (max (max N12 N13) (max N14 N15)) (max (max N16 N17) N18))
  -- Pointwise Band-3 residual threshold + divisor bound threshold:
  obtain ⟨N_b3, _, hB3Thm⟩ := band3DelProb_pt_err_of_stkTrackAt q hQD hM hDiv80k hMSize
  obtain ⟨N_tau, _, hTauAll⟩ := exists_N_tauMax_le_rpow (δ := p.eta1 / 6400) (by have := p.eta1_pos; positivity)
  obtain ⟨N_ne, _, hPosAreaNEAll⟩ := exists_N_pos_area_cell_nonempty p.R0 M_dir hM
  -- Explicit `n`-independent base constants for the 4 pieces (`egloCQ = C_q_base * L^50`, `egloCS = C_q_base * L^40`):
  set C_q_base : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hCqBasePos : 0 < C_q_base := by
    dsimp [C_q_base]; exact_mod_cast Nat.ceil_pos.mpr (by have := q.Cstate_pos; have := p.c0_pos; positivity)
  set C_amp : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * (q.Bstk : ℝ) ^ L
  have hCampPos : 0 < C_amp := by
    have := conBeta0Inv_pos; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity
  set C_glueA : ℝ := C_stk_all * ((p.Mstk : ℝ) * (3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2))
  set C_glueC : ℝ :=
    2 * ((2 * L : ℝ) * 3 * ((D : ℝ) + 1) * C_sp * (24 : ℝ) ^ (L - 19) +
      (2 * L : ℝ) * 35 * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18) +
      (L : ℝ) * 18 * (9 * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18)) +
    6 * C_sp * (24 : ℝ) ^ (L - 19)
  set C_geo1 : ℝ := C_sp * (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L + 1
  set K_bdy : ℕ := 35 + 2 * D * (4 * max 1 p.R0 + 1)
  set C_F0_base : ℝ := 3 * (K_ref : ℝ) ^ 2 * (640000 / c_beta) * C_q_base +
    3 * (K_ref : ℝ) * (640000 / c_beta) * 2 +
    3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * C_q_base) +
    3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120 * C_q_base ^ 2) +
    3 * (((C_q_base / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ))) +
    10 * certAlphaDiscDerivMax
  set C_osc : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) * 600
  have hC0Pos : 0 < p.c0 := p.c0_pos
  -- Asymptotic thresholds crushing EVERY polynomial-decay error term!
  have hEv1 : ∀ᶠ n : ℕ in Filter.atTop,
      (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 ∧
      3 * egloCQ p q n * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) ≤ (1 / 2 : ℝ) * c_beta ∧
      2 ≤ (n : ℝ) ^ p.eta1 ∧
      certAreaErrConst M_dir / (n : ℝ) ≤ 1 / 2 ∧
      (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) ∧
      2 * C_amp * (n : ℝ) ^ (-(99 / 800 : ℝ) * p.eta1) ≤ 1 := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 := by
      have hEv := (isLittleO_egloL_pow_rpow_neg (15) (p.eta1 / 8) (by have := p.eta1_pos; positivity)).bound
        (show 0 < (1 : ℝ) / ((q.Bstk : ℝ) ^ L + 1) by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
      filter_upwards [hEv, Filter.eventually_ge_atTop 3] with n hnB hn3
      have hL0 : 0 ≤ (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8)) := by have := egloL_pos (by omega : 2 ≤ n); positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hL0, norm_one, mul_one] at hnB
      have hB0 : (0 : ℝ) < (q.Bstk : ℝ) ^ L + 1 := by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity
      calc (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8))
          = (q.Bstk : ℝ) ^ L * ((egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8))) := by ring
        _ ≤ ((q.Bstk : ℝ) ^ L + 1) * (1 / ((q.Bstk : ℝ) ^ L + 1)) := mul_le_mul (by linarith) hnB hL0 hB0.le
        _ = 1 := mul_one_div_cancel hB0.ne'
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, 3 * egloCQ p q n * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) ≤ (1 / 2 : ℝ) * c_beta := by
      have hEv := (isLittleO_egloL_pow_rpow_neg 50 ((6 / 5 : ℝ) * (p.eta1 / 8)) (by have := p.eta1_pos; positivity)).bound
        (show 0 < ((1 / 2 : ℝ) * c_beta) / (3 * C_q_base) by positivity)
      filter_upwards [hEv, Filter.eventually_ge_atTop 3] with n hnB hn3
      have hL0 : 0 ≤ (egloL n) ^ 50 * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) := by have := egloL_pos (by omega : 2 ≤ n); positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hL0, norm_one, mul_one] at hnB
      have hEq : 3 * egloCQ p q n * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) =
          (3 * C_q_base) * ((egloL n) ^ 50 * (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8)))) := by
        dsimp [C_q_base]; unfold egloCQ egloCS egloCR; ring
      rw [hEq]
      calc _ ≤ (3 * C_q_base) * (((1 / 2 : ℝ) * c_beta) / (3 * C_q_base)) := mul_le_mul_of_nonneg_left hnB (by positivity)
        _ = (1 / 2 : ℝ) * c_beta := by field_simp [hCqBasePos.ne']
    have h3 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ p.eta1 :=
      ((tendsto_rpow_atTop p.eta1_pos).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 2)
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, certAreaErrConst M_dir / (n : ℝ) ≤ 1 / 2 := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * certAreaErrConst M_dir) + 1)] with n hn
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hnPos]; have := le_trans (Nat.le_ceil (2 * certAreaErrConst M_dir)) (by exact_mod_cast (by omega : Nat.ceil (2 * certAreaErrConst M_dir) ≤ n) : (Nat.ceil (2 * certAreaErrConst M_dir) : ℝ) ≤ n); linarith
    have h5 : ∀ᶠ n : ℕ in Filter.atTop, (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
      have hEps : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1)] with n hn
      have := (div_le_iff₀ hEps).mp (le_trans (Nat.le_ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir))) (by exact_mod_cast (by omega : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n) : (Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) : ℝ) ≤ (n : ℝ)))
      linarith
    have h6 : ∀ᶠ n : ℕ in Filter.atTop, 2 * C_amp * (n : ℝ) ^ (-(99 / 800 : ℝ) * p.eta1) ≤ 1 := by
      have hEv := (isLittleO_const_rpow_atTop_of_neg (C := 2 * C_amp) (δ := -(99 / 800 : ℝ) * p.eta1) (by linarith only [p.eta1_pos])).bound zero_lt_one
      filter_upwards [(tendsto_natCast_atTop_atTop.eventually hEv), Filter.eventually_ge_atTop 3] with n hnB hn3
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_one, mul_one] at hnB; exact hnB
    filter_upwards [h1, h2, h3, h4, h5, h6] with n a b c d e f using ⟨a, b, c, d, e, f⟩
  -- Crush Piece A (`n^{-3 η₁ / 4}`), Piece B (`n^{-η₁ / 1600}` & `n^{-η₁ / 8}`), Piece C remainders (`n^{-η₁ / 40}`), Piece D (`n^{-η₁ / 12}`):
  set M_poly : ℕ := 3 * q.Mfac + 35
  set C_crush_base : ℝ :=
    (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1) * 16 +
    (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * C_q_base) + 1) * 16 +
    (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * C_q_base) + 1) * 16 +
    (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0_base + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) + 1) * 16
  have hCcrushBasePos : 0 < C_crush_base := by
    have : 0 ≤ C_glueA := by dsimp [C_glueA]; positivity
    have : 0 ≤ C_glueC := by dsimp [C_glueC]; positivity
    have : 0 ≤ C_geo1 := by dsimp [C_geo1]; positivity
    have : 0 ≤ C_F0_base := by dsimp [C_F0_base]; unfold certAlphaDiscDerivMax; positivity
    have : 0 ≤ C_osc := by dsimp [C_osc]; positivity
    have : (0 : ℝ) ≤ (q.Bstk : ℝ) ^ L := pow_nonneg (Nat.cast_nonneg _) L
    dsimp only [C_crush_base]; unfold certAlphaDiscDerivMax certAreaErrConst; positivity
  have hEvCrush : ∀ᶠ n : ℕ in Filter.atTop,
      C_crush_base * (egloL n) ^ (M_poly + 100) * (n : ℝ) ^ (-(p.eta1 / 1600)) ≤ (1 / 256 : ℝ) * p.c0 := by
    have hEv := (isLittleO_egloL_pow_rpow_neg (M_poly + 100) (p.eta1 / 1600) (by have := p.eta1_pos; positivity)).bound
      (show 0 < ((1 / 256 : ℝ) * p.c0) / C_crush_base by positivity)
    filter_upwards [hEv, Filter.eventually_ge_atTop 3] with n hnB hn3
    have hL0 : 0 ≤ (egloL n) ^ (M_poly + 100) * (n : ℝ) ^ (-(p.eta1 / 1600)) := by have := egloL_pos (by omega : 2 ≤ n); positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hL0, norm_one, mul_one] at hnB
    calc C_crush_base * (egloL n) ^ (M_poly + 100) * (n : ℝ) ^ (-(p.eta1 / 1600))
        = C_crush_base * ((egloL n) ^ (M_poly + 100) * (n : ℝ) ^ (-(p.eta1 / 1600))) := by ring
      _ ≤ C_crush_base * (((1 / 256 : ℝ) * p.c0) / C_crush_base) := mul_le_mul_of_nonneg_left hnB hCcrushBasePos.le
      _ = (1 / 256 : ℝ) * p.c0 := mul_div_cancel₀ _ hCcrushBasePos.ne'
  obtain ⟨N_ev1, hNev1⟩ := Filter.eventually_atTop.mp hEv1
  obtain ⟨N_ev2, hNev2⟩ := Filter.eventually_atTop.mp hEvCrush
  have hNMaxPos : 100 ≤ max (max (max (max 100 N_arith) (max N_sp N_b3)) (max (max N_tau N_ev1) N_ev2)) N_ne :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨max (max (max (max 100 N_arith) (max N_sp N_b3)) (max (max N_tau N_ev1) N_ev2)) N_ne, hNMaxPos,
    fun n hnGe hn => ?_⟩
  have hnNe : N_ne ≤ n := le_trans (le_max_right _ _) hnGe
  have hnL0 : max (max (max 100 N_arith) (max N_sp N_b3)) (max (max N_tau N_ev1) N_ev2) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnL1 : max (max 100 N_arith) (max N_sp N_b3) ≤ n := le_trans (le_max_left _ _) hnL0
  have hnR1 : max (max N_tau N_ev1) N_ev2 ≤ n := le_trans (le_max_right _ _) hnL0
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL1)
  have hn3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ 100) hn100
  have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 3) hn3
  have hnArith : N_arith ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL1)
  have hnSp : N_sp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL1)
  have hnB3 : N_b3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL1)
  have hnTau : N_tau ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR1)
  have hnEv1 : N_ev1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR1)
  have hnEv2 : N_ev2 ≤ n := le_trans (le_max_right _ _) hnR1
  intro RB2 R_bdy m_micro j hRB2Eq hR0RB2 hRB2 hRB2LeR hRLeN hm hmEq
  subst hmEq
  let m_micro : ℕ := egloMicroGridM p n
  have hmEq : m_micro = egloMicroGridM p n := rfl
  intro hmLeN hmRB2LeN hRB2Ratio hScaleRatio hMicroRB2Eps hRB2Eps hj
    hCover hAreaAcc hScaleSum hQSlLo hMomMicro hMomBdy pref spec st hInv1 hInvSt hDisj hNotQAll hNotQHatAll hNotS hNotSHat hHS hStk1 hPreExt hStkTrack hConTrack
    r hMax hGood hNotRet hD1Bd
  have hLenL : r.len.1 = L := Nat.eq_sub_of_add_eq hMax
  have h1All := hNev1 n hnEv1
  have hCrushBase := hNev2 n hnEv2
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) hn3)
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  set c_Q : ℝ := egloCQ p q n
  set c_S : ℝ := egloCS p q n
  have hcQ0 : 0 ≤ c_Q := (egloCQ_pos p q hn2).le
  have hcS0 : 0 ≤ c_S := (egloCS_pos p q hn2).le
  have hL100 : (1 : ℝ) ≤ (egloL n) ^ 100 := one_le_pow₀ hLGe1
  have hL50 : (egloL n) ^ 50 ≤ (egloL n) ^ 100 := pow_le_pow_right₀ hLGe1 (by norm_num)
  have hL40 : (egloL n) ^ 40 ≤ (egloL n) ^ 100 := pow_le_pow_right₀ hLGe1 (by norm_num)
  have hcQLe : c_Q ≤ C_q_base * (egloL n) ^ 100 := by
    have hEq : c_Q = C_q_base * (egloL n) ^ 50 := by dsimp [c_Q, C_q_base]; unfold egloCQ egloCS egloCR; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_left hL50 hCqBasePos.le
  have hcSLe : c_S ≤ C_q_base * (egloL n) ^ 100 := by
    have hEq : c_S = C_q_base * (egloL n) ^ 40 := by dsimp [c_S, C_q_base]; unfold egloCS egloCR; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_left hL40 hCqBasePos.le
  have hcQSqLe : c_Q ^ 2 ≤ C_q_base ^ 2 * (egloL n) ^ 100 := by
    have hEq : c_Q = C_q_base * (egloL n) ^ 50 := by dsimp [c_Q, C_q_base]; unfold egloCQ egloCS egloCR; ring
    rw [hEq, mul_pow, ← pow_mul]
  set C_F0 : ℝ := 3 * (K_ref : ℝ) ^ 2 * (640000 / c_beta) * c_S +
    3 * (K_ref : ℝ) * (640000 / c_beta) * 2 +
    3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) +
    3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) +
    3 * (((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ))) +
    10 * certAlphaDiscDerivMax
  set C_crush : ℝ :=
    (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1) * 16 +
    (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 +
    (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 +
    (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) + 1) * 16
  have hBstkLPos : (0 : ℝ) < (q.Bstk : ℝ) ^ L := pow_pos (by exact_mod_cast q.Bstk_pos) L
  have hCglueA0 : 0 ≤ C_glueA := by dsimp only [C_glueA]; positivity
  have hCglueC0 : 0 ≤ C_glueC := by dsimp only [C_glueC]; positivity
  have hCgeo1_0 : 0 ≤ C_geo1 := by dsimp only [C_geo1]; positivity
  have hCF0_0 : 0 ≤ C_F0 := by dsimp only [C_F0]; unfold certAlphaDiscDerivMax; positivity
  have hCosc0 : 0 ≤ C_osc := by dsimp only [C_osc]; positivity
  have hT1_0 : 0 ≤ (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1) * 16 := by positivity
  have hT2_0 : 0 ≤ (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 := by positivity
  have hT3_0 : 0 ≤ (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 := by positivity
  have hT4_0 : 0 ≤ (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) + 1) * 16 := by
    unfold certAreaErrConst certAlphaDiscDerivMax; positivity
  have hT1LeCrush : (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1) * 16 ≤ C_crush := by dsimp only [C_crush]; linarith
  have hT2LeCrush : (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 ≤ C_crush := by dsimp only [C_crush]; linarith
  have hT3LeCrush : (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) * (1 + 3 * c_Q) + 1) * 16 ≤ C_crush := by dsimp only [C_crush]; linarith
  have hT4LeCrush : (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) * (C_F0 + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) + 1) * 16 ≤ C_crush := by dsimp only [C_crush]; linarith
  have hCcrushPos : 0 < C_crush := lt_of_lt_of_le (by positivity) hT1LeCrush
  have hCrushLeBase : C_crush ≤ C_crush_base * (egloL n) ^ 100 := by
    have hF0Le : C_F0 ≤ C_F0_base * (egloL n) ^ 100 := by
      dsimp only [C_F0, C_F0_base]
      have h1 := mul_le_mul_of_nonneg_left hcSLe (show 0 ≤ 3 * (K_ref : ℝ) ^ 2 * (640000 / c_beta) by positivity)
      have h2 := le_mul_of_one_le_right (show 0 ≤ 3 * (K_ref : ℝ) * (640000 / c_beta) * 2 by positivity) hL100
      have h3 := mul_le_mul_of_nonneg_left hcQLe (show 0 ≤ 3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72)) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hcQSqLe (show 0 ≤ 3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120) by positivity)
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcQLe hcBetaPos.le) (by positivity : (0 : ℝ) ≤ (6 / 5 : ℝ) * p.c0))
        (show 0 ≤ (640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ)) by positivity)) (by norm_num : (0 : ℝ) ≤ 3)
      have h6 := le_mul_of_one_le_right (show 0 ≤ 10 * certAlphaDiscDerivMax by unfold certAlphaDiscDerivMax; positivity) hL100
      have hF0Ring : (3 * (K_ref : ℝ) ^ 2 * (640000 / c_beta) * C_q_base +
          3 * (K_ref : ℝ) * (640000 / c_beta) * 2 +
          3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * C_q_base) +
          3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120 * C_q_base ^ 2) +
          3 * (((C_q_base / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ))) +
          10 * certAlphaDiscDerivMax) * (egloL n) ^ 100 =
          3 * (K_ref : ℝ) ^ 2 * (640000 / c_beta) * (C_q_base * (egloL n) ^ 100) +
          3 * (K_ref : ℝ) * (640000 / c_beta) * 2 * (egloL n) ^ 100 +
          3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72)) * (C_q_base * (egloL n) ^ 100) +
          3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120) * (C_q_base ^ 2 * (egloL n) ^ 100) +
          3 * (C_q_base * (egloL n) ^ 100 / c_beta / ((6 / 5 : ℝ) * p.c0) * ((640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ)))) +
          10 * certAlphaDiscDerivMax * (egloL n) ^ 100 := by ring
      have hF0L : 3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72) * c_Q) =
          3 * ((K_ref : ℝ) ^ 2 * (640000 / c_beta) * 5 * (48 * 26 + 72)) * c_Q := by ring
      have hF0L2 : 3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120 * c_Q ^ 2) =
          3 * ((K_ref : ℝ) ^ 2 * 320000 * (6 / c_beta) * 120) * c_Q ^ 2 := by ring
      have hF0L3 : 3 * (((c_Q / c_beta) / ((6 / 5 : ℝ) * p.c0)) * (640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ))) =
          3 * (c_Q / c_beta / ((6 / 5 : ℝ) * p.c0) * ((640000 : ℝ) ^ 2 * (64 * (K_ref : ℝ) ^ 2 * (K_bdy : ℝ)))) := by ring
      linarith [h1, h2, h3, h4, h5, h6, hF0Ring, hF0L, hF0L2, hF0L3]
    have h1Q : 1 + 3 * c_Q ≤ (1 + 3 * C_q_base) * (egloL n) ^ 100 := by
      have hEq : (1 + 3 * C_q_base) * (egloL n) ^ 100 = (egloL n) ^ 100 + 3 * (C_q_base * (egloL n) ^ 100) := by ring
      linarith [hcQLe, hL100, hEq]
    have hGL0 : 0 ≤ C_glueA := by dsimp [C_glueA]; positivity
    have hGC0 : 0 ≤ C_glueC := by dsimp [C_glueC]; positivity
    have hG10 : 0 ≤ C_geo1 := by dsimp [C_geo1]; positivity
    have hOsc0 : 0 ≤ C_osc := by dsimp [C_osc]; positivity
    dsimp only [C_crush, C_crush_base]
    have ht1 := le_mul_of_one_le_right (show 0 ≤ (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1) * 16 by positivity) hL100
    have ht2 := mul_le_mul_of_nonneg_left h1Q (show 0 ≤ 4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp) by positivity)
    have ht3 := mul_le_mul_of_nonneg_left h1Q (show 0 ≤ 4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp) by positivity)
    have ht4 := mul_le_mul_of_nonneg_left
      (show C_F0 + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc ≤
        (C_F0_base + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) * (egloL n) ^ 100 by
        have ha := le_mul_of_one_le_right (show 0 ≤ 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc by unfold certAlphaDiscDerivMax certAreaErrConst; positivity) hL100
        have hEq4 : (C_F0_base + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) * (egloL n) ^ 100 =
            C_F0_base * (egloL n) ^ 100 + (6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc) * (egloL n) ^ 100 := by ring
        linarith [hF0Le, ha, hEq4])
      (show 0 ≤ 12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp) by positivity)
    have hCrushRing : ∀ a b c d e f g h Lx : ℝ,
        (a * 16 + (b * c + 1) * 16 + (d * c + 1) * 16 + (e * f + 1) * 16) * Lx =
        a * 16 * Lx + (b * (c * Lx) + Lx) * 16 + (d * (c * Lx) + Lx) * 16 + (e * (f * Lx) + Lx) * 16 :=
      fun _ _ _ _ _ _ _ _ _ => by ring
    have hC4 := hCrushRing
      (C_B3 * (q.Bstk : ℝ) ^ L * C_glueA + 1)
      (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_geo1 + 1000) * (1 + C_amp))
      (1 + 3 * C_q_base)
      (4 * C_B3 * (q.Bstk : ℝ) ^ L * (C_glueC * (2 : ℝ) ^ L + (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_geo1) * (1 + C_amp))
      (12 * ((D₀ : ℝ) ^ 2) * C_geo1 * (1 + C_amp))
      (C_F0_base + 6 * (K_ref : ℝ) * (640000 / c_beta) + 12 * certAlphaDiscDerivMax * certAreaErrConst M_dir + 6 * C_osc)
      0 0 ((egloL n) ^ 100)
    linarith [ht1, ht2, ht3, ht4, hL100, hC4]
  have hCrush : C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(p.eta1 / 1600)) ≤ (1 / 256 : ℝ) * p.c0 := by
    calc _ ≤ (C_crush_base * (egloL n) ^ 100) * (egloL n) ^ M_poly * (n : ℝ) ^ (-(p.eta1 / 1600)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrushLeBase (by positivity)) (Real.rpow_nonneg hnPos.le _)
      _ = C_crush_base * (egloL n) ^ (M_poly + 100) * (n : ℝ) ^ (-(p.eta1 / 1600)) := by rw [pow_add]; ring
      _ ≤ (1 / 256 : ℝ) * p.c0 := hCrushBase
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hEClockB := egloEClock_bounds p (k := j) (le_trans (by norm_num) hn2) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)
  have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
  have hRB2GeHalf : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
    have hFl : (n : ℝ) ^ p.eta1 - 1 < (RB2 : ℝ) := by rw [hRB2Eq]; exact Nat.sub_one_lt_floor _
    linarith [h1All.2.2.1]
  have hInvRB2 : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-p.eta1) := by
    rw [div_le_iff₀ hRB2Pos, Real.rpow_neg hnPos.le]
    have hPos : 0 < (n : ℝ) ^ p.eta1 := Real.rpow_pos_of_pos hnPos _
    have hM := mul_le_mul_of_nonneg_left hRB2GeHalf (show 0 ≤ 2 * ((n : ℝ) ^ p.eta1)⁻¹ by positivity)
    have hEq : 2 * ((n : ℝ) ^ p.eta1)⁻¹ * ((1 / 2 : ℝ) * (n : ℝ) ^ p.eta1) = 1 := by field_simp [hPos.ne']
    linarith
  have hmGePow : (n : ℝ) ^ (p.eta1 / 3) ≤ (m_micro : ℝ) := by
    rw [hmEq]; unfold egloMicroGridM
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hInvM : 1 / (m_micro : ℝ) ≤ (n : ℝ) ^ (-(p.eta1 / 3)) := by
    rw [Real.rpow_neg hnPos.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnPos _) hmGePow
  have hTauBd : (tauMax (4 * n ^ 2) : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3200) := by
    have h4n2 : N_tau ≤ 4 * n ^ 2 := le_trans hnTau (le_trans (Nat.le_self_pow (by norm_num) n) (Nat.le_mul_of_pos_left _ (by norm_num)))
    have h1 := hTauAll (4 * n ^ 2) h4n2
    have hCast : ((4 * n ^ 2 : ℕ) : ℝ) = 4 * (n : ℝ) ^ 2 := by push_cast; ring
    rw [hCast, Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnPos.le] at h1
    have h4Pow : (4 : ℝ) ^ (p.eta1 / 6400) ≤ 2 := by
      have h1' : (4 : ℝ) ^ (p.eta1 / 6400) ≤ (4 : ℝ) ^ ((1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [p.eta1_lt_one_div_seven])
      have hSq : (4 : ℝ) ^ ((1 / 2 : ℝ)) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    push_cast at h1; rw [show (2 : ℝ) * (p.eta1 / 6400) = p.eta1 / 3200 by ring] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h4Pow (Real.rpow_nonneg hnPos.le _))
  -- Pointwise Band-3 residual bound `|Δ_B3(z)| ≤ W_B3 = C_B3 * stkResFV q n 1 j * (ln n / n)`:
  let Δ_B3 : Fin n × Fin n → ℝ := fun z =>
    band3DelProb spec j st z -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j z * (Real.log (n : ℝ) / (n : ℝ))
  set W_B3 : ℝ := C_B3 * stkResFV q n 1 j * (Real.log (n : ℝ) / (n : ℝ))
  have hWB3Pos : 0 < W_B3 := by
    dsimp [W_B3]; unfold stkResFV; have := stkCV_pos q hn2 1; positivity
  have hΔPt : ∀ z ∈ st.openSet, |Δ_B3 z| ≤ W_B3 := fun z hz => by
    have h1 := hB3Thm n hnB3 hn RB2 m_micro D₀ hR0RB2 hRB2 hm hCover hAreaAcc
      hScaleSum hQSlLo ⟨j, Nat.lt_succ_of_le hj.le⟩ hj pref hInv1 hInvSt
      (by have hEqP : restrictPref pref (Nat.le_of_lt_succ (Fin.last j).2) = pref := by funext t; rfl
          simpa [hEqP] using hNotQAll (Fin.last j)) hStkTrack z hz
    simpa [Δ_B3, W_B3, C_B3, c_beta, K_ref, D, spec, st] using h1
  -- Key relation `stkResFV q n 1 j = (q.Bstk)^L * stkResFV q n p.Mstk j` and `stkResFV q n 1 j ≤ 1`:
  have hFV1Eq : stkResFV q n 1 j = (q.Bstk : ℝ) ^ L * stkResFV q n p.Mstk j := by
    unfold stkResFV stkCV; rw [show p.Mstk - 1 = L from rfl, Nat.sub_self, pow_zero, mul_one]; ring
  have hFV1Le1 : stkResFV q n 1 j ≤ 1 := by
    unfold stkResFV stkCV; rw [show p.Mstk - 1 = L from rfl]
    calc _ ≤ (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
          have := mul_le_mul_of_nonneg_left hEClockB.2.1 (by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity : 0 ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ L)
          linarith
      _ ≤ 1 := h1All.1
  -- Setup `r₀`, `lastSlot`, `c_end`, `σ_end`, `S_end`, `T_suf`, `w_tail`:
  let r₀ := stkResDepth1Prefix r
  have hBstkPos : (0 : ℝ) < (q.Bstk : ℝ) := q.Bstk_pos
  have hBstkGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos))
  have hLMfacPos : 0 < (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := Real.rpow_pos_of_pos hLPos _
  have hVScR0NN : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := stkResVScale_nonneg _ _ _ _ _ _ _ _
  have hVScExR0NN : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j := stkP3_stkResVScaleExact_nonneg_p3 _ _ _ _ _ _ _ _
  have hWCritR0NN : 0 ≤ stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r₀ j := (stkP3_stkResWCrit_pos_p3 q hn3 M_dir RB2 hm D₀ p.Mstk r₀ j).le
  let lastSlot : Fin (2 * r.pathLen + 1) := Fin.last (2 * r.pathLen)
  let c_end := band3RegionResCell (r.template.region lastSlot)
  let σ_end := r.template.sig lastSlot
  let S_end := stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c_end) σ_end
  let T_suf := stkResOuterSufTpl r hMax
  set qSlEnd := concreteQSlCell hn M_dir RB2 j c_end
  have hqSlEndPos : 0 < qSlEnd := concreteQSlCell_pos hn M_dir RB2 j c_end
  set B_sc : ℝ := egloScaleB n m_micro
  set F_bar : ℝ := stkResFV q n p.Mstk j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j
  set W_bar : ℝ := stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j
  have hBarEq : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j = F_bar + 2 * W_bar := by
    unfold stkResBarrierExact; dsimp [F_bar, W_bar, StkResIdx.pathLen]; rw [hMax]
  have hFBarNN : 0 ≤ F_bar := by
    dsimp [F_bar]; unfold stkResFV stkResVScaleExact stkResVScaleFull stkBeta0Prod
    have := stkCV_pos q hn2 p.Mstk
    exact mul_nonneg (mul_nonneg this.le hEPos.le) (mul_nonneg (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
      (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg _ _ _ _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  have hWBarPos : 0 < W_bar := by
    dsimp [W_bar]; unfold stkResWCrit stkResPostGVVScaleExact stkBeta0Prod
    refine mul_pos conBeta0Inv_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (stkCV_pos q hn2 r.pathLen) hEPos)
      (Real.rpow_pos_of_pos hLPos _)) (Real.exp_pos _))
      (Finset.prod_pos fun i _ => mul_pos (localAmp_pos _ _ _) (by linarith only [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))])))
      (Finset.prod_pos fun i _ => Finset.prod_pos fun d _ => mul_pos (localAmp_pos _ _ _) (by linarith only [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d])))
      (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j))
      (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _))
  -- Basic lower bound `vScale(r) ≤ (egloL n)^{3 Mfac} * n^{η₁/4} * W_bar` and `(∏_r localAmp*(x+1)) * vScale(r) ≤ (egloL n)^{3 Mfac} / (egloL n ^ 15 * e(j)) * W_bar`:
  set ampProdR : ℝ :=
    (∏ i ∈ r.template.nonRootPlacedSlots,
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
        (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) *
    (∏ i ∈ r.template.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1))
  have hAmpGe1 : 1 ≤ ampProdR := by
    dsimp [ampProdR]
    refine real_one_le_mul_stk (real_one_le_prod_stk fun i _ => ?_) (real_one_le_prod_stk fun i _ => real_one_le_prod_stk fun d _ => ?_)
    · have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i)))).1
      nlinarith only [hA, concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))]
    · have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d)).1
      nlinarith only [hA, concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d]
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := h1All.2.2.2.2.1
  have hBeta0Ge1 : 1 ≤ conBeta0Inv * stkBeta0Prod r j := by
    have hB0 := stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hj.le r
    have hInv : conBeta0Inv = 1 / (conBeta0Lo ^ (D * (2 * p.Mstk + 1))) := rfl
    rw [hInv, one_div, inv_mul_eq_div, one_le_div (pow_pos conBeta0Lo_pos _)]
    exact hB0.1
  have hWBarGeAmp : (egloL n) ^ 15 * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampProdR *
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ≤ W_bar := by
    dsimp only [W_bar, ampProdR]; unfold stkResWCrit stkResPostGVVScaleExact stkCV
    rw [show r.pathLen = p.Mstk from hMax, Nat.sub_self, pow_zero, mul_one]
    have hExp1 : 1 ≤ Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) := Real.one_le_exp (by have := conK2Post_pos q; positivity)
    have hPos1 : 0 ≤ (egloL n) ^ 15 * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := by
      have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity
    have hPos2 : 0 ≤ ampProdR * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
      mul_nonneg (by linarith) (stkResVScale_nonneg _ _ _ _ _ _ _ _)
    have h1 := le_mul_of_one_le_right hPos1 hExp1
    have h2 := mul_le_mul_of_nonneg_right h1 hPos2
    have h3 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hPos1 (Real.exp_pos (conK2Post q * ((j : ℝ) / (n : ℝ)))).le) hPos2) hBeta0Ge1
    dsimp only [ampProdR] at h2 h3
    exact le_trans (le_of_eq (by ring)) (le_trans h2 (le_trans (le_of_eq (by ring)) (le_trans h3 (le_of_eq (by ring)))))
  have hVScLeW : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ≤
      (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) * W_bar := by
    have hPowInv : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac) = 1 := by
      rw [← Real.rpow_natCast (egloL n) (3 * q.Mfac), ← Real.rpow_add hLPos]; push_cast; simp
    have h1 : (n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ≤ W_bar := by
      have hL15 : (1 : ℝ) ≤ (egloL n) ^ 15 := one_le_pow₀ hLGe1
      have hMul1 : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ (egloL n) ^ 15 * egloEClock p n j :=
        le_trans hEClockB.1 (le_mul_of_one_le_left hEPos.le hL15)
      have hMul2 := mul_le_mul_of_nonneg_right hMul1 (Real.rpow_nonneg hLPos.le (-(3 * (q.Mfac : ℝ))))
      have hMul3 := le_trans (mul_le_mul_of_nonneg_right hMul2 (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity) hAmpGe1) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))
      exact le_trans hMul3 hWBarGeAmp
    have hM := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) by positivity)
    have hEq : ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) *
        ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) =
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hN1 : (n : ℝ) ^ (p.eta1 / 4) * (n : ℝ) ^ (-(p.eta1 / 4)) = 1 := by rw [← Real.rpow_add hnPos]; simp
      calc _ = ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * q.Mfac)) *
              ((n : ℝ) ^ (p.eta1 / 4) * (n : ℝ) ^ (-(p.eta1 / 4))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by ring
        _ = stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by rw [hPowInv, hN1, one_mul, one_mul]
    linarith
  -- **PIECE A**: depth-1 / Tier-0 gluing error (`≤ (1 / 256) * p.c0 * (ln n / n) * W_bar`)!
  have hPieceA : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot) -
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * Δ_B3 z| ≤
      (1 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
    let wTrunc : Fin n × Fin n → ℝ := fun z => if z ∈ st.openSet then Δ_B3 z else 0
    have hwBd : ∀ z, |wTrunc z| ≤ W_B3 := fun z => by
      dsimp [wTrunc]; split_ifs with hz
      · exact hΔPt z hz
      · rw [abs_zero]; exact hWB3Pos.le
    have hEq1 : ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot) =
        ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, wTrunc (f lastSlot) :=
      Finset.sum_congr rfl fun f hf => by
        have hOp := ((Finset.mem_filter.mp hf).2.2 lastSlot (by simp [lastSlot, StkResIdx.pathLen])
          (by unfold Band3PathTemplateRes.isPlaced; simp [lastSlot, StkResIdx.pathLen])).1
        dsimp [wTrunc]; rw [if_pos hOp]
    have hEq2 : ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * Δ_B3 z =
        ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * wTrunc z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun z hz => by
        dsimp [wTrunc]; rw [if_pos (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).1]
    rw [hEq1, hEq2]
    have hGA := stkRes_outer_badGlue_weighted_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps
      hCstk1 hCstkAll hInvSt hDisj hHS hStk1 hPreExt (hQSlLo j hj.le) hMomMicro hMomBdy r hMax hGood hNotRet hD1Bd wTrunc hWB3Pos.le hwBd
    have hExpA : (n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ (-(p.eta1 / 1600)) := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [p.eta1_pos])
    have hL15M : (egloL n) ^ 15 * (egloL n) ^ (3 * q.Mfac) ≤ (egloL n) ^ M_poly := by
      rw [← pow_add]; exact pow_le_pow_right₀ hLGe1 (by dsimp [M_poly]; omega)
    have hCoeff : W_B3 * C_glueA * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ≤
        (C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(p.eta1 / 1600))) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by
      have hWB3Le : W_B3 ≤ C_B3 * (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp [W_B3]; unfold stkResFV stkCV; rw [show p.Mstk - 1 = L from rfl]
        have h1 : (egloL n) ^ 15 * (q.Bstk : ℝ) ^ L * egloEClock p n j ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ L * 1 :=
          mul_le_mul_of_nonneg_left hEClockB.2.2 (by have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); positivity)
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCB3Pos.le) (show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity)
        linarith
      have hCC : 2 * C_B3 * (q.Bstk : ℝ) ^ L * C_glueA ≤ C_crush := by
        have hX0 : 0 ≤ C_B3 * (q.Bstk : ℝ) ^ L * C_glueA := mul_nonneg (mul_nonneg hCB3Pos.le hBstkLPos.le) hCglueA0
        linarith [hT1LeCrush]
      calc _ ≤ (C_B3 * (q.Bstk : ℝ) ^ L * (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) * C_glueA *
              (2 * (n : ℝ) ^ (-p.eta1)) * ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) * W_bar) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hWB3Le (by dsimp [C_glueA]; positivity)) hInvRB2 (by positivity) (by dsimp [C_glueA]; positivity))
              hVScLeW (stkResVScale_nonneg _ _ _ _ _ _ _ _) (by dsimp [C_glueA]; positivity)
        _ = (2 * C_B3 * (q.Bstk : ℝ) ^ L * C_glueA) * ((egloL n) ^ 15 * (egloL n) ^ (3 * q.Mfac)) *
              ((n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 4)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar := by ring
        _ ≤ C_crush * (egloL n) ^ M_poly * (n : ℝ) ^ (-(p.eta1 / 1600)) * (Real.log (n : ℝ) / (n : ℝ)) * W_bar :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hCC hL15M (by positivity) hCcrushPos.le) hExpA (by positivity) (by positivity)) (by positivity)) hWBarPos.le
    exact le_trans hGA (le_trans hCoeff (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrush (by positivity)) hWBarPos.le))
  -- Exact suffix weight `w_tail` and `conResGeo` / `stkResVScaleExact` / `stkResWCrit` factorization helpers!
  let freeOpT := T_suf.openSlots.filter fun i => ¬ (i.1 = 0 ∨ i.1 = 2 * L)
  set w_tail : ℝ :=
    (∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i)) / (n : ℝ)) *
    (∏ i ∈ freeOpT, band1SigProbStep M_dir n j (band3RegionResCell (T_suf.region i)) (T_suf.sig i) *
      concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)))
  have hwTailNN : 0 ≤ w_tail := mul_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (concreteQSlCell_pos hn M_dir RB2 j _).le)
  have hFreeOpEq : ∀ x z, (stkResOuterConIdx r hMax x z).freeOpenSlots = freeOpT := fun x z =>
    stkP3_stkRes_outer_freeOpenSlots_eq_p3 r hMax x z
  have hTplEq : ∀ x z, (stkResOuterConIdx r hMax x z).template = T_suf := fun _ _ => rfl
  have hConVRefEq : ∀ x z,
      conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z) j =
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * w_tail := fun x z => by
    unfold conResVRef; simp_rw [hFreeOpEq, hTplEq]; dsimp only [w_tail]; exact mul_assoc _ _ _
  have hConVScExEq : ∀ x z,
      conResVScaleExact hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z) j =
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) +
          conResGeoFloor (stkResOuterConIdx r hMax x z)) * w_tail := fun x z =>
    stkP3_conResVScaleExact_outer_eq_p3 hn M_dir RB2 R_bdy hm D₀ p.Mstk r hMax x z j
  -- Exact partition of slots `(r₀, T_suf, lastSlot) → r` for BOTH `stkResVScaleExact` AND `ampProdR * stkResVScale`!
  have hExactProdLe :
      stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail *
        (band1SigProbStep M_dir n j c_end σ_end * qSlEnd) ≤
      stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hGeoLe := stkP3_stkRes_outer_geoLe_p3 (RB2 := RB2) hn hLogPos hm r hMax (by omega)
    have hV0 := stkResVScaleExact_eq_prod hn M_dir RB2 hm D₀ p.Mstk r₀ j
    have hVR := stkResVScaleExact_eq_prod hn M_dir RB2 hm D₀ p.Mstk r j
    rw [hV0, hVR]
    have hPlEq := stkP3_stkRes_outer_placed_prod_split_p3 r hMax (by omega)
      (fun reg _ => concreteRhoCell n j (band3RegionResCell reg) / (n : ℝ))
    have hOpEq := stkP3_stkRes_outer_open_prod_split_p3 r hMax (by omega)
      (fun reg σ => band1SigProbStep M_dir n j (band3RegionResCell reg) σ * concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg))
    have hSlotNN : 0 ≤ (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
        (Finset.prod_nonneg fun _ _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (concreteQSlCell_pos hn M_dir RB2 j _).le)
    have hM := mul_le_mul_of_nonneg_right hGeoLe hSlotNN
    conv_lhs at hM => rw [← hPlEq, ← hOpEq]
    dsimp only [r₀, T_suf, freeOpT, c_end, σ_end, qSlEnd, lastSlot, L, w_tail] at hM ⊢
    exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
  -- Mirror `localAmp*(x+1)` comparison: for ANY `G_c ≥ 0` bounding `card + floor` (or `card`) over `((n² ln n)^L / n²)`:
  -- `stkResVScaleExact r₀` + `stkResWCrit r₀`, `conResVScaleExact rc` + `conResWCrit rc`, and `qSlEnd` combine directly into `ampProdR * stkResVScale r j`!
  set ampR0 : ℝ :=
    (∏ i ∈ r₀.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₀.template.region i))) *
      (concreteRhoCell n j (band3RegionResCell (r₀.template.region i)) + 1)) *
    (∏ i ∈ r₀.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r₀.template.sig i d = true),
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₀.template.region i)) d) *
        (concreteBeta1Cell M_dir n j (band3RegionResCell (r₀.template.region i)) d + 1))
  set ampSuf : ℝ :=
    (∏ i ∈ T_suf.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (T_suf.region i))) *
      (concreteRhoCell n j (band3RegionResCell (T_suf.region i)) + 1)) *
    (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T_suf.sig i d = true),
      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
        (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d + 1))
  have hAmpR0NN : 0 ≤ ampR0 := by
    dsimp only [ampR0]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r₀.template.region i))]))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r₀.template.region i)) d]))
  have hAmpSufNN : 0 ≤ ampSuf := by
    dsimp only [ampSuf]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (T_suf.region i))]))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (T_suf.region i)) d]))
  have hAmpProdSplit : ampR0 * ampSuf ≤ ampProdR := by
    have hEndGe1 : 1 ≤ ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ_end d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c_end d) *
          (concreteBeta1Cell M_dir n j c_end d + 1) := real_one_le_prod_stk fun d _ => by
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n j c_end d)).1
      nlinarith only [hA, concreteBeta1Cell_nonneg M_dir n j c_end d]
    have hPlEq := stkP3_stkRes_outer_placed_prod_split_p3 r hMax (by omega)
      (fun reg _ => localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell reg)) *
        (concreteRhoCell n j (band3RegionResCell reg) + 1))
    have hOpEq := stkP3_stkRes_outer_open_prod_split_p3 r hMax (by omega)
      (fun reg σ => ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell reg) d) *
          (concreteBeta1Cell M_dir n j (band3RegionResCell reg) d + 1))
    have h0 : 0 ≤ ampR0 * ampSuf := mul_nonneg hAmpR0NN hAmpSufNN
    have hEq : ampProdR = (ampR0 * ampSuf) * (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ_end d = true),
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c_end d) *
          (concreteBeta1Cell M_dir n j c_end d + 1)) := by
      dsimp only [ampProdR, ampR0, ampSuf, r₀, T_suf, freeOpT, c_end, σ_end, lastSlot, L]
      rw [← hPlEq, ← hOpEq]; ring
    rw [hEq]; exact le_mul_of_one_le_right h0 hEndGe1
  -- Slot product without `ρ, β₁, β₀`: `stkResVScale r₀ j * (n² ln n)^L * w_tail_base * qSlEnd ≤ stkResVScale r j`:
  set w_tail_base : ℝ := (∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) *
    (∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)))
  have hwTailBaseNN : 0 ≤ w_tail_base :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)
      (Finset.prod_nonneg fun _ _ => (concreteQSlCell_pos hn M_dir RB2 j _).le)
  have hwTailLeAmp : w_tail ≤ ampSuf * w_tail_base := by
    dsimp only [w_tail, ampSuf, w_tail_base]
    have hP1 : (∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i)) / (n : ℝ)) ≤
        (∏ i ∈ T_suf.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (T_suf.region i))) *
          (concreteRhoCell n j (band3RegionResCell (T_suf.region i)) + 1)) * (∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) fun i _ => ?_
      have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (T_suf.region i)))).1
      have hLe : concreteRhoCell n j (band3RegionResCell (T_suf.region i)) ≤
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (T_suf.region i))) *
            (concreteRhoCell n j (band3RegionResCell (T_suf.region i)) + 1) := by nlinarith only [hA, concreteRhoCell_nonneg (n := n) j (band3RegionResCell (T_suf.region i))]
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hLe (by positivity)
    have hP2 : (∏ i ∈ freeOpT, band1SigProbStep M_dir n j (band3RegionResCell (T_suf.region i)) (T_suf.sig i) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i))) ≤
        (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T_suf.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d + 1)) *
        (∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (concreteQSlCell_pos hn M_dir RB2 j _).le) fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (stkP3_band1SigProbStep_le_prod_localAmp_p3 (conK1Post q) (conK1Post_pos q).le hLogPos (band3RegionResCell (T_suf.region i)) (T_suf.sig i)) (concreteQSlCell_pos hn M_dir RB2 j _).le
    have hM := mul_le_mul hP1 hP2 (Finset.prod_nonneg fun i _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (Real.exp_pos _).le)
      (mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (T_suf.region i))])) (Finset.prod_nonneg fun _ _ => by positivity))
    exact le_trans hM (le_of_eq (by ring))
  have hBaseProdLe : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * w_tail_base * qSlEnd ≤
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hGeoLe := stkP3_stkRes_outer_geoLe_p3 (RB2 := RB2) hn hLogPos hm r hMax (by omega)
    have hPlEq := stkP3_stkRes_outer_placed_prod_split_p3 r hMax (by omega) (fun _ _ => (1 : ℝ) / (n : ℝ))
    have hOpEq := stkP3_stkRes_outer_open_prod_split_p3 r hMax (by omega)
      (fun reg _ => concreteQSlCell hn M_dir RB2 j (band3RegionResCell reg))
    unfold stkResVScale
    have hSlotNN : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)
        (Finset.prod_nonneg fun _ _ => (concreteQSlCell_pos hn M_dir RB2 j _).le)
    have hM := mul_le_mul_of_nonneg_right hGeoLe hSlotNN
    conv_lhs at hM => rw [← hPlEq, ← hOpEq]
    dsimp only [r₀, T_suf, freeOpT, c_end, qSlEnd, lastSlot, L, w_tail_base] at hM ⊢
    exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
  -- Depth-1 `r₀` raw-count decomposition from `hStkTrack`:
  have hR0Good : IsGoodStkIdx r₀ := ⟨fun i hi => by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen] at hi2; omega,
    fun hPl => hGood.2 hPl⟩
  have hR0NotRet : ¬ stkResRetired r₀ j st := fun hRet => hNotRet (by
    rcases hRet with h1 | ⟨i, hi, hBad⟩
    · exact Or.inl h1
    · refine Or.inr ⟨⟨i.1, by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen] at hi2 ⊢; omega⟩, ?_, hBad⟩
      rcases stkP3_mem_nonRootOpenSlots_iff.mp hi with ⟨hO, hi0⟩
      exact stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hO, hi0⟩)
  have hR0RawLe : ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).card : ℝ) ≤
      2 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j + 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
    have hTr := (abs_le.mp (hStkTrack r₀ hR0Good hR0NotRet)).2
    have hTV : stkResTV hn M_dir RB2 hm D₀ p.Mstk r₀ j st = stkResVRef hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
      unfold stkResTV; rw [dif_neg (by dsimp only [r₀, stkResDepth1Prefix]; omega)]
    have hVRefLe : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r₀ j ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
      rw [stkResVScaleExact_eq_prod]; unfold stkResVRef
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀])
        (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
        (Finset.prod_nonneg fun _ _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (concreteQSlCell_pos hn M_dir RB2 j _).le)
    have hRawEq : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st = ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).card : ℝ) := by
      exact stkResRawCount_eq_card_validSet _ _ _ _ _ _ _ r₀ st
    unfold stkResDev stkResBarrierExact at hTr; rw [hTV, hRawEq] at hTr
    have hFV0 : stkResFV q n r₀.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j ≤
        stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
      rw [show r₀.pathLen = 1 from rfl]; exact mul_le_of_le_one_left (stkP3_stkResVScaleExact_nonneg_p3 hn M_dir RB2 hm D₀ p.Mstk r₀ j) hFV1Le1
    linarith only [hTr, hVRefLe, hFV0]
  have hR0ExLeAmp : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j ≤ ampR0 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
    unfold stkResVScaleExact stkResVScaleFull stkBeta0Prod
    have hB0Le1 : (∏ i ∈ r₀.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r₀.template.sig i d = false),
          band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r₀.template.region i)).band1Band d)) ≤ 1 :=
      (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hj.le r₀).2
    refine le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
      (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg _ _ _ _ _)) hB0Le1) ?_
    have hP1 : (∏ i ∈ r₀.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r₀.template.region i))) ≤
        ∏ i ∈ r₀.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₀.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r₀.template.region i)) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => concreteRhoCell_nonneg _ _) fun i _ => by
        have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r₀.template.region i)))).1
        nlinarith only [hA, concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r₀.template.region i))]
    have hP2 : (∏ i ∈ r₀.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r₀.template.sig i d = true),
          concreteBeta1Cell M_dir n j (band3RegionResCell (r₀.template.region i)) d) ≤
        ∏ i ∈ r₀.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r₀.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₀.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r₀.template.region i)) d + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg _ _ _ _ _) fun i _ =>
        Finset.prod_le_prod₀ (fun _ _ => concreteBeta1Cell_nonneg _ _ _ _ _) fun d _ => by
          have hA := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r₀.template.region i)) d)).1
          nlinarith only [hA, concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r₀.template.region i)) d]
    have hM := mul_le_mul_of_nonneg_left (mul_le_mul hP1 hP2 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg _ _ _ _ _)
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith only [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r₀.template.region i))]))) hVScR0NN
    dsimp only [ampR0]
    exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
  have hR0WLeAmp : stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r₀ j ≤
      C_amp * (egloL n) ^ 15 * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampR0 *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
    unfold stkResWCrit stkResPostGVVScaleExact stkCV
    rw [show r₀.pathLen = 1 from rfl, show p.Mstk - 1 = L from rfl]
    have hExpLe : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) := by
      apply Real.exp_le_exp.mpr
      have hj2n : (j : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have h1 : (j : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hj.le) (Nat.floor_le (by unfold certMass; positivity))
        have h2 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith only [h1, h2, hnPos]
      nlinarith only [hj2n, conK2Post_pos q]
    have hB0Le1 := (stkBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hj.le r₀).2
    have hNN1 : 0 ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ L * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := by
      have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); have := Real.rpow_pos_of_pos hLPos (-(3 * (q.Mfac : ℝ))); positivity
    have hNN2 : 0 ≤ ampR0 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := mul_nonneg hAmpR0NN hVScR0NN
    have hDrop' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hNN1 (Real.exp_pos (conK2Post q * ((j : ℝ) / (n : ℝ)))).le) hNN2) hB0Le1) conBeta0Inv_pos.le
    have hStep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpLe hNN1) hNN2) conBeta0Inv_pos.le
    dsimp only [C_amp, ampR0] at hDrop' hStep ⊢
    exact le_trans (le_of_eq (by ring)) (le_trans hDrop' (le_trans hStep (le_of_eq (by ring))))
  -- Bound `|S_end|` via `¬ ruleGloEgloQ` (`≤ N(c_end) * band1SigProbStep * qSlEnd + 3 * c_Q * e(j)^{6/5} * N(c_end) * qSlEnd`):
  have hEndLive : paperRefinedCellIsLive p.R0 c_end ∧ j ≤ paperRefinedCellExitTick n p.R0 c_end := by
    have hEndMem : lastSlot ∈ r.template.nonRootOpenSlots :=
      stkP3_mem_nonRootOpenSlots_iff.mpr ⟨by unfold Band3PathTemplateRes.isPlaced; simp [lastSlot, StkResIdx.pathLen],
        by simp [lastSlot, StkResIdx.pathLen]⟩
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨lastSlot, hEndMem, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 c_end)) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hEndInRef : c_end ∈ paperRefinedCellFinset p.R0 M_dir := band3RegionResCell_mem _
  set N_end : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c_end).card : ℝ)
  have hNendLeN2 : N_end ≤ (n : ℝ) ^ 2 := by
    have h1 : (paperRefinedCellPts hn p.R0 M_dir c_end).card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
    dsimp only [N_end]; rw [Fintype.card_prod, Fintype.card_fin] at h1; exact_mod_cast (by simpa [sq] using h1)
  have hSendCardLe : (S_end.card : ℝ) ≤
      N_end * band1SigProbStep M_dir n j c_end σ_end * qSlEnd +
      3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * N_end * qSlEnd := by
    by_cases hEmp : (paperRefinedCellPts hn p.R0 M_dir c_end).card = 0
    · have hE : paperRefinedCellPts hn p.R0 M_dir c_end = ∅ := Finset.card_eq_zero.mp hEmp
      have hSE : S_end = ∅ := by dsimp [S_end]; unfold stateLabeledOpenSet; simp [hE]
      rw [hSE, Finset.card_empty, Nat.cast_zero]; dsimp [N_end]; rw [hEmp, Nat.cast_zero]; ring_nf; exact le_rfl
    · let nonEmptySq := (Finset.univ : Finset (Fin m_micro × Fin m_micro)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).Nonempty
      have hArea := hAreaAcc c_end hEndInRef hEmp
      have hScS := hScaleSum c_end hEndInRef hArea.1
      have hOpenEq : (S_end.card : ℝ) = ∑ ij ∈ nonEmptySq, egloQOpen hn p.R0 M_dir hm st ⟨c_end, ij.1, ij.2⟩ σ_end := by
        have hPart := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c_end (st.openSet.filter fun z => siteStateSig st z = σ_end)
        have hEqS : (st.openSet.filter fun z => siteStateSig st z = σ_end) ∩ paperRefinedCellPts hn p.R0 M_dir c_end = S_end := by
          ext z; simp [S_end, stateLabeledOpenSet]; tauto
        have hEqM : ∀ ij : Fin m_micro × Fin m_micro,
            ((st.openSet.filter fun z => siteStateSig st z = σ_end) ∩ microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card =
            (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩) σ_end).card := fun ij => by
          congr 1; ext z; simp [stateLabeledOpenSet]; tauto
        rw [hEqS] at hPart; simp_rw [hEqM] at hPart
        have hR : (S_end.card : ℝ) = ∑ ij : Fin m_micro × Fin m_micro, egloQOpen hn p.R0 M_dir hm st ⟨c_end, ij.1, ij.2⟩ σ_end := by
          unfold egloQOpen; exact_mod_cast hPart.symm
        rw [hR]; symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => by
          have hE : microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩ = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩)
          unfold egloQOpen stateLabeledOpenSet; simp [hE]
      have hNEq : N_end = ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card : ℝ) := by
        have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c_end Finset.univ; simp only [Finset.univ_inter] at h1
        have hR : N_end = ∑ ij : Fin m_micro × Fin m_micro, ((microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card : ℝ) := by dsimp only [N_end]; exact_mod_cast h1.symm
        rw [hR]; symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => by
          rw [Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩), Finset.card_empty, Nat.cast_zero]
      rw [hOpenEq]; conv_rhs => arg 1; rw [hNEq, Finset.sum_mul, Finset.sum_mul]
      have hPerIJ : ∀ ij ∈ nonEmptySq,
          egloQOpen hn p.R0 M_dir hm st ⟨c_end, ij.1, ij.2⟩ σ_end -
            ((microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n j c_end σ_end * qSlEnd ≤
          c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m_micro * qSlEnd := fun ij _ => by
        have h1' : (∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c_end, ij.1, ij.2⟩ σ|) ≤
            qSlEnd * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m_micro) := by
          exact eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (restrictPref pref le_rfl)
            (hNotQAll (Fin.last j)) c_end hEndInRef hEndLive.1 hEndLive.2 ij.1 ij.2
        have h2 : |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c_end, ij.1, ij.2⟩ σ_end| ≤
            ∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c_end, ij.1, ij.2⟩ σ| :=
          Finset.single_le_sum (f := fun σ : Band1StateSig p.R0 => |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c_end, ij.1, ij.2⟩ σ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ σ_end)
        have h3 : egloQOpen hn p.R0 M_dir hm st ⟨c_end, ij.1, ij.2⟩ σ_end -
            ((microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n j c_end σ_end * qSlEnd ≤
            qSlEnd * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m_micro) :=
          le_trans (le_abs_self _) (le_trans h2 h1')
        linarith [h3]
      have hSub : (∑ ij ∈ nonEmptySq, egloQOpen hn p.R0 M_dir hm st ⟨c_end, ij.1, ij.2⟩ σ_end) -
            (∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).card : ℝ) * band1SigProbStep M_dir n j c_end σ_end * qSlEnd) ≤
          3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * N_end * qSlEnd := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ _ij ∈ nonEmptySq, (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m_micro * qSlEnd) := Finset.sum_le_sum hPerIJ
          _ = (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m_micro) * qSlEnd := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)) * (3 * N_end) * qSlEnd :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScS (by positivity)) hqSlEndPos.le
          _ = _ := by ring
      linarith only [hSub]
  -- Uniform `hSpUp` on `r ∈ {8..18}`:
  have hSpUp : ∀ (r' : ℕ), 8 ≤ r' → r' ≤ 18 →
      ∀ (P_v : Fin (r' - 1) → StripPoly) (P_m : Fin r' → StripPoly) (a b : Fin n × Fin n),
        stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1) P_v P_m a b ≤
          C_sp * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r' / ((n : ℝ) ^ 2) := fun r' hr8 hr18 P_v P_m a b => by
    have hMul : ∀ (C : ℝ), C ≤ C_sp →
        C * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r' / ((n : ℝ) ^ 2) ≤
        C_sp * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r' / ((n : ℝ) ^ 2) := fun C hC =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _)
    rcases (by omega : r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11 ∨ r' = 12 ∨ r' = 13 ∨ r' = 14 ∨ r' = 15 ∨ r' = 16 ∨ r' = 17 ∨ r' = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_trans (hB8 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnSp))) p.R0 P_v P_m a b) (hMul C8 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    · exact le_trans (hB9 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnSp))) p.R0 P_v P_m a b) (hMul C9 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    · exact le_trans (hB10 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnSp))) p.R0 P_v P_m a b) (hMul C10 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    · exact le_trans (hB11 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnSp))) p.R0 P_v P_m a b) (hMul C11 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    · exact le_trans (hB12 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C12 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))))
    · exact le_trans (hB13 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C13 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))))
    · exact le_trans (hB14 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C14 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))))
    · exact le_trans (hB15 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C15 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))))
    · exact le_trans (hB16 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · exact le_trans (hB17 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnSp)))) p.R0 P_v P_m a b) (hMul C17 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · exact le_trans (hB18 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnSp))) p.R0 P_v P_m a b) (hMul C18 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hMacSuf : ∀ i : Fin (2 * L + 1), 1 ≤ i.1 → i.1 < 2 * L → (T_suf.region i).1.isLeft ∧ (T_suf.region i).2 = none :=
    fun i hi1 _ => hGood.1 ⟨2 + i.1, by have := i.2; dsimp only [StkResIdx.pathLen]; omega⟩ (by dsimp only; omega)
  have hB2Log : ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ L ≤ (2 : ℝ) ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by
    rw [← mul_pow]
    have h1 : (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hLogGe1]) (sq_nonneg _)
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (by linarith only [hLogGe1])) (le_trans h1 (le_of_eq (by ring))) L
  -- Uniform `conResGeo` upper bound `≤ C_geo1 * ((n² ln n)^L / n²)` for ALL `x, z`:
  have hConGeoCardLe : ∀ x z : Fin n × Fin n,
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) ≤
        C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := fun x z => by
    by_cases hxz : x = z
    · have hE : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
          have hf' : f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf) := hf
          exact (stkP3_mem_conResGeo_tier0_iff.mp hf').2.1.1 hxz
      rw [hE, Finset.card_empty, Nat.cast_zero]; dsimp [C_geo1]; positivity
    · have hSm := (conResGeo_tier0_smooth_of_arithP18 (R_bdy := R_bdy) hn3 hM hRB2 (le_trans hRB2LeR hRLeN) hRB2Eq hm hL19
        T_suf hMacSuf hCspPos.le hε0 hSpUp x z z hxz hxz (fun y _ _ => by simp; positivity)).1
      calc _ ≤ C_sp * (24 : ℝ) ^ (L - 18) * ((2 : ℝ) ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) / ((n : ℝ) ^ 2) :=
            le_trans hSm (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB2Log (by positivity)) (sq_nonneg _))
        _ = (C_sp * (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := by ring
        _ ≤ C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_geo1]; linarith only []) (by positivity)
  have hConGeoPlusFlLe : ∀ x z : Fin n × Fin n,
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) +
        conResGeoFloor (stkResOuterConIdx r hMax x z) ≤
      (C_geo1 + 1000 * (n : ℝ) ^ (p.eta1 / 3200) * Real.log (n : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := fun x z => by
    have hFl : conResGeoFloor (stkResOuterConIdx r hMax x z) ≤
        1000 * (n : ℝ) ^ (p.eta1 / 3200) * Real.log (n : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := by
      unfold conResGeoFloor stkResOuterConIdx
      have hEq : (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (L - 2) =
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) := by
        have hPow : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L = ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (L - 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (le_trans (by norm_num : 2 ≤ 19) hL19)]
        rw [hPow]; field_simp [hnPos.ne'] <;> ring
      have hLogMul : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) ≤
          Real.log (n : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) :=
        le_mul_of_one_le_left (by positivity) hLogGe1
      calc 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (L - 2)
          = 500 * (tauMax (4 * n ^ 2) : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := by rw [← hEq]; ring
        _ ≤ 500 * (2 * (n : ℝ) ^ (p.eta1 / 3200)) * (Real.log (n : ℝ) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTauBd (by norm_num)) hLogMul (by positivity) (by positivity)
        _ = _ := by ring
    exact (add_le_add (hConGeoCardLe x z) hFl).trans_eq (by ring)
  -- **PIECE B**: replace `conResRawCount` by `conResVRef` via two-sided `ConTrackAt` (`≤ (1 / 256) * p.c0 * (ln n / n) * (F_bar + 2 * W_bar)`)!
  have hPieceB : |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
          conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z| ≤
      (1 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
    set G_B : ℝ := C_geo1 + 1000 * (n : ℝ) ^ (p.eta1 / 3200) * Real.log (n : ℝ)
    have hGBPos : 0 < G_B := by dsimp [G_B, C_geo1]; positivity
    have hPerPair : ∀ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, ∀ z ∈ S_end,
        |(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
          conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z| ≤
        W_B3 * ((egloEClock p n j) ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) := fun g₀ hg₀ z hz => by
      set rc := stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z
      have hxOpen : g₀ ⟨2, by omega⟩ ∈ st.openSet := ((Finset.mem_filter.mp hg₀).2.2 ⟨2, by omega⟩ (by dsimp only; omega) (by simp [Band3PathTemplateRes.isPlaced])).1
      have hzOpen : z ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).1
      have hNotRetRC : ¬ conResRetired rc j st := by
        rintro (⟨i, hi, hEx⟩ | hBdy)
        · rw [hFreeOpEq] at hi
          have hInOp : (⟨2 + i.1, by have hi2 := i.2; dsimp only [rc, stkResOuterConIdx, ConResIdx.pathLen] at hi2; dsimp only [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1)) ∈ r.template.nonRootOpenSlots :=
            stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResOuterSufTpl_eq r hMax i).symm.trans (stkP3_mem_openSlots_iff.mp (Finset.mem_filter.mp hi).1), by dsimp only; omega⟩
          exact hNotRet (Or.inr ⟨_, hInOp, hEx⟩)
        · rcases hBdy with hxPl | hzPl
          · exact Finset.disjoint_left.mp hDisj hxOpen hxPl
          · exact Finset.disjoint_left.mp hDisj hzOpen hzPl
      have hTr := hConTrack rc (fun _ => by change 3 * p.Maux + 4 ≤ p.Mstk - 1; have : p.Mstk = 3 * p.Maux + 6 := rfl; omega) hNotRetRC
      simp only [↓reduceIte] at hTr
      rw [abs_mul]
      have hBarLe : conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ rc j ≤
          (egloEClock p n j) ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base := by
        unfold conResBarrierExact conResFV
        have hTerm1 : (egloEClock p n j) ^ ((1 : ℝ) / 100) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ rc j ≤
            (egloEClock p n j) ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail := by
          rw [hConVScExEq]
          have h1 := mul_le_mul_of_nonneg_right (hConGeoPlusFlLe (g₀ ⟨2, by omega⟩) z) hwTailNN
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hEPos.le ((1 : ℝ) / 100))
          dsimp [G_B] at h2 ⊢
          exact le_trans (le_of_eq (by ring)) (le_trans h2 (le_of_eq (by ring)))
        have hTerm2 : conResWCrit q hn M_dir RB2 R_bdy hm D₀ rc j ≤
            C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
              G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base := by
          have hFreeOpRC : rc.freeOpenSlots = freeOpT := hFreeOpEq _ _
          have hTplRC : rc.template = T_suf := rfl
          unfold conResWCrit conResPostGVVScaleExact conResVScale
          simp_rw [hFreeOpRC, hTplRC]
          have hB0Le1 : conBeta0Prod rc j ≤ 1 := stkP3_conBeta0Prod_le_one_p3 rc j
          have hExpLe : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (2 * conK2Post q) := by
            apply Real.exp_le_exp.mpr
            have hj2n : (j : ℝ) / (n : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hnPos]; have h1 : (j : ℝ) ≤ certMass * (n : ℝ) := le_trans (Nat.cast_le.mpr hj.le) (Nat.floor_le (by unfold certMass; positivity))
              have h2 : certMass ≤ 2 := by unfold certMass; norm_num
              nlinarith only [h1, h2, hnPos]
            nlinarith only [hj2n, conK2Post_pos q]
          have hPreLe : conBeta0Inv * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ C_amp := by
            dsimp only [C_amp]; calc _ ≤ conBeta0Inv * Real.exp (2 * conK2Post q) := mul_le_mul_of_nonneg_left hExpLe conBeta0Inv_pos.le
              _ ≤ _ := le_mul_of_one_le_right (by have := conBeta0Inv_pos; positivity) hBstkGe1
          have hGeoW : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rc).card : ℝ) + conResGeoFloor rc) * w_tail_base ≤
              G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base :=
            mul_le_mul_of_nonneg_right (hConGeoPlusFlLe (g₀ ⟨2, by omega⟩) z) hwTailBaseNN
          have hNN : 0 ≤ egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf :=
            mul_nonneg (mul_nonneg hEPos.le (Real.rpow_nonneg hLPos.le _)) hAmpSufNN
          have hG0 : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rc).card : ℝ) + conResGeoFloor rc :=
            add_nonneg (Nat.cast_nonneg _) (by unfold conResGeoFloor rc stkResOuterConIdx; positivity)
          have hProdNN : 0 ≤ (conBeta0Inv * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)))) *
              ((egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf) *
                ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rc).card : ℝ) + conResGeoFloor rc) * w_tail_base)) :=
            mul_nonneg (mul_nonneg conBeta0Inv_pos.le (Real.exp_pos _).le) (mul_nonneg hNN (mul_nonneg hG0 hwTailBaseNN))
          have h1 := mul_le_of_le_one_right hProdNN hB0Le1
          have h2 := mul_le_mul hPreLe (mul_le_mul_of_nonneg_left hGeoW hNN) (mul_nonneg hNN (mul_nonneg hG0 hwTailBaseNN)) hCampPos.le
          have hEqL : conBeta0Inv * (egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
              (∏ i ∈ T_suf.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (T_suf.region i))) *
                (concreteRhoCell n j (band3RegionResCell (T_suf.region i)) + 1)) *
              (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T_suf.sig i d = true),
                localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
                  (concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d + 1)) *
              ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rc).card : ℝ) + conResGeoFloor rc) *
                (∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)))) * conBeta0Prod rc j) =
              (conBeta0Inv * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)))) *
              ((egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf) *
                ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rc).card : ℝ) + conResGeoFloor rc) * w_tail_base)) * conBeta0Prod rc j := by
            dsimp only [ampSuf, w_tail_base]; ring
          exact hEqL.le.trans (h1.trans (h2.trans_eq (by ring)))
        have hT2NN : 0 ≤ C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCampPos.le hEPos.le) (Real.rpow_nonneg hLPos.le _)) hAmpSufNN) hGBPos.le) (by positivity)) hwTailBaseNN
        linarith only [hTerm1, hTerm2, hT2NN]
      rw [mul_comm W_B3]
      have hPowNN : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) :=
        div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _)
      exact mul_le_mul (le_trans hTr hBarLe) (hΔPt z hzOpen) (abs_nonneg _)
        (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hEPos.le _) hGBPos.le) hPowNN) hwTailNN)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCampPos.le) hEPos.le) hLMfacPos.le) hAmpSufNN) hGBPos.le) hPowNN) hwTailBaseNN))
    -- Sum over `g₀` and `z`:
    have hSumAll : |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
            conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z| ≤
        ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).card : ℝ) * (S_end.card : ℝ) *
        (W_B3 * ((egloEClock p n j) ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
          2 * C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
            G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base)) := by
      calc _ ≤ ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, ∑ z ∈ S_end,
              |(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
                conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, ∑ _z ∈ S_end, _ :=
            Finset.sum_le_sum fun g₀ hg₀ => Finset.sum_le_sum fun z hz => hPerPair g₀ hg₀ z hz
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hNonNegIn : 0 ≤ W_B3 * ((egloEClock p n j) ^ ((1 : ℝ) / 100) * G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail +
        2 * C_amp * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * ampSuf *
          G_B * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * w_tail_base) := by
      have hAmpS0 : 0 ≤ ampSuf := hAmpSufNN
      have hWT0 : 0 ≤ w_tail_base := hwTailBaseNN
      exact mul_nonneg hWB3Pos.le (add_nonneg (by positivity) (by positivity))
    have hPlug := le_trans hSumAll (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR0RawLe (Nat.cast_nonneg _)) hNonNegIn)
    have hFVM_eq : stkResFV q n p.Mstk j = (egloL n) ^ 15 * egloEClock p n j := by
      unfold stkResFV stkCV; rw [Nat.sub_self, pow_zero, mul_one]
    have hWB3Eq : W_B3 = C_B3 * ((q.Bstk : ℝ) ^ L * stkResFV q n p.Mstk j) * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [W_B3]; rw [hFV1Eq]
    exact le_trans hPlug (stkP3_stkRes_outer_pieceB_alg_p3
      (M_poly := M_poly) (Mfac := q.Mfac)
      (fvM := stkResFV q n p.Mstk j)
      (vR := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j)
      (vREx := stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)
      (N_end := N_end) (S_card := (S_end.card : ℝ))
      (sigEnd := band1SigProbStep M_dir n j c_end σ_end)
      hn3
      (by dsimp only [M_poly]; omega) (by dsimp only [M_poly]; omega) (by dsimp only [M_poly]; omega)
      p.c0_pos p.eta1_pos hBstkPos hCB3Pos hCampPos hCgeo1_0 hcQ0 hCcrushPos
      hEPos hEClockB.2.1 hEClockB.2.2 rfl hGBPos hFVM_eq hWB3Eq rfl hWBarPos hFBarNN
      hVScR0NN hVScExR0NN hWCritR0NN (stkResVScale_nonneg _ _ _ _ _ _ _ _)
      hwTailNN hwTailBaseNN hAmpR0NN hAmpSufNN hAmpGe1
      hqSlEndPos (Nat.cast_nonneg _) hNendLeN2 (Nat.cast_nonneg _)
      (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (stkP3_band1SigProbStep_le_one_p3 _ _ _ _ _)
      hSendCardLe hExactProdLe hR0ExLeAmp hR0WLeAmp hwTailLeAmp hAmpProdSplit hBaseProdLe hWBarGeAmp
      h1All.2.2.2.2.2 hT2LeCrush hCrush)

  -- **PIECES C & D**: decompose `∑ g₀, ∑ z ∈ S_end, conResVRef(g₀ 2, z) * Δ_B3 z` over `(ij, r_res)`!
  have hPieceCD : |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| ≤
      (3 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by
    by_cases hEmpEnd : (paperRefinedCellPts hn p.R0 M_dir c_end).card = 0
    · have hE : paperRefinedCellPts hn p.R0 M_dir c_end = ∅ := Finset.card_eq_zero.mp hEmpEnd
      have hSE : S_end = ∅ := by dsimp [S_end]; unfold stateLabeledOpenSet; simp [hE]
      rw [hSE]; simp; positivity
    have hAreaEnd := hAreaAcc c_end hEndInRef hEmpEnd
    have hScEnd := hScaleSum c_end hEndInRef hAreaEnd.1
    let nonEmptySq := (Finset.univ : Finset (Fin m_micro × Fin m_micro)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩).Nonempty
    let S_sub : (Fin m_micro × Fin m_micro) → (Fin D₀ × Fin D₀) → Finset (Fin n × Fin n) := fun ij r_res =>
      (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩) σ_end).filter fun z =>
        (⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩) = r_res
    -- Exact partition of `S_end` into `S_sub ij r_res` (`ij ∈ nonEmptySq`, `r_res : Fin D₀ × Fin D₀`):
    have hSumPart : ∀ (F_z : Fin n × Fin n → ℝ),
        (∑ z ∈ S_end, F_z z) = ∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀, ∑ z ∈ S_sub ij r_res, F_z z := fun F_z => by
      have hMicroPart : S_end = nonEmptySq.biUnion fun ij =>
          stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩) σ_end := by
        ext z; simp only [S_end, nonEmptySq, stateLabeledOpenSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hzO, hzC⟩, hzSig⟩
          let ix : Fin m_micro := ⟨(m_micro * z.1.1) / n, (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left z.1.2 hm)⟩
          let iy : Fin m_micro := ⟨(m_micro * z.2.1) / n, (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left z.2.2 hm)⟩
          have hzM : z ∈ microSubCellPts hn p.R0 M_dir hm ⟨c_end, ix, iy⟩ :=
            (mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c_end, ix, iy⟩ z).mpr ⟨hzC, rfl⟩
          exact ⟨(ix, iy), ⟨z, hzM⟩, ⟨hzO, hzM⟩, hzSig⟩
        · rintro ⟨ij, _, ⟨hzO, hzM⟩, hzSig⟩
          exact ⟨⟨hzO, ((mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩ z).mp hzM).1⟩, hzSig⟩
      have hDisjM : (nonEmptySq : Set (Fin m_micro × Fin m_micro)).PairwiseDisjoint fun ij =>
          stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩) σ_end := by
        intro ij₁ _ ij₂ _ hNe; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1 h2
        have hm1 := ((mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c_end, ij₁.1, ij₁.2⟩ z).mp (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2).2
        have hm2 := ((mem_microSubCellPts_iff hn p.R0 M_dir hm ⟨c_end, ij₂.1, ij₂.2⟩ z).mp (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2).2
        exact hNe (hm1.symm.trans hm2)
      rw [hMicroPart, Finset.sum_biUnion hDisjM]
      refine Finset.sum_congr rfl fun ij _ => ?_
      exact (Finset.sum_fiberwise (stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩) σ_end)
        (fun z => ((⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩ : Fin D₀), (⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩ : Fin D₀))) F_z).symm
    -- Per-`(ij, r_res)` Fourier bound via `stkRes_microCell_resClass_b3Res_sum_le`:
    set ε_area : ℝ := certAreaErrConst M_dir / (n : ℝ)
    set osc_alpha : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) *
      (96 * (1 / (m_micro : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
       32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
       32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)))
    set Err_fourier : ℝ :=
      C_F0 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) +
      6 * ((K_ref : ℝ) * (640000 / c_beta)) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
      (12 * certAlphaDiscDerivMax * ε_area + 6 * osc_alpha) * (Real.log (n : ℝ) / (n : ℝ))
    have hEF0 : 0 ≤ Err_fourier := by
      dsimp only [Err_fourier, osc_alpha, ε_area]; unfold certAlphaDiscDerivMax certAreaErrConst; positivity
    have hWB30 : 0 ≤ W_B3 := by
      dsimp only [W_B3]; unfold stkResFV; have := stkCV_pos q hn2 1; positivity
    have hFourSub : ∀ ij ∈ nonEmptySq, ∀ r_res : Fin D₀ × Fin D₀,
        |∑ z ∈ S_sub ij r_res, Δ_B3 z| ≤ Err_fourier * egloScaleB n m_micro * qSlEnd := fun ij _ r_res => by
      have hTolAll : ∀ t ≤ j, 3 * c_Q * (egloEClock p n t) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := fun t ht => by
        have hEB := egloEClock_bounds p (k := t) (le_trans (by norm_num) hn2) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact le_trans ht hj.le)
        have h1 : (egloEClock p n t) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-((6 / 5 : ℝ) * (p.eta1 / 8))) := by
          have hP := Real.rpow_le_rpow (egloEClock_pos p n t).le hEB.2.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
          rwa [← Real.rpow_mul hnPos.le, show -(p.eta1 / 8) * (6 / 5 : ℝ) = -((6 / 5 : ℝ) * (p.eta1 / 8)) by ring] at hP
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h1All.2.1
      exact stkRes_microCell_resClass_b3Res_sum_le hM hDiv80k hMSize hn3 hD₀ hR0RB2 hRB2
        hmLeN hRB2Ratio hScaleRatio hnSize hj hcQ0 hcS0
        (by dsimp [ε_area]; unfold certAreaErrConst; positivity) h1All.2.2.2.1 hTolAll hCover
        hScaleSum hAreaAcc (hPosAreaNEAll n hnNe hn) (hQSlLo j hj.le)
        hInv1 hInvSt hNotQAll hNotQHatAll hNotS hNotSHat
        ⟨⟨c_end, ij.1, ij.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(c_end, ij.1, ij.2), Finset.mem_product.mpr ⟨hEndInRef, Finset.mem_univ _⟩, rfl⟩, hEndLive.1⟩⟩
        hEndLive.2 σ_end r_res
    -- Per-`g₀` smoothness + single-point + Fourier bound!
    set smoothFac : ℝ := (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L * ε_arith + C_glueC * (2 : ℝ) ^ L / (RB2 : ℝ)
    have hSmoothNN : 0 ≤ smoothFac := by dsimp only [smoothFac]; positivity
    have hPerG0 : ∀ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        |∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| ≤
        w_tail * (
          smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (S_end.card : ℝ) * W_B3 +
          C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
          3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) := fun g₀ _ => by
      set x := g₀ ⟨2, by omega⟩
      have hPull : (∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z) j * Δ_B3 z) =
          w_tail * ∑ z ∈ S_end, ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; rw [hConVRefEq]; ring
      rw [hPull, abs_mul, abs_of_nonneg hwTailNN]
      refine mul_le_mul_of_nonneg_left ?_ hwTailNN
      rw [hSumPart]
      -- Bound each `(ij, r_res)` summand cleanly!
      have hEachSub : ∀ ij ∈ nonEmptySq, ∀ r_res : Fin D₀ × Fin D₀,
          |∑ z ∈ S_sub ij r_res, ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z| ≤
          smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((S_sub ij r_res).card : ℝ) * W_B3 +
          (if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0) +
          C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (Err_fourier * egloScaleB n m_micro * qSlEnd) := fun ij hij r_res => by
        by_cases hNE : ((S_sub ij r_res).erase x).Nonempty
        · let z₀ := hNE.choose
          have hz0Mem : z₀ ∈ (S_sub ij r_res).erase x := hNE.choose_spec
          have hxz0 : x ≠ z₀ := (Finset.mem_erase.mp hz0Mem).1.symm
          have hz0In : z₀ ∈ S_sub ij r_res := (Finset.mem_erase.mp hz0Mem).2
          have hSplit : (∑ z ∈ S_sub ij r_res, ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z) =
              ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ) * (∑ z ∈ S_sub ij r_res, Δ_B3 z) -
              (if x ∈ S_sub ij r_res then ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ) * Δ_B3 x else 0) +
              ∑ z ∈ (S_sub ij r_res).erase x,
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) -
                 ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ)) * Δ_B3 z := by
            have hZeroX : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x x)).card : ℝ) = 0 := by
              have hE : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x x) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
                  dsimp only [stkResOuterConIdx] at hf
                  exact (stkP3_mem_conResGeo_tier0_iff.mp hf).2.1.1 rfl
              rw [hE, Finset.card_empty, Nat.cast_zero]
            by_cases hxIn : x ∈ S_sub ij r_res
            · rw [if_pos hxIn, ← Finset.add_sum_erase _ _ hxIn, hZeroX, zero_mul, zero_add]
              rw [← Finset.add_sum_erase (S_sub ij r_res) Δ_B3 hxIn, mul_add]
              simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
            · rw [if_neg hxIn, Finset.erase_eq_of_notMem hxIn, sub_zero]
              simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
          -- Smoothness bound for every `z ∈ (S_sub ij r_res).erase x`:
          have hDiffZ : ∀ z ∈ (S_sub ij r_res).erase x,
              |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) -
               ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ)| ≤
              smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := fun z hz => by
            have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
            have hzIn : z ∈ S_sub ij r_res := (Finset.mem_erase.mp hz).2
            have hzMic : z ∈ microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩ :=
              (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzIn).1).1).2
            have hz0Mic : z₀ ∈ microSubCellPts hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩ :=
              (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz0In).1).1).2
            have hCoord := microSubCellPts_coord_diff_le hn p.R0 M_dir hm ⟨c_end, ij.1, ij.2⟩ hzMic hz0Mic
            have hModEq : ((⟨z.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z.2.1 % D₀, Nat.mod_lt _ hD₀⟩) : Fin D₀ × Fin D₀) =
                (⟨z₀.1.1 % D₀, Nat.mod_lt _ hD₀⟩, ⟨z₀.2.1 % D₀, Nat.mod_lt _ hD₀⟩) :=
              (Finset.mem_filter.mp hzIn).2.trans (Finset.mem_filter.mp hz0In).2.symm
            have hMod1 : (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z₀.1.1 : ℤ) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by
                have h := congrArg (fun pr => pr.1.1) hModEq; exact_mod_cast h))
            have hMod2 : (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z₀.2.1 : ℤ) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by
                have h := congrArg (fun pr => pr.2.1) hModEq; exact_mod_cast h))
            have hD1 : |(((z.1.1 : ℤ) - (z₀.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) := by
              have h1 : (|(z.1.1 : ℤ) - (z₀.1.1 : ℤ)| : ℝ) ≤ ((n / m_micro : ℤ) : ℝ) := by exact_mod_cast hCoord.1
              have h2 : (|(z.1.1 : ℤ) - (z₀.1.1 : ℤ)| : ℝ) = |(((z.1.1 : ℤ) - (z₀.1.1 : ℤ) : ℤ) : ℝ)| := by push_cast; rfl
              have h3 : ((n / m_micro : ℤ) : ℝ) = ((n / m_micro : ℕ) : ℝ) := by norm_cast
              have h4 : ((n / m_micro : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) := by
                have hDiv : ((n / m_micro : ℕ) : ℝ) ≤ (n : ℝ) / (m_micro : ℝ) := by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]; exact_mod_cast Nat.div_mul_le_self n m_micro
                have hPow : (n : ℝ) / (m_micro : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := by
                  calc (n : ℝ) / (m_micro : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3) :=
                        div_le_div_of_nonneg_left hnPos.le (Real.rpow_pos_of_pos hnPos _) hmGePow
                    _ = (n : ℝ) ^ (1 - p.eta1 / 3) := by rw [Real.rpow_sub hnPos, Real.rpow_one]
                linarith only [hDiv, hPow, Real.rpow_nonneg hnPos.le (1 - p.eta1 / 3)]
              linarith only [h1, h2, h3, h4]
            have hD2 : |(((z.2.1 : ℤ) - (z₀.2.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) := by
              have h1 : (|(z.2.1 : ℤ) - (z₀.2.1 : ℤ)| : ℝ) ≤ ((n / m_micro : ℤ) : ℝ) := by exact_mod_cast hCoord.2
              have h2 : (|(z.2.1 : ℤ) - (z₀.2.1 : ℤ)| : ℝ) = |(((z.2.1 : ℤ) - (z₀.2.1 : ℤ) : ℤ) : ℝ)| := by push_cast; rfl
              have h3 : ((n / m_micro : ℤ) : ℝ) = ((n / m_micro : ℕ) : ℝ) := by norm_cast
              have h4 : ((n / m_micro : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3) := by
                have hDiv : ((n / m_micro : ℕ) : ℝ) ≤ (n : ℝ) / (m_micro : ℝ) := by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]; exact_mod_cast Nat.div_mul_le_self n m_micro
                have hPow : (n : ℝ) / (m_micro : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := by
                  calc (n : ℝ) / (m_micro : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3) :=
                        div_le_div_of_nonneg_left hnPos.le (Real.rpow_pos_of_pos hnPos _) hmGePow
                    _ = (n : ℝ) ^ (1 - p.eta1 / 3) := by rw [Real.rpow_sub hnPos, Real.rpow_one]
                linarith only [hDiv, hPow, Real.rpow_nonneg hnPos.le (1 - p.eta1 / 3)]
              linarith only [h1, h2, h3, h4]
            let c_v18 : Fin 17 → PaperRefinedCell p.R0 := fun j' =>
              band3RegionResCell (T_suf.region ⟨2 * (L - 18) + 2 * (j'.1 + 1), by have := j'.2; omega⟩)
            let c_m18 : Fin 18 → PaperRefinedCell p.R0 := fun j' =>
              band3RegionResCell (T_suf.region ⟨2 * (L - 18) + 2 * j'.1 + 1, by have := j'.2; omega⟩)
            have hP18Loc :
                ∀ y : Fin n × Fin n, y ≠ z → y ≠ z₀ →
                  |stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1)
                      (fun j' => paperRefinedStripPoly p.R0 M_dir hM (c_v18 j'))
                      (fun j' => paperRefinedStripPoly p.R0 M_dir hM (c_m18 j')) y z -
                    stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1)
                      (fun j' => paperRefinedStripPoly p.R0 M_dir hM (c_v18 j'))
                      (fun j' => paperRefinedStripPoly p.R0 M_dir hM (c_m18 j')) y z₀| ≤
                  ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) :=
              fun y hyz hyz0 =>
                hP18All n hnArith c_v18 c_m18
                  (fun j' => band3RegionResCell_mem (T_suf.region ⟨2 * (L - 18) + 2 * (j'.1 + 1), by have := j'.2; omega⟩))
                  (fun j' => band3RegionResCell_mem (T_suf.region ⟨2 * (L - 18) + 2 * j'.1 + 1, by have := j'.2; omega⟩))
                  y z z₀ hyz hyz0 hMod1 hMod2 hD1 hD2
            have hSm := (conResGeo_tier0_smooth_of_arithP18 (R_bdy := R_bdy) hn3 hM hRB2 (le_trans hRB2LeR hRLeN) hRB2Eq hm hL19
              T_suf hMacSuf hCspPos.le hε0 hSpUp x z z₀ hxz hxz0 hP18Loc).2
            have hCoef0 : 0 ≤ (24 : ℝ) ^ (L - 18) * ε_arith + C_glueC / (RB2 : ℝ) :=
              add_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) _) hε0) (div_nonneg hCglueC0 hRB2Pos.le)
            calc |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) -
                  ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ)|
                ≤ ((24 : ℝ) ^ (L - 18) * ε_arith + C_glueC / (RB2 : ℝ)) *
                    ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ L / ((n : ℝ) ^ 2) := hSm
              _ ≤ ((24 : ℝ) ^ (L - 18) * ε_arith + C_glueC / (RB2 : ℝ)) *
                    ((2 : ℝ) ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) / ((n : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB2Log hCoef0) (sq_nonneg (n : ℝ))
              _ = smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) := by dsimp only [smoothFac]; ring
          have hP1 : |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ) * (∑ z ∈ S_sub ij r_res, Δ_B3 z)| ≤
              C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (Err_fourier * egloScaleB n m_micro * qSlEnd) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul (hConGeoCardLe x z₀) (hFourSub ij hij r_res) (abs_nonneg _) (by positivity)
          have hP2 : |if x ∈ S_sub ij r_res then ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ) * Δ_B3 x else 0| ≤
              if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0 := by
            split_ifs with hxIn
            · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hxOp : x ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxIn).1).1).1
              exact mul_le_mul (hConGeoCardLe x z₀) (hΔPt x hxOp) (abs_nonneg _) (by positivity)
            · simp
          have hP3 : |∑ z ∈ (S_sub ij r_res).erase x,
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) -
                 ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z₀)).card : ℝ)) * Δ_B3 z| ≤
              smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((S_sub ij r_res).card : ℝ) * W_B3 := by
            calc _ ≤ ∑ z ∈ (S_sub ij r_res).erase x, (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) :=
                  le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z hz => by
                    rw [abs_mul]
                    have hzOp : z ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).1).1).1
                    exact mul_le_mul (hDiffZ z hz) (hΔPt z hzOp) (abs_nonneg _) (mul_nonneg hSmoothNN (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _))))
              _ = (((S_sub ij r_res).erase x).card : ℝ) * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((S_sub ij r_res).card : ℝ) * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _))
                    (mul_nonneg (mul_nonneg hSmoothNN (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _))) hWB30)
              _ = _ := by ring
          rw [hSplit]
          have hTri := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add hP1 hP2)) hP3)
          linarith only [hTri]
        · -- Empty `(S_sub ij r_res).erase x`: every `z ∈ S_sub ij r_res` has `z = x`, so `conResGeo(x, z) = ∅`!
          have hZero : ∑ z ∈ S_sub ij r_res, ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have hzx : z = x := by
                by_contra hNe; exact hNE ⟨z, Finset.mem_erase.mpr ⟨hNe, hz⟩⟩
              subst hzx
              have hE : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x x) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
                  dsimp only [stkResOuterConIdx] at hf
                  exact (stkP3_mem_conResGeo_tier0_iff.mp hf).2.1.1 rfl
              rw [hE, Finset.card_empty, Nat.cast_zero, zero_mul]
          rw [hZero, abs_zero]
          have hPowDiv0 : 0 ≤ (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) :=
            div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _)
          have h1 : 0 ≤ smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((S_sub ij r_res).card : ℝ) * W_B3 :=
            mul_nonneg (mul_nonneg (mul_nonneg hSmoothNN hPowDiv0) (Nat.cast_nonneg _)) hWB30
          have h2 : 0 ≤ if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0 := by
            split_ifs
            · exact mul_nonneg (mul_nonneg hCgeo1_0 hPowDiv0) hWB30
            · exact le_rfl
          have h3 : 0 ≤ C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (Err_fourier * egloScaleB n m_micro * qSlEnd) :=
            mul_nonneg (mul_nonneg hCgeo1_0 hPowDiv0) (mul_nonneg (mul_nonneg hEF0 (egloScaleB_pos n m_micro).le) hqSlEndPos.le)
          exact add_nonneg (add_nonneg h1 h2) h3
      -- Sum `hEachSub` over `ij ∈ nonEmptySq` and `r_res : Fin D₀ × Fin D₀`:
      have hCardSum : (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀, ((S_sub ij r_res).card : ℝ)) = (S_end.card : ℝ) := by
        have h1 := hSumPart (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; exact h1.symm
      have hIndSum : (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀, if x ∈ S_sub ij r_res then (1 : ℝ) else 0) ≤ 1 := by
        have h1 := hSumPart (fun z => if z = x then (1 : ℝ) else 0)
        have hSub1 : ∀ ij r_res, (∑ z ∈ S_sub ij r_res, if z = x then (1 : ℝ) else 0) = if x ∈ S_sub ij r_res then (1 : ℝ) else 0 := fun ij r_res => by
          simp [Finset.sum_ite_eq']
        simp_rw [hSub1] at h1; rw [← h1, Finset.sum_ite_eq']; split_ifs <;> norm_num
      have hFourSum : (∑ ij ∈ nonEmptySq, ∑ _r_res : Fin D₀ × Fin D₀,
            C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (Err_fourier * egloScaleB n m_micro * qSlEnd)) ≤
          3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd := by
        have hScN2 : (nonEmptySq.card : ℝ) * egloScaleB n m_micro ≤ 3 * (n : ℝ) ^ 2 :=
          le_trans hScEnd (by dsimp only [N_end] at hNendLeN2; linarith only [hNendLeN2])
        calc _ = ((D₀ : ℝ) ^ 2) * C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
                ((nonEmptySq.card : ℝ) * egloScaleB n m_micro) * Err_fourier * qSlEnd := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          _ ≤ ((D₀ : ℝ) ^ 2) * C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
                (3 * (n : ℝ) ^ 2) * Err_fourier * qSlEnd :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScN2 (mul_nonneg (mul_nonneg (sq_nonneg _) hCgeo1_0) (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _)))) hEF0) hqSlEndPos.le
          _ = 3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd := by
              field_simp [hnPos.ne'] <;> ring
      have hTriAll : |∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀, ∑ z ∈ S_sub ij r_res,
            ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z| ≤
          (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
            smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((S_sub ij r_res).card : ℝ) * W_B3) +
          (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
            if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0) +
          (∑ ij ∈ nonEmptySq, ∑ _r_res : Fin D₀ × Fin D₀,
            C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (Err_fourier * egloScaleB n m_micro * qSlEnd)) := by
        calc _ ≤ ∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
                |∑ z ∈ S_sub ij r_res, ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) * Δ_B3 z| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ _ := by simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun r_res _ => hEachSub ij hij r_res
      have hS1 : (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
            smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * ((S_sub ij r_res).card : ℝ) * W_B3) =
          smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (S_end.card : ℝ) * W_B3 := by
        rw [← hCardSum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hS2 : (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
            if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0) ≤
          C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 := by
        have hEq : (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀,
              if x ∈ S_sub ij r_res then C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 else 0) =
            (∑ ij ∈ nonEmptySq, ∑ r_res : Fin D₀ × Fin D₀, if x ∈ S_sub ij r_res then (1 : ℝ) else 0) *
            (C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        rw [hEq]; exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hCgeo1_0 (div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L) (sq_nonneg _))) hWB30) hIndSum
      linarith only [hTriAll, hS1, hS2, hFourSum]
    -- Sum `hPerG0` over `g₀ ∈ Valid(r₀, st)` using `hR0RawLe`, and bound the 3 terms (C1, C2, D) each by `(1 / 256) * p.c0 * (ln n / n) * (F_bar + 2 * W_bar)`:
    have hSumG0 : |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| ≤
        (2 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₀ j + 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r₀ j) * w_tail *
        (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (S_end.card : ℝ) * W_B3 +
         C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
         3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd) := by
      have h1 : |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
            ∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| ≤
          ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).card : ℝ) *
          (w_tail * (smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (S_end.card : ℝ) * W_B3 +
            C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
            3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd)) := by
        calc _ ≤ ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
                |∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, _ := Finset.sum_le_sum hPerG0
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hPowL0 : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := pow_nonneg (mul_nonneg (sq_nonneg _) hLogPos.le) L
      have hPowDiv0 : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2) := div_nonneg hPowL0 (sq_nonneg _)
      have hInNN : 0 ≤ smoothFac * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * (S_end.card : ℝ) * W_B3 +
          C_geo1 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) * W_B3 +
          3 * ((D₀ : ℝ) ^ 2) * C_geo1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * Err_fourier * qSlEnd :=
        add_nonneg
          (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hSmoothNN hPowDiv0) (Nat.cast_nonneg _)) hWB30)
            (mul_nonneg (mul_nonneg hCgeo1_0 hPowDiv0) hWB30))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _)) hCgeo1_0) hPowL0) hEF0) hqSlEndPos.le)
      have h2 := mul_le_mul_of_nonneg_right hR0RawLe (mul_nonneg hwTailNN hInNN)
      exact le_trans h1 (le_trans h2 (le_of_eq (by ring)))
    have hOscBd : osc_alpha ≤ C_osc * (egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3)) := by
      have hInvRB2Le : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(p.eta1 / 3)) :=
        le_trans hInvRB2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnGe1R (by linarith only [p.eta1_pos])) zero_le_two)
      have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hLogPos.le
      have hInvRB2Sq : 1 / ((RB2 : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ (-(p.eta1 / 3)) :=
        le_trans (one_div_le_one_div_of_le hRB2Pos (by have hR1 : (1 : ℝ) ≤ (RB2 : ℝ) := Nat.one_le_cast.mpr hRB2; nlinarith only [hR1])) hInvRB2Le
      have h1L : (1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) ≤ 4 * (egloL n) ^ 2 := by
        rw [div_le_iff₀ hLogPos, hLSq]; nlinarith only [hLogGe1]
      have h2L : (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 2 * (egloL n) ^ 2 := by
        rw [div_le_iff₀ hLogPos, hLSq]; nlinarith only [hLogGe1]
      have h3L : 1 / Real.log (n : ℝ) ≤ (egloL n) ^ 2 := by
        rw [div_le_iff₀ hLogPos, hLSq]; nlinarith only [hLogGe1]
      have hT1 : 96 * (1 / (m_micro : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) ≤ 384 * ((egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3))) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hInvM (by norm_num : (0 : ℝ) ≤ 96)) h1L (by positivity) (by positivity)).trans_eq (by ring)
      have hT2 : 32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ 128 * ((egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3))) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hInvRB2Le (by norm_num : (0 : ℝ) ≤ 32)) h2L (by positivity) (by positivity)).trans_eq (by ring)
      have hT3 : 32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 64 * ((egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3))) := by
        have hEq : 32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) = 32 * (1 / (RB2 : ℝ) ^ 2) * (1 / Real.log (n : ℝ)) := by ring
        rw [hEq]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hInvRB2Sq (by norm_num : (0 : ℝ) ≤ 32)) h3L (by positivity) (by positivity)).trans_eq (by ring)
      dsimp only [osc_alpha, C_osc]
      rw [show ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) * 600 * (egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3)) =
          (((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ)) * (600 * ((egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3)))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hPNN : 0 ≤ (egloL n) ^ 2 * (n : ℝ) ^ (-(p.eta1 / 3)) := by positivity
      linarith only [hT1, hT2, hT3, hPNN]
    have hFVM_eq : stkResFV q n p.Mstk j = (egloL n) ^ 15 * egloEClock p n j := by
      unfold stkResFV stkCV; rw [Nat.sub_self, pow_zero, mul_one]
    have hWB3Eq : W_B3 = C_B3 * ((q.Bstk : ℝ) ^ L * stkResFV q n p.Mstk j) * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [W_B3]; rw [hFV1Eq]
    have hεLe' : ε_arith ≤ ((1 / 256 : ℝ) * p.c0) / (2 * C_B3 * (q.Bstk : ℝ) ^ L * (24 : ℝ) ^ (L - 18) * (2 : ℝ) ^ L) := by
      have hEq24 : L - 18 = p.Mstk - 19 := by omega
      rw [hEq24]; unfold stkOuterEpsArithMax at hεLe; exact hεLe
    exact le_trans hSumG0 (stkP3_stkRes_outer_pieceCD_alg_p3
      (M_poly := M_poly) (Mfac := q.Mfac) (D₀ := D₀)
      (eps0 := certEps0) (K_ref := (K_ref : ℝ))
      (αDeriv := certAlphaDiscDerivMax) (areaErr := certAreaErrConst M_dir)
      (fvM := stkResFV q n p.Mstk j)
      (vR := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j)
      (vREx := stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j)
      (N_end := N_end) (S_card := (S_end.card : ℝ))
      (sigEnd := band1SigProbStep M_dir n j c_end σ_end)
      hn3 hRB2 (by dsimp only [M_poly]; omega) (by dsimp only [M_poly]; omega)
      p.c0_pos p.eta1_pos p.eta1_lt_one_div_seven p.eta1_le_eps0 p.heps0_pos
      hBstkPos hBstkGe1 hCB3Pos hCampPos hCgeo1_0 hCglueC0 hcQ0 hCcrushPos
      hCF0_0 hCosc0 (Nat.cast_nonneg _) hcBetaPos
      (by unfold certAlphaDiscDerivMax; positivity) (by unfold certAreaErrConst; positivity) hε0
      hEPos hEClockB.1 hEClockB.2.1 hEClockB.2.2 hFVM_eq hWB3Eq rfl hWBarPos hFBarNN
      hVScR0NN hVScExR0NN hWCritR0NN (stkResVScale_nonneg _ _ _ _ _ _ _ _)
      hwTailNN hwTailBaseNN hAmpR0NN hAmpSufNN hAmpGe1
      hqSlEndPos (hQSlLo j hj.le c_end hEndLive.1 hEndLive.2)
      (Nat.cast_nonneg _) hNendLeN2 (Nat.cast_nonneg _)
      (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (stkP3_band1SigProbStep_le_one_p3 _ _ _ _ _)
      rfl rfl hOscBd rfl hEF0
      hSendCardLe hExactProdLe hR0ExLeAmp hR0WLeAmp hwTailLeAmp hAmpProdSplit hBaseProdLe hWBarGeAmp
      hInvRB2 h1All.1 hεLe' hT3LeCrush hT4LeCrush hCrush)
  -- Combine Pieces A, B, C, D (`(1/256 + 1/256 + 3/256) = 5/256 ≤ 1/32 = 8/256`)!
  have hTriAll : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot)| ≤
      |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot) -
        ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * Δ_B3 z| +
      |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
          conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z| +
      |∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z| := by
    have hEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot)) =
        (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot) -
          ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
            ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * Δ_B3 z) +
        (∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st -
            conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j) * Δ_B3 z) +
        (∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResVRef hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) j * Δ_B3 z) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    conv_lhs => rw [hEq]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  rw [hBarEq]
  have hPieceA' : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, Δ_B3 (f lastSlot) -
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * Δ_B3 z| ≤
      (1 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) :=
    le_trans hPieceA (mul_le_mul_of_nonneg_left (by linarith only [hFBarNN, hWBarPos]) (by positivity))
  have hNNBar : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) := by positivity
  have hEqTot : (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) -
      ((1 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) +
       (1 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar) +
       (3 / 256 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar)) =
      (3 / 256 : ℝ) * (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (F_bar + 2 * W_bar)) := by ring
  linarith only [hTriAll, hPieceA', hPieceB, hPieceCD, hNNBar, hEqTot]

end NoThreeInLine.Closure
