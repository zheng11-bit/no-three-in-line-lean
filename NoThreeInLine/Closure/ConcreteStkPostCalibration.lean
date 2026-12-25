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
import NoThreeInLine.Closure.ConcreteConFinalDischarge
import NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge
import NoThreeInLine.Closure.ConcreteStkDevWindows
namespace NoThreeInLine.Closure

set_option maxRecDepth 131072
attribute [local implicit_reducible] StkResIdx.pathLen

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM


set_option maxHeartbeats 2600000

/-! ### 3. Unified `n ≥ N_cal` Scalar & Freedman Calibrations for Post-Activation `E_stk` (`exists_N_stkPost_calibrations`) -/

private lemma stkPost_common_cap (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ) :
    ∃ B : ℝ, 16 ≤ B ∧ x1 ≤ B ∧ x2 ≤ B ∧ x3 ≤ B ∧ x4 ≤ B ∧ x5 ≤ B ∧ x6 ≤ B ∧ x7 ≤ B ∧ x8 ≤ B ∧ x9 ≤ B ∧ x10 ≤ B ∧ x11 ≤ B ∧ x12 ≤ B := by
  refine ⟨max 16 (max x1 (max x2 (max x3 (max x4 (max x5 (max x6 (max x7 (max x8 (max x9 (max x10 (max x11 (x12)))))))))))), ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  all_goals simp only [le_max_iff, le_refl, or_true, true_or]

set_option maxHeartbeats 94500000 in
/-- **UNIFIED `n ≥ N_cal` POST-ACTIVATION CALIBRATIONS FOR `E_stk` (`exists_N_stkPost_calibrations`)**:
    Produces a single explicit `N_cal ≥ 100` certifying ALL scalar smallness bounds for
    `stkResDev_simple_leaf_b3Res_le`, `condExp_stkResPostZProc_le_zero`,
    `stkResPostZProc_jump_cap_on_good`, `stkResPostZProc_quadVar_step_le`, AND both
    Freedman excursion margins simultaneously (noting `m_micro / RB2 ≤ 4 * n^{-(2/3) p.eta1}`
    beats `L_mult^2 = (ln n)^{3 q.Mfac} * n^{p.eta1 / 2}` by `n^{-p.eta1 / 6}`)! -/
theorem exists_N_stkPost_calibrations
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {C_stk c_cell C_step : ℝ}
    (hCstk : 0 ≤ C_stk) (hcCellPos : 0 < c_cell) (hCstep : 0 ≤ C_step) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let D_R : ℝ := (D : ℝ)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let K_tot : ℕ := 3 * p.Mstk + 1
    let Dm_max : ℕ := K_op * D + K_op
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let c_cap : ℝ := 0.45 * certEpsDir
    let L_b1 : ℝ := p.uMax + 1
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    let C_w : ℝ := max 64 C_stk1
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
    let C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
    let C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
    let C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
    let C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
    let C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
    let C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
    let C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad + ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
    let C_lin : ℝ := ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)
    let C_gbT : ℝ := 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gbAll : ℝ := 4096 + 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
      ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
    let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
    let C_bar1 : ℝ := (q.Bstk : ℝ) ^ (p.Mstk - 1) * (8 : ℝ) ^ 2 +
      2 * conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
    let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
    let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
    let C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
    let C_gb_stk : ℝ := (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_rawJ : ℝ :=
      (p.Mstk : ℝ) * (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk) +
      (D_R + 2 * (D_R * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)) +
      (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_gb_stk) +
      (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk))
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref +
      C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W)
    let C_J : ℝ := (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) * C_rawJ + C_det
    let C_rate : ℝ := max 1 (max p.Cdir (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1))
    let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all
    let C_cre_pin : ℝ := 64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk
    let C_b1 : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)
    let C_gb : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_pt : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_rawQ : ℝ := 5 * (
      ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
      (D_R * C_b1) * ((K_op : ℝ) * D_R * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * D_R * C_rate * C_Fpl) + ((K_op : ℝ) * D_R * C_rate * C_Fpl) ^ 2) +
      C_gb * ((K_op : ℝ) * (D_R + 1) * C_rate * C_Fpl) +
      (C_pt * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2))
    let C_Q : ℝ := 3 * ((1 + (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2) * C_rawQ + C_det ^ 2)
    ∃ N_cal : ℕ, 100 ≤ N_cal ∧ 0 < C_J ∧ 0 < C_Q ∧ ∀ n ≥ N_cal,
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let Q_min : ℝ := (1 / 2 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / Q_min
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := p.Cdir / (n : ℝ)
      let H_sl_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
      let P_thin_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
      let ε_area : ℝ := certAreaErrConst M_dir / (n : ℝ)
      let c_Q : ℝ := egloCQ p q n
      let L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) ∧
      m_micro ≤ RB2 ∧
      4 ≤ RB2 ∧
      ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) ∧
      ε_area ≤ 1 / 2 ∧
      C_deltaQ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 ∧
      conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      P_thin_max ≤ (m_micro : ℝ) / (RB2 : ℝ) ∧
      Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ) ∧
      P_thin_max ≤ 1 ∧
      C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 ∧
      (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) ∧
      ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ∧
      (∀ j ≤ N,
        let δ_B3_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
        let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
        let H_max : ℝ := (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ))
        let prefFac : ℝ := 1 + 7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)))
        let stayErr : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
          ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
            (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))
        let creErr : ℝ := (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
          ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
        let crossLinErr : ℝ := (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
          ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
            (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))
        let pickErr : ℝ := (p.uMax / (n : ℝ)) * errPick * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
        let detErr : ℝ := C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
        let quadB3Err : ℝ := (K_op : ℝ) * δ_B3_max *
          (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) +
            C_join * (1 / (RB2 : ℝ)))
        let simpleErr : ℝ :=
          C_stk_all * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
            errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) +
          (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))
        let C_root : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
          C_ex + 3 * ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W)
        let L_e : ℝ := (egloL n) ^ (3 * q.Mfac) / egloEClock p n j
        3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta ∧
        errPick ≤ 1 / 10 ∧
        (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
          2 * simpleErr + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
          (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
          conK2Post q / (n : ℝ)) ∧
      C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ≤ 1 / 2 ∧
      8 * (Real.log (n : ℝ)) ^ 2 *
        (2 * C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 +
         C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult / 3) ≤ 1 := by
  intro p D D_R K_ref K_op K_tot Dm_max c_beta c_cap L_b1 C_con C_stk1 C_stk_all C_w
    C_deltaQ C_Q1 C_Qquad C_e1 C_stepB C_metz C_bStep C_Bquad C_PQB C_lin C_gbT C_gbAll
    C_self C_join C_bar1 C_ex C_W C_cv C_gb_stk C_pt_stk C_rawJ C_lip_ref C_lip_W C_det
    C_J C_rate C_Fpl C_cre_pin C_b1 C_gb C_pt C_rawQ C_Q
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEtaPos : (0 : ℝ) < p.eta1 := p.eta1_pos
  have hEtaTiny : p.eta1 ≤ (1 / 100 : ℝ) * certEps0 := by
    have h1 := (le_mul_of_one_le_left p.eta1_pos.le
      (le_trans (by norm_num : (1 : ℝ) ≤ 400) p.C3_ge_400)).trans p.C3_mul_eta1_le
    change p.eta1 ≤ (0.01 : ℝ) * certEps0 at h1
    exact h1.trans_eq (by norm_num)
  have hEtaLt1 : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  have hcCapPos : 0 < c_cap := by dsimp [c_cap]; unfold certEpsDir; positivity
  have hK2Pos : 0 < conK2Post q := conK2Post_pos q
  have hK1Pos : 0 < conK1Post q := conK1Post_pos q
  have hB0InvPos : 0 < conBeta0Inv := conBeta0Inv_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hCdirPos : 0 < p.Cdir := p.Cdir_pos
  have hUMaxPos : 0 < p.uMax := zero_lt_one.trans_le p.huMax_ge1
  have hPsi2 : (2 : ℝ) ≤ conPsiEff := conPsiEff_ge_two
  have hBstkPos : (0 : ℝ) < (q.Bstk : ℝ) := q.Bstk_pos
  have hCwPos : 0 < C_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hAreaPos : 0 < certAreaErrConst M_dir := by unfold certAreaErrConst; positivity
  have hCrate1 : 1 ≤ C_rate := le_max_left _ _
  have hDeltaQ0 : 0 ≤ C_deltaQ := by dsimp [C_deltaQ]; unfold certAlphaDiscStepLip; positivity
  have hLin0 : 0 ≤ C_lin := by
    dsimp [C_lin, C_bStep, C_metz, C_stepB, C_e1, L_b1]
    have : (0 : ℝ) ≤ max (160000 : ℝ) (D_R * p.Cdir + C_metz) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  have hPQB0 : 0 ≤ C_PQB := by
    dsimp [C_PQB, C_Qquad, C_Q1, C_Bquad, C_bStep, C_metz, C_stepB, C_e1, L_b1]
    unfold certAlphaDiscStepLip
    have : (0 : ℝ) ≤ max (160000 : ℝ) (D_R * p.Cdir + C_metz) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  have hSelf0 : 0 ≤ C_self := by dsimp [C_self, C_gbAll, C_stk1, C_con]; positivity
  have hJoin0 : 0 ≤ C_join := by dsimp [C_join, C_stk_all]; positivity
  have hBar1_0 : 0 ≤ C_bar1 := by dsimp [C_bar1]; positivity
  have hW0 : 0 ≤ C_W := by dsimp [C_W]; positivity
  have hCvPos : 0 < C_cv := pow_pos hBstkPos _
  have hLref0 : 0 ≤ C_lip_ref := by dsimp only [C_lip_ref]; positivity
  have hLWPos : 0 < C_lip_W := by
    have hu : 0 < ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide : 0 < 3) _) _) _)
    dsimp only [C_lip_W]
    positivity
  have hDetPos : 0 < C_det := by
    have hs : 0 ≤ C_stk_all := pow_nonneg (by norm_num : (0 : ℝ) ≤ 9000000) _
    dsimp only [C_det]
    positivity
  have hDet0 := hDetPos.le
  have hCJPos : 0 < C_J := by
    refine add_pos_of_nonneg_of_pos ?_ hDetPos
    dsimp only [C_rawJ, C_gb_stk, C_pt_stk, C_gbT, C_ex, C_stk_all]; positivity
  have hCJ0 := hCJPos.le
  have hCQPos : 0 < C_Q := by
    refine mul_pos (by norm_num : (0 : ℝ) < 3) (add_pos_of_nonneg_of_pos ?_ (sq_pos_of_pos hDetPos))
    dsimp only [C_rawQ, C_Fpl, C_cre_pin, C_b1, C_gb, C_pt, C_gbT, C_ex, C_stk_all]; positivity
  have hCQ0 := hCQPos.le
  let δ_min : ℝ := p.eta1 / 40
  have hδPos : 0 < δ_min := div_pos hEtaPos (by norm_num)
  let K_cQ : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hKcQ0 : 0 ≤ K_cQ := Nat.cast_nonneg _
  let K_sl : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1
  have hKslPos : 0 < K_sl := by dsimp [K_sl]; unfold certAlphaDiscDerivMax; positivity
  let K_d : ℕ := A_stk + 3 * q.Mfac + 45
  let K_pcol : ℝ := (64 / (3 * c_cell)) * 6 + (64 / 3) * (6 / c_cell)
  let K_pair : ℝ := K_pcol + 8 / c_cell + 4 * (p.Cdir + 2 * K_sl) ^ 2
  let K_errP : ℝ := 2 * certAreaErrConst M_dir + (6 / c_beta) * K_cQ
  let P_facMax : ℝ := 1 + 7680000 * ((24 : ℝ) ^ p.Mstk + 1) * 2
  let K_stay : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) +
    ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * 2) *
      ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1))
  let K_cre : ℝ := (p.Mstk : ℝ) * (2 * (p.uMax / c_beta)) *
    ((K_op : ℝ) * (D_R * p.Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
      (2 : ℝ) ^ D * C_self * 8)
  let K_cross : ℝ := C_lin * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
    (((K_op : ℝ) * conPsiEff + (K_op : ℝ) * D_R * p.Cdir + (K_op : ℝ)) * C_stk_all +
      (p.Mstk : ℝ) * (2 * (p.uMax / c_beta)) * ((2 : ℝ) ^ D * C_stk_all))
  let K_pick : ℝ := p.uMax * K_errP * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
  let K_detE : ℝ := C_PQB * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
  let K_quadB3 : ℝ := (K_op : ℝ) * C_stk * (C_bar1 * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) + 2 * C_join)
  let K_simp : ℝ := 2 * (C_stk_all * ((2 * p.uMax / c_beta) + K_errP * certAlphaDiscDerivMax) +
    (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * 2)
  let K_root : ℝ := (2 / c_cell) *
    ((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
      C_ex + 3 * C_cv * (C_ex + 2 * C_W))
  let K_remW : ℝ :=
    P_facMax * (K_stay + K_cre) + K_cross + K_pick + K_detE + K_quadB3 + K_simp + C_step + K_root +
    (p.Mstk : ℝ) * p.uMax * K_errP * C_cv + C_step
  obtain ⟨M_all, hBound0, hBound1, hBound2, hBound3, hBound4, hBound5, hBound6, hBound7, hBound8, hBound9, hBound10, hBound11, hBound12⟩ :=
    stkPost_common_cap (2 * certAreaErrConst M_dir)
      (4 * C_deltaQ)
      (C_lin)
      (conK1Post q * (p.uMax + 1))
      ((p.c0 + conK2Post q))
      (K_sl)
      (C_stk)
      ((6 * K_cQ) / c_beta)
      (20 * K_errP)
      (K_remW / conK2Post q)
      (8 * C_J)
      (128 * (2 * C_Q + C_J))





  have hKrem0 : 0 ≤ K_remW := by
    dsimp [K_remW, P_facMax, K_stay, K_cre, K_cross, K_pick, K_detE, K_quadB3, K_simp, K_root,
      K_errP, K_pair, K_pcol, C_stk_all, C_ex, C_cv]
    unfold certAlphaDiscDerivMax; positivity
  have hMall0 : 0 ≤ M_all := le_trans (by norm_num : (0:ℝ) ≤ 16) hBound0

  obtain ⟨N_m, _, hNm⟩ := exists_N_const_mul_log_pow_le_rpow (C := M_all + 1) (δ := δ_min) hδPos K_d
  let N_cal : ℕ := max 100 N_m
  refine ⟨N_cal, le_max_left _ _, hCJPos, hCQPos, fun n hnGe => ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnM : N_m ≤ n := le_trans (le_max_right _ _) hnGe
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hMast : (M_all + 1) * (Real.log (n : ℝ)) ^ K_d ≤ (n : ℝ) ^ δ_min := hNm n hnM
  have hSmall : ∀ (C : ℝ) (k : ℕ) (δ : ℝ), 0 ≤ C → C ≤ M_all → k ≤ K_d → δ_min ≤ δ →
      C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ 1 := fun C k δ hC0 hCLe hkLe hδLe => by
    rw [Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]
    calc C * (Real.log (n : ℝ)) ^ k
        ≤ (M_all + 1) * (Real.log (n : ℝ)) ^ K_d :=
          mul_le_mul (hCLe.trans (le_add_of_nonneg_right zero_le_one)) (pow_le_pow_right₀ hLogGe1 hkLe) (pow_nonneg hLogPos.le _) (add_nonneg hMall0 zero_le_one)
      _ ≤ (n : ℝ) ^ δ_min := hMast
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hn1 hδLe
  have hLGe1 : 1 ≤ egloL n := egloL_ge_one (by omega)
  have hLLeLog : egloL n ≤ Real.log (n : ℝ) := by
    unfold egloL
    calc Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hLogGe1 (by decide : 2 ≠ 0))
      _ = Real.log (n : ℝ) := Real.sqrt_sq hLogPos.le
  have hLPowLe : ∀ m : ℕ, (egloL n) ^ m ≤ (Real.log (n : ℝ)) ^ m := fun m =>
    pow_le_pow_left₀ (egloL_pos (by omega)).le hLLeLog m
  have hL15Le8 : (egloL n) ^ 15 ≤ (Real.log (n : ℝ)) ^ 8 := by
    calc (egloL n) ^ 15 ≤ (egloL n) ^ 16 := pow_le_pow_right₀ hLGe1 (by omega)
      _ = ((egloL n) ^ 2) ^ 8 := by rw [← pow_mul]
      _ = (Real.log (n : ℝ)) ^ 8 := by rw [egloL_sq_eq_log (by omega)]
  have hcQLe : egloCQ p q n ≤ K_cQ * (Real.log (n : ℝ)) ^ (25 : ℕ) := by
    unfold egloCQ egloCS egloCR
    have hEq : (egloL n) ^ 10 * (K_cQ * (egloL n) ^ 40) = K_cQ * ((egloL n) ^ 2) ^ 25 := by ring
    rw [hEq, egloL_sq_eq_log (by omega)]
  intro N m_micro RB2 Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max ε_area c_Q L_mult pairCap
  have h16LeEta : (16 : ℝ) ≤ (n : ℝ) ^ p.eta1 := by
    have h1 := hSmall 16 0 p.eta1 (by norm_num) hBound0
      (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [pow_zero, mul_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
    exact h1
  have hRB2Half : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
    have hFl : (n : ℝ) ^ p.eta1 - 1 ≤ (RB2 : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith only [hFl,h16LeEta]
  have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := lt_of_lt_of_le (by positivity) hRB2Half
  have hRB2Ge4 : 4 ≤ RB2 := by
    have h4R : (4 : ℝ) ≤ (RB2 : ℝ) := by linarith only [hRB2Half,h16LeEta]
    exact_mod_cast h4R
  have hInvRB2 : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-p.eta1) := by
    rw [Real.rpow_neg hnPos.le, div_le_iff₀ hRB2Pos]
    have h1 := mul_le_mul_of_nonneg_left hRB2Half (inv_nonneg.mpr (Real.rpow_pos_of_pos hnPos p.eta1).le)
    rw [show ((n : ℝ) ^ p.eta1)⁻¹ * ((1 / 2 : ℝ) * (n : ℝ) ^ p.eta1) = 1 / 2 by field_simp [(Real.rpow_pos_of_pos hnPos _).ne']] at h1
    linarith only [h1]
  have hMicroGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast (egloMicroGridM_pos p n)
  have hMicroLe : (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 (by positivity)
    have hC := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) by positivity)).le
    dsimp [m_micro]; unfold egloMicroGridM
    by_cases hM1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))
    · rw [max_eq_right hM1]; linarith only [hC,h1]
    · rw [max_eq_left (by omega)]; push_cast; linarith only [h1]
  have hMicroDivRB2 : (m_micro : ℝ) / (RB2 : ℝ) ≤ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1) := by
    rw [div_eq_mul_one_div]
    calc (m_micro : ℝ) * (1 / (RB2 : ℝ))
        ≤ (2 * (n : ℝ) ^ (p.eta1 / 3)) * (2 * (n : ℝ) ^ (-p.eta1)) :=
          mul_le_mul hMicroLe hInvRB2 (by positivity) (by positivity)
      _ = 4 * ((n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (-p.eta1)) := by ring
      _ = 4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1) := by rw [← Real.rpow_add hnPos]; congr 2; ring
  have hMicro2DivRB2 : (m_micro : ℝ) ^ 2 / (RB2 : ℝ) ≤ 8 * (n : ℝ) ^ (-(p.eta1 / 3)) := by
    have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
          show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
      linarith only [h1]
    rw [div_eq_mul_one_div]
    calc (m_micro : ℝ) ^ 2 * (1 / (RB2 : ℝ))
        ≤ (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) * (2 * (n : ℝ) ^ (-p.eta1)) :=
          mul_le_mul hSq hInvRB2 (by positivity) (by positivity)
      _ = 8 * ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (-p.eta1)) := by ring
      _ = 8 * (n : ℝ) ^ (-(p.eta1 / 3)) := by rw [← Real.rpow_add hnPos]; congr 2; ring
  have hmLeRB2 : m_micro ≤ RB2 := by
    have h4Le : (4 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have h1 := hSmall 4 0 ((2 / 3 : ℝ) * p.eta1) (by norm_num)
        (le_trans (by norm_num : (4 : ℝ) ≤ 16) hBound0)
        (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
      rw [pow_zero, mul_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
      exact h1
    have hR : (m_micro : ℝ) ≤ (RB2 : ℝ) := by
      calc (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := hMicroLe
        _ = (1 / 2 : ℝ) * (4 * (n : ℝ) ^ (p.eta1 / 3)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (p.eta1 / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4Le (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 := by rw [← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ (RB2 : ℝ) := hRB2Half
    exact_mod_cast hR
  have hMicro2RB2CubeEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
    have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
          show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
      linarith only [h1]
    have hCube : (RB2 : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * p.eta1) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRB2Le 3
      rwa [← Real.rpow_natCast ((n : ℝ) ^ p.eta1) 3, ← Real.rpow_mul hnPos.le,
           show p.eta1 * (3 : ℕ) = 3 * p.eta1 by push_cast; ring] at h1
    have h4Le : (4 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0 - (11 / 3 : ℝ) * p.eta1) := by
      have h1 := hSmall 4 0 ((955 / 1000 : ℝ) * certEps0 - (11 / 3 : ℝ) * p.eta1) (by norm_num)
        (le_trans (by norm_num : (4 : ℝ) ≤ 16) hBound0)
        (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
      rw [pow_zero, mul_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
      exact h1
    calc ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3)
        ≤ (4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) * (n : ℝ) ^ (3 * p.eta1) :=
          mul_le_mul hSq hCube (by positivity) (by positivity)
      _ = 4 * (n : ℝ) ^ ((11 / 3 : ℝ) * p.eta1) := by rw [mul_assoc, ← Real.rpow_add hnPos]; congr 2; ring
      _ ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0 - (11 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ ((11 / 3 : ℝ) * p.eta1) :=
          mul_le_mul_of_nonneg_right h4Le (by positivity)
      _ = (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hEpsHalf : ε_area ≤ 1 / 2 := by
    have h1 := hSmall (2 * certAreaErrConst M_dir) 0 1 (by positivity)
      hBound1
      (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [pow_zero, mul_one, Real.rpow_neg_one] at h1
    dsimp [ε_area]; rw [div_eq_mul_inv]; linarith only [h1]
  have hN1Div : Real.log (n : ℝ) / (n : ℝ) = (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-1 : ℝ) := by
    rw [pow_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hLogDeltaQ : C_deltaQ * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 := by
    have h1 := hSmall (4 * C_deltaQ) 1 1 (by positivity)
      hBound2
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [pow_one, Real.rpow_neg_one] at h1
    rw [show C_deltaQ * Real.log (n : ℝ) / (n : ℝ) = (4 * C_deltaQ * Real.log (n : ℝ) * (n : ℝ)⁻¹) / 4 by ring]
    linarith only [h1]
  have hClinLogN : C_lin * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have h1 := hSmall C_lin 1 1 hLin0
      hBound3
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rwa [hN1Div, ← mul_assoc]
  have hK1Sm : conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have h1 := hSmall (conK1Post q * (p.uMax + 1)) 1 1 (by positivity)
      hBound4
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rwa [hN1Div, ← mul_assoc]
  have hK2Sm : (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have h1 := hSmall (p.c0 + conK2Post q) 1 1 (by positivity)
      hBound5
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rwa [hN1Div, ← mul_assoc]
  have hThinLeInvRB2 : P_thin_max ≤ 1 / (RB2 : ℝ) := by
    have h1 := hSmall K_sl 1 (1 - p.eta1) hKslPos.le
      hBound6
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [pow_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
    have hPthinLeK : P_thin_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_nonneg hLogPos.le hnPos.le)
    refine le_trans hPthinLeK ?_
    rw [le_div_iff₀ hRB2Pos]
    calc K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (RB2 : ℝ)
        ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ p.eta1 := mul_le_mul_of_nonneg_left hRB2Le (by positivity)
      _ = (K_sl * Real.log (n : ℝ)) * ((n : ℝ) ^ p.eta1 / (n : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (1 - p.eta1) * ((n : ℝ) ^ p.eta1 / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ ((1 - p.eta1) + p.eta1) / (n : ℝ) := by rw [← mul_div_assoc, ← Real.rpow_add hnPos]
      _ = 1 := by rw [sub_add_cancel, Real.rpow_one, div_self hnPos.ne']
  have hThinRB2 : P_thin_max ≤ (m_micro : ℝ) / (RB2 : ℝ) :=
    le_trans hThinLeInvRB2 (div_le_div_of_nonneg_right hMicroGe1 hRB2Pos.le)
  have hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ) := by
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ P_thin_max := by
      dsimp [P_thin_max]
      have hGe1 : (1 : ℝ) ≤ 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax := by
        unfold certAlphaDiscDerivMax; linarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hC0Pos.le) hUMaxPos.le) hEtaPos.le]
      exact le_mul_of_one_le_left (div_nonneg hLogPos.le hnPos.le) hGe1
    exact le_trans h1 hThinLeInvRB2
  have hThinLe1 : P_thin_max ≤ 1 :=
    le_trans hThinLeInvRB2 (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ RB2 by omega)) hRB2Pos.le)
  have hCstk1Le : C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 :=
    hSmall C_stk A_stk (p.eta1 / 8) hCstk
      hBound7
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
  have hDetRate : (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) := by
    have h1 := hSmall 1 7 (1 - p.eta1) zero_le_one
      (le_trans (by norm_num : (1 : ℝ) ≤ 16) hBound0)
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [one_mul, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
    rw [le_div_iff₀ hRB2Pos]
    calc (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) * (RB2 : ℝ)
        ≤ (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ p.eta1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL15Le8 (by positivity)) hRB2Le (by positivity) (by positivity)
      _ = (Real.log (n : ℝ)) ^ 2 * ((Real.log (n : ℝ)) ^ 7 * ((n : ℝ) ^ p.eta1 / (n : ℝ))) := by ring
      _ ≤ (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (1 - p.eta1) * ((n : ℝ) ^ p.eta1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (sq_nonneg _)
      _ = (Real.log (n : ℝ)) ^ 2 * 1 := by
          rw [← mul_div_assoc, ← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one, div_self hnPos.ne']
      _ ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) := mul_le_mul_of_nonneg_left hMicroGe1 (sq_nonneg _)
  have hDetQV : ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
    have h1 := hSmall 1 17 (1 - p.eta1) zero_le_one
      (le_trans (by norm_num : (1 : ℝ) ≤ 16) hBound0)
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    rw [one_mul, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
    rw [le_div_iff₀ (mul_pos hnPos hRB2Pos)]
    have hSqL : ((egloL n) ^ 15) ^ 2 ≤ (Real.log (n : ℝ)) ^ 16 :=
      (pow_le_pow_left₀ (by positivity) hL15Le8 2).trans_eq (by rw [← pow_mul])
    calc ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 * ((n : ℝ) * (RB2 : ℝ))
        = ((egloL n) ^ 15) ^ 2 * ((Real.log (n : ℝ)) ^ 2 * ((RB2 : ℝ) / (n : ℝ))) := by field_simp [hnPos.ne'] <;> ring
      _ ≤ (Real.log (n : ℝ)) ^ 16 * ((Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ p.eta1 / (n : ℝ))) :=
          mul_le_mul hSqL (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRB2Le hnPos.le) (sq_nonneg _)) (by positivity) (by positivity)
      _ = Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ 17 * ((n : ℝ) ^ p.eta1 / (n : ℝ))) := by ring
      _ ≤ Real.log (n : ℝ) * ((n : ℝ) ^ (1 - p.eta1) * ((n : ℝ) ^ p.eta1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hLogPos.le
      _ = Real.log (n : ℝ) * 1 := by
          rw [← mul_div_assoc, ← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one, div_self hnPos.ne']
      _ ≤ Real.log (n : ℝ) * (m_micro : ℝ) := mul_le_mul_of_nonneg_left hMicroGe1 hLogPos.le
  -- Shared helpers for `L_mult`, `1 / Q_min`, `p_col_max`, `pairCap`:
  have hLMultLe : L_mult ≤ (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) :=
    mul_le_mul_of_nonneg_right (hLPowLe (3 * q.Mfac)) (Real.rpow_nonneg hnPos.le _)
  have hInvQMin : 1 / Q_min ≤ (2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) :=
    le_of_eq (by dsimp [Q_min]; rw [Real.rpow_neg hnPos.le]; field_simp [hcCellPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'])
  have hMomLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := extMomentOrder_le_sq_log_add_two (by omega : 3 ≤ n)
    have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
    linarith only [h1,hSq1]
  have hPcolLe : p_col_max ≤ K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
    have h1 : 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2) ≤ 6 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hA : 2 / ((n : ℝ) * (RB2 : ℝ)) ≤ 4 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [show 2 / ((n : ℝ) * (RB2 : ℝ)) = (2 / (n : ℝ)) * (1 / (RB2 : ℝ)) by ring]
        calc _ ≤ (2 / (n : ℝ)) * (2 * (n : ℝ) ^ (-p.eta1)) := mul_le_mul_of_nonneg_left hInvRB2 (by positivity)
          _ = 4 * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-p.eta1)) := by rw [Real.rpow_neg_one]; ring
          _ = 4 * (n : ℝ) ^ (-(1 + p.eta1)) := by rw [← Real.rpow_add hnPos]; congr 2; ring
      have hB : 1 / ((n : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [show 1 / ((n : ℝ) ^ 2) = (n : ℝ) ^ (-2 : ℝ) by rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]]
        linarith only [Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1] : (-2 : ℝ) ≤ -(1 + p.eta1)), Real.rpow_pos_of_pos hnPos (-(1 + p.eta1))]
      linarith only [hA,hB]
    have h2 : (extMomentOrder n : ℝ) / Q_min ≤ (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      rw [div_eq_mul_one_div]
      calc (extMomentOrder n : ℝ) * (1 / Q_min)
          ≤ (3 * (Real.log (n : ℝ)) ^ 2) * ((2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
            mul_le_mul hMomLe hInvQMin (by dsimp [Q_min]; positivity) (by positivity)
        _ = (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by ring
        _ ≤ (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaTiny,hEpsPos])) (by positivity)
    have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
    have hP1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 64 / (3 * c_cell) by positivity)
    have hP1' : (64 / (3 * c_cell)) * (6 * (n : ℝ) ^ (-(1 + p.eta1))) ≤
        (64 / (3 * c_cell)) * 6 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have := mul_le_mul_of_nonneg_left hSq1 (show 0 ≤ (64 / (3 * c_cell)) * 6 * (n : ℝ) ^ (-(1 + p.eta1)) by positivity)
      linarith only [this]
    have hP2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 64 / 3 by norm_num)
    dsimp only [p_col_max, K_pcol]; rw [mul_div_assoc (64 / 3 : ℝ) (extMomentOrder n : ℝ) Q_min]; linarith only [hP1,hP1',hP2]
  have hPairLe : pairCap ≤ K_pair * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
    have hCone4 : (2 + M_4cyc + M_cone) / Q_min ≤ (8 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hM1 : (1 : ℝ) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by positivity)
      have hM2 : M_cone ≤ M_4cyc := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEpsPos])
      have hTop : 2 + M_4cyc + M_cone ≤ 4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := by dsimp only [M_4cyc] at hM2 ⊢; linarith only [hM1,hM2]
      rw [div_eq_mul_one_div]
      calc (2 + M_4cyc + M_cone) * (1 / Q_min)
          ≤ (4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) * ((2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
            mul_le_mul hTop hInvQMin (by dsimp [Q_min]; positivity) (by positivity)
        _ = (8 / c_cell) * (n : ℝ) ^ (((21 / 1000 : ℝ) * certEps0) + (-(1 + (96 / 100 : ℝ) * certEps0))) := by
            rw [Real.rpow_add hnPos]; ring
        _ ≤ (8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaTiny,hEpsPos])) (by positivity)
        _ ≤ (8 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
            have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hLogGe1
            have := mul_le_mul_of_nonneg_left hSq1 (show 0 ≤ (8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1)) by positivity)
            linarith only [this]
    have hSqRates : 4 * (R1_max + H_sl_max + P_thin_max) ^ 2 ≤
        4 * (p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hSumR : R1_max + H_sl_max + P_thin_max ≤ (p.Cdir + 2 * K_sl) * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp [R1_max, H_sl_max, P_thin_max, K_sl]
        have hCdirLog : p.Cdir / (n : ℝ) ≤ p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hCdirPos.le hLogGe1) hnPos.le
        linarith only [hCdirLog, div_nonneg hLogPos.le hnPos.le]
      have hSq := pow_le_pow_left₀ (by dsimp [R1_max, H_sl_max, P_thin_max]; unfold certAlphaDiscDerivMax; positivity) hSumR 2
      have hN2 : ((Real.log (n : ℝ) / (n : ℝ)) ^ 2) ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [div_pow, div_eq_mul_inv, show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) by
          rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1,hEtaPos])) (sq_nonneg _)
      calc 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
          ≤ 4 * ((p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
            have : ((p.Cdir + 2 * K_sl) * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 = (p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := mul_pow _ _ _
            linarith only [this,hSq]
        _ ≤ 4 * ((p.Cdir + 2 * K_sl) ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
    dsimp only [pairCap, K_pair]; linarith only [hPcolLe,hCone4,hSqRates]
  refine ⟨hRB2Half, hmLeRB2, hRB2Ge4, hMicro2RB2CubeEps, hEpsHalf, hLogDeltaQ, hK1Sm, hK2Sm,
    hThinRB2, hLogNRB2, hThinLe1, hCstk1Le, hDetRate, hDetQV, fun j hjN => ?_, ?_, ?_⟩
  · intro δ_B3_max errPick H_max prefFac stayErr creErr crossLinErr pickErr detErr quadB3Err simpleErr C_root L_e
    have hEB := egloEClock_bounds p (k := j) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hjN)
    have hELo : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ egloEClock p n j := hEB.1
    have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) := hEB.2.1
    have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
    have hEPow65 : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
      calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow hEPos.le hEHi (by norm_num)
        _ = (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
    have hTolHalf : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := by
      have h1 := hSmall ((6 * K_cQ) / c_beta) 25 (3 * p.eta1 / 20) (by positivity)
        hBound8
        (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
      have h2 : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 3 * (K_cQ * (Real.log (n : ℝ)) ^ 25) * (n : ℝ) ^ (-(3 * p.eta1 / 20)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcQLe (by norm_num)) hEPow65 (Real.rpow_nonneg hEPos.le _) (by positivity)
      have h3 : 3 * (K_cQ * (Real.log (n : ℝ)) ^ 25) * (n : ℝ) ^ (-(3 * p.eta1 / 20)) =
          ((1 / 2 : ℝ) * c_beta) * (((6 * K_cQ) / c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) := by
        field_simp [hcBetaPos.ne'] <;> ring
      rw [h3] at h2; exact h2.trans (mul_le_of_le_one_right (by positivity) h1)
    have hErrPickPow : errPick ≤ K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
      have hA : 2 * ε_area ≤ 2 * certAreaErrConst M_dir * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
        dsimp [ε_area]
        rw [show 2 * (certAreaErrConst M_dir / (n : ℝ)) = 2 * certAreaErrConst M_dir * (n : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring]
        have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ hLogGe1
        have hP1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(3 * p.eta1 / 20)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1,hEtaPos])
        calc 2 * certAreaErrConst M_dir * (n : ℝ) ^ (-1 : ℝ)
            ≤ 2 * certAreaErrConst M_dir * ((Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) :=
              mul_le_mul_of_nonneg_left (le_trans hP1 (le_mul_of_one_le_left (Real.rpow_nonneg hnPos.le _) hL1)) (by positivity)
          _ = _ := by ring
      have hB : (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
          ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hcQLe (show 0 ≤ 6 / c_beta by positivity)) hEPow65
          (Real.rpow_nonneg hEPos.le _) (by positivity)
        linarith only [this]
      dsimp only [errPick, K_errP]; linarith only [hA,hB]
    have hErrPickLe : errPick ≤ 1 / 10 := by
      have hSm := hSmall (20 * K_errP) 25 (3 * p.eta1 / 20) (by dsimp [K_errP]; positivity)
        hBound9
        (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
      linarith only [hSm,hErrPickPow]
    have hSmallRemW :
        (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
          2 * simpleErr + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
          (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
          conK2Post q / (n : ℝ) := by
      rw [le_div_iff₀ hnPos]
      have hPowDec : ∀ (k : ℕ) (δ : ℝ), k ≤ K_d → δ_min ≤ δ →
          (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-δ_min) := fun k δ hk hδ =>
        mul_le_mul (pow_le_pow_right₀ hLogGe1 hk) (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hδ))
          (Real.rpow_nonneg hnPos.le _) (by positivity)
      set U : ℝ := (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-δ_min)
      have hU0 : 0 ≤ U := by dsimp [U]; positivity
      have hLeLe : L_e ≤ L_mult := by
        dsimp [L_e, L_mult]
        rw [div_le_iff₀ hEPos]
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) * egloEClock p n j := by
          have hP := mul_le_mul_of_nonneg_left hELo (Real.rpow_nonneg hnPos.le (p.eta1 / 4))
          rwa [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hP
        rw [mul_assoc]; exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hLGe1) _) h1
      have hLe0 : 0 ≤ L_e := div_nonneg (pow_nonneg (egloL_pos (by omega)).le _) hEPos.le
      have hnL : (n : ℝ) * L_e ≤ (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4) := by
        calc (n : ℝ) * L_e ≤ (n : ℝ) * L_mult := mul_le_mul_of_nonneg_left hLeLe hnPos.le
          _ ≤ (n : ℝ) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) := mul_le_mul_of_nonneg_left hLMultLe hnPos.le
          _ = (Real.log (n : ℝ)) ^ (3 * q.Mfac) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (p.eta1 / 4)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hnPos]
      have hProdNeg : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) * ((n : ℝ) * L_e) ≤ U := by
        calc _ ≤ ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) :=
              mul_le_mul_of_nonneg_left hnL (by positivity)
          _ = (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4)) := by
              rw [show ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) =
                ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 + p.eta1)) * (n : ℝ) ^ (1 + p.eta1 / 4)) by ring,
                ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
          _ ≤ U := hPowDec (3 * q.Mfac + 2) (3 * p.eta1 / 4) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
      have hLogN2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [div_eq_mul_inv, show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) by
          rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1,hEtaPos])) (sq_nonneg _)
      have hRateInvRB2 : (1 / (RB2 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_e) ≤ 2 * U := by
        have hCancel : (1 / (RB2 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_e) =
            (1 / (RB2 : ℝ)) * Real.log (n : ℝ) * L_e := by field_simp [hnPos.ne'] <;> ring
        rw [hCancel]
        calc _ ≤ (2 * (n : ℝ) ^ (-p.eta1)) * Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hInvRB2 hLogPos.le) (le_trans hLeLe hLMultLe) hLe0 (by positivity)
          _ = 2 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(3 * p.eta1 / 4))) := by
              rw [show (2 * (n : ℝ) ^ (-p.eta1)) * Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
                2 * (((Real.log (n : ℝ)) ^ (3 * q.Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 4))) by ring,
                ← pow_succ, ← Real.rpow_add hnPos]; congr 3; ring
          _ ≤ 2 * U := mul_le_mul_of_nonneg_left (hPowDec (3 * q.Mfac + 1) (3 * p.eta1 / 4) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])) (by norm_num)
      have hRatio : errPick / egloEClock p n j ≤ K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min) := by
        dsimp [errPick, ε_area, K_errP]; rw [add_div]
        have hA : 2 * (certAreaErrConst M_dir / (n : ℝ)) / egloEClock p n j ≤
            (2 * certAreaErrConst M_dir) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min) := by
          calc _ ≤ 2 * (certAreaErrConst M_dir / (n : ℝ)) / (n : ℝ) ^ (-(p.eta1 / 4)) :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnPos _) hELo
            _ = 2 * certAreaErrConst M_dir * (n : ℝ) ^ (-(1 - p.eta1 / 4)) := by
                rw [show 2 * (certAreaErrConst M_dir / (n : ℝ)) / (n : ℝ) ^ (-(p.eta1 / 4)) =
                  2 * certAreaErrConst M_dir * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (p.eta1 / 4)) by
                  rw [Real.rpow_neg hnPos.le, Real.rpow_neg_one]; field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos _).ne']]
                rw [← Real.rpow_add hnPos]; congr 2; ring
            _ ≤ 2 * certAreaErrConst M_dir * ((Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min)) :=
                mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos]))
                  (le_mul_of_one_le_left (Real.rpow_nonneg hnPos.le (-δ_min)) (one_le_pow₀ hLogGe1))) (by positivity)
            _ = _ := by ring
        have hB : (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) / egloEClock p n j ≤
            ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min) := by
          have hDivE : (egloEClock p n j) ^ ((6 : ℝ) / 5) / egloEClock p n j = (egloEClock p n j) ^ ((1 : ℝ) / 5) := by
            rw [div_eq_iff hEPos.ne', ← Real.rpow_add_one hEPos.ne']; norm_num
          have hE15 : (egloEClock p n j) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ (-δ_min) := by
            calc _ ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow hEPos.le hEHi (by norm_num)
              _ = (n : ℝ) ^ (-δ_min) := by rw [← Real.rpow_mul hnPos.le]; dsimp [δ_min]; congr 1; ring
          rw [mul_div_assoc, hDivE]
          have := mul_le_mul (mul_le_mul_of_nonneg_left hcQLe (show 0 ≤ 6 / c_beta by positivity)) hE15
            (Real.rpow_nonneg hEPos.le _) (by positivity)
          linarith only [this]
        linarith only [hA,hB]
      have hErrPickDivE : errPick * L_e ≤ K_errP * U := by
        have hEq : errPick * L_e = (errPick / egloEClock p n j) * (egloL n) ^ (3 * q.Mfac) := by dsimp [L_e]; ring
        rw [hEq]
        calc _ ≤ (K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min)) * (Real.log (n : ℝ)) ^ (3 * q.Mfac) :=
              mul_le_mul hRatio (hLPowLe (3 * q.Mfac)) (by positivity) (by dsimp [K_errP]; positivity)
          _ = K_errP * ((Real.log (n : ℝ)) ^ (3 * q.Mfac + 25) * (n : ℝ) ^ (-δ_min)) := by rw [pow_add]; ring
          _ ≤ K_errP * U := mul_le_mul_of_nonneg_left (hPowDec (3 * q.Mfac + 25) δ_min (by dsimp [K_d]; omega) le_rfl) (by dsimp [K_errP]; positivity)
      have hErrPickLogE : errPick * Real.log (n : ℝ) * L_e ≤ K_errP * U := by
        have hEq : errPick * Real.log (n : ℝ) * L_e = (errPick / egloEClock p n j) * (Real.log (n : ℝ) * (egloL n) ^ (3 * q.Mfac)) := by dsimp [L_e]; ring
        rw [hEq]
        calc _ ≤ (K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min)) * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (3 * q.Mfac)) :=
              mul_le_mul hRatio (mul_le_mul_of_nonneg_left (hLPowLe (3 * q.Mfac)) hLogPos.le) (by positivity) (by dsimp [K_errP]; positivity)
          _ = K_errP * ((Real.log (n : ℝ)) ^ (3 * q.Mfac + 26) * (n : ℝ) ^ (-δ_min)) := by
              rw [show (K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-δ_min)) * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (3 * q.Mfac)) =
                K_errP * (((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 25 * Real.log (n : ℝ)) * (n : ℝ) ^ (-δ_min)) by ring,
                ← pow_add, ← pow_succ]
          _ ≤ K_errP * U := mul_le_mul_of_nonneg_left (hPowDec (3 * q.Mfac + 26) δ_min (by dsimp [K_d]; omega) le_rfl) (by dsimp [K_errP]; positivity)
      have hHslLe : H_sl_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := le_rfl
      have hPthinLe : P_thin_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_nonneg hLogPos.le hnPos.le)
      have hR1Le : R1_max ≤ p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp [R1_max]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hCdirPos.le hLogGe1) hnPos.le
      have hDeltaB3Le : δ_B3_max ≤ Real.log (n : ℝ) / (n : ℝ) := by
        dsimp [δ_B3_max]
        calc C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
            ≤ C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
              mul_le_mul_of_nonneg_left hEHi (by positivity)
          _ = (C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8))) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hCstk1Le (by positivity)
          _ = _ := one_mul _
      have hPrefLe : prefFac ≤ P_facMax := by
        exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
          (show 1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)) ≤ 2 by linarith only [hClinLogN]) (by positivity))
      have hStayLe : stayErr * ((n : ℝ) * L_e) ≤ K_stay * U := by
        have hHP : H_sl_max * P_thin_max ≤ K_sl ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) := by
          have h1 := mul_le_mul hHslLe hPthinLe (by dsimp [P_thin_max]; unfold certAlphaDiscDerivMax; positivity) (by positivity)
          have h2 : K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (K_sl * (Real.log (n : ℝ) / (n : ℝ))) = K_sl ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
          rw [h2] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left hLogN2 (sq_nonneg _))
        have hA : ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) * ((n : ℝ) * L_e) ≤
            (((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair)) * U := by
          have hIn : (K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap ≤
              ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) := by
            have hHP' := mul_le_mul_of_nonneg_left hHP (Nat.cast_nonneg K_op)
            have := mul_le_mul_of_nonneg_left hPairLe (by positivity : (0 : ℝ) ≤ 2 * ((max 1 Dm_max : ℝ) ^ 3))
            linarith only [hHP',this]
          calc _ ≤ ((2 : ℝ) ^ (D * K_op) * C_stk_all) * (((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) *
                  ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)))) * ((n : ℝ) * L_e) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIn (by dsimp [C_stk_all]; positivity)) (by positivity)
            _ = (((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair)) *
                  ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) * ((n : ℝ) * L_e)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hProdNeg (by dsimp [K_pair, K_pcol, C_stk_all]; positivity)
        have hB : ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
              (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max)) * ((n : ℝ) * L_e) ≤
            (((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * 2) * ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1))) * U := by
          have hSum : H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max) ≤
              ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1)) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp only [H_max]
            have hR := mul_le_mul_of_nonneg_left hR1Le (show 0 ≤ 2 * D_R by positivity)
            have hA := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hHslLe hPthinLe) hR) hDeltaB3Le) (Nat.cast_nonneg K_op)
            linarith only [hA]
          calc _ ≤ ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
                  (((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1)) * (Real.log (n : ℝ) / (n : ℝ))) * ((n : ℝ) * L_e) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by positivity)) (by positivity)
            _ = ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1))) *
                  ((1 / (RB2 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_e)) := by ring
            _ ≤ ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * (2 * K_sl + 2 * D_R * p.Cdir + 1))) * (2 * U) :=
                mul_le_mul_of_nonneg_left hRateInvRB2 (by positivity)
            _ = _ := by ring
        dsimp only [stayErr, K_stay]; linarith only [hA,hB]
      have hCreLe : creErr * ((n : ℝ) * L_e) ≤ K_cre * U := by
        have hEP2 : 1 + errPick ≤ 2 := by linarith only [hErrPickLe]
        have hRateLe3 : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 3)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1,hEtaPos])) hLogPos.le
        have hM2Log : (m_micro : ℝ) ^ 2 / (RB2 : ℝ) ≤ 8 * ((Real.log (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 3))) := by
          calc _ ≤ 8 * (n : ℝ) ^ (-(p.eta1 / 3)) := hMicro2DivRB2
            _ ≤ 8 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg hnPos.le _) hLogGe1) (by norm_num)
        have hIn : (K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) ≤
            ((K_op : ℝ) * (D_R * p.Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + (2 : ℝ) ^ D * C_self * 8) *
              (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) := by
          have h1 : D_R * R1_max + P_thin_max ≤ (D_R * p.Cdir + K_sl) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) := by
            have := mul_le_mul_of_nonneg_left hR1Le (show (0 : ℝ) ≤ D_R from Nat.cast_nonneg D)
            exact le_trans (by linarith only [this,hPthinLe]) (mul_le_mul_of_nonneg_left hRateLe3 (show 0 ≤ D_R * p.Cdir + K_sl by positivity))
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K_op)) (show 0 ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all by dsimp [C_stk_all]; positivity)
          have h3 := mul_le_mul_of_nonneg_left hM2Log (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D * C_self)
          linarith only [h2,h3]
        have hPow3 : (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) * L_e ≤ U := by
          calc _ ≤ (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
                mul_le_mul_of_nonneg_left (le_trans hLeLe hLMultLe) (by positivity)
            _ = (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
                rw [show (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
                  ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) by ring,
                  ← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
            _ ≤ U := hPowDec (3 * q.Mfac + 1) (p.eta1 / 12) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
        have hErrPick0 : 0 ≤ errPick := by
          dsimp only [errPick, ε_area, c_Q]
          have hCQ0 : 0 ≤ egloCQ p q n := (egloCQ_pos p q (by omega)).le
          positivity
        have hErrNN : 0 ≤ 1 + errPick := by linarith only [hErrPick0]
        calc creErr * ((n : ℝ) * L_e)
            = ((p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / c_beta))) *
                (((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
                  (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) * L_e) := by
              dsimp [creErr]; field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
          _ ≤ ((p.Mstk : ℝ) * (2 * (p.uMax / c_beta))) *
                ((((K_op : ℝ) * (D_R * p.Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + (2 : ℝ) ^ D * C_self * 8) *
                  (Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3)))) * L_e) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEP2 (by positivity)) (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_right hIn hLe0)
                (by dsimp [R1_max, P_thin_max, C_stk_all]; unfold certAlphaDiscDerivMax; positivity) (by positivity)
          _ = K_cre * ((Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3))) * L_e) := by dsimp [K_cre]; ring
          _ ≤ K_cre * U := mul_le_mul_of_nonneg_left hPow3 (by dsimp [K_cre, C_stk_all]; positivity)
      have hCrossLe : crossLinErr * ((n : ℝ) * L_e) ≤ K_cross * U := by
        have hEP2 : 1 + errPick ≤ 2 := by linarith only [hErrPickLe]
        have hInvNLog : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
        have hIn : (H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
              (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all) ≤
            (((K_op : ℝ) * conPsiEff + (K_op : ℝ) * D_R * p.Cdir + (K_op : ℝ)) * C_stk_all +
              (p.Mstk : ℝ) * (2 * (p.uMax / c_beta)) * ((2 : ℝ) ^ D * C_stk_all)) * (Real.log (n : ℝ) / (n : ℝ)) := by
          have hA : H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max ≤
              ((K_op : ℝ) * conPsiEff + (K_op : ℝ) * D_R * p.Cdir + (K_op : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) := by
            dsimp [H_max]; have hRR := mul_le_mul_of_nonneg_left hR1Le (show 0 ≤ (K_op : ℝ) * D_R by positivity)
            have := mul_le_mul_of_nonneg_left hDeltaB3Le (Nat.cast_nonneg K_op); linarith only [hRR,this]
          have hB : (1 + errPick) * (p.uMax / ((n : ℝ) * c_beta)) ≤ (2 * (p.uMax / c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) := by
            rw [show p.uMax / ((n : ℝ) * c_beta) = (p.uMax / c_beta) * (1 / (n : ℝ)) by ring]
            calc _ ≤ 2 * ((p.uMax / c_beta) * (Real.log (n : ℝ) / (n : ℝ))) :=
                  mul_le_mul hEP2 (mul_le_mul_of_nonneg_left hInvNLog (by positivity)) (by positivity) (by norm_num)
              _ = _ := by ring
          have h1 := mul_le_mul_of_nonneg_right hA (show 0 ≤ C_stk_all by dsimp [C_stk_all]; positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg p.Mstk)) (show 0 ≤ (2 : ℝ) ^ D * C_stk_all by dsimp [C_stk_all]; positivity)
          linarith only [h1,h2]
        calc crossLinErr * ((n : ℝ) * L_e)
            ≤ (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
                ((((K_op : ℝ) * conPsiEff + (K_op : ℝ) * D_R * p.Cdir + (K_op : ℝ)) * C_stk_all +
                  (p.Mstk : ℝ) * (2 * (p.uMax / c_beta)) * ((2 : ℝ) ^ D * C_stk_all)) * (Real.log (n : ℝ) / (n : ℝ))) * ((n : ℝ) * L_e) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIn (by positivity)) (by positivity)
          _ = K_cross * (((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * L_e)) := by dsimp [K_cross]; ring
          _ ≤ K_cross * (((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) * ((n : ℝ) * L_e)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLogN2 (by positivity)) (by dsimp [K_cross, C_stk_all]; positivity)
          _ ≤ K_cross * U := mul_le_mul_of_nonneg_left hProdNeg (by dsimp [K_cross, C_stk_all]; positivity)
      have hPickLe : pickErr * ((n : ℝ) * L_e) ≤ K_pick * U := by
        have hEq : pickErr * ((n : ℝ) * L_e) =
            (p.uMax * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))) * (errPick * L_e) := by
          dsimp [pickErr]; field_simp [hnPos.ne'] <;> ring
        rw [hEq]
        calc _ ≤ (p.uMax * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))) * (K_errP * U) :=
              mul_le_mul_of_nonneg_left hErrPickDivE (by dsimp [C_stk_all]; positivity)
          _ = K_pick * U := by dsimp [K_pick]; ring
      have hDetELe : detErr * ((n : ℝ) * L_e) ≤ K_detE * U := by
        have hEq : detErr * ((n : ℝ) * L_e) = K_detE * (((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * L_e)) := by
          dsimp [detErr, K_detE]; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hLogN2 (by positivity)) hProdNeg)
          (by dsimp [K_detE, C_stk_all]; positivity)
      have hQuadB3Le : quadB3Err * ((n : ℝ) * L_e) ≤ K_quadB3 * U := by
        have hCancel : δ_B3_max * ((n : ℝ) * L_e) = C_stk * (Real.log (n : ℝ)) ^ (A_stk + 1) * (egloL n) ^ (3 * q.Mfac) := by
          dsimp [δ_B3_max, L_e]; field_simp [hnPos.ne', hEPos.ne'] <;> ring
        have hEq : quadB3Err * ((n : ℝ) * L_e) =
            (K_op : ℝ) * (δ_B3_max * ((n : ℝ) * L_e)) *
              (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) + C_join * (1 / (RB2 : ℝ))) := by
          dsimp [quadB3Err]; ring
        rw [hEq, hCancel]
        have hA : (Real.log (n : ℝ)) ^ (A_stk + 1) * (egloL n) ^ (3 * q.Mfac) * ((egloL n) ^ 15 * egloEClock p n j) ≤ U := by
          calc _ ≤ (Real.log (n : ℝ)) ^ (A_stk + 1) * (Real.log (n : ℝ)) ^ (3 * q.Mfac) * ((Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hLPowLe (3 * q.Mfac)) (by positivity))
                  (mul_le_mul hL15Le8 hEHi hEPos.le (by positivity)) (by positivity) (by positivity)
            _ = (Real.log (n : ℝ)) ^ (A_stk + 1 + 3 * q.Mfac + 8) * (n : ℝ) ^ (-(p.eta1 / 8)) := by
                rw [show (Real.log (n : ℝ)) ^ (A_stk + 1) * (Real.log (n : ℝ)) ^ (3 * q.Mfac) * ((Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8))) =
                  ((Real.log (n : ℝ)) ^ (A_stk + 1) * (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 8) * (n : ℝ) ^ (-(p.eta1 / 8)) by ring,
                  ← pow_add, ← pow_add]
            _ ≤ U := hPowDec (A_stk + 1 + 3 * q.Mfac + 8) (p.eta1 / 8) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
        have hB : (Real.log (n : ℝ)) ^ (A_stk + 1) * (egloL n) ^ (3 * q.Mfac) * (1 / (RB2 : ℝ)) ≤ 2 * U := by
          calc _ ≤ (Real.log (n : ℝ)) ^ (A_stk + 1) * (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (2 * (n : ℝ) ^ (-p.eta1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hLPowLe (3 * q.Mfac)) (by positivity)) hInvRB2 (by positivity) (by positivity)
            _ = 2 * ((Real.log (n : ℝ)) ^ (A_stk + 1 + 3 * q.Mfac) * (n : ℝ) ^ (-p.eta1)) := by rw [pow_add]; ring
            _ ≤ 2 * U := mul_le_mul_of_nonneg_left (hPowDec (A_stk + 1 + 3 * q.Mfac) p.eta1 (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ (K_op : ℝ) * C_stk * (C_bar1 * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) by dsimp [C_stk_all]; positivity)
        have h2 := mul_le_mul_of_nonneg_left hB (show 0 ≤ (K_op : ℝ) * C_stk * C_join by positivity)
        dsimp only [K_quadB3]; linarith only [h1,h2]
      have hSimpLe : (2 * simpleErr) * ((n : ℝ) * L_e) ≤ K_simp * U := by
        have hPow96 : (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * ((n : ℝ) * L_e) ≤ U := by
          calc _ ≤ (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) :=
                mul_le_mul_of_nonneg_left hnL (by positivity)
            _ = (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (-((96 / 100 : ℝ) * certEps0 - p.eta1 / 4)) := by
                rw [show (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) =
                  (Real.log (n : ℝ)) ^ (3 * q.Mfac) * ((n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (n : ℝ) ^ (1 + p.eta1 / 4)) by ring,
                  ← Real.rpow_add hnPos]; congr 2; ring
            _ ≤ U := hPowDec (3 * q.Mfac) ((96 / 100 : ℝ) * certEps0 - p.eta1 / 4) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
        have hErrLog : errPick * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_e) ≤ K_errP * U := by
          rw [show errPick * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_e) = errPick * Real.log (n : ℝ) * L_e by field_simp [hnPos.ne'] <;> ring]
          exact hErrPickLogE
        have h1 := mul_le_mul_of_nonneg_left hPow96 (show 0 ≤ 2 * C_stk_all * (2 * p.uMax / c_beta) by dsimp [C_stk_all]; positivity)
        have h2 := mul_le_mul_of_nonneg_left hErrLog (show 0 ≤ 2 * C_stk_all * certAlphaDiscDerivMax by dsimp [C_stk_all]; unfold certAlphaDiscDerivMax; positivity)
        have h3 := mul_le_mul_of_nonneg_left hRateInvRB2
          (show 0 ≤ 2 * ((K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join) by positivity)
        dsimp only [simpleErr, K_simp]; linarith only [h1,h2,h3]
      have hStep1Le : (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * ((n : ℝ) * L_e) ≤ C_step * U := by
        calc _ ≤ (C_step * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)))) * ((n : ℝ) * L_e) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogN2 hCstep) (by positivity)
          _ = C_step * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) * ((n : ℝ) * L_e)) := by ring
          _ ≤ C_step * U := mul_le_mul_of_nonneg_left hProdNeg hCstep
      have hRootLe : ((1 / Q_min) * C_root) * ((n : ℝ) * L_e) ≤ K_root * U := by
        have hCRootLe : C_root ≤ ((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
            C_ex + 3 * C_cv * (C_ex + 2 * C_W)) * (Real.log (n : ℝ)) ^ 8 := by
          have hL8Ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := one_le_pow₀ hLogGe1
          dsimp [C_root]
          have hA : (2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex ≤
              ((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex) * (Real.log (n : ℝ)) ^ 8 :=
            le_mul_of_one_le_right (by dsimp [C_stk_all, C_ex]; positivity) hL8Ge1
          have hB : 3 * ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W) ≤ (3 * C_cv * (C_ex + 2 * C_W)) * (Real.log (n : ℝ)) ^ 8 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL15Le8 (by norm_num : (0 : ℝ) ≤ 3))
              (show 0 ≤ C_cv by dsimp [C_cv]; positivity)) (show 0 ≤ C_ex + 2 * C_W by dsimp [C_ex]; positivity)
            linarith only [this]
          linarith only [hA,hB]
        have hPowR : (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (Real.log (n : ℝ)) ^ 8 * ((n : ℝ) * L_e) ≤ U := by
          calc _ ≤ (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (Real.log (n : ℝ)) ^ 8 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) :=
                mul_le_mul_of_nonneg_left hnL (by positivity)
            _ = (Real.log (n : ℝ)) ^ (3 * q.Mfac + 8) * (n : ℝ) ^ (-((96 / 100 : ℝ) * certEps0 - p.eta1 / 4)) := by
                rw [show (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (Real.log (n : ℝ)) ^ 8 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (1 + p.eta1 / 4)) =
                  ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 8) * ((n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (n : ℝ) ^ (1 + p.eta1 / 4)) by ring,
                  ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
            _ ≤ U := hPowDec (3 * q.Mfac + 8) ((96 / 100 : ℝ) * certEps0 - p.eta1 / 4) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
        calc ((1 / Q_min) * C_root) * ((n : ℝ) * L_e)
            ≤ ((2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) *
                (((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
                  C_ex + 3 * C_cv * (C_ex + 2 * C_W)) * (Real.log (n : ℝ)) ^ 8)) * ((n : ℝ) * L_e) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hInvQMin hCRootLe (by dsimp [C_root, C_stk_all, C_ex, C_cv]; positivity) (by positivity)) (by positivity)
          _ = K_root * ((n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) * (Real.log (n : ℝ)) ^ 8 * ((n : ℝ) * L_e)) := by dsimp [K_root]; ring
          _ ≤ K_root * U := mul_le_mul_of_nonneg_left hPowR (by dsimp [K_root, C_stk_all, C_ex, C_cv]; positivity)
      have hT3Le : ((p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac))) * (n : ℝ) ≤
          ((p.Mstk : ℝ) * p.uMax * K_errP * C_cv) * U := by
        have hCancel : ((p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac))) * (n : ℝ) =
            ((p.Mstk : ℝ) * p.uMax * C_cv) * (errPick * ((egloL n) ^ 15 * (egloL n) ^ (3 * q.Mfac))) := by
          field_simp [hnPos.ne'] <;> ring
        rw [hCancel]
        have hMid : errPick * ((egloL n) ^ 15 * (egloL n) ^ (3 * q.Mfac)) ≤ K_errP * U := by
          calc _ ≤ (K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) * ((Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ)) ^ (3 * q.Mfac)) :=
                mul_le_mul hErrPickPow (mul_le_mul hL15Le8 (hLPowLe (3 * q.Mfac)) (by positivity) (by positivity)) (by positivity) (by dsimp [K_errP]; positivity)
            _ = K_errP * ((Real.log (n : ℝ)) ^ (3 * q.Mfac + 33) * (n : ℝ) ^ (-(3 * p.eta1 / 20))) := by
                rw [show (K_errP * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) * ((Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ)) ^ (3 * q.Mfac)) =
                  K_errP * (((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 25 * (Real.log (n : ℝ)) ^ 8) * (n : ℝ) ^ (-(3 * p.eta1 / 20))) by ring,
                  ← pow_add, ← pow_add]
            _ ≤ K_errP * U := mul_le_mul_of_nonneg_left (hPowDec (3 * q.Mfac + 33) (3 * p.eta1 / 20) (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])) (by dsimp [K_errP]; positivity)
        have := mul_le_mul_of_nonneg_left hMid (show 0 ≤ (p.Mstk : ℝ) * p.uMax * C_cv by dsimp [C_cv]; positivity)
        linarith only [this]
      have hStep2Le : (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * (n : ℝ) ≤ C_step * U := by
        have hEq : ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) = (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; field_simp [hnPos.ne']
        rw [mul_assoc, hEq]
        exact mul_le_mul_of_nonneg_left (hPowDec 2 1 (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])) hCstep
      have hPrefStayCre : (prefFac * (stayErr + creErr)) * ((n : ℝ) * L_e) ≤ (P_facMax * (K_stay + K_cre)) * U := by
        have hSC0 : 0 ≤ stayErr + creErr := by
          have hCQ0 : 0 ≤ egloCQ p q n := (egloCQ_pos p q (by omega)).le
          have hPsi0 : 0 ≤ conPsiEff := by linarith only [hPsi2]
          dsimp only [stayErr, creErr, H_max, R1_max, H_sl_max, P_thin_max, δ_B3_max, errPick, ε_area, c_Q, pairCap, p_col_max, M_4cyc, M_cone, Q_min, C_stk_all]
          unfold certAlphaDiscDerivMax; positivity
        have hP0 : 0 ≤ P_facMax := by dsimp [P_facMax]; positivity
        calc (prefFac * (stayErr + creErr)) * ((n : ℝ) * L_e)
            ≤ (P_facMax * (stayErr + creErr)) * ((n : ℝ) * L_e) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrefLe hSC0) (by positivity)
          _ = P_facMax * (stayErr * ((n : ℝ) * L_e) + creErr * ((n : ℝ) * L_e)) := by ring
          _ ≤ P_facMax * (K_stay * U + K_cre * U) := mul_le_mul_of_nonneg_left (add_le_add hStayLe hCreLe) hP0
          _ = _ := by ring
      have hKremU : K_remW * U ≤ conK2Post q := by
        have hSm := hSmall (K_remW / conK2Post q) K_d δ_min (by positivity)
          hBound10
          le_rfl le_rfl
        have hEq : K_remW * U = conK2Post q * ((K_remW / conK2Post q) * (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-δ_min)) := by
          dsimp [U]; field_simp [hK2Pos.ne']
        rw [hEq]; exact mul_le_of_le_one_right hK2Pos.le hSm
      have hDist : ((prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
            2 * simpleErr + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
          (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * (n : ℝ) =
          (prefFac * (stayErr + creErr)) * ((n : ℝ) * L_e) +
          crossLinErr * ((n : ℝ) * L_e) + pickErr * ((n : ℝ) * L_e) + detErr * ((n : ℝ) * L_e) +
          quadB3Err * ((n : ℝ) * L_e) + (2 * simpleErr) * ((n : ℝ) * L_e) +
          (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * ((n : ℝ) * L_e) +
          ((1 / Q_min) * C_root) * ((n : ℝ) * L_e) +
          ((p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac))) * (n : ℝ) +
          (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * (n : ℝ) := by ring
      rw [hDist]
      have hKremEq : K_remW * U =
          (P_facMax * (K_stay + K_cre)) * U + K_cross * U + K_pick * U + K_detE * U + K_quadB3 * U +
          K_simp * U + C_step * U + K_root * U + ((p.Mstk : ℝ) * p.uMax * K_errP * C_cv) * U + C_step * U := by
        dsimp [K_remW]; ring
      linarith only [hPrefStayCre,hCrossLe,hPickLe,hDetELe,hQuadB3Le,hSimpLe,hStep1Le,hRootLe,hT3Le,hStep2Le,hKremEq,hKremU]
    exact ⟨hTolHalf, hErrPickLe, hSmallRemW⟩
  · -- Freedman margin `C_J * ((ln n)^2 * m_micro / RB2) * L_mult ≤ 1 / 2`:
    have h1 : ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ≤
        4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(5 / 12 : ℝ) * p.eta1) := by
      rw [mul_div_assoc]
      calc (Real.log (n : ℝ)) ^ 2 * ((m_micro : ℝ) / (RB2 : ℝ)) * L_mult
          ≤ (Real.log (n : ℝ)) ^ 2 * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMicroDivRB2 (sq_nonneg _)) hLMultLe (by dsimp [L_mult]; positivity) (by positivity)
        _ = 4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(5 / 12 : ℝ) * p.eta1) := by
            rw [show (Real.log (n : ℝ)) ^ 2 * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
              4 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (p.eta1 / 4)) by ring,
              ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
    have hSm := hSmall (8 * C_J) (3 * q.Mfac + 2) ((5 / 12 : ℝ) * p.eta1) (by positivity)
      hBound11
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    calc C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult
        = C_J * (((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult) := by ring
      _ ≤ C_J * (4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(5 / 12 : ℝ) * p.eta1)) := mul_le_mul_of_nonneg_left h1 hCJ0
      _ = (8 * C_J * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(5 / 12 : ℝ) * p.eta1)) / 2 := by ring
      _ ≤ 1 / 2 := by rw [show -(5 / 12 : ℝ) * p.eta1 = -((5 / 12 : ℝ) * p.eta1) by ring]; exact div_le_div_of_nonneg_right hSm (by norm_num)
  · -- Freedman exponent `8 * (ln n)^2 * (2 C_Q (ln n * m_micro / RB2) L_mult^2 + C_J ((ln n)^2 * m_micro / RB2) L_mult / 3) ≤ 1`:
    have hL2Sharp : L_mult ^ 2 = (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2) := by
      dsimp only [L_mult]
      rw [mul_pow, ← pow_mul, show 3 * q.Mfac * 2 = 2 * (3 * q.Mfac) by ring, pow_mul,
          egloL_sq_eq_log (by omega), ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 4)) 2, ← Real.rpow_mul hnPos.le,
          show p.eta1 / 4 * (2 : ℕ) = p.eta1 / 2 by push_cast; ring]
    have hP1S : (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 ≤
        4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
      rw [hL2Sharp, mul_div_assoc]
      calc Real.log (n : ℝ) * ((m_micro : ℝ) / (RB2 : ℝ)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2))
          ≤ Real.log (n : ℝ) * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroDivRB2 hLogPos.le) (by positivity)
        _ = 4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
            rw [show Real.log (n : ℝ) * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2)) =
              4 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (p.eta1 / 2)) by ring,
              ← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
    have hP2S : ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ≤
        4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
      rw [mul_div_assoc]
      calc (Real.log (n : ℝ)) ^ 2 * ((m_micro : ℝ) / (RB2 : ℝ)) * L_mult
          ≤ (Real.log (n : ℝ)) ^ 2 * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMicroDivRB2 (sq_nonneg _)) hLMultLe (by dsimp [L_mult]; positivity) (by positivity)
        _ = 4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(5 / 12 : ℝ) * p.eta1) := by
            rw [show (Real.log (n : ℝ)) ^ 2 * (4 * (n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
              4 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (p.eta1 / 4)) by ring,
              ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ 4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt1,hEtaPos])) (by positivity)
    have hSm := hSmall (128 * (2 * C_Q + C_J)) (3 * q.Mfac + 4) (p.eta1 / 6) (by positivity)
      hBound12
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaTiny, hEtaLt1, hEpsPos])
    have hPow1Le2 : (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) ≤ (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) :=
      pow_le_pow_right₀ hLogGe1 (by omega)
    have hSum : 2 * C_Q * ((Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2) +
        C_J * (((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult) / 3 ≤
        4 * (2 * C_Q + C_J) * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
      have hA := mul_le_mul_of_nonneg_left (le_trans hP1S (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow1Le2 (by norm_num)) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 6))))) (show 0 ≤ 2 * C_Q by positivity)
      have hB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP2S hCJ0) (by norm_num : (0 : ℝ) ≤ 3)
      have hB' : C_J * (4 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6))) / 3 ≤
          4 * C_J * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
        have : 0 ≤ C_J * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6)) := by positivity
        linarith only [this]
      linarith only [hA,hB,hB']
    have hMul8 := mul_le_mul_of_nonneg_left hSum (show 0 ≤ 8 * (Real.log (n : ℝ)) ^ 2 by positivity)
    have hEq4 : 8 * (Real.log (n : ℝ)) ^ 2 * (4 * (2 * C_Q + C_J) * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 6))) =
        32 * (2 * C_Q + C_J) * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 4) * (n : ℝ) ^ (-(p.eta1 / 6)) := by
      rw [show (Real.log (n : ℝ)) ^ (3 * q.Mfac + 4) = (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) by
        rw [← pow_add]; congr 1; omega]
      ring
    have hEqLHS : 8 * (Real.log (n : ℝ)) ^ 2 *
        (2 * C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 +
         C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult / 3) =
        8 * (Real.log (n : ℝ)) ^ 2 *
        (2 * C_Q * ((Real.log (n : ℝ) * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult ^ 2) +
         C_J * (((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * L_mult) / 3) := by ring
    rw [hEqLHS]
    linarith only [hMul8, hEq4, hSm, show (0 : ℝ) ≤ (2 * C_Q + C_J) * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 4) * (n : ℝ) ^ (-(p.eta1 / 6)) by positivity]



end NoThreeInLine.Closure
