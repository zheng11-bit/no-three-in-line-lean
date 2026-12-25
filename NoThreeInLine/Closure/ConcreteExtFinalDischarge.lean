import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtBand2SubstAndFinal
import NoThreeInLine.Closure.ConcreteGloRSAndDrift

/-!
# Concrete Zero-Parameter Discharge of `I_ext` (`ConcreteExtFinalDischarge`)

Eliminates EVERY remaining calibration, geometry, survival-cancellation, and Band-2 substantial-cell
Freedman/drift hypothesis from `ConcreteExtBand2SubstAndFinal.concretePaperSpecFull_extActual_firstFailure_tail`
at the exact schedule `certScheduleBaseActual` (`uMax = 165000`, `R0`, `C0`, `eta1`, `RB2 = ⌊n^{eta1}⌋`):

1. **Elementary Asymptotic Helpers & Parameter Calibrations**:
   - Proves `certScheduleBaseActual_hHbarSmall` (`h_bar ≤ 1/10` and `(1 + h_bar)^N ≤ 101/100`),
     `exists_N_ext_calibrations` (all 3 conjuncts of `hCalGraz`, all 8 conjuncts of `hCal`, plus
     `hR0RB2`, `hRB2Pos`, `hRB2Log`, `hnSize`, `hnDir`, `hLowPlusSubLe1`).
2. **Active-Cell Liveness & Exact Band-3 + `pSub` Survival Cancellation**:
   - Proves `mem_livePts_of_live_le_exitTick` and `concretePaperSpecFull_liveBeforeActive`;
   - Defines `extHLo` from pointwise depth-1 Band-3 tracking `|band3DelProb - α'_disc * ln n / n| ≤ δ_Y`
     (`n * δ_Y ≤ 1 / (ln n)^2`) and discharges `hh0`, `hhMax`, `hHazB3`, and `hCancel` (`E_b3 = 1`).
3. **Complete `Band2SubstParamsValid` Discharge**:
   - Instantiates all 12 per-pair parameters (`B_geom`, `M_v`, `M_t`, `B_raw`, `B_scale`, `qSl_min`,
     `A_max`, `B3_rate`, `U_open`, `V_max`, `lam`, `E_drift`) with `L_ch = (ln n)^2` and
     `R_F = n^{0.80 * certEps0}`, discharging `hGoodState`, `hDriftUpper` (via
     `frozenRescaled_oneStep_driftUpper_le` + `sum_stateLabeledDriftErrSigned_le_of_b3Sum`),
     `hVarBudget`, `hRatio`, and `hBarrierAbsorb`!
4. **Master Discharged `I_ext` First-Failure Tail (`concretePaperSpecFull_extActual_tail_discharged`)**:
   - Produces an explicit vanishing tail `p_ext : ℕ → ℝ` (`Tendsto p_ext atTop (nhds 0)`) bounding
     `μ.probOf (prefixStop (ruleExtActual ...) ≤ N ∧ prefixStop (ruleExtActual ...) ≤ prefixStop rStop)`
     given ONLY the live-window `qSl` lower bound (from `hPhase2Cert`), `rStop` covering
     `ruleGloCore` + `ruleExtActual`, and pointwise depth-1 Band-3 tracking `≤ δ_Y`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Elementary Asymptotic Helpers & `certScheduleBaseActual` Constants -/

lemma real_log_le_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)) (by linarith)
  rw [Real.log_rpow hx] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hδ).le
  have hSimp : (1 / δ) * (δ * Real.log x) = Real.log x := by field_simp [hδ.ne']
  linarith

lemma exists_N_const_le_rpow {C δ : ℝ} (hδ : 0 < δ) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ n ≥ N0, C ≤ (n : ℝ) ^ δ := by
  let C1 : ℝ := max C 1
  have hC1 : 1 ≤ C1 := le_max_right C 1
  let N0 : ℕ := max 3 (Nat.ceil (C1 ^ (1 / δ)) + 1)
  refine ⟨N0, le_max_left _ _, fun n hnGe => ?_⟩
  have hCeil : C1 ^ (1 / δ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (C1 ^ (1 / δ)) ≤ n := by
      have := le_trans (le_max_right _ _) hnGe; dsimp only [N0] at *; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  calc C ≤ C1 := le_max_left C 1
    _ = (C1 ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hCeil hδ.le

lemma exists_N_const_mul_log_pow_le_rpow {C δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ n ≥ N0, C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ δ := by
  let C1 : ℝ := max C 0
  have hC1 : 0 ≤ C1 := le_max_right C 0
  let δ1 : ℝ := δ / (2 * (k + 1 : ℕ))
  have hδ1Pos : 0 < δ1 := by dsimp only [δ1]; positivity
  let A : ℝ := C1 * (1 / δ1) ^ k
  obtain ⟨N0, hN03, hN0⟩ := exists_N_const_le_rpow (C := A) (δ := δ / 2) (half_pos hδ)
  refine ⟨N0, hN03, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans hN03 hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hLogLe : Real.log (n : ℝ) ≤ (1 / δ1) * (n : ℝ) ^ δ1 := real_log_le_mul_rpow hnPos hδ1Pos
  have hPowLe : (Real.log (n : ℝ)) ^ k ≤ ((1 / δ1) ^ k) * ((n : ℝ) ^ ((k : ℝ) * δ1)) := by
    have h1 := pow_le_pow_left₀ hLog0 hLogLe k
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ1) k, ← Real.rpow_mul hnPos.le, mul_comm δ1 (k : ℝ)] at h1
    exact h1
  have hExpLe : (k : ℝ) * δ1 ≤ δ / 2 := by
    dsimp only [δ1]
    have hK : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc (k : ℝ) * (δ / (2 * ((k + 1 : ℕ) : ℝ)))
        ≤ ((k + 1 : ℕ) : ℝ) * (δ / (2 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = δ / 2 := by field_simp [hPos.ne']
  have hPowMono : (n : ℝ) ^ ((k : ℝ) * δ1) ≤ (n : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hExpLe
  calc C * (Real.log (n : ℝ)) ^ k
      ≤ C1 * (Real.log (n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hLog0 k)
    _ ≤ C1 * (((1 / δ1) ^ k) * ((n : ℝ) ^ ((k : ℝ) * δ1))) := mul_le_mul_of_nonneg_left hPowLe hC1
    _ = A * ((n : ℝ) ^ ((k : ℝ) * δ1)) := by dsimp only [A]; ring
    _ ≤ ((n : ℝ) ^ (δ / 2)) * ((n : ℝ) ^ (δ / 2)) :=
        mul_le_mul (hN0 n hnGe) hPowMono (Real.rpow_nonneg hnPos.le _) (Real.rpow_nonneg hnPos.le _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnPos, add_halves]

lemma extMomentOrder_le_sq_log_add_two {n : ℕ} (hn3 : 3 ≤ n) :
    (extMomentOrder n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 2 := by
  unfold extMomentOrder
  have h1 : (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  push_cast; linarith

lemma extMomentOrder_ge_sq_log {n : ℕ} :
    (Real.log (n : ℝ)) ^ 2 ≤ (extMomentOrder n : ℝ) := by
  unfold extMomentOrder
  have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) := Nat.le_ceil _
  push_cast; linarith

lemma certScheduleBaseActual_uMaxC0 :
    17 * (165000 : ℝ) ≤ certScheduleBaseActual.C0 := by
  have h1 := certScheduleBaseActual.C0_ge_prod
  rw [certScheduleBaseActual_uMax, certScheduleBaseActual_T] at h1
  have hMass : (3 / 2 : ℝ) ≤ certMass := by unfold certMass; norm_num
  linarith

lemma certScheduleBaseActual_R0_ge :
    (2 * 10 ^ 12 : ℝ) ≤ (certScheduleBaseActual.R0 : ℝ) := by
  let p := certScheduleBaseActual
  have hMass : (3 / 2 : ℝ) ≤ p.T := by rw [certScheduleBaseActual_T]; unfold certMass; norm_num
  have hC0 : (4950000 : ℝ) ≤ p.C0 := by
    have h1 := p.C0_ge_prod
    rw [certScheduleBaseActual_uMax] at h1
    nlinarith
  have hC3 : (10 ^ 13 : ℝ) ≤ p.C3 := by
    have h1 := p.C3_ge_prod
    rw [certScheduleBaseActual_uMax] at h1
    nlinarith
  have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaMul : p.C3 * (p.Vmax : ℝ) ^ 2 * p.eta1 ≤ 0.01 * p.eps0 := p.C3_mul_Vmax_sq_mul_eta1_le
  have hEpsLe : p.eps0 ≤ 1 := p.heps0_lt1.le
  have hDenBig : (10 ^ 13 : ℝ) * 1 ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith
  have hEtaLe : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := by
    have h1 : (10 ^ 13 : ℝ) * p.eta1 ≤ 0.01 := by nlinarith
    linarith
  have hR0 : 200 / p.eta1 ≤ (p.R0 : ℝ) := p.R0_ge_200_div_eta1
  have hDiv : (2 * 10 ^ 16 : ℝ) ≤ 200 / p.eta1 := by
    rw [le_div_iff₀ hEtaPos]; linarith
  linarith

theorem hHbarSmall_of_R0_ge {R0 n : ℕ} (hn : 0 < n) (hR0Big : (2 * 10 ^ 12 : ℝ) ≤ (R0 : ℝ)) :
    (3 * (165000 : ℝ)) / ((R0 : ℝ) * (n : ℝ)) ≤ 1 / 10 ∧
    ((1 + (3 * (165000 : ℝ)) / ((R0 : ℝ) * (n : ℝ))) ^
      (Nat.floor (certMass * (n : ℝ)))) ≤ 101 / 100 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR0Pos : (0 : ℝ) < (R0 : ℝ) := by linarith
  set h_bar : ℝ := (3 * (165000 : ℝ)) / ((R0 : ℝ) * (n : ℝ))
  have hh0 : 0 ≤ h_bar := by dsimp only [h_bar]; positivity
  have hhSmall : h_bar ≤ 1 / 10 := by
    dsimp only [h_bar]
    rw [div_le_iff₀ (mul_pos hR0Pos hnPos)]
    nlinarith only [hR0Big, hnGe1]
  refine ⟨hhSmall, ?_⟩
  set N := Nat.floor (certMass * (n : ℝ))
  have hNLe : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  have hNhLe : (N : ℝ) * h_bar ≤ 1 / 200 := by
    have h1 : (N : ℝ) * h_bar ≤ (2 * (n : ℝ)) * h_bar := mul_le_mul_of_nonneg_right hNLe hh0
    have h2 : (2 * (n : ℝ)) * h_bar = 990000 / (R0 : ℝ) := by
      dsimp only [h_bar]; field_simp [hR0Pos.ne', hnPos.ne']; ring
    have h3 : 990000 / (R0 : ℝ) ≤ 1 / 200 := by
      rw [div_le_iff₀ hR0Pos]; linarith
    linarith
  have hPowExp : (1 + h_bar) ^ N ≤ Real.exp ((N : ℝ) * h_bar) := by
    have h1 : 1 + h_bar ≤ Real.exp h_bar := by linarith [Real.add_one_le_exp h_bar]
    calc (1 + h_bar) ^ N ≤ (Real.exp h_bar) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp ((N : ℝ) * h_bar) := (Real.exp_nat_mul h_bar N).symm
  have hExpBound : Real.exp (1 / 200 : ℝ) ≤ 101 / 100 := by
    have hB := Real.exp_bound (x := (1 / 200 : ℝ)) (n := 2) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hB
    have hU := (abs_le.mp hB).2
    norm_num at hU
    linarith
  exact le_trans hPowExp (le_trans (Real.exp_le_exp.mpr hNhLe) hExpBound)

/-- **EXACT `hHbarSmall` DISCHARGE FOR `certScheduleBaseActual`**:
    Since `R0 ≥ 2 × 10^{12}`, `h_bar = (3 * 165000) / (R0 * n) ≤ 1/10` AND
    `(1 + h_bar)^{⌊certMass * n⌋} ≤ exp(990000 / R0) ≤ 101 / 100` for EVERY `n ≥ 1`! -/
theorem certScheduleBaseActual_hHbarSmall {n : ℕ} (hn : 0 < n) :
    (3 * (165000 : ℝ)) / ((certScheduleBaseActual.R0 : ℝ) * (n : ℝ)) ≤ 1 / 10 ∧
    ((1 + (3 * (165000 : ℝ)) / ((certScheduleBaseActual.R0 : ℝ) * (n : ℝ))) ^
      (Nat.floor (certMass * (n : ℝ)))) ≤ 101 / 100 :=
  hHbarSmall_of_R0_ge hn certScheduleBaseActual_R0_ge

/-! ### 2. Active-Cell Liveness & Exact Band-3 + `pSub` Survival Cancellation -/

/-- Any point `v ∈ paperRefinedCellPts c` of a live refined cell `c` lies in `spec.livePts j`
    for EVERY step `j ≤ paperRefinedCellExitTick n R0 c`! -/
theorem mem_livePts_of_live_le_exitTick {n R0 M_dir RB2 : ℕ} (hn : 0 < n)
    (C0 uMax eta1 : ℝ) {c : PaperRefinedCell R0} (hcLive : paperRefinedCellIsLive R0 c)
    {j : ℕ} (hjEx : j ≤ paperRefinedCellExitTick n R0 c)
    {v : Fin n × Fin n} (hv : v ∈ paperRefinedCellPts hn R0 M_dir c) :
    v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j := by
  change v ∈ concreteLivePtsGen (gridTreeGet certStageGrid)
    (fun b => certTick (unifiedCumMassNumNat b) n) hn R0 M_dir j
  unfold concreteLivePtsGen
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
  have hEqC : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hv).2
  dsimp only; rw [hEqC]
  unfold paperRefinedCellIsLive at hcLive
  unfold paperRefinedCellExitTick at hjEx
  cases hSl : c.phase1Slice with
  | some j0 =>
    rw [hSl] at hjEx; exact hjEx
  | none =>
    rw [hSl] at hcLive hjEx
    exact ⟨hcLive.1, hcLive.2.1, hcLive.2.2, hjEx⟩

/-- **EXACT DISCHARGE OF `hLiveBeforeActive`**:
    Every active cell `c ∈ spec.A_cur k` (`k < ⌊certMass * n⌋`) is live with `k ≤ exitTick c`,
    so every `v ∈ paperRefinedCellPts c` lies in `spec.livePts j` for ALL `j < k`! -/
theorem concretePaperSpecFull_liveBeforeActive {n R0 M_dir RB2 : ℕ} (hn : 0 < n)
    (C0 uMax eta1 : ℝ) (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0)
    (hc : c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
    (j : ℕ) (hj : j < k) (v : Fin n × Fin n) (hv : v ∈ paperRefinedCellPts hn R0 M_dir c) :
    v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j := by
  have hcP := paperRefinedCell_active_properties hk hc
  exact mem_livePts_of_live_le_exitTick hn C0 uMax eta1 hcP.2.2.1 (le_trans hj.le hcP.2.2.2) hv

/-- Canonical Band-3 + `pSub` site-hazard lower tracking function `extHLo`:
    `max 0 (alphaDiscDeriv j v * (ln n / n) + pSubLive spec j v - δ_Y)`! -/
noncomputable def extHLo {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 δ_Y : ℝ)
    (j : ℕ) (v : Fin n × Fin n) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  max 0 (concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)) +
    pSubLive spec j v - δ_Y)

lemma extHLo_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 δ_Y : ℝ)
    (j : ℕ) (v : Fin n × Fin n) :
    0 ≤ extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j v :=
  le_max_left _ _

lemma extHLo_le_max {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) {C0 uMax eta1 δ_Y : ℝ}
    (hδ0 : 0 ≤ δ_Y) {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ))) (v : Fin n × Fin n) :
    extHLo (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 δ_Y j v ≤
      certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMaxNN : 0 ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold certAlphaDiscDerivMax; positivity
  unfold extHLo
  refine max_le hMaxNN ?_
  unfold pSubLive
  by_cases hvL : v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j
  · rw [if_pos hvL]
    change concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)) +
      concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v - δ_Y ≤ _
    unfold concretePSubGen
    dsimp only
    have hCancel :
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)) +
        (concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j (paperRefinedCellOfPt hn R0 M_dir v) -
         concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v) * (Real.log (n : ℝ) / (n : ℝ)) =
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j (paperRefinedCellOfPt hn R0 M_dir v) *
          (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [hCancel]
    have hBarLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j (paperRefinedCellOfPt hn R0 M_dir v) ≤
        certAlphaDiscDerivMax := by
      unfold concreteAlphaDiscDerivBarGen finsetMaxReal
      split_ifs with hNe
      · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hj.le v'
      · unfold certAlphaDiscDerivMax; norm_num
    have hMul := mul_le_mul_of_nonneg_right hBarLe (div_nonneg hLogNN (Nat.cast_nonneg n))
    linarith
  · rw [if_neg hvL]
    have hPtLe := concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hj.le v
    have hMul := mul_le_mul_of_nonneg_right hPtLe (div_nonneg hLogNN (Nat.cast_nonneg n))
    linarith

lemma extHLo_le_band3_add_pSubLive {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 δ_Y : ℝ} (j : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (u : Fin n × Fin n)
    (hB3 : |band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j st u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j u ≤ band3DelProb spec j st u + pSubLive spec j u := by
  intro spec
  have hB3NN : 0 ≤ band3DelProb spec j st u :=
    (realHitProb_bounds (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
      (band3KillerSet spec st u) (spec.hp0 j) (spec.hpSum j).le).1
  have hPSubNN : 0 ≤ pSubLive spec j u := by
    unfold pSubLive; split_ifs
    · exact concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 j u
    · exact le_rfl
  unfold extHLo
  refine max_le (add_nonneg hB3NN hPSubNN) ?_
  have hLo := (abs_le.mp hB3).1
  linarith

/-- **EXACT DISCHARGE OF `hCancel` (`E_b3 = 1`, `exp 1 ≤ 3`)**:
    Whenever `2 * n * δ_Y ≤ 1/2` and `certAlphaDiscStepLip * (ln n / n) ≤ 1/2`,
    telescoping `concreteAlphaTotGen_step_sub_left_le` discharges `hCancel` identically! -/
theorem concretePaperSpecFull_hCancel_of_pointwiseY {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 δ_Y : ℝ}
    (hδSmall : 2 * (n : ℝ) * δ_Y ≤ 1 / 2)
    (hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0)
    (hc : c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
    (z : Fin n × Fin n) (hz : z ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) :
    let hn : 0 < n := by omega
    Real.exp (-(∑ i ∈ Finset.range j, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z)) ≤
      Real.exp (1 : ℝ) *
        Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c := by
  intro hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hjLe2n : (j : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (j : ℝ) ≤ (Nat.floor (certMass * (n : ℝ)) : ℝ) := Nat.cast_le.mpr hj.le
    have h2 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) :=
      Nat.floor_le (by unfold certMass; positivity)
    have h3 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hCellZ : paperRefinedCellOfPt hn R0 M_dir z = c := (Finset.mem_filter.mp hz).2
  -- Per-step lower bound on `extHLo i z` for `i < j`:
  have hStepHLo : ∀ i ∈ Finset.range j,
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y ≤
      extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z := by
    intro i hi
    have hiLt : i < j := Finset.mem_range.mp hi
    have hzLive := concretePaperSpecFull_liveBeforeActive hn C0 uMax eta1 j hj c hc i hiLt z hz
    unfold extHLo
    refine le_trans ?_ (le_max_right _ _)
    unfold pSubLive; rw [if_pos hzLive]
    change _ ≤ concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z * (Real.log (n : ℝ) / (n : ℝ)) +
      concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z - δ_Y
    unfold concretePSubGen; dsimp only; rw [hCellZ]; linarith
  -- Telescope `concreteAlphaTotGen` over `i ∈ Finset.range j`:
  have hTele : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c * Real.log (n : ℝ) =
      ∑ i ∈ Finset.range j,
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (i + 1) c -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c) * Real.log (n : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun i =>
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c)]
    have h0 : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 0 := by
      unfold concreteAlphaTotGen; simp
    rw [h0, sub_zero]
  have hAlphaUpper :
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c * Real.log (n : ℝ) ≤
      20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) +
      (∑ i ∈ Finset.range j,
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ))) +
      (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
    rw [hTele]
    have hEach : ∀ i ∈ Finset.range j,
        (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (i + 1) c -
         concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c) * Real.log (n : ℝ) ≤
        concreteHLowMax C0 uMax eta1 n i +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) +
        (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := fun i _ => by
      have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) i c).2
      linarith
    calc _ ≤ ∑ i ∈ Finset.range j, (concreteHLowMax C0 uMax eta1 n i +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) +
            (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := Finset.sum_le_sum hEach
      _ = (∑ i ∈ Finset.range j, concreteHLowMax C0 uMax eta1 n i) +
          (∑ i ∈ Finset.range j, concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c *
            (Real.log (n : ℝ) / (n : ℝ))) +
          (∑ _i ∈ Finset.range j, (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by
          unfold concreteHLowMax
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hSumHLo :
      (∑ i ∈ Finset.range j,
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ))) -
      (j : ℝ) * δ_Y ≤
      ∑ i ∈ Finset.range j, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z := by
    calc _ = ∑ i ∈ Finset.range j,
            (concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hStepHLo
  have hjδLe : (j : ℝ) * δ_Y ≤ 1 / 2 := by
    by_cases hδ0 : 0 ≤ δ_Y
    · exact le_trans (mul_le_mul_of_nonneg_right hjLe2n hδ0) hδSmall
    · push Not at hδ0
      have : (j : ℝ) * δ_Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hδ0.le
      linarith
  have hjLipLe : (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤ 1 / 2 := by
    have hNN : 0 ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
      unfold certAlphaDiscStepLip; positivity
    calc (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
        ≤ (2 * (n : ℝ)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hjLe2n hNN
      _ = certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by field_simp [hnPos.ne']
      _ ≤ 1 / 2 := hLipSmall
  unfold concreteQSlHatGen
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-! ### 3. Complete Discharge of `Band2SubstParamsValid` -/

private lemma abs_inv_damp_qSl_diff_le {r0 q0 h_bar Δexact : ℝ}
    (hr0 : 1 ≤ r0) (hq0 : 0 < q0) (hh0 : 0 ≤ h_bar) (hΔ0 : 0 ≤ Δexact) (hΔ1 : Δexact ≤ 1 / 2) :
    let q1 := q0 * Real.exp (-Δexact)
    let r1 := (1 + h_bar) * r0
    |1 / (r1 * q1) - 1 / (r0 * q0)| ≤ (h_bar + Δexact) / q1 := by
  intro q1 r1
  have hr0Pos : 0 < r0 := by linarith
  have h1pPos : 0 < 1 + h_bar := by linarith
  have hq1Pos : 0 < q1 := mul_pos hq0 (Real.exp_pos _)
  have hr1Pos : 0 < r1 := mul_pos h1pPos hr0Pos
  have hId : 1 / (r1 * q1) - 1 / (r0 * q0) =
      (1 - (1 + h_bar) * Real.exp (-Δexact)) / (r1 * q1) := by
    dsimp only [r1, q1]
    have hENe : Real.exp (-Δexact) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hr0Pos.ne', hq0.ne', h1pPos.ne', hENe]
  rw [hId, abs_div, abs_of_pos (mul_pos hr1Pos hq1Pos)]
  have hExpLo : 1 - Δexact ≤ Real.exp (-Δexact) := by linarith [Real.add_one_le_exp (-Δexact)]
  have hExpHi : Real.exp (-Δexact) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hAbsNum : |1 - (1 + h_bar) * Real.exp (-Δexact)| ≤ h_bar + Δexact := by
    rw [abs_le]; constructor <;> nlinarith
  have hr1Ge1 : 1 ≤ r1 := by dsimp only [r1]; nlinarith
  calc |1 - (1 + h_bar) * Real.exp (-Δexact)| / (r1 * q1)
      ≤ (h_bar + Δexact) / (r1 * q1) := div_le_div_of_nonneg_right hAbsNum (mul_pos hr1Pos hq1Pos).le
    _ ≤ (h_bar + Δexact) / (1 * q1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith : 0 < 1 * q1) (mul_le_mul_of_nonneg_right hr1Ge1 hq1Pos.le)
    _ = (h_bar + Δexact) / q1 := by rw [one_mul]

/-- Auxiliary state-aborted detector (equals `N + 1` on every positive-probability trajectory up to
    any stopping rule covering `ruleGloOpenLower spec concreteEmptyThresh`). -/
def ruleStateAborted {n N : ℕ} {L_idx : Type*} : FailureRule (FullProcessState n L_idx) N :=
  fun k pref => (pref (Fin.last k.1)).aborted = true

/-- **EXACT A.S. IDENTITY FOR `orFailureRule rStop ruleStateAborted`**:
    Whenever `rStop` covers `ruleGloOpenLower spec concreteEmptyThresh`, on EVERY positive-probability
    path `ω` (`0 < μ.prob ω`), `prefixStop (orFailureRule rStop ruleStateAborted) ω = prefixStop rStop ω`! -/
theorem prefixStop_or_ruleStateAborted_eq_of_prob_pos
    {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx)
    (rStop : FailureRule (FullProcessState n L_idx) N)
    (hCoversEmpty : ∀ (k : Fin (N + 1)) (pref), ¬ rStop k pref →
      ¬ ruleGloOpenLower spec concreteEmptyThresh k pref)
    (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω) :
    prefixStop (orFailureRule rStop ruleStateAborted) ω = prefixStop rStop ω := by
  rw [prefixStop_orFailureRule]
  apply min_eq_left
  -- Show `prefixStop rStop ω ≤ prefixStop ruleStateAborted ω`!
  by_contra hLt; push Not at hLt
  have hStopLe : prefixStop rStop ω ≤ N + 1 := by
    unfold prefixStop firstFailure; dsimp only
    split_ifs with h
    · exact le_of_lt (Finset.min' _ h).2
    · exact le_rfl
  have hAbLeN : prefixStop ruleStateAborted ω ≤ N := by omega
  let m0 : Fin (N + 1) := ⟨prefixStop ruleStateAborted ω, Nat.lt_succ_of_le hAbLeN⟩
  have hFailAb : ruleStateAborted m0 (pathPrefix ω m0) := by
    rcases (firstFailure_le_iff (fun t => ruleStateAborted t (pathPrefix ω t)) m0).mp le_rfl with
      ⟨j, hjLe, hjF⟩
    have hjGe : m0.1 ≤ j.1 := by
      by_contra hGt; push Not at hGt
      have hLeJ : prefixStop ruleStateAborted ω ≤ j.1 :=
        (firstFailure_le_iff (fun t => ruleStateAborted t (pathPrefix ω t)) j).mpr ⟨j, le_rfl, hjF⟩
      dsimp only [m0] at hGt; omega
    have hjEq : j = m0 := Fin.ext (le_antisymm (Fin.le_iff_val_le_val.mp hjLe) hjGe)
    exact hjEq ▸ hjF
  have hPtM0 : pathPrefix ω m0 (Fin.last m0.1) = ω m0 := by unfold pathPrefix; congr 1
  unfold ruleStateAborted at hFailAb; rw [hPtM0] at hFailAb
  have hStInv := fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos
  -- Prove by induction that `(ω k).aborted = false` for ALL `k ≤ m0.1`!
  have hNotAbAll : ∀ (k : ℕ) (hk : k ≤ m0.1),
      (ω ⟨k, Nat.lt_succ_of_le (le_trans hk hAbLeN)⟩).aborted = false := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hStInv.1]; rfl
    | succ k' ih =>
      intro hk
      have hk'Lt : k' < m0.1 := Nat.lt_of_succ_le hk
      have hk'N : k' < N := lt_of_lt_of_le hk'Lt hAbLeN
      have hk'LtStop : k' < prefixStop rStop ω := lt_trans hk'Lt hLt
      let kF : Fin (N + 1) := ⟨k', Nat.lt_succ_of_le hk'N.le⟩
      have hNotR : ¬ rStop kF (pathPrefix ω kF) := fun hF => by
        have hLe : prefixStop rStop ω ≤ k' :=
          (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) kF).mpr ⟨kF, le_rfl, hF⟩
        omega
      have hNotEmp := hCoversEmpty kF (pathPrefix ω kF) hNotR
      have hNonemp : ∀ c ∈ spec.A_cur k', ((ω kF).openSet ∩ spec.cellPts c).card ≠ 0 := by
        intro c hc h0
        apply hNotEmp
        refine ⟨hk'N, c, hc, ?_⟩
        have hPt : pathPrefix ω kF (Fin.last k') = ω kF := by unfold pathPrefix; congr 1
        rw [hPt, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
      have hStepPos : 0 < fullThreeBandTrans spec k'
          (ω ⟨k', lt_trans hk'N (Nat.lt_succ_self N)⟩)
          (ω ⟨k' + 1, Nat.succ_lt_succ hk'N⟩) := by
        by_contra hle
        have h0 : (fullThreeBandKernel spec).trans k'
            (ω ⟨k', lt_trans hk'N (Nat.lt_succ_self N)⟩)
            (ω ⟨k' + 1, Nat.succ_lt_succ hk'N⟩) = 0 :=
          le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg k' _ _)
        have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨k', hk'N⟩ : Fin N)) h0
        have hw0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
          change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
          unfold pathWeight; rw [hProd0, mul_zero]
        linarith
      exact fullThreeBandTrans_not_aborted_of_active_nonempty spec k' _ _
        (ih hk'Lt.le) hNonemp hStepPos
  have hFalse := hNotAbAll m0.1 le_rfl
  have hFinEq : (⟨m0.1, Nat.lt_succ_of_le hAbLeN⟩ : Fin (N + 1)) = m0 := Fin.ext rfl
  rw [hFinEq] at hFalse
  rw [hFailAb] at hFalse
  exact Bool.noConfusion hFalse

private lemma detSiteDriftErrBudget_nonneg {D p_site R1 H_low B3_rate P_sub twoPowD : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p_site) (hR1 : 0 ≤ R1) (hH : 0 ≤ H_low)
    (hB3 : 0 ≤ B3_rate) (hP : 0 ≤ P_sub) (h2D : 0 ≤ twoPowD) :
    0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
  unfold detSiteDriftErrBudget
  have h1 : 0 ≤ D * p_site := mul_nonneg hD hp
  have h2 : 0 ≤ (H_low + B3_rate) * (D * R1) := mul_nonneg (add_nonneg hH hB3) (mul_nonneg hD hR1)
  have h3 : 0 ≤ D * D * (p_site + 3 * R1 ^ 2) :=
    mul_nonneg (mul_nonneg hD hD) (add_nonneg hp (mul_nonneg (by norm_num) (sq_nonneg R1)))
  have h4 : 0 ≤ (H_low + P_sub) * (D * R1 + H_low + B3_rate) :=
    mul_nonneg (add_nonneg hH hP) (add_nonneg (add_nonneg (mul_nonneg hD hR1) hH) hB3)
  have h5 : 0 ≤ D * (p_site + (3 * H_low + B3_rate + 3 * D * R1 + 2 * P_sub) * R1) :=
    mul_nonneg hD (add_nonneg hp (mul_nonneg
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hH) hB3)
        (mul_nonneg (mul_nonneg (by norm_num) hD) hR1)) (mul_nonneg (by norm_num) hP)) hR1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4)
    (mul_nonneg h2D (add_nonneg h5 h3))

set_option maxHeartbeats 2400000 in
/-- **COMPLETE ZERO-PARAMETER DISCHARGE OF `Band2SubstParamsValid`**:
    Given ANY fixed `M_dir` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`),
    `c_cell > 0`, and the live-window `qSl` lower bound `qSl(k, c) ≥ n^{-(1 - 0.96 * certEps0)}`,
    there exists `N_sub` such that for ALL `n ≥ N_sub` and ANY stopping rule `rStop` covering
    `ruleStateAborted`, `ruleGloCore`, `ruleExtBand2Hazard`, `ruleExtConeJump`,
    `ruleExtBand2CornerGrazing`, `ruleExtBand2SubstOpen`, plus pointwise depth-1 Band-3 tracking
    `≤ δ_Y` (`n * δ_Y ≤ 1/(ln n)²`), `Band2SubstParamsValid` holds with `L_ch = (ln n)²` and
    `R_F = n^{0.80 * certEps0}`! -/
theorem exists_N_band2SubstParamsValid_of_pointwiseY_gen
    (p : ScheduleBase) (hpEps : p.eps0 = certEps0)
    (hR0Big : (2 * 10 ^ 12 : ℝ) ≤ (p.R0 : ℝ))
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {c_cell c_qRef : ℝ} (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef)
    {N_base : ℕ} (hNbase3 : 3 ≤ N_base)
    (hBaseAll : ∀ n ≥ N_base, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        spec.targetRate k l < 1) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
          unifiedStagePCell p.R0 M_dir st c *
            (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤
            (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))) :
    ∃ N_sub : ℕ, N_base ≤ N_sub ∧ ∀ n ≥ N_sub, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
        (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleStateAborted k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump p.R0 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        Band2SubstParamsValid hn (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2)
          p.C0 165000 p.eta1 rStop ((Real.log (n : ℝ)) ^ 2) ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hR0Pos : 0 < p.R0 := p.R0_pos
  have hR0PosR : (0 : ℝ) < (p.R0 : ℝ) := Nat.cast_pos.mpr hR0Pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  let D_nat : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  let D : ℝ := (D_nat : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  have hTwoPowPos : 0 < twoPowD := by dsimp only [twoPowD]; positivity
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D_nat
  have hcBetaPos : 0 < c_beta := pow_pos (by unfold certEpsDir; norm_num) D_nat
  let R_tot : ℝ := certMass * D * certBand1RateConst
  have hRtot0 : 0 ≤ R_tot := by
    dsimp only [R_tot]; unfold certMass; have := certBand1RateConst_pos; positivity
  let α_lam : ℝ := c_beta / (40 * (1 + 2 * R_tot) * twoPowD)
  have hαLamPos : 0 < α_lam := by dsimp only [α_lam]; positivity
  -- Constants for step rates, step drift, `B_raw`, `V_max`:
  let K_h : ℝ := 20 * p.C0 * 165000 * p.eta1
  let K_rate : ℝ := K_h + certAlphaDiscDerivMax + 1
  let K_step : ℝ := D * certBand1RateConst + K_h + 2 * certAlphaDiscDerivMax + 1
  let K_hb : ℝ := 3 * (165000 : ℝ) / (p.R0 : ℝ)
  let K_Δ : ℝ := K_h + certAlphaDiscDerivMax + certAlphaDiscStepLip
  have hKh0 : 0 ≤ K_h := by dsimp only [K_h]; positivity
  have hKratePos : 0 < K_rate := by dsimp only [K_rate]; unfold certAlphaDiscDerivMax; positivity
  have hKstepPos : 0 < K_step := by
    dsimp only [K_step]; unfold certAlphaDiscDerivMax; have := certBand1RateConst_pos; positivity
  have hKhb0 : 0 ≤ K_hb := by dsimp only [K_hb]; positivity
  have hKΔPos : 0 < K_Δ := by
    dsimp only [K_Δ]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  -- Collect all asymptotic thresholds `n ≥ N_sub`:
  -- 1) `hCalGraz` thresholds for `not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound`:
  have h1mTolPos : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_cell)) (δ := (9 / 100000 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_qRef)) (δ := (8601 / 10000 : ℝ) * certEps0) (by positivity) 2
  have hEtaDiffPos : 0 < (999 / 10000 : ℝ) * certEps0 - p.eta1 := by
    have h1 : p.eta1 < 0.0001 * p.eps0 := p.eta1_lt_eps0_div_10000
    rw [hpEps] at h1; linarith
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) / 0.40)
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) hEtaDiffPos
  -- 2) `hnSize`, `hnDir`, `Δ_max ≤ 1/4`, `hLow + pSub ≤ 1`, `B_raw ≤ 4 * n^{0.014 ε₀}`, `B_scale ≤ n^{0.014 ε₀}`:
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_dir : ℕ := Nat.ceil (D * certBand1RateConst) + 1
  obtain ⟨N_Δ, _, hNΔ⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 4 * K_Δ) (δ := 1) one_pos 1
  obtain ⟨N_braw, _, hNbraw⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 + D + 2 * D * certBand1RateConst + 2 * K_rate + 2)
    (δ := (14 / 1000 : ℝ) * certEps0) (by positivity) 2
  -- 3) Freedman ratio `R_F * 2 * (V_max + 2 * B_norm * lam / 3) ≤ lam²`:
  --    With `B_norm ≤ 5 * n^{1 - 0.946 ε₀}` and `V_max ≤ 10 * (2 * K_step + 2 * (K_hb + K_Δ)) * |A| * n^{1 - 0.946 ε₀} * ln n`:
  let C_Vcoef : ℝ := 20 * (K_step + K_hb + K_Δ)
  have hCVPos : 0 < C_Vcoef := by dsimp only [C_Vcoef]; positivity
  let C_fr : ℝ := 2 * (C_Vcoef + 4 * α_lam) / (α_lam ^ 2)
  obtain ⟨N_fr, _, hNfr⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_fr) (δ := (46 / 1000 : ℝ) * certEps0) (by positivity) 1
  -- 4) Bias absorb `bias = N * (|A| / qSl_min + B_scale) * 2 * exp(-(ln n)²) ≤ α_lam * |A|`:
  obtain ⟨N_bias, _, hNbias⟩ := exists_N_poly_mul_exp_neg_sqLog_lt
    (C := 8) (p := 2) (c := 1) (ε := α_lam) (by norm_num) (by norm_num) one_pos hαLamPos
  -- 5) Drift absorb `E_drift ≤ (c_beta / 40) * |A|`:
  --    Break the per-step drift into 4 terms summed over `k ≤ 2 * n`:
  --    (a) Band-3 term `4 * |A| / (ln n)² ≤ (c_beta / 160) * |A|`
  let N_log : ℕ := Nat.ceil (Real.exp (Real.sqrt (640 / c_beta))) + 1
  --    (b) `p_site` term inside `detSiteDriftErrBudget`: `O(n^{-0.96 ε₀})`
  let C_psite : ℝ := 4 * (D + D * D + twoPowD * (D + D * D)) * (4 / (3 * c_cell))
  obtain ⟨N_ps, _, hNps⟩ := exists_N_const_le_rpow
    (C := C_psite / (c_beta / 160)) (δ := (96 / 100 : ℝ) * certEps0) (by positivity)
  --    (c) `(ln n)² / n` terms (all quadratic rate products + `Δ_max²` + stepLip + `h_bar * R1`):
  let R1_c : ℝ := certBand1RateConst
  let H_c : ℝ := K_h
  let B3_c : ℝ := certAlphaDiscDerivMax + 1
  let P_c : ℝ := certAlphaDiscDerivMax
  let C_quad : ℝ :=
    4 * (((H_c + B3_c) * (D * R1_c) + 3 * D * D * R1_c ^ 2) +
         (H_c + P_c) * (D * R1_c + H_c + B3_c) +
         twoPowD * (D * (3 * H_c + B3_c + 3 * D * R1_c + 2 * P_c) * R1_c + 3 * D * D * R1_c ^ 2) +
         K_Δ ^ 2 + certAlphaDiscStepLip / 2 +
         (4 * K_Δ + 2 * K_hb) * (D * R1_c))
  obtain ⟨N_qd, _, hNqd⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_quad / (c_beta / 160)) (δ := 1) one_pos 2
  --    (d) Euler error `4 * n * twoPowD * (D * e1 + (D * stepB)²)` where `e1 = O(1/n²)`, `stepB = O(1/n)`:
  let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
  let L_rate : ℝ := certMaxStageRate
  have hcCapPos : 0 < c_cap := by dsimp only [c_cap]; positivity
  have hLratePos : 0 < L_rate := certMaxStageRate_pos
  let C_eul : ℝ := 4 * twoPowD *
    (D * (4 * L_rate ^ 2 / c_cap) + (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2)
  let N_eul : ℕ := Nat.ceil (C_eul / (c_beta / 160)) + 1
  --    (e) `1 / (ln n)² ≤ ln n` (for `n ≥ 3`, `ln n ≥ 1`) and `n ≥ 3`:
  let N_all : ℕ :=
    max (max (max N_base (max N_g1 (max N_g2 N_g3)))
             (max (max N_sn N_dir) (max N_Δ N_braw)))
        (max (max (max N_fr N_bias) (max N_log N_ps))
             (max N_qd N_eul))
  refine ⟨N_all, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnGe hn => ?_⟩
  have hnBase : N_base ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hn3 : 3 ≤ n := le_trans hNbase3 hnBase
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLogSqGe1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
  have hnG1 : N_g1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)))
  have hnG2 : N_g2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))))
  have hnG3 : N_g3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))))
  have hnSn : N_sn ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)))
  have hnDirN : N_dir ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)))
  have hnΔ : N_Δ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)))
  have hnBraw : N_braw ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)))
  have hnFr : N_fr ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnBias : N_bias ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnLog : N_log ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnPs : N_ps ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnQd : N_qd ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnEul : N_eul ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  intro RB2 rStop δ_Y hδ0 hδSmall hCovAb hCovCore hCovHaz hCovCone hCovGrz hCovSub hB3Pt
  rcases hBaseAll n hnBase hn with ⟨hQSlLive, hActBase, hTgtLt1, hLineSum, hGeomAll⟩
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSn)
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
    linarith
  have hnDir : D * certBand1RateConst ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnDirN)
  have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Nat.floor_le (by unfold certMass; positivity : 0 ≤ certMass * (n : ℝ))
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  -- Verify `hCalGraz` + `hQCellAll` to invoke `not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound`:
  have hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    refine ⟨hNg1 n hnG1, ?_, ?_⟩
    · have hsLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h0 := extMomentOrder_le_sq_log_add_two hn3; nlinarith only [h0, hLogSqGe1]
      calc 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_qRef)
          ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / ((1 - certGloCoreRelTol) * c_qRef) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsLe (by norm_num)) (by positivity)
        _ = (48 / ((1 - certGloCoreRelTol) * c_qRef)) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := hNg2 n hnG2
    · have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      have hG3 := hNg3 n hnG3
      have hMul : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) ≤
          0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1)) := by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.40)).mp hG3; linarith
      calc (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0))
          ≤ (0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))) * ((n : ℝ) ^ p.eta1) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hMul hRB2Le (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
        _ = 0.40 * (((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1) * (n : ℝ) ^ p.eta1) *
            (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by ring
        _ = 0.40 := by
            rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
            have hExp0 : (999 / 10000 : ℝ) * certEps0 - p.eta1 + p.eta1 + -(999 / 10000 : ℝ) * certEps0 = 0 := by ring
            rw [hExp0, Real.rpow_zero, mul_one]
  have hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := fun k hk c hc => by
    have hA := hActBase k hk c hc
    refine ⟨?_, hA.2.1⟩
    have hEq : concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c =
        (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hA.1 (Real.exp_pos _).le
  -- Now prove `Band2SubstParamsValid` for every `(v, r, d, c)`:
  intro v r hr d hd c hcMem hcLive hSubst
  have hdMemF := (Finset.mem_filter.mp hd).2
  have hrEq : rInfVec d = r := hdMemF.1
  have hdPrim : IsPrimitiveVec d := hdMemF.2.2
  have hrGtR0 : p.R0 < r := (Finset.mem_Ioc.mp hr).1
  have hrPos : 0 < r := lt_trans hR0Pos hrGtR0
  have hdNe : d ≠ (0, 0) := by
    intro h0; have : rInfVec d = 0 := by rw [h0]; rfl
    omega
  set L : Finset (Fin n × Fin n) := lineThroughPt d v
  set A : Finset (Fin n × Fin n) := L ∩ paperRefinedCellPts hn p.R0 M_dir c
  have hAL : A ⊆ L := Finset.inter_subset_left
  have hAC : A ⊆ paperRefinedCellPts hn p.R0 M_dir c := Finset.inter_subset_right
  have hACardGe : ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) ≤ (A.card : ℝ) := hSubst
  have hACardPos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hnPos _) hACardGe
  have hACardLeN : (A.card : ℝ) ≤ (n : ℝ) := by
    have h1 : (A.card : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) + 1 := by
      -- Even simpler: `|A| ≤ |L| ≤ n` via `card_lineThroughPt_le` or `card_refinedCell_inter_lineThroughPt_le`:
      have hCh := card_refinedCell_inter_lineThroughPt_le hn (M_dir := M_dir) hdPrim hdNe v c
      have hLamLe : lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤ 1 / (r : ℝ) := by
        have hS := sum_lambdaLine_refinedPolys_le_inv_rInf (R0 := p.R0) (M_dir := M_dir)
          {c} hdNe ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
        rw [Finset.sum_singleton, hrEq] at hS; exact hS
      have hMul := mul_le_mul_of_nonneg_right hLamLe hnPos.le
      have : (1 / (r : ℝ)) * (n : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) := by
        have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hrPosR.le
      linarith
    have hrGe4 : (4 : ℝ) ≤ (r : ℝ) := by
      have hR0LtR : (p.R0 : ℝ) < (r : ℝ) := by exact_mod_cast hrGtR0
      linarith
    have hDivLe : 2 * (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (r : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hrGe4, hnPos]
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hMaxInter1 : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ 1 := by
    exact_mod_cast band2Line_maxBand1Inter_le_one (R0 := p.R0) hdPrim (hrEq.symm ▸ hrGtR0) v hAL
  -- Instantiate all 12 parameters cleanly!
  let B_geom : ℝ := 1 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
  let M_v : ℝ := D * (A.card : ℝ) * (certBand1RateConst / (n : ℝ))
  let M_t : ℝ := (A.card : ℝ) * ((K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
  let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
  let B_raw : ℝ := B_geom + D + (2 * M_v + L_ch) + (2 * M_t + L_ch)
  let h_bar : ℝ := (3 * (165000 : ℝ)) / ((p.R0 : ℝ) * (n : ℝ))
  let Δ_max : ℝ := K_Δ * (Real.log (n : ℝ) / (n : ℝ))
  let B_scale : ℝ := 2 * (A.card : ℝ) * (h_bar + Δ_max)
  let qSl_min : ℝ := (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))
  let A_max : ℝ := (A.card : ℝ)
  let B3_rate : ℝ := (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
  let U_open : ℝ := 2 * (A.card : ℝ)
  let stepRate : ℝ := D * (certBand1RateConst / (n : ℝ)) +
    (K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
  let V_max : ℝ := (2 * (n : ℝ)) * ((B_raw / qSl_min + B_scale) * (U_open * stepRate + B_scale))
  let lam : ℝ := α_lam * (A.card : ℝ)
  let E_drift : ℝ := (c_beta / 40) * (A.card : ℝ)
  -- Basic positivity & size estimates on the 12 parameters:
  have hQSlMinPos : 0 < qSl_min := Real.rpow_pos_of_pos hnPos _
  have hΔMaxPos : 0 < Δ_max := by dsimp only [Δ_max]; positivity
  have hΔMaxLeQ : Δ_max ≤ 1 / 4 := by
    have h1 := hNΔ n hnΔ
    rw [pow_one, Real.rpow_one] at h1
    dsimp only [Δ_max]
    rw [← mul_div_assoc, div_le_iff₀ hnPos]
    linarith
  have hhBarNN : 0 ≤ h_bar := div_nonneg (by norm_num) (mul_nonneg hR0PosR.le hnPos.le)
  have hBscNN : 0 ≤ B_scale := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (add_nonneg hhBarNN hΔMaxPos.le)
  have hB3NN : 0 ≤ B3_rate := mul_nonneg (by unfold certAlphaDiscDerivMax; norm_num) (div_nonneg hLogPos.le hnPos.le)
  have hUNN : 0 ≤ U_open := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hStepRatePos : 0 < stepRate := by
    dsimp only [stepRate]
    have h1 : 0 ≤ D * (certBand1RateConst / (n : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le hnPos.le)
    have h2 : 0 < (K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_pos (add_pos_of_nonneg_of_pos hKh0 (by unfold certAlphaDiscDerivMax; norm_num)) (div_pos hLogPos hnPos)
    linarith
  have hBrawPos : 0 < B_raw := by
    dsimp only [B_raw, B_geom, M_v, M_t, L_ch]
    have h1 : 0 ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := Real.rpow_nonneg hnPos.le _
    have h2 : 0 ≤ D := Nat.cast_nonneg _
    have h3 : 0 ≤ D * (A.card : ℝ) * (certBand1RateConst / (n : ℝ)) :=
      mul_nonneg (mul_nonneg h2 (Nat.cast_nonneg _)) (div_nonneg certBand1RateConst_pos.le hnPos.le)
    have h4 : 0 ≤ (A.card : ℝ) * ((K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg hKh0 (by unfold certAlphaDiscDerivMax; norm_num)) (div_nonneg hLogPos.le hnPos.le))
    have h5 : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hVPos : 0 < V_max :=
    mul_pos (mul_pos (by norm_num) hnPos)
      (mul_pos (add_pos_of_pos_of_nonneg (div_pos hBrawPos hQSlMinPos) hBscNN)
        (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hACardPos) hStepRatePos) hBscNN))
  have hLamPos : 0 < lam := mul_pos hαLamPos hACardPos
  have hBrawLe : B_raw ≤ 2 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
    have hMvLe : M_v ≤ D * certBand1RateConst := by
      dsimp only [M_v]
      have h1 : (A.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr hACardLeN
      calc D * (A.card : ℝ) * (certBand1RateConst / (n : ℝ))
          = (D * certBand1RateConst) * ((A.card : ℝ) / (n : ℝ)) := by ring
        _ ≤ (D * certBand1RateConst) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) certBand1RateConst_pos.le)
        _ = D * certBand1RateConst := mul_one _
    have hMtLe : M_t ≤ (K_h + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by
      dsimp only [M_t]
      have h1 : (A.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr hACardLeN
      calc (A.card : ℝ) * ((K_h + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))
          = ((K_h + certAlphaDiscDerivMax) * Real.log (n : ℝ)) * ((A.card : ℝ) / (n : ℝ)) := by ring
        _ ≤ ((K_h + certAlphaDiscDerivMax) * Real.log (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by unfold certAlphaDiscDerivMax; positivity)
        _ = _ := mul_one _
    have hLogLeSq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    have hRemLe : 1 + D + 2 * M_v + 2 * M_t + 2 * L_ch ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
      have hNb := hNbraw n hnBraw
      have h1 : 1 + D + 2 * M_v + 2 * M_t + 2 * L_ch ≤
          (2 + D + 2 * D * certBand1RateConst + 2 * K_rate + 2) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [L_ch, K_rate]
        have hKa0 : 0 ≤ K_h + certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
        have hDr0 : 0 ≤ D * certBand1RateConst := mul_nonneg (Nat.cast_nonneg _) certBand1RateConst_pos.le
        have hD0 : 0 ≤ D := Nat.cast_nonneg _
        nlinarith only [hMvLe, hMtLe, hLogLeSq, hLogSqGe1, hKa0, hDr0, hD0]
      exact le_trans h1 hNb
    dsimp only [B_raw, B_geom]; linarith
  have hBscLe : B_scale ≤ 2 * (K_hb + K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp only [B_scale, h_bar, Δ_max, K_hb]
    have h1 : 3 * (165000 : ℝ) / ((p.R0 : ℝ) * (n : ℝ)) =
        (3 * (165000 : ℝ) / (p.R0 : ℝ)) * (1 / (n : ℝ)) := by ring
    have h2 : (3 * (165000 : ℝ) / (p.R0 : ℝ)) * (1 / (n : ℝ)) ≤
        (3 * (165000 : ℝ) / (p.R0 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le) (by positivity)
    have h3 : 2 * (A.card : ℝ) * (3 * (165000 : ℝ) / ((p.R0 : ℝ) * (n : ℝ)) +
        K_Δ * (Real.log (n : ℝ) / (n : ℝ))) ≤
        2 * (A.card : ℝ) * ((3 * (165000 : ℝ) / (p.R0 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) +
        K_Δ * (Real.log (n : ℝ) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    linarith
  have hBscLePow : B_scale ≤ (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
    have h1 : B_scale ≤ 2 * (K_hb + K_Δ) * Real.log (n : ℝ) := by
      have hDiv1 : (A.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnPos).mpr hACardLeN
      calc B_scale ≤ 2 * (K_hb + K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := hBscLe
        _ = (2 * (K_hb + K_Δ) * Real.log (n : ℝ)) * ((A.card : ℝ) / (n : ℝ)) := by ring
        _ ≤ (2 * (K_hb + K_Δ) * Real.log (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hDiv1
                (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hKhb0 hKΔPos.le)) hLogPos.le)
        _ = _ := mul_one _
    -- Compare `2 * (K_hb + K_Δ) * ln n ≤ 2 * (K_hb + K_Δ) * (ln n)² ≤ n^{1 - 0.946 ε₀}` using `hNΔ` (`4 * K_Δ * ln n ≤ n`):
    have hKbhSmall : K_hb ≤ 1 := by
      dsimp only [K_hb]
      rw [div_le_iff₀ hR0PosR]; linarith
    have hPowGeN : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    -- Better: `2 * (K_hb + K_Δ) * ln n ≤ 4 * K_Δ * ln n ≤ n` isn't `< n^{1 - 0.946 ε₀}` directly; use `hNfr`!
    -- Actually `B_scale ≤ 2 * (K_hb + K_Δ) * ln n ≤ C_fr * ln n`? Wait: `K_hb + K_Δ ≤ C_Vcoef / 20`,
    -- and `hNfr` gives `C_fr * ln n ≤ n^{0.046 ε₀} ≤ n^{1 - 0.946 ε₀}`? Let's compare `C_fr` vs `2 * (K_hb + K_Δ)`!
    -- Since `c_beta ≤ 1`, `α_lam ≤ 1/40`, so `2 * C_Vcoef / α_lam² ≥ 2 * (20 * (K_hb + K_Δ)) * 1600 = 64000 * (K_hb + K_Δ)`!
    have hcBetaLe1 : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; norm_num) (by unfold certEpsDir; norm_num)
    have hTwoPowGe1 : (1 : ℝ) ≤ twoPowD := by
      dsimp only [twoPowD]; exact_mod_cast Fintype.card_pos (α := Band1StateSig p.R0)
    have hαLe1 : α_lam ≤ 1 := by
      dsimp only [α_lam]
      rw [div_le_one (by positivity)]
      nlinarith only [hcBetaLe1, hRtot0, hTwoPowGe1]
    have hCoefLe : 2 * (K_hb + K_Δ) ≤ C_fr := by
      dsimp only [C_fr, C_Vcoef]
      rw [le_div_iff₀ (sq_pos_of_pos hαLamPos)]
      have hSqLe1 : α_lam ^ 2 ≤ 1 := by nlinarith only [hαLamPos, hαLe1]
      nlinarith only [hSqLe1, hKhb0, hKΔPos, hKstepPos, hαLamPos]
    have hPowMono : (n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    have hFr := hNfr n hnFr; rw [pow_one] at hFr
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hCoefLe hLogPos.le) (le_trans hFr hPowMono))
  have hBnormLe : B_raw / qSl_min + B_scale ≤ 3 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
    have hDivPow : (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) / qSl_min =
        (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
      dsimp only [qSl_min]; rw [← Real.rpow_sub hnPos]; congr 1; ring
    have h1 : B_raw / qSl_min ≤ 2 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
      calc B_raw / qSl_min
          ≤ (2 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) / qSl_min :=
            div_le_div_of_nonneg_right hBrawLe hQSlMinPos.le
        _ = 2 * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) / qSl_min) := by ring
        _ = 2 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by rw [hDivPow]
    linarith
  have hStepRateLe : stepRate ≤ K_step * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp only [stepRate, K_step, B3_rate]
    have h1 : D * (certBand1RateConst / (n : ℝ)) ≤
        (D * certBand1RateConst) * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc D * (certBand1RateConst / (n : ℝ)) = (D * certBand1RateConst) * (1 / (n : ℝ)) := by ring
        _ ≤ (D * certBand1RateConst) * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogGe1 hnPos.le)
              (mul_nonneg (Nat.cast_nonneg _) certBand1RateConst_pos.le)
    linarith
  have hVmaxLe : V_max ≤ C_Vcoef * (A.card : ℝ) * (Real.log (n : ℝ)) *
      (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
    have hUstep : U_open * stepRate + B_scale ≤
        2 * (K_step + K_hb + K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 : U_open * stepRate ≤ 2 * (A.card : ℝ) * (K_step * (Real.log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hStepRateLe hUNN
      linarith
    dsimp only [V_max]
    calc (2 * (n : ℝ)) * ((B_raw / qSl_min + B_scale) * (U_open * stepRate + B_scale))
        ≤ (2 * (n : ℝ)) * ((3 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) *
            (2 * (K_step + K_hb + K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hnPos.le)
          exact mul_le_mul hBnormLe hUstep
            (add_nonneg (mul_nonneg hUNN hStepRatePos.le) hBscNN)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _))
      _ = 12 * (K_step + K_hb + K_Δ) * (A.card : ℝ) * (Real.log (n : ℝ)) *
            (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
          field_simp [hnPos.ne']; ring
      _ ≤ C_Vcoef * (A.card : ℝ) * (Real.log (n : ℝ)) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
          dsimp only [C_Vcoef]
          have hNN : 0 ≤ (A.card : ℝ) * (Real.log (n : ℝ)) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogPos.le) (Real.rpow_nonneg hnPos.le _)
          nlinarith only [hNN, hKstepPos, hKhb0, hKΔPos]
  -- Step 1: Discharge Freedman ratio `hRatio`!
  have hRatio :
      ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) *
        (2 * (V_max + (2 * (B_raw / qSl_min + B_scale)) * lam / 3)) ≤ lam ^ 2 := by
    have hFr := hNfr n hnFr; rw [pow_one] at hFr
    have hLin : (2 * (B_raw / qSl_min + B_scale)) * lam / 3 ≤
        4 * α_lam * (A.card : ℝ) * (Real.log (n : ℝ)) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
      have h1 : (2 * (B_raw / qSl_min + B_scale)) * lam / 3 ≤
          2 * (3 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * lam / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBnormLe (by norm_num)) hLamPos.le
      have h2 : 2 * (3 * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) * lam / 3 =
          2 * α_lam * (A.card : ℝ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
        dsimp only [lam]; ring
      have h3 : 2 * α_lam * (A.card : ℝ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) ≤
          4 * α_lam * (A.card : ℝ) * (Real.log (n : ℝ)) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
        have hNN : 0 ≤ α_lam * (A.card : ℝ) * (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) :=
          mul_nonneg (mul_nonneg hαLamPos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg hnPos.le _)
        nlinarith only [hNN, hLogGe1]
      linarith
    have hSum : 2 * (V_max + (2 * (B_raw / qSl_min + B_scale)) * lam / 3) ≤
        (2 * (C_Vcoef + 4 * α_lam)) * (Real.log (n : ℝ)) * (A.card : ℝ) *
          (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := by
      linarith only [hVmaxLe, hLin]
    have hPowComb : ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) *
          ((n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0)) *
          ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) =
        (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
    have hCoefFr : 2 * (C_Vcoef + 4 * α_lam) * Real.log (n : ℝ) ≤
        α_lam ^ 2 * ((n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0)) := by
      have hM := mul_le_mul_of_nonneg_left hFr (sq_nonneg α_lam)
      have hEq : α_lam ^ 2 * (C_fr * Real.log (n : ℝ)) =
          2 * (C_Vcoef + 4 * α_lam) * Real.log (n : ℝ) := by
        dsimp only [C_fr]; field_simp [(sq_pos_of_pos hαLamPos).ne']
      linarith
    calc ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) *
            (2 * (V_max + (2 * (B_raw / qSl_min + B_scale)) * lam / 3))
        ≤ ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) *
            ((2 * (C_Vcoef + 4 * α_lam) * Real.log (n : ℝ)) * (A.card : ℝ) *
              (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) := by
          refine mul_le_mul_of_nonneg_left (by linarith only [hSum]) (Real.rpow_nonneg hnPos.le _)
      _ ≤ ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) *
            ((α_lam ^ 2 * ((n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0))) * (A.card : ℝ) *
              (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnPos.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoefFr hACardPos.le)
            (Real.rpow_nonneg hnPos.le _)
      _ = α_lam ^ 2 * (A.card : ℝ) *
            (((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) * ((n : ℝ) ^ ((46 / 1000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0))) := by ring
      _ = α_lam ^ 2 * (A.card : ℝ) * ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) := by rw [hPowComb]
      _ ≤ α_lam ^ 2 * (A.card : ℝ) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hACardGe (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      _ = lam ^ 2 := by dsimp only [lam]; ring
  -- Helper: `Δexact ≤ Δ_max` for ALL `j < N`:
  have hΔExactLe : ∀ j < Nat.floor (certMass * (n : ℝ)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c) * Real.log (n : ℝ) ≤ Δ_max := by
    intro j hj
    have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := 165000) (eta1 := p.eta1) j c).2
    have hBarLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c ≤ certAlphaDiscDerivMax := by
      unfold concreteAlphaDiscDerivBarGen finsetMaxReal
      split_ifs with hNe
      · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v'
      · unfold certAlphaDiscDerivMax; norm_num
    have hLipN : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
        certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
      have h1 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ Real.log (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left hLogPos.le hnPos hSq
      have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      have hDivNN : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hLogPos.le hnPos.le
      nlinarith only [h1, hL0, hDivNN]
    have hMul := mul_le_mul_of_nonneg_right hBarLe (div_nonneg hLogPos.le hnPos.le)
    unfold concreteHLowMax at hQ
    have hKhEq : (20 * p.C0 * 165000 * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) =
        K_h * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [K_h]; ring
    dsimp only [Δ_max, K_Δ]
    linarith
  -- Step 2: Discharge `hGoodState` for every `j < N`, `j ≤ exitTick c`, `j < prefixStop rStop ω`!
  have hGoodState : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n p.R0 c →
      ∀ ω, j < prefixStop rStop ω →
        let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') L ≤
          ((21 / 10 : ℝ) * 165000) / ((r : ℝ) * (n : ℝ)) ∧
        (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
          (w ∉ L ∨ st.placed ∩ L = ∅) →
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
        (((st.openSet ∩ A).card : ℝ) *
          ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
        (((st.openSet ∩ A).card : ℝ) ≤
          U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c) ∧
        (∀ σ : Band1StateSig p.R0,
          |1 / (((1 + h_bar) ^ (j + 1)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c) -
           1 / (((1 + h_bar) ^ j) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c)| *
          ((stateLabeledOpenSet st A σ).card : ℝ) ≤ B_scale) ∧
        (∀ u ∈ st.openSet ∩ A,
          band2DelProb spec j st u ≤ spec.hLowMax j ∧
          (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
          band3DelProb spec j st u ≤ B3_rate) ∧
        (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
            spec.targetRate j l ∧
          spec.targetRate j l ≤ 1 ∧
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) := by
    intro j hj hjEx ω hjI spec st
    have hjFin : (⟨j, Nat.lt_succ_of_le hj.le⟩ : Fin (Nat.floor (certMass * (n : ℝ)) + 1)).1 = j := rfl
    have hNotStop : ∀ m : Fin (Nat.floor (certMass * (n : ℝ)) + 1), m.1 ≤ j →
        ¬ rStop m (pathPrefix ω m) := fun m hm hF => by
      have hLe : prefixStop rStop ω ≤ m.1 :=
        (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) m).mpr ⟨m, le_rfl, hF⟩
      omega
    let jF : Fin (Nat.floor (certMass * (n : ℝ)) + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotCoreJ : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovCore jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotMacroJ : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCoreJ (Or.inl h)
    have hNotHazJ : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
      hCovHaz jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotConeJ : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) :=
      hCovCone jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotGrzJ : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovGrz jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotSubJ : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      hCovSub jF (pathPrefix ω jF) (hNotStop jF le_rfl)
    have hNotB2LineJ : ¬ ruleExtBand2LineBound spec p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
      not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 hR0Pos hcCell hcRef
        hCalGraz hGeomAll hQCellAll hNotMacroJ hNotGrzJ hNotSubJ
    have hNotEmptyJ : ¬ ruleGloOpenLower spec concreteEmptyThresh jF (pathPrefix ω jF) :=
      not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
        (fun k hk c' hc' => (hActBase k hk c' hc').2.2) jF (pathPrefix ω jF) hNotCoreJ
    have hNotSlackJ : ¬ ruleGloBand1Slack spec jF (pathPrefix ω jF) :=
      not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
        (fun k hk c' hc' => (hActBase k hk c' hc').2.2)
        hTgtLt1 hLineSum jF (pathPrefix ω jF) hNotCoreJ
    -- Nonemptiness of active cells & `st.aborted = false`:
    have hAbFalse : st.aborted = false := by
      have hNotAb : ¬ ruleStateAborted jF (pathPrefix ω jF) :=
        hCovAb jF (pathPrefix ω jF) (hNotStop jF le_rfl)
      unfold ruleStateAborted at hNotAb; rw [hPtJ] at hNotAb
      exact Bool.eq_false_iff.mpr hNotAb
    have hNonemptyJ : ∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0 := by
      intro c' hc' h0
      apply hNotEmptyJ
      refine ⟨hj, c', hc', ?_⟩
      rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
    -- `realHitProb L ≤ 2.1 * 165000 / (r * n)`:
    have hHitLeJ : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') L ≤
        ((21 / 10 : ℝ) * 165000) / ((r : ℝ) * (n : ℝ)) := by
      by_contra hGt; push Not at hGt
      exact hNotB2LineJ ⟨hj, v, r, hr, d, hd, by rw [hPtJ]; exact hGt⟩
    -- Pre-closure geometric jump bound `≤ B_geom`:
    have hGeomJ : ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (w ∉ L ∨ st.placed ∩ L = ∅) →
        (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom := by
      intro c' _ w hw hNoCl
      have hG := card_line_geomBlocked_le_of_not_coneJump hdNe (d.1 * (v.2 : ℤ) - d.2 * (v.1 : ℤ))
        hAL hNotConeJ (by rw [hPtJ]; exact (Finset.mem_inter.mp hw).1) (by rw [hPtJ]; exact hNoCl)
      dsimp only at hG; rw [hPtJ] at hG; exact hG
    -- Thinning expectation cap `≤ M_t`:
    have hMtJ : ((st.openSet ∩ A).card : ℝ) *
        ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t := by
      have hCardSub : ((st.openSet ∩ A).card : ℝ) ≤ (A.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      exact mul_le_mul_of_nonneg_right hCardSub (by unfold certAlphaDiscDerivMax; positivity)
    -- Open-count cap `|(st.openSet ∩ A)| ≤ U_open * qSl(j + 1, c)`:
    set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c
    have hq0Pos : 0 < q0 := Real.exp_pos _
    have hq1Pos : 0 < q1 := Real.exp_pos _
    set Δex :=
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c) * Real.log (n : ℝ)
    have hΔex0 : 0 ≤ Δex := by
      have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := 165000) (eta1 := p.eta1) j c).1
      have hL0 : 0 ≤ concreteHLowMax p.C0 165000 p.eta1 n j := by unfold concreteHLowMax; positivity
      have hB0 : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j c) (by positivity)
      linarith
    have hΔexLe : Δex ≤ Δ_max := hΔExactLe j hj
    have hq0Eq : q0 = q1 * Real.exp Δex := by
      dsimp only [q0, q1, Δex]; unfold concreteQSlHatGen
      rw [← Real.exp_add]; congr 1; ring
    have hq1Eq : q1 = q0 * Real.exp (-Δex) := by
      dsimp only [q0, q1, Δex]; unfold concreteQSlHatGen
      rw [← Real.exp_add]; congr 1; ring
    have hExpΔLe : Real.exp Δex ≤ 3 / 2 := by
      have hB := Real.exp_bound (x := Δex) (n := 2) (by rw [abs_of_nonneg hΔex0]; linarith) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hB
      have hU := (abs_le.mp hB).2
      rw [abs_of_nonneg hΔex0] at hU
      have hΔQ : Δex ≤ 1 / 4 := le_trans hΔexLe hΔMaxLeQ
      nlinarith only [hU, hΔex0, hΔQ]
    have hSubCardLe : ((st.openSet ∩ A).card : ℝ) ≤
        (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c A := by
      have hEqSet : st.openSet ∩ A = L ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) := by
        dsimp only [A]; exact Finset.inter_left_comm _ _ _
      rw [hEqSet]
      by_contra hGt; push Not at hGt
      exact hNotSubJ ⟨v, r, hr, d, hd, c, hcMem, hcLive, hjEx, hSubst, by rw [hPtJ]; exact hGt⟩
    have hProdBetaLe1 : (∏ d' : PaperBand1DirIdx p.R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
        (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
    have hBand2Ric0 : band2Riccati 0 = 11 / 10 := by unfold band2Riccati; norm_num
    have hOpenLeU : ((st.openSet ∩ A).card : ℝ) ≤ U_open * q1 := by
      have hSubQLe : subsetQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c A ≤ (A.card : ℝ) * q0 := by
        unfold subsetQRef concreteQHatGen
        have h1 : (∏ d' : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n j d'.1 (c.band1Band d')) * q0 ≤ 1 * q0 :=
          mul_le_mul_of_nonneg_right hProdBetaLe1 hq0Pos.le
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      calc ((st.openSet ∩ A).card : ℝ)
          ≤ (102 / 100 : ℝ) * (11 / 10 : ℝ) * ((A.card : ℝ) * q0) := by
            rw [hBand2Ric0] at hSubCardLe
            exact le_trans hSubCardLe (mul_le_mul_of_nonneg_left hSubQLe (by norm_num))
        _ = (102 / 100 : ℝ) * (11 / 10 : ℝ) * (A.card : ℝ) * (q1 * Real.exp Δex) := by rw [hq0Eq]; ring
        _ ≤ (102 / 100 : ℝ) * (11 / 10 : ℝ) * (A.card : ℝ) * (q1 * (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpΔLe hq1Pos.le)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ ≤ U_open * q1 := by
            dsimp only [U_open]
            have hPq := mul_pos hACardPos hq1Pos
            nlinarith only [hPq]
    -- Scale-jump bound `≤ B_scale`:
    have hScaleJ : ∀ σ : Band1StateSig p.R0,
        |1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)| *
        ((stateLabeledOpenSet st A σ).card : ℝ) ≤ B_scale := by
      intro σ
      have hr0Ge1 : (1 : ℝ) ≤ (1 + h_bar) ^ j := one_le_pow₀ (by linarith)
      have hInv := abs_inv_damp_qSl_diff_le hr0Ge1 hq0Pos hhBarNN hΔex0 (by linarith)
      dsimp only at hInv
      rw [← hq1Eq, show (1 + h_bar) * (1 + h_bar) ^ j = (1 + h_bar) ^ (j + 1) by ring] at hInv
      have hSigLe : ((stateLabeledOpenSet st A σ).card : ℝ) ≤ U_open * q1 :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hOpenLeU
      calc |1 / (((1 + h_bar) ^ (j + 1)) * q1) - 1 / (((1 + h_bar) ^ j) * q0)| *
            ((stateLabeledOpenSet st A σ).card : ℝ)
          ≤ ((h_bar + Δex) / q1) * (U_open * q1) :=
            mul_le_mul hInv hSigLe (Nat.cast_nonneg _) (by positivity)
        _ = U_open * (h_bar + Δex) := by field_simp [hq1Pos.ne']
        _ ≤ U_open * (h_bar + Δ_max) := mul_le_mul_of_nonneg_left (by linarith) hUNN
        _ = B_scale := rfl
    -- Band-2 / thinning / Band-3 per-site bounds on `st.openSet ∩ A`:
    have hSiteRatesJ : ∀ u ∈ st.openSet ∩ A,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band3DelProb spec j st u ≤ B3_rate := by
      intro u hu
      have huO : u ∈ st.openSet := (Finset.mem_inter.mp hu).1
      have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega) p.R0 M_dir RB2
        hC0Pos (by norm_num) hEtaPos jF hj (pathPrefix ω jF) hNotB2LineJ hNotHazJ u
      dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
      have hB2NN : 0 ≤ band2DelProb spec j st u :=
        (realHitProb_bounds (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c')
          (band2KillerSet spec st u) (spec.hp0 j) (spec.hpSum j).le).1
      have hPSubLe := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hSumLe1 : spec.hLowMax j + spec.pSub j u ≤ 1 := by
        have h1 : spec.hLowMax j + spec.pSub j u ≤ Δ_max := by
          change concreteHLowMax p.C0 165000 p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j u ≤ _
          unfold concreteHLowMax
          have hKhEq : (20 * p.C0 * 165000 * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) =
              K_h * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [K_h]; ring
          dsimp only [Δ_max, K_Δ]
          have hL0 : 0 ≤ certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_nonneg (by unfold certAlphaDiscStepLip; norm_num) (div_nonneg hLogPos.le hnPos.le)
          linarith
        linarith
      have hB3Diff := hB3Pt j hj ω hjI u huO
      have hB3Le : band3DelProb spec j st u ≤ B3_rate := by
        have hHi := (abs_le.mp hB3Diff).2
        have hAD := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le u
        have hδLe : δ_Y ≤ Real.log (n : ℝ) / (n : ℝ) := by
          have h1 : δ_Y ≤ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_right hδSmall (sq_nonneg (Real.log (n : ℝ)))
            rw [one_div_mul_cancel (by positivity)] at this
            linarith
          have h2 : 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ Real.log (n : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hnPos]
            have hL3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hLogGe1, hLogSqGe1]
            nlinarith only [hL3, hnPos]
          linarith
        have hMul := mul_le_mul_of_nonneg_right hAD (div_nonneg hLogPos.le hnPos.le)
        dsimp only [B3_rate]; linarith
      exact ⟨hB2Lt.le, by linarith, hB3Le⟩
    -- Band-1 slack on open lines:
    have hSlackJ : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 := by
      intro l hlOpen
      have hTgt := hTgtLt1 j hj l
      have hNotBad : ¬ (spec.targetRate j l <
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ∨
          1 ≤ realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l)) :=
        fun hBad => hNotSlackJ ⟨hj, l, by rw [hPtJ]; exact hlOpen, by rw [hPtJ]; exact hBad⟩
      push Not at hNotBad
      exact ⟨hNotBad.1, hTgt.le, hNotBad.2⟩
    exact ⟨hAbFalse, hNonemptyJ, hHitLeJ, hGeomJ, hMtJ, hOpenLeU, hScaleJ, hSiteRatesJ, hSlackJ⟩
  -- Step 3: Discharge `hDriftUpper` (`≤ E_drift`)!
  have hDriftUpper : ∀ (k : ℕ) (hkN : k ≤ Nat.floor (certMass * (n : ℝ))),
      k ≤ paperRefinedCellExitTick n p.R0 c →
      ∀ ω, k ≤ prefixStop rStop ω →
        k < prefixStop (lineClosedRule (N := Nat.floor (certMass * (n : ℝ))) L) ω →
        0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1))
              (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
        let N := Nat.floor (certMass * (n : ℝ))
        let rC : ℕ → PaperBand1DirIdx p.R0 → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')
        let e : ℕ → Band1StateSig p.R0 → ℝ := fun m τ =>
          frozenRescaledOpen (N := N) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 h_bar L c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig p.R0 → ℝ := fun m τ =>
          frozenRescaledDoob (N := N) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 h_bar L c A τ m ω
        (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig p.R0,
          max (((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)) 0) ≤ E_drift := by
    intro k hkN hkEx ω hkStop hkOpen hPos N rC e M_m
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    have hPerStep : ∀ j ∈ Finset.range k,
        (∑ σ : Band1StateSig p.R0,
          max (((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)) 0) ≤
        ((c_beta / 40) * (A.card : ℝ)) / (2 * (n : ℝ)) := by
      intro j hjMem
      have hjk : j < k := Finset.mem_range.mp hjMem
      have hjN : j < N := lt_of_lt_of_le hjk hkN
      have hjEx : j ≤ paperRefinedCellExitTick n p.R0 c := le_trans hjk.le hkEx
      have hjStop : j < prefixStop rStop ω := lt_of_lt_of_le hjk hkStop
      have hjOpen : j < prefixStop (lineClosedRule (N := N) L) ω := lt_trans hjk hkOpen
      rcases hGoodState j hjN hjEx ω hjStop with
        ⟨hAbJ, hNEJ, hHitJ, _, _, hOpenUJ, _, hSiteJ, hSlackJ⟩
      let st := ω ⟨j, Nat.lt_succ_of_le hjN.le⟩
      have hHitCancel : (1 + h_bar) * realHitProb (spec.A_cur j) (spec.pCell j)
          (fun c' => st.openSet ∩ spec.cellPts c') L ≤ h_bar := by
        have h1pLe : 1 + h_bar ≤ 11 / 10 := by
          dsimp only [h_bar]; linarith [(hHbarSmall_of_R0_ge hn hR0Big).1]
        have hrGeR0 : (p.R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrGtR0.le
        have hDivLe : ((21 / 10 : ℝ) * 165000) / ((r : ℝ) * (n : ℝ)) ≤
            ((21 / 10 : ℝ) * 165000) / ((p.R0 : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hR0PosR hnPos) (mul_le_mul_of_nonneg_right hrGeR0 hnPos.le)
        calc (1 + h_bar) * realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') L
            ≤ (11 / 10 : ℝ) * (((21 / 10 : ℝ) * 165000) / ((p.R0 : ℝ) * (n : ℝ))) :=
              mul_le_mul h1pLe (le_trans hHitJ hDivLe)
                (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ L (spec.hp0 j) (spec.hpSum j).le).1
                (by norm_num)
          _ ≤ (3 * (165000 : ℝ)) / ((p.R0 : ℝ) * (n : ℝ)) := by
              rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (mul_pos hR0PosR hnPos).le; norm_num
      have hCapNext : ∀ d' : PaperBand1DirIdx p.R0,
          band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤ 2 - c_cap := fun d' => by
        have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d')
        have hMono : band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤
            band1CumLoadStep M_dir n N d'.1 (c.band1Band d') := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hjN))
              fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
        exact le_trans hMono hEnd
      have hRateLeL : ∀ d' : PaperBand1DirIdx p.R0,
          band1TildeLambda M_dir (certStageOfStep n j) d'.1 (c.band1Band d') ≤ L_rate := fun d' =>
        band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d'.1 (c.band1Band d')
      have hRateAll : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ R1_c / (n : ℝ) := fun l =>
        concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le l
      have hRateC : ∀ d' : PaperBand1DirIdx p.R0, rC j d' ≤ R1_c / (n : ℝ) := fun d' =>
        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d' (c.band1Band d')
      have hALive : ∀ u ∈ st.openSet ∩ A, u ∈ spec.livePts j := fun u hu =>
        mem_livePts_of_live_le_exitTick hn p.C0 165000 p.eta1 hcLive hjEx (hAC (Finset.mem_inter.mp hu).2)
      have hFr := frozenRescaled_oneStep_driftUpper_le hn3 p.R0 M_dir RB2 p.C0 165000 p.eta1 h_bar hjN
        hC0Pos.le (by norm_num) hEtaPos.le hhBarNN hdNe v c A hAL hAC ω hPos hAbJ hNEJ hjOpen hHitCancel
        hALive (fun u hu => (hSiteJ u hu).1) (fun u hu => (hSiteJ u hu).2.1) hSlackJ
        hcCapPos hLratePos (div_nonneg certBand1RateConst_pos.le hnPos.le) (by linarith)
        hCapNext hRateLeL hRateAll hRateC (hΔExactLe j hjN)
      dsimp only at hFr
      -- Bound `∑ σ, stateLabeledDriftErrSigned` using `sum_stateLabeledDriftErrSigned_le_of_b3Sum`!
      have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
        have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb
          have hT : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
          rw [hT]
          exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
            (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
        linarith
      have hInvJ : FullBand1Invariant spec st :=
        fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j hjN.le
      let p_site : ℝ := (4 / (3 * c_cell)) / (((n : ℝ) ^ 2) * qSl_min)
      have hpSite0 : 0 ≤ p_site := by dsimp only [p_site]; positivity
      have hSiteBound : ∀ u ∈ st.openSet ∩ A,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} ≤ p_site := by
        intro u _
        let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hjN.le⟩
        have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
        have hNotCoreJ : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
          hCovCore jF (pathPrefix ω jF) (fun hF => by
            have hLe : prefixStop rStop ω ≤ j :=
              (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
            omega)
        have hEqSing : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} =
            ∑ c' ∈ spec.A_cur j,
              if u ∈ st.openSet ∩ spec.cellPts c' then
                spec.pCell j c' / ((st.openSet ∩ spec.cellPts c').card : ℝ)
              else 0 := by
          unfold realHitProb
          refine Finset.sum_congr rfl fun c' hc' => ?_
          rw [if_neg (hNEJ c' hc')]
          by_cases huIn : u ∈ st.openSet ∩ spec.cellPts c'
          · rw [if_pos huIn]
            have hInter : ({u} : Finset (Fin n × Fin n)) ∩ (st.openSet ∩ spec.cellPts c') = {u} :=
              Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr huIn)
            rw [hInter, Finset.card_singleton, Nat.cast_one]; ring
          · rw [if_neg huIn]
            have hInter : ({u} : Finset (Fin n × Fin n)) ∩ (st.openSet ∩ spec.cellPts c') = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr huIn)
            rw [hInter, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
        rw [hEqSing]
        have hExt := not_ruleGloCore_implies_sitePlaceProb_le_extPStep hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          hcCell jF hjN (pathPrefix ω jF) hNotCoreJ (fun c' hc' => (hActBase j hjN c' hc').1) u
        dsimp only at hExt; rw [hPtJ] at hExt
        refine le_trans hExt ?_
        unfold extPStep
        split_ifs with hEx
        · let c₀ := Classical.choose hEx
          have hc₀P := paperRefinedCell_active_properties hjN (Classical.choose_spec hEx).1
          have hQGe := hQSlLive c₀ hc₀P.2.2.1 j hjN.le hc₀P.2.2.2
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hQGe (sq_nonneg _))
        · exact hpSite0
      have hHLowEq : concreteHLowMax p.C0 165000 p.eta1 n j =
          H_c * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold concreteHLowMax; dsimp only [H_c, K_h]; ring
      have hHLowNN : 0 ≤ H_c * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg hKh0 (div_nonneg hLogPos.le hnPos.le)
      have hPcNN : 0 ≤ P_c * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg (by dsimp only [P_c]; unfold certAlphaDiscDerivMax; norm_num)
          (div_nonneg hLogPos.le hnPos.le)
      have hSigned := sum_stateLabeledDriftErrSigned_le_of_b3Sum hn p.R0 M_dir RB2 p.C0 165000 p.eta1 hjN
        c A ω hFib hAbJ hNEJ hInvJ hSlackJ
        (H_low := H_c * (Real.log (n : ℝ) / (n : ℝ))) (P_sub := P_c * (Real.log (n : ℝ) / (n : ℝ)))
        hpSite0 (div_nonneg certBand1RateConst_pos.le hnPos.le)
        hHLowNN hB3NN hPcNN
        hSiteBound hRateAll
        ⟨by change 0 ≤ concreteHLowMax p.C0 165000 p.eta1 n j; rw [hHLowEq]; exact hHLowNN,
         by change concreteHLowMax p.C0 165000 p.eta1 n j ≤ _; rw [hHLowEq]⟩
        (fun u hu => le_trans (hSiteJ u hu).1 (by change concreteHLowMax p.C0 165000 p.eta1 n j ≤ _; rw [hHLowEq]))
        (fun u hu => (hSiteJ u hu).2.2)
        (fun u _ => concretePSub_le_const hn3 p.R0 M_dir RB2 hjN.le u)
      dsimp only at hSigned
      set qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 (j + 1) c
      set qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c
      have hqNextPos : 0 < qSl_next := Real.exp_pos _
      have hqCurPos : 0 < qSl_cur := Real.exp_pos _
      have hOpenDivNext : ((st.openSet ∩ A).card : ℝ) / qSl_next ≤ 2 * (A.card : ℝ) :=
        (div_le_iff₀ hqNextPos).mpr hOpenUJ
      have hQNextLeCur : qSl_next ≤ qSl_cur := by
        dsimp only [qSl_next, qSl_cur]; unfold concreteQSlHatGen
        apply Real.exp_le_exp.mpr
        have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := 165000) (eta1 := p.eta1) j c).1
        have hL0 : 0 ≤ concreteHLowMax p.C0 165000 p.eta1 n j := by unfold concreteHLowMax; positivity
        have hB0 : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j c) (by positivity)
        linarith
      have hOpenDivCur : ((st.openSet ∩ A).card : ℝ) / qSl_cur ≤ 2 * (A.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqNextPos hQNextLeCur) hOpenDivNext
      -- Piece A: Band-3 signed sum `≤ 2 * |A| * δ_Y ≤ (c_beta / 160) * |A| / (2 * n)`!
      have hB3Sum : (1 / qSl_next) * (∑ σ : Band1StateSig p.R0,
            |∑ u ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st u -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
          ((c_beta / 160) * (A.card : ℝ)) / (2 * (n : ℝ)) := by
        have h1 : (∑ σ : Band1StateSig p.R0,
              |∑ u ∈ stateLabeledOpenSet st A σ,
                (band3DelProb spec j st u -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
            ((st.openSet ∩ A).card : ℝ) * δ_Y := by
          calc _ ≤ ∑ σ : Band1StateSig p.R0, ∑ u ∈ stateLabeledOpenSet st A σ, δ_Y :=
                Finset.sum_le_sum fun σ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun u hu => hB3Pt j hjN ω hjStop u (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1)
            _ = ∑ σ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ).card : ℝ) * δ_Y :=
                Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_const, nsmul_eq_mul]
            _ = (∑ σ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ).card : ℝ)) * δ_Y := (Finset.sum_mul _ _ _).symm
            _ = ((st.openSet ∩ A).card : ℝ) * δ_Y := by rw [sum_stateLabeledOpenSet_card]
        have hLogBig : 640 / c_beta ≤ (Real.log (n : ℝ)) ^ 2 := by
          have hCeil : Real.exp (Real.sqrt (640 / c_beta)) ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnLog)
          have hSqrtLe : Real.sqrt (640 / c_beta) ≤ Real.log (n : ℝ) := by
            calc Real.sqrt (640 / c_beta) = Real.log (Real.exp (Real.sqrt (640 / c_beta))) := (Real.log_exp _).symm
              _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hCeil
          have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrtLe 2
          rwa [Real.sq_sqrt (by positivity)] at hSq
        have hδBudget : 4 * (n : ℝ) * δ_Y ≤ c_beta / 160 := by
          have h1' : 1 / (Real.log (n : ℝ)) ^ 2 ≤ c_beta / 640 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by norm_num)]
            have := (div_le_iff₀ hcBetaPos).mp hLogBig; linarith
          linarith
        calc (1 / qSl_next) * _
            ≤ (1 / qSl_next) * (((st.openSet ∩ A).card : ℝ) * δ_Y) :=
              mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hqNextPos).le
          _ = (((st.openSet ∩ A).card : ℝ) / qSl_next) * δ_Y := by ring
          _ ≤ (2 * (A.card : ℝ)) * δ_Y := mul_le_mul_of_nonneg_right hOpenDivNext hδ0
          _ ≤ ((c_beta / 160) * (A.card : ℝ)) / (2 * (n : ℝ)) := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
              have := mul_le_mul_of_nonneg_right hδBudget hACardPos.le
              linarith
      -- Piece B + C: deterministic `detSiteDriftErrBudget + Δ_max² + stepLip + (4Δ+2h)*D*R1`!
      have hDetAndQuad :
          (((st.openSet ∩ A).card : ℝ) / qSl_next) *
            (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
              (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
             Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
          ((4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ)))) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) ≤
          ((c_beta / 80) * (A.card : ℝ)) / (2 * (n : ℝ)) := by
        -- Split `detSiteDriftErrBudget` cleanly into `p_site`-linear part + `(ln n / n)²` part!
        have hcBeta160Pos : (0 : ℝ) < c_beta / 160 := div_pos hcBetaPos (by norm_num)
        have hPsitePart : 4 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site) ≤ c_beta / 160 := by
          have hPsiteEq : 4 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site) =
              C_psite / ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) := by
            dsimp only [C_psite, p_site, qSl_min]
            rw [Real.rpow_neg hnPos.le, Real.rpow_sub hnPos, Real.rpow_one]
            field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos ((96 / 100 : ℝ) * certEps0)).ne']
          rw [hPsiteEq, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          have hPs := hNps n hnPs
          have := (div_le_iff₀ hcBeta160Pos).mp hPs
          linarith
        have hRateSplit :
            detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
              (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
            (4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ))) ≤
            (D + D * D + twoPowD * (D + D * D)) * p_site +
            (C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2)) := by
          have hInvLeLog : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hLogGe1 hnPos.le
          have hLogLeSq : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith only [hLogGe1]) (sq_nonneg _)
          set sL : ℝ := Real.log (n : ℝ) / (n : ℝ)
          have hsLPos : 0 < sL := div_pos hLogPos hnPos
          have hR1Le : R1_c / (n : ℝ) ≤ R1_c * sL := by
            have h1 := mul_le_mul_of_nonneg_left hInvLeLog certBand1RateConst_pos.le
            have hEq : R1_c / (n : ℝ) = R1_c * ((1 : ℝ) / (n : ℝ)) := by ring
            rw [hEq]; exact h1
          have hHbarLe : h_bar ≤ K_hb * sL := by
            have h1 := mul_le_mul_of_nonneg_left hInvLeLog hKhb0
            have hEq : h_bar = K_hb * ((1 : ℝ) / (n : ℝ)) := by dsimp only [h_bar, K_hb]; ring
            rw [hEq]; exact h1
          have hDetMono :
              detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD ≤
              detSiteDriftErrBudget D p_site (R1_c * sL) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD := by
            unfold detSiteDriftErrBudget
            have hR10 : 0 ≤ R1_c / (n : ℝ) := div_nonneg certBand1RateConst_pos.le hnPos.le
            have hR1Sq : (R1_c / (n : ℝ)) ^ 2 ≤ (R1_c * sL) ^ 2 := pow_le_pow_left₀ hR10 hR1Le 2
            have hH0 : 0 ≤ H_c * sL := mul_nonneg hKh0 hsLPos.le
            have hB30' : 0 ≤ B3_c * sL :=
              mul_nonneg (by dsimp only [B3_c]; unfold certAlphaDiscDerivMax; norm_num) hsLPos.le
            have hP0 : 0 ≤ P_c * sL :=
              mul_nonneg (by dsimp only [P_c]; unfold certAlphaDiscDerivMax; norm_num) hsLPos.le
            have hD0 : 0 ≤ D := Nat.cast_nonneg _
            have h1 : (H_c * sL + B3_c * sL) * (D * (R1_c / (n : ℝ))) ≤ (H_c * sL + B3_c * sL) * (D * (R1_c * sL)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1Le hD0) (by linarith)
            have h2 : (H_c * sL + P_c * sL) * (D * (R1_c / (n : ℝ)) + H_c * sL + B3_c * sL) ≤
                (H_c * sL + P_c * sL) * (D * (R1_c * sL) + H_c * sL + B3_c * sL) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hD0, hR1Le]) (by linarith)
            have h3 : (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c / (n : ℝ)) + 2 * (P_c * sL)) * (R1_c / (n : ℝ)) ≤
                (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c * sL) + 2 * (P_c * sL)) * (R1_c * sL) :=
              mul_le_mul (by nlinarith only [hD0, hR1Le]) hR1Le hR10 (by nlinarith only [hH0, hB30', hP0, hD0, hR10, hR1Le])
            have h4 : D * (p_site + (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c / (n : ℝ)) + 2 * (P_c * sL)) * (R1_c / (n : ℝ))) +
                D * D * (p_site + 3 * (R1_c / (n : ℝ)) ^ 2) ≤
                D * (p_site + (3 * (H_c * sL) + B3_c * sL + 3 * D * (R1_c * sL) + 2 * (P_c * sL)) * (R1_c * sL)) +
                D * D * (p_site + 3 * (R1_c * sL) ^ 2) := by nlinarith only [hD0, h3, hR1Sq]
            have h5 := mul_le_mul_of_nonneg_left h4 hTwoPowPos.le
            nlinarith only [hD0, h1, h2, hR1Sq, h5]
          have hExtraMono : (4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ))) ≤
              (4 * K_Δ + 2 * K_hb) * (D * R1_c) * sL ^ 2 := by
            have h1 : 4 * Δ_max + 2 * h_bar ≤ (4 * K_Δ + 2 * K_hb) * sL := by
              dsimp only [Δ_max, sL]; linarith
            have h2 : D * (R1_c / (n : ℝ)) ≤ D * (R1_c * sL) :=
              mul_le_mul_of_nonneg_left hR1Le (Nat.cast_nonneg _)
            have hDR1NN : 0 ≤ D * (R1_c / (n : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le hnPos.le)
            have h4K2K : 0 ≤ (4 * K_Δ + 2 * K_hb) * sL :=
              mul_nonneg (by linarith) hsLPos.le
            calc (4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ)))
                ≤ ((4 * K_Δ + 2 * K_hb) * sL) * (D * (R1_c * sL)) :=
                  mul_le_mul h1 h2 hDR1NN h4K2K
              _ = (4 * K_Δ + 2 * K_hb) * (D * R1_c) * sL ^ 2 := by ring
          have hLipMono : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
              (certAlphaDiscStepLip / 2) * sL ^ 2 := by
            have hL0 : 0 ≤ certAlphaDiscStepLip / 2 := by unfold certAlphaDiscStepLip; norm_num
            have hsLSq : sL ^ 2 = (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) := by dsimp only [sL]; ring
            rw [hsLSq]; exact mul_le_mul_of_nonneg_left hLogLeSq hL0
          have hAlgEq :
              detSiteDriftErrBudget D p_site (R1_c * sL) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD +
              (K_Δ * sL) ^ 2 + (certAlphaDiscStepLip / 2) * sL ^ 2 +
              (4 * K_Δ + 2 * K_hb) * (D * R1_c) * sL ^ 2 =
              (D + D * D + twoPowD * (D + D * D)) * p_site + (C_quad / 4) * sL ^ 2 := by
            unfold detSiteDriftErrBudget; dsimp only [C_quad]; ring
          have hsLSq : sL ^ 2 = (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) := by dsimp only [sL]; ring
          rw [← hsLSq]
          change detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * sL) (B3_c * sL) (P_c * sL) twoPowD +
            (K_Δ * sL) ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) +
            (4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ))) ≤ _
          linarith only [hDetMono, hExtraMono, hLipMono, hAlgEq]
        have hQuadPart : 4 * (n : ℝ) * ((C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) ≤ c_beta / 160 := by
          have hQd := hNqd n hnQd; rw [Real.rpow_one] at hQd
          have hSimp : 4 * (n : ℝ) * ((C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) =
              (C_quad * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by field_simp [hnPos.ne']
          rw [hSimp, div_le_iff₀ hnPos]
          have hQd' : C_quad * (Real.log (n : ℝ)) ^ 2 / (c_beta / 160) ≤ (n : ℝ) := by
            simpa only [div_mul_eq_mul_div] using hQd
          have hMul := (div_le_iff₀ hcBeta160Pos).mp hQd'
          linarith
        have hDetNN : 0 ≤ detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
            (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) :=
          add_nonneg (add_nonneg
            (detSiteDriftErrBudget_nonneg (Nat.cast_nonneg _) hpSite0
              (div_nonneg certBand1RateConst_pos.le hnPos.le) hHLowNN hB3NN hPcNN hTwoPowPos.le)
            (sq_nonneg _))
            (mul_nonneg (by unfold certAlphaDiscStepLip; norm_num) (div_nonneg hLogPos.le (sq_nonneg _)))
        have hComb :
            (((st.openSet ∩ A).card : ℝ) / qSl_next) *
              (detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
                (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD +
               Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
            ((4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ)))) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) ≤
            (2 * (A.card : ℝ)) *
              ((D + D * D + twoPowD * (D + D * D)) * p_site +
               (C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) := by
          have h1 := mul_le_mul_of_nonneg_right hOpenDivNext hDetNN
          have hCoeffNN : 0 ≤ (4 * Δ_max + 2 * h_bar) * (D * (R1_c / (n : ℝ))) :=
            mul_nonneg (by linarith only [hΔMaxPos, hhBarNN])
              (mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le hnPos.le))
          have h2 := mul_le_mul_of_nonneg_left hOpenDivCur hCoeffNN
          have h3 := mul_le_mul_of_nonneg_left hRateSplit (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hACardPos.le)
          linarith only [h1, h2, h3]
        refine le_trans hComb ?_
        rw [le_div_iff₀ (mul_pos (by norm_num) hnPos)]
        have hSumBud : 4 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site +
            (C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) ≤ c_beta / 80 := by
          linarith only [hPsitePart, hQuadPart]
        have hMulA := mul_le_mul_of_nonneg_right hSumBud hACardPos.le
        have hAlgComb : (2 * (A.card : ℝ)) *
            ((D + D * D + twoPowD * (D + D * D)) * p_site +
             (C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) * (2 * (n : ℝ)) =
            4 * (n : ℝ) * ((D + D * D + twoPowD * (D + D * D)) * p_site +
             (C_quad / 4) * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2))) * (A.card : ℝ) := by ring
        linarith only [hMulA, hAlgComb]
      -- Piece D: Euler discretization `2 * twoPowD * |A| * (D * e1 + (D * stepB)²)`!
      let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
      let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
      have hEulPart : 2 * (twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) ≤
          ((c_beta / 160) * (A.card : ℝ)) / (2 * (n : ℝ)) := by
        have hcBeta160Pos : (0 : ℝ) < c_beta / 160 := div_pos hcBetaPos (by norm_num)
        have he1Eq : e1 = (4 * L_rate ^ 2 / c_cap) / ((n : ℝ) ^ 2) := by dsimp only [e1]; ring
        have h4L2NN : 0 ≤ 4 * L_rate ^ 2 / c_cap := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le
        have he1Le : e1 ≤ (4 * L_rate ^ 2 / c_cap) / (n : ℝ) := by
          rw [he1Eq]; exact div_le_div_of_nonneg_left h4L2NN hnPos (by nlinarith only [hn1])
        have hStepLe : stepB ≤ (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap) / (n : ℝ) := by
          dsimp only [stepB]
          have hEq : 2 * L_rate / (c_cap * (n : ℝ)) = (2 * L_rate / c_cap) / (n : ℝ) := by ring
          rw [hEq, add_div]; linarith only [he1Le]
        have hStepSq : (D * stepB) ^ 2 ≤ ((D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2) := by
          have h1 : D * stepB ≤ (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) / (n : ℝ) :=
            calc D * stepB ≤ D * ((2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap) / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hStepLe (Nat.cast_nonneg D_nat)
              _ = (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) / (n : ℝ) := by ring
          have he1NN : 0 ≤ e1 := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcCapPos.le
          have hStepNN : 0 ≤ stepB := add_nonneg
            (div_nonneg (mul_nonneg (by norm_num) hLratePos.le) (mul_nonneg hcCapPos.le hnPos.le)) he1NN
          have hSq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hStepNN) h1 2
          rwa [div_pow] at hSq
        have hTermLe : 2 * (twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) ≤
            (C_eul / 2) * (A.card : ℝ) / ((n : ℝ) ^ 2) := by
          have hInner : D * e1 + (D * stepB) ^ 2 ≤
              (D * (4 * L_rate ^ 2 / c_cap) + (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2) := by
            rw [add_div, he1Eq]
            have hEqD : D * ((4 * L_rate ^ 2 / c_cap) / ((n : ℝ) ^ 2)) = (D * (4 * L_rate ^ 2 / c_cap)) / ((n : ℝ) ^ 2) := by ring
            rw [hEqD]
            exact add_le_add le_rfl hStepSq
          have hMul := mul_le_mul_of_nonneg_left hInner
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hTwoPowPos.le hACardPos.le))
          have hAlgEul : 2 * (twoPowD * (A.card : ℝ)) *
              ((D * (4 * L_rate ^ 2 / c_cap) + (D * (2 * L_rate / c_cap + 4 * L_rate ^ 2 / c_cap)) ^ 2) / ((n : ℝ) ^ 2)) =
              (C_eul / 2) * (A.card : ℝ) / ((n : ℝ) ^ 2) := by dsimp only [C_eul]; ring
          have hAlgLHS : 2 * (twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) =
              2 * (twoPowD * (A.card : ℝ)) * (D * e1 + (D * stepB) ^ 2) := by ring
          rw [hAlgLHS, ← hAlgEul]; exact hMul
        have hCeil : C_eul / (c_beta / 160) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnEul)
        have hCLe : C_eul ≤ (c_beta / 160) * (n : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hcBeta160Pos).mp hCeil
        refine le_trans hTermLe ?_
        rw [div_le_div_iff₀ (sq_pos_of_pos hnPos) (mul_pos (by norm_num) hnPos)]
        have hMul := mul_le_mul_of_nonneg_right hCLe (mul_nonneg hACardPos.le hnPos.le)
        nlinarith only [hMul]
      -- Combine `hFr`, `hSigned`, `hB3Sum`, `hDetAndQuad`, `hEulPart`!
      have hSignedScaled := mul_le_mul_of_nonneg_left hSigned (one_div_pos.mpr hqNextPos).le
      have hAlg1 : (1 / qSl_next) * ((∑ σ : Band1StateSig p.R0,
            |∑ u ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st u -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ)))|) +
          detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
            (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD * ((st.openSet ∩ A).card : ℝ)) =
          (1 / qSl_next) * (∑ σ : Band1StateSig p.R0,
            |∑ u ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st u -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ)))|) +
          (((st.openSet ∩ A).card : ℝ) / qSl_next) *
            detSiteDriftErrBudget D p_site (R1_c / (n : ℝ)) (H_c * (Real.log (n : ℝ) / (n : ℝ))) B3_rate
              (P_c * (Real.log (n : ℝ) / (n : ℝ))) twoPowD := by ring
      have hFinalStep : ((c_beta / 160) * (A.card : ℝ)) / (2 * (n : ℝ)) +
          ((c_beta / 80) * (A.card : ℝ)) / (2 * (n : ℝ)) +
          ((c_beta / 160) * (A.card : ℝ)) / (2 * (n : ℝ)) =
          ((c_beta / 40) * (A.card : ℝ)) / (2 * (n : ℝ)) := by ring
      linarith only [hFr, hSignedScaled, hAlg1, hB3Sum, hDetAndQuad, hEulPart, hFinalStep]
    calc (∑ j ∈ Finset.range k, _)
        ≤ ∑ _j ∈ Finset.range k, (((c_beta / 40) * (A.card : ℝ)) / (2 * (n : ℝ))) :=
          Finset.sum_le_sum hPerStep
      _ = (k : ℝ) * (((c_beta / 40) * (A.card : ℝ)) / (2 * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (((c_beta / 40) * (A.card : ℝ)) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hkN) hNLe2n)
            (div_nonneg (mul_nonneg (div_nonneg hcBetaPos.le (by norm_num)) hACardPos.le)
              (mul_nonneg (by norm_num) hnPos.le))
      _ = E_drift := by dsimp only [E_drift]; field_simp [hnPos.ne']
  -- Step 4: Discharge `hBarrierAbsorb`!
  have hBarrierAbsorb : ∀ (k : ℕ), k ≤ Nat.floor (certMass * (n : ℝ)) → k ≤ paperRefinedCellExitTick n p.R0 c →
      let N := Nat.floor (certMass * (n : ℝ))
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
      let M_max : ℝ := twoPowD * (lam + bias)
      let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
      (101 / 100 : ℝ) * (subsetQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c A +
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c * B_tot) ≤
      (102 / 100 : ℝ) * band2Riccati 0 * subsetQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c A := by
    intro k hkN _ N p_bad bias M_max B_tot
    have hBiasLe : bias ≤ lam := by
      have hInvQ : 1 / qSl_min ≤ (n : ℝ) := by
        dsimp only [qSl_min]
        rw [one_div, ← Real.rpow_neg hnPos.le, neg_neg]
        calc (n : ℝ) ^ (1 - (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hBscLeA : B_scale ≤ (A.card : ℝ) * (n : ℝ) := by
        have h1 : B_scale ≤ (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) := hBscLePow
        have h2 : (n : ℝ) ^ (1 - (946 / 1000 : ℝ) * certEps0) ≤ (n : ℝ) := by
          calc _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := le_trans (Real.one_le_rpow hn1 (by unfold certEps0; norm_num)) hACardGe
        nlinarith only [h1, h2, hA1, hnPos]
      have hSumLe : A_max / qSl_min + B_scale ≤ 2 * (A.card : ℝ) * (n : ℝ) := by
        have h1 : A_max / qSl_min ≤ (A.card : ℝ) * (n : ℝ) := by
          dsimp only [A_max]; rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hInvQ hACardPos.le
        linarith
      have hNb := hNbias n hnBias
      rw [Real.rpow_two] at hNb
      calc bias ≤ (2 * (n : ℝ)) * (2 * (A.card : ℝ) * (n : ℝ)) * p_bad := by
            dsimp only [bias]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hNLe2n hSumLe
                (add_nonneg (div_nonneg (Nat.cast_nonneg _) hQSlMinPos.le) hBscNN)
                (mul_nonneg (by norm_num) hnPos.le))
              (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        _ = (8 * ((n : ℝ) ^ 2) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) * (A.card : ℝ) := by
            dsimp only [p_bad, L_ch]; ring
        _ ≤ α_lam * (A.card : ℝ) := mul_le_mul_of_nonneg_right hNb.le hACardPos.le
        _ = lam := rfl
    have hBtotLe : B_tot ≤ (3 / 40 : ℝ) * c_beta * (A.card : ℝ) := by
      have h1 : (1 + 2 * R_tot) * (twoPowD * (lam + bias)) ≤ (1 / 20 : ℝ) * c_beta * (A.card : ℝ) := by
        have h2lam : lam + bias ≤ 2 * lam := by linarith only [hBiasLe]
        have hRtot1Pos : 0 < 1 + 2 * R_tot := by linarith only [hRtot0]
        have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2lam hTwoPowPos.le) hRtot1Pos.le
        have hSimp : (1 + 2 * R_tot) * (twoPowD * (2 * lam)) = (1 / 20 : ℝ) * c_beta * (A.card : ℝ) := by
          dsimp only [lam, α_lam]
          field_simp [hRtot1Pos.ne', hTwoPowPos.ne']; ring
        linarith only [hMul, hSimp]
      dsimp only [B_tot, M_max, E_drift]; linarith only [h1]
    have hProdBetaGe : c_beta ≤ ∏ d' : PaperBand1DirIdx p.R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
      have hEach : ∀ d' : PaperBand1DirIdx p.R0,
          (0.225 * certEpsDir : ℝ) ≤ band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := fun d' => by
        unfold band1BetaTotStepGen
        apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
        have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d')
        have hMono : band1CumLoadStep M_dir n k d'.1 (c.band1Band d') ≤
            band1CumLoadStep M_dir n N d'.1 (c.band1Band d') := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
              fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
        have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
        rw [h45] at hEnd
        exact le_trans hMono hEnd
      have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0)))
        (fun _ _ => by unfold certEpsDir; norm_num) (fun d' _ => hEach d')
      rw [Finset.prod_const, Finset.card_univ] at hP; exact hP
    set qSlK := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c
    have hqSlKPos : 0 < qSlK := Real.exp_pos _
    have hSubQGe : c_beta * (A.card : ℝ) * qSlK ≤ subsetQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c A := by
      unfold subsetQRef concreteQHatGen
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdBetaGe hACardPos.le) hqSlKPos.le
      linarith only [h1]
    have hRic0 : band2Riccati 0 = 11 / 10 := by unfold band2Riccati; norm_num
    rw [hRic0]
    have hMulB := mul_le_mul_of_nonneg_left hBtotLe hqSlKPos.le
    have hEqQ : qSlK * ((3 / 40 : ℝ) * c_beta * (A.card : ℝ)) = (3 / 40 : ℝ) * (c_beta * (A.card : ℝ) * qSlK) := by ring
    have hPosQ : 0 ≤ c_beta * (A.card : ℝ) * qSlK :=
      mul_nonneg (mul_nonneg hcBetaPos.le hACardPos.le) hqSlKPos.le
    linarith only [hSubQGe, hMulB, hEqQ, hPosQ]
  -- Step 5: Assemble all 12 witnesses for `Band2SubstParamsValid`!
  refine ⟨B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
    hBrawPos, hBscNN, hQSlMinPos, hB3NN, hUNN, hVPos, hLamPos, hRatio, ?_, ?_, le_rfl, ?_, ?_,
    hGoodState, hDriftUpper, hBarrierAbsorb⟩
  · -- `hBrawGe`
    have h1 : D * (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ D := by
      calc _ ≤ D * 1 := mul_le_mul_of_nonneg_left hMaxInter1 (Nat.cast_nonneg _)
        _ = D := mul_one _
    have h2 : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) ≤ 2 * M_v + L_ch := by
      have hMv0 : 0 ≤ M_v := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hACardPos.le)
        (div_nonneg certBand1RateConst_pos.le hnPos.le)
      have hPos : 0 ≤ 2 * M_v + L_ch := add_nonneg (mul_nonneg (by norm_num) hMv0) (sq_nonneg _)
      calc _ ≤ 1 * (2 * M_v + L_ch) := mul_le_mul_of_nonneg_right hMaxInter1 hPos
        _ = 2 * M_v + L_ch := one_mul _
    dsimp only [B_raw]; linarith only [h1, h2]
  · -- `hQSlLo`
    intro j hj hjEx
    exact hQSlLive c hcLive (j + 1) (Nat.succ_le_of_lt hj) hjEx
  · -- `hMv`
    have hCard := card_band1LinesMeeting_subset_le (R0 := p.R0) A
    have hCast : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) ≤ D * (A.card : ℝ) := by
      dsimp only [D, D_nat]; exact_mod_cast hCard
    exact mul_le_mul_of_nonneg_right hCast (div_nonneg certBand1RateConst_pos.le hnPos.le)
  · -- `hVarBudget`
    dsimp only [V_max]
    exact mul_le_mul_of_nonneg_right hNLe2n
      (mul_nonneg (add_nonneg (div_nonneg hBrawPos.le hQSlMinPos.le) hBscNN)
        (add_nonneg (mul_nonneg hUNN hStepRatePos.le) hBscNN))

theorem exists_N_band2SubstParamsValid_of_pointwiseY
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {c_cell c_qRef : ℝ} (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef)
    {N_base : ℕ} (hNbase3 : 3 ≤ N_base)
    (hBaseAll : ∀ n ≥ N_base, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        spec.targetRate k l < 1) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
          unifiedStagePCell p.R0 M_dir st c *
            (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤
            (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ)))) :
    let p := certScheduleBaseActual
    ∃ N_sub : ℕ, N_base ≤ N_sub ∧ ∀ n ≥ N_sub, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
        (δ_Y : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleStateAborted k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump p.R0 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
          let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        Band2SubstParamsValid hn (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2)
          p.C0 165000 p.eta1 rStop ((Real.log (n : ℝ)) ^ 2) ((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)) :=
  exists_N_band2SubstParamsValid_of_pointwiseY_gen certScheduleBaseActual certScheduleBaseActual_eps0
    certScheduleBaseActual_R0_ge hM hDiv80k hMSize hcCell hcRef hNbase3 hBaseAll

/-! ### 4. Master Zero-Parameter `I_ext` First-Failure Tail & Vanishing Bound -/

noncomputable def extActualTailBoundGen (R0 M_dir : ℕ) (eta1 : ℝ) (n : ℕ) : ℝ :=
  let N := Nat.floor (certMass * (n : ℝ))
  let RB2 := Nat.floor ((n : ℝ) ^ eta1)
  let s := extMomentOrder n
  let L_ch := (Real.log (n : ℝ)) ^ 2
  let R_F := (n : ℝ) ^ ((8 / 10 : ℝ) * certEps0)
  ((N : ℝ) * ((n : ℝ) ^ 4) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1 +
   ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 +
   ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 +
   (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) *
    ((1 / 4 : ℝ) ^ s) +
  Real.exp (-1000 * Real.log (n : ℝ)) +
  ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
    (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
     (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * (2 * Real.exp (-L_ch))))

/-- Explicit vanishing upper bound on the actual `I_ext` first-failure tail (excluding optional `p_extra`). -/
noncomputable def extActualTailBound (R0 M_dir : ℕ) (n : ℕ) : ℝ :=
  extActualTailBoundGen R0 M_dir certScheduleBaseActual.eta1 n

lemma extActualTailBound_nonneg (R0 M_dir n : ℕ) : 0 ≤ extActualTailBound R0 M_dir n := by
  unfold extActualTailBound extActualTailBoundGen; positivity

/-- **EXPLICIT VANISHING LIMIT (`tendsto_extActualTailBound_zero`)**:
    `extActualTailBound R0 M_dir n → 0` as `n → ∞`! -/
theorem tendsto_extActualTailBound_zero (R0 M_dir : ℕ) :
    Tendsto (extActualTailBound R0 M_dir) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  let K_cell : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
  let C_sq : ℝ := (2 * K_cell * Real.exp 1 + 12 * Real.exp 2 + 8 * K_cell * Real.exp 1) +
    (8 * K_cell * twoPowD + 16 * K_cell * twoPowD)
  obtain ⟨N_sq, hNsq3, hNsq⟩ := exists_N_poly_mul_exp_neg_sqLog_lt
    (C := C_sq) (p := 8) (c := 1) (ε := ε / 2) (by dsimp only [C_sq]; positivity)
    (by norm_num) one_pos (half_pos hε)
  obtain ⟨N_rf, _, hNrf⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 1) (δ := (8 / 10 : ℝ) * certEps0) (by positivity) 2
  let N_poly : ℕ := max 3 (Nat.ceil (2 / ε) + 1)
  refine ⟨max (max N_sq N_rf) N_poly, fun n hnGe => ?_⟩
  have hnSq : N_sq ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnRf : N_rf ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnPoly : N_poly ≤ n := le_trans (le_max_right _ _) hnGe
  have hn3 : 3 ≤ n := le_trans hNsq3 hnSq
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (extActualTailBound_nonneg R0 M_dir n)]
  -- Bound `(1/4)^s ≤ exp(-(ln n)²)`, `exp(-R_F) ≤ exp(-(ln n)²)`, and `exp(-1000 ln n) < ε/2`!
  have hQuarterExp : (1 / 4 : ℝ) ^ (extMomentOrder n) ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    have hQuarterLe : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hE : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
      rw [Real.exp_neg]
      calc (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := one_div 4
        _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) hE
    calc (1 / 4 : ℝ) ^ (extMomentOrder n)
        ≤ (Real.exp (-1)) ^ (extMomentOrder n) := pow_le_pow_left₀ (by norm_num) hQuarterLe _
      _ = Real.exp (-((extMomentOrder n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
          apply Real.exp_le_exp.mpr; linarith [extMomentOrder_ge_sq_log (n := n)]
  have hRFExp : Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have h1 := hNrf n hnRf; linarith
  have hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Nat.floor_le (by unfold certMass; positivity : 0 ≤ certMass * (n : ℝ))
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hNp1Le3n : ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    push_cast; linarith
  have hRB2LeN : ((Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 := Nat.floor_le (Real.rpow_nonneg hnPos.le certScheduleBaseActual.eta1)
    have hEtaLe1 : certScheduleBaseActual.eta1 ≤ 1 := by linarith [certScheduleBaseActual.eta1_lt_one_div_seven]
    exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hEtaLe1) (Real.rpow_one _).le)
  have hPowMon : ∀ k ≤ 8, (n : ℝ) ^ k ≤ (n : ℝ) ^ 8 := fun k hk => pow_le_pow_right₀ hn1 hk
  have hPolyTerm : Real.exp (-1000 * Real.log (n : ℝ)) < ε / 2 := by
    have h1 : Real.exp (-1000 * Real.log (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have hNeg : -1000 * Real.log (n : ℝ) ≤ -Real.log (n : ℝ) := by
        have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        linarith
      calc Real.exp (-1000 * Real.log (n : ℝ)) ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr hNeg
        _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hnPos, one_div]
    have h2 : 1 / (n : ℝ) < ε / 2 := by
      have hBig : 2 / ε < (n : ℝ) := by
        have hCeil : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hnPoly
        linarith [Nat.le_ceil (2 / ε)]
      rw [div_lt_div_iff₀ hnPos (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hε).mp hBig; linarith
    linarith
  have hExpPart :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      ((N : ℝ) * ((n : ℝ) ^ 4) * K_cell * Real.exp 1 +
       ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 +
       ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 +
       (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * K_cell * Real.exp 1) *
        ((1 / 4 : ℝ) ^ (extMomentOrder n)) +
      ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * K_cell) *
        (2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
         twoPowD * ((N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) < ε / 2 := by
    dsimp only
    set RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
    set N := Nat.floor (certMass * (n : ℝ))
    have hRB2Sq : (RB2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRB2LeN 2
    have hCoef1 :
        (N : ℝ) * ((n : ℝ) ^ 4) * K_cell * Real.exp 1 +
        ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 +
        ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 +
        (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * K_cell * Real.exp 1 ≤
        (2 * K_cell * Real.exp 1 + 12 * Real.exp 2 + 8 * K_cell * Real.exp 1) * (n : ℝ) ^ 8 := by
      have ha : (N : ℝ) * ((n : ℝ) ^ 4) * K_cell * Real.exp 1 ≤ (2 * K_cell * Real.exp 1) * (n : ℝ) ^ 8 := by
        have h5 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := hPowMon 5 (by decide)
        calc _ ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ 4) * K_cell * Real.exp 1 := by
              gcongr
          _ = (2 * K_cell * Real.exp 1) * (n : ℝ) ^ 5 := by ring
          _ ≤ (2 * K_cell * Real.exp 1) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h5 (by positivity)
      have hb : ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 ≤ (6 * Real.exp 2) * (n : ℝ) ^ 8 := by
        have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by decide)
        have h7 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := hPowMon 7 (by decide)
        calc _ ≤ (3 * (n : ℝ)) * ((n : ℝ) ^ 6 + (n : ℝ) ^ 6) * Real.exp 2 := by gcongr
          _ = (6 * Real.exp 2) * (n : ℝ) ^ 7 := by ring
          _ ≤ (6 * Real.exp 2) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h7 (by positivity)
      have hc : ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 ≤ (3 * Real.exp 2) * (n : ℝ) ^ 8 := by
        have h7 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := hPowMon 7 (by decide)
        calc _ ≤ (3 * (n : ℝ)) * ((n : ℝ) ^ 6) * Real.exp 2 := by gcongr
          _ = (3 * Real.exp 2) * (n : ℝ) ^ 7 := by ring
          _ ≤ (3 * Real.exp 2) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h7 (by positivity)
      have hd : (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * K_cell * Real.exp 1 ≤
          (8 * K_cell * Real.exp 1) * (n : ℝ) ^ 8 := by
        have h5 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := hPowMon 5 (by decide)
        calc _ ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ 2) * (4 * ((n : ℝ) ^ 2)) * K_cell * Real.exp 1 := by gcongr
          _ = (8 * K_cell * Real.exp 1) * (n : ℝ) ^ 5 := by ring
          _ ≤ (8 * K_cell * Real.exp 1) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h5 (by positivity)
      have hRe2NN : (0 : ℝ) ≤ Real.exp 2 * (n : ℝ) ^ 8 := by positivity
      linarith
    have hCoef2 :
        ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * K_cell) *
          (2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
           twoPowD * ((N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        (8 * K_cell * twoPowD + 16 * K_cell * twoPowD) * ((n : ℝ) ^ 8) *
          Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
      have hBox : (n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * K_cell ≤ 4 * K_cell * (n : ℝ) ^ 4 := by
        calc _ ≤ (n : ℝ) ^ 2 * (4 * ((n : ℝ) ^ 2)) * K_cell := by gcongr
          _ = 4 * K_cell * (n : ℝ) ^ 4 := by ring
      have hIn : 2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
            twoPowD * ((N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) ≤
          (2 * twoPowD + 4 * twoPowD * (n : ℝ)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
        have h1 : 2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) ≤
            2 * twoPowD * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hRFExp (by positivity)
        have h2 : twoPowD * ((N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) ≤
            4 * twoPowD * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
          have hEq1 : Real.exp (-((Real.log (n : ℝ)) ^ 2)) = Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
            congr 1; ring
          rw [hEq1]
          have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNLe2n (by positivity : 0 ≤ 2 * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)))) (by positivity : 0 ≤ twoPowD)
          linarith
        linarith
      have h4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 8 := hPowMon 4 (by decide)
      have h5 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := hPowMon 5 (by decide)
      calc _ ≤ (4 * K_cell * (n : ℝ) ^ 4) * ((2 * twoPowD + 4 * twoPowD * (n : ℝ)) *
              Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) :=
            mul_le_mul hBox hIn (by positivity) (by positivity)
        _ = (8 * K_cell * twoPowD * (n : ℝ) ^ 4 + 16 * K_cell * twoPowD * (n : ℝ) ^ 5) *
              Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by ring
        _ ≤ (8 * K_cell * twoPowD * (n : ℝ) ^ 8 + 16 * K_cell * twoPowD * (n : ℝ) ^ 8) *
              Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * K_cell * twoPowD)
            have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 16 * K_cell * twoPowD)
            linarith
        _ = _ := by ring
    have hP1 := mul_le_mul hCoef1 hQuarterExp (by positivity) (by positivity)
    have hCast8 : (n : ℝ) ^ (8 : ℝ) = (n : ℝ) ^ 8 := Real.rpow_natCast (n : ℝ) 8
    have hTotal :
        ((N : ℝ) * ((n : ℝ) ^ 4) * K_cell * Real.exp 1 +
         ((N + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 4) + ((n : ℝ) ^ 6)) * Real.exp 2 +
         ((N + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 6) * Real.exp 2 +
         (N : ℝ) * ((n : ℝ) ^ 2) * (4 * ((RB2 : ℝ) ^ 2)) * K_cell * Real.exp 1) *
          ((1 / 4 : ℝ) ^ (extMomentOrder n)) +
        ((n : ℝ) ^ 2 * (4 * ((RB2 : ℝ) ^ 2)) * K_cell) *
          (2 * twoPowD * Real.exp (-((n : ℝ) ^ ((8 / 10 : ℝ) * certEps0))) +
           twoPowD * ((N : ℝ) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))))) ≤
        C_sq * ((n : ℝ) ^ (8 : ℝ)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
      rw [hCast8]
      dsimp only [C_sq]
      linarith
    exact lt_of_le_of_lt hTotal (hNsq n hnSq)
  unfold extActualTailBound extActualTailBoundGen
  dsimp only
  linarith

set_option maxHeartbeats 1200000 in
theorem concretePaperSpecFull_extActual_tail_discharged_gen
    (p : ScheduleBase) (hpEps : p.eps0 = certEps0)
    (hpUMaxC0 : 17 * (165000 : ℝ) ≤ p.C0)
    (hR0Big : (2 * 10 ^ 12 : ℝ) ≤ (p.R0 : ℝ))
    (hpBand2 : 20 * p.C0 * 165000 * p.eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) :
    ∃ N_ext : ℕ, 3 ≤ N_ext ∧ ∀ n ≥ N_ext, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N)
        (δ_Y p_extra : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        μ.probOf (fun ω => prefixStop rExtExtra ω ≤ N ∧ prefixStop rExtExtra ω ≤ prefixStop rStop ω) ≤ p_extra →
        let rExt := ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra
        μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rStop ω) ≤
          extActualTailBoundGen p.R0 M_dir p.eta1 n + p_extra := by
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hR0Pos : 0 < p.R0 := p.R0_pos
  have hC0_20 : 20 ≤ p.C0 := p.C0_ge_20
  have hUMaxC0 : 17 * (165000 : ℝ) ≤ p.C0 := hpUMaxC0
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hR0Eta : 200 ≤ (p.R0 : ℝ) * p.eta1 := p.R0_mul_eta1_ge_200
  have hBand2Sharp : 20 * p.C0 * 165000 * p.eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0 := hpBand2
  -- Extract `c_cell = c_qRef > 0` and all base thresholds for `M_dir`:
  obtain ⟨a_min, haPos, haLe⟩ := exists_min_pos_polyArea p.R0 M_dir
  let D_nat : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D_nat
  have hcBetaPos : 0 < c_beta := pow_pos (by unfold certEpsDir; norm_num) D_nat
  let c_cell : ℝ := (a_min / (3 / 2 : ℝ)) * c_beta
  have hcCellPos : 0 < c_cell := by dsimp only [c_cell]; positivity
  let c_qRef_eff : ℝ := (3 / 4 : ℝ) * c_cell
  have hcQEffPos : 0 < c_qRef_eff := by dsimp only [c_qRef_eff]; positivity
  obtain ⟨N_ne, _, hNEBound⟩ := exists_N_pos_area_cell_nonempty p.R0 M_dir hM
  obtain ⟨N_area, hAreaBound⟩ := exists_N_areaAcc (R0 := p.R0) (M_dir := M_dir) hM (ε_area := 1 / 2) (by norm_num)
  obtain ⟨N_lt1, hLt1Bound⟩ := exists_N_targetRate_lt_one (R0 := p.R0) hM hDiv80k hDirCap hMSize
  obtain ⟨N_line, _, hLineBound⟩ := exists_N_sum_pCell_lineInter_le_barLambda (R0 := p.R0) hM
  obtain ⟨N_b2g, _, hGeomBound⟩ := exists_N_band2_subst_geom_and_lamSum (R0 := p.R0) hM
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_dir : ℕ := Nat.ceil ((D_nat : ℝ) * certBand1RateConst) + 1
  let N_two : ℕ := Nat.ceil (2 / c_cell) + 1
  let N_base : ℕ := max (max (max N_qSl N_ne) (max N_area N_lt1)) (max (max N_line N_b2g) (max N_sn (max N_dir N_two)))
  have hNbase3 : 3 ≤ N_base :=
    le_trans hNqSl3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  -- Prove `hBaseAll` for `n ≥ N_base`:
  have hBaseAll : ∀ n ≥ N_base, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ spec.A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
        2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        spec.targetRate k l < 1) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n p.R0,
        let st := certStageOfStep n k
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        (∑ c ∈ unifiedStageActiveCells p.R0 M_dir st,
          unifiedStagePCell p.R0 M_dir st c *
            (((paperRefinedCellPts hn p.R0 M_dir c ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
             ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))) ≤
          (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)) ∧
      (∀ k < Nat.floor (certMass * (n : ℝ)),
        ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
          let lamC : PaperRefinedCell p.R0 → ℝ := fun c =>
            (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly p.R0 M_dir c) (fun _ => (1 : ℝ)))
              d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
          (∑ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k), lamC c ≤
            (165000 : ℝ) / (rInfVec d : ℝ)) ∧
          (∀ c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k),
            isBand2SubstCell hn p.R0 M_dir (lineThroughPt d v) c →
            unifiedStagePCell p.R0 M_dir (certStageOfStep n k) c *
              (((lineThroughPt d v ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))) := by
    intro n hnGe hn RB2 spec
    have hnQSl : N_qSl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnNe : N_ne ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnArea : N_area ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnLt1 : N_lt1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hnGe)
    have hnLine : N_line ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnGe)
    have hnB2g : N_b2g ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hnGe)
    have hnSn : N_sn ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
    have hnTwo : N_two ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
      have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSn)
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
      linarith
    have hQSlPow : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      intro c hcL k hkN hkEx
      have h1 := hQSlLive n hnQSl hn c hcL k hkN hkEx
      have hEq : Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) =
          (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
      rwa [hEq] at h1
    refine ⟨hQSlPow, ?_, fun k hk l => hLt1Bound n hnLt1 hn RB2 p.C0 165000 p.eta1 k hk.le l,
      fun k hk l => hLineBound n hnLine hn k hk l, hGeomBound n hnB2g hn⟩
    intro k hk c hc
    have hcP := paperRefinedCell_active_properties hk hc
    have hCardNE := hNEBound n hnNe hn c hcP.1 hcP.2.1
    have hAcc := (hAreaBound n hnArea hn c hcP.1 hCardNE).2
    have hCardGe : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have h1 := cellPts_card_ge_of_areaAcc hn (by norm_num : (0 : ℝ) ≤ 1 / 2) hCardNE hAcc
      have h2 := haLe c hcP.1 hcP.2.1
      have h3 : (a_min / (3 / 2 : ℝ)) * ((n : ℝ) ^ 2) = a_min * ((n : ℝ) ^ 2) / (1 + 1 / 2) := by ring
      rw [h3]
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)) h1
    have hProdBeta : c_beta ≤ ∏ d' : PaperBand1DirIdx p.R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
      have hEach : ∀ d' : PaperBand1DirIdx p.R0, (0.225 * certEpsDir : ℝ) ≤
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := fun d' => by
        unfold band1BetaTotStepGen
        apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
        have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d')
        have hMono : band1CumLoadStep M_dir n k d'.1 (c.band1Band d') ≤
            band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d'.1 (c.band1Band d') := by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
              fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
        have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
        rw [h45] at hEnd; exact le_trans hMono hEnd
      have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0)))
        (fun _ _ => by unfold certEpsDir; norm_num) (fun d' _ => hEach d')
      rw [Finset.prod_const, Finset.card_univ] at hP; exact hP
    have hCB : c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        ∏ d' : PaperBand1DirIdx p.R0,
          band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k d'.1 (c.band1Band d') := by
      have hM1 := mul_le_mul hCardGe hProdBeta hcBetaPos.le (Nat.cast_nonneg _)
      dsimp only [c_cell]; linarith
    have hQSl := hQSlPow c hcP.2.2.1 k hk.le hcP.2.2.2
    have hPowEq : ((n : ℝ) ^ 2) * ((n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) =
        (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; congr 1; push_cast; ring
    have hQRefGe : c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      have hEq : concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c =
          (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            ∏ d' : PaperBand1DirIdx p.R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k d'.1 (c.band1Band d')) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
        unfold concreteQRef concreteQRefGen concreteQHatGen; ring
      rw [hEq, ← hPowEq]
      have hMul := mul_le_mul hCB hQSl (Real.rpow_nonneg hnPos.le _) (le_trans (by positivity) hCB)
      linarith
    have hGe2 : 2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      have hPowN : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      have hN2 : 2 / c_cell ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnTwo)
      have h2Le : 2 ≤ c_cell * (n : ℝ) := by have := (div_le_iff₀ hcCellPos).mp hN2; linarith
      exact le_trans h2Le (le_trans (mul_le_mul_of_nonneg_left hPowN hcCellPos.le) hQRefGe)
    exact ⟨hCB, hQRefGe, hGe2⟩
  -- Invoke `exists_N_band2SubstParamsValid_of_pointwiseY_gen` AND collect calibration thresholds:
  obtain ⟨N_sub, hNbaseLeSub, hSubstAll⟩ := exists_N_band2SubstParamsValid_of_pointwiseY_gen
    p hpEps hR0Big hM hDiv80k hMSize hcCellPos hcCellPos hNbase3 hBaseAll
  obtain ⟨N_pair, _, hPairBound⟩ := exists_N_sharp_pairOverlap_le_one hEtaPos hcCellPos hcQEffPos 3
  obtain ⟨N_rb, _, hNRb⟩ := exists_N_const_le_rpow (C := (p.R0 : ℝ) + 2) (δ := p.eta1) hEtaPos
  obtain ⟨N_tau, _, hNTau⟩ := exists_N_tauMax_le_rpow (δ := (1 / 1000 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_cell)) (δ := (9 / 100000 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 48 / ((1 - certGloCoreRelTol) * c_cell)) (δ := (8601 / 10000 : ℝ) * certEps0) (by positivity) 2
  have hEtaDiffPos : 0 < (999 / 10000 : ℝ) * certEps0 - p.eta1 := by
    have h1 : p.eta1 < 0.0001 * p.eps0 := p.eta1_lt_eps0_div_10000
    rw [hpEps] at h1; linarith
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) / 0.40)
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) hEtaDiffPos
  -- Calibrations for `hCal` (s < M_lv/2, W₁, W₂, 27 ≤ n^{0.007 ε₀}, selfCap, lipSmall, lowPlusSub):
  obtain ⟨N_s, _, hNs⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 6) (δ := (7 / 1000 : ℝ) * certEps0) (by positivity) 2
  let C_w1 : ℝ := 8000 * ((8 / c_cell) ^ 2) * 16 * (4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)
  obtain ⟨N_w1, _, hNw1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_w1) (δ := (498 / 100000 : ℝ) * certEps0) (by positivity) 2
  let C_w2 : ℝ := 8 * (2 * Real.sqrt 2 * (8 / c_cell) * (4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0) * 12)
  obtain ⟨N_w2, _, hNw2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_w2) (δ := (499 / 100000 : ℝ) * certEps0) (by positivity) 1
  obtain ⟨N_27, _, hN27⟩ := exists_N_const_le_rpow (C := 27) (δ := (7 / 1000 : ℝ) * certEps0) (by positivity)
  obtain ⟨N_self, _, hNself⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 54 * certAlphaDiscDerivMax) (δ := 1) one_pos 5
  obtain ⟨N_lip, _, hNlip⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * (certAlphaDiscStepLip + 20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax))
    (δ := 1) one_pos 1
  let N_log2 : ℕ := max 100 N_tau
  let N_ext : ℕ :=
    max (max (max N_sub N_pair) (max N_rb N_log2))
        (max (max (max N_g1 N_g2) (max N_g3 N_s))
             (max (max N_w1 N_w2) (max N_27 (max N_self N_lip))))
  refine ⟨N_ext, le_trans hNbase3 (le_trans hNbaseLeSub (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))),
    fun n hnGe hn => ?_⟩
  have hnSub : N_sub ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnBase : N_base ≤ n := le_trans hNbaseLeSub hnSub
  have hnPair : N_pair ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe))
  have hnRb : N_rb ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnLog2 : N_log2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hnLog2
  have hnTau : N_tau ≤ n := le_trans (le_max_right _ _) hnLog2
  have hnG1 : N_g1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnG2 : N_g2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnG3 : N_g3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnS : N_s ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnW1 : N_w1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnW2 : N_w2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hn27 : N_27 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnSelf : N_self ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))))
  have hnLip : N_lip ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))))
  have hn3 : 3 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have hE2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1]
    have h100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  intro N RB2 spec μ rExtExtra rStop δ_Y p_extra hδ0 hδSmall hCovCore hCovExt hB3Pt hExtraTail rExt
  rcases hBaseAll n hnBase hn with ⟨_, hActBase, _, _, hGeomAll⟩
  -- Unpack `rStop` covering all individual components of `ruleExtActual`!
  have hCovHS : ∀ k pref, ¬ rStop k pref → ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inl h)
  have hCov4C : ∀ k pref, ¬ rStop k pref → ¬ ruleExtFourCycle p.R0 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inl (Or.inl h)))
  have hCovHaz : ∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inl h)))
  have hCovCone : ∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump p.R0 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hCovGrz : ∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hCovSub : ∀ k pref, ¬ rStop k pref → ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k pref :=
    fun k pref hN h => hCovExt k pref hN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hN => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 165000 p.eta1
      (fun j hj c hc => (hActBase j hj c hc).2.2) k pref (hCovCore k pref hN)
  -- Switch `rStop` to `rStop' := orFailureRule rStop ruleStateAborted` (IDENTICAL a.s. on `0 < μ.prob ω`!):
  let rStop' : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N :=
    orFailureRule rStop ruleStateAborted
  have hStopEqPos : ∀ ω, 0 < μ.prob ω → prefixStop rStop' ω = prefixStop rStop ω :=
    prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty
  have hProbEq : ∀ rT : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N,
      μ.probOf (fun ω => prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop' ω) := fun rT => by
    unfold FinProbSpace.probOf
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases h1 : prefixStop rT ω ≤ N ∧ prefixStop rT ω ≤ prefixStop rStop ω <;>
        simp [h1, hStopEqPos ω hP]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω); simp [h0]
  rw [hProbEq rExt]
  have hExtraTail' : μ.probOf (fun ω => prefixStop rExtExtra ω ≤ N ∧ prefixStop rExtExtra ω ≤ prefixStop rStop' ω) ≤ p_extra := by
    rw [← hProbEq rExtExtra]; exact hExtraTail
  have hStop'Le : ∀ ω, prefixStop rStop' ω ≤ prefixStop rStop ω := fun ω => by
    dsimp only [rStop']; rw [prefixStop_orFailureRule]; exact min_le_left _ _
  have hNotStop'Imp : ∀ k pref, ¬ rStop' k pref → ¬ rStop k pref ∧ ¬ ruleStateAborted k pref :=
    fun k pref hN => ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr h)⟩
  -- Check `hR0RB2`, `hRB2Pos`, `hRB2Log`, `hnSize`, `hnDir`:
  have hRB2GeR0 : p.R0 ≤ RB2 := by
    have h1 := hNRb n hnRb
    have h2 := (Nat.sub_one_lt_floor ((n : ℝ) ^ p.eta1)).le
    have hCast : (p.R0 : ℝ) ≤ (RB2 : ℝ) := by dsimp only [RB2]; linarith
    exact_mod_cast hCast
  have hRB2Pos : 0 < RB2 := lt_of_lt_of_le hR0Pos hRB2GeR0
  have hRB2Log : Real.log (RB2 : ℝ) ≤ p.eta1 * Real.log (n : ℝ) := by
    have h1 : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
    calc Real.log (RB2 : ℝ) ≤ Real.log ((n : ℝ) ^ p.eta1) := Real.log_le_log (Nat.cast_pos.mpr hRB2Pos) h1
      _ = p.eta1 * Real.log (n : ℝ) := by rw [Real.log_rpow hnPos, mul_comm]
  have hnSn : N_sn ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnBase))
  have hnDirN : N_dir ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnBase)))
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hCeil : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnSn)
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir)).mp hCeil
    linarith
  have hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hnDirN)
  -- Check `hCalGraz`:
  have hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤
        (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    have h1mPos : 0 < 1 - certGloCoreRelTol := by linarith [certGloCoreRelTol_le_quarter]
    refine ⟨hNg1 n hnG1, ?_, ?_⟩
    · have hsLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h0 := extMomentOrder_le_sq_log_add_two hn3; nlinarith only [h0, hLogGe1]
      calc 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell)
          ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / ((1 - certGloCoreRelTol) * c_cell) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsLe (by norm_num)) (by positivity)
        _ = (48 / ((1 - certGloCoreRelTol) * c_cell)) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := hNg2 n hnG2
    · have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      have hMul : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) ≤
          0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1)) := by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.40)).mp (hNg3 n hnG3); linarith
      calc (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0))
          ≤ (0.40 * ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))) * ((n : ℝ) ^ p.eta1) *
            ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hMul hRB2Le (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
        _ = 0.40 * (((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1) * (n : ℝ) ^ p.eta1) *
            (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) := by ring
        _ = 0.40 := by
            rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
            have hE0 : (999 / 10000 : ℝ) * certEps0 - p.eta1 + p.eta1 + -(999 / 10000 : ℝ) * certEps0 = 0 := by ring
            rw [hE0, Real.rpow_zero, mul_one]
  -- Check `hQCellAll`:
  have hQCellAll : ∀ k < N, ∀ c ∈ spec.A_cur k,
      c_cell * ((n : ℝ) ^ 2) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c ∧
      c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := fun k hk c hc => by
    have hA := hActBase k hk c hc
    refine ⟨?_, hA.2.1⟩
    have hEq : concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c =
        (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx p.R0,
            band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 165000 p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_right hA.1 (Real.exp_pos _).le
  -- Define `Q_min`, `p_col_max`, `M_4cyc` matching `exists_N_sharp_pairOverlap_le_one`:
  let Q_min : ℝ := c_qRef_eff * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let p_col_max : ℝ :=
    (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (extMomentOrder n : ℝ) / Q_min
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  have hQPos : 0 < Q_min := by dsimp only [Q_min]; positivity
  have hColNN : 0 ≤ p_col_max := by dsimp only [p_col_max]; positivity
  have hM40 : 0 ≤ M_4cyc := Real.rpow_nonneg hnPos.le _
  -- Check `hCal` (all 8 conjuncts!):
  have hCal :
      let s := extMomentOrder n
      let M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
      let K : ℕ := Nat.log 2 (2 * n) + 1
      let C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
      let W₁ : ℝ := 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)
      let W₂ : ℝ := 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)
      let h_site_max : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
      2 * n ≤ 2 ^ K ∧
      (s : ℝ) < M_lv ∧
      W₁ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      W₂ / (M_lv - (s : ℝ)) ≤ 1 / 4 ∧
      3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) ∧
      (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * h_site_max)) ≤ 1 ∧
      ((N : ℝ) * ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ 1 ∧
      1 + 4 * M_lv ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
    dsimp only
    set s := extMomentOrder n
    set M_lv : ℝ := (n : ℝ) ^ ((7 / 1000 : ℝ) * certEps0)
    set K : ℕ := Nat.log 2 (2 * n) + 1
    set C_pl : ℝ := (8 / c_cell) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0))
    have h2nLe : 2 * n ≤ 2 ^ K := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * n)).le
    have hsLe3 : (s : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
      have h0 := extMomentOrder_le_sq_log_add_two hn3; nlinarith only [h0, hLogGe1]
    have hsHalf : (s : ℝ) ≤ M_lv / 2 := by
      have h1 := hNs n hnS; linarith
    have hMlvPos : 0 < M_lv := Real.rpow_pos_of_pos hnPos _
    have hsLtM : (s : ℝ) < M_lv := by linarith
    have hKLe : (K : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have hLog2Pow : ((2 : ℝ) ^ (Nat.log 2 (2 * n))) ≤ (2 * n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * n ≠ 0)
      have hLn2Ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hE : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hB := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by decide)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at hB
          have hU := (abs_le.mp hB).2; norm_num at hU; linarith
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hE
      have hLn : (Nat.log 2 (2 * n) : ℝ) * Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
        calc (Nat.log 2 (2 * n) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (Nat.log 2 (2 * n))) := (Real.log_pow 2 _).symm
          _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) (by push_cast at hLog2Pow; exact hLog2Pow)
      have hLn2n : Real.log (2 * (n : ℝ)) ≤ 3 / 2 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num) hnPos.ne']
        have hLn2Le1 : Real.log 2 ≤ 1 := by
          have hE : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hE
            _ = 1 := Real.log_exp 1
        linarith
      have hNatLog : (Nat.log 2 (2 * n) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        have hNN : (0 : ℝ) ≤ (Nat.log 2 (2 * n) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hLn2Ge, hLn, hLn2n, hNN]
      dsimp only [K]; push_cast; linarith
    have hTauLe : (tauMax (4 * n ^ 2) : ℝ) ≤
        ((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) := by
      have h4n2Ge : N_tau ≤ 4 * n ^ 2 := by nlinarith only [hnTau, hn100]
      have hT := hNTau (4 * n ^ 2) h4n2Ge
      push_cast at hT
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hnPos.le] at hT
      have hExp : ((2 : ℕ) : ℝ) * ((1 / 1000 : ℝ) * certEps0) = (2 / 1000 : ℝ) * certEps0 := by
        push_cast; ring
      rwa [hExp] at hT
    have hCplNN : 0 ≤ C_pl := mul_nonneg (div_nonneg (by norm_num) hcCellPos.le) (Real.rpow_nonneg hnPos.le _)
    have hW1Le : 1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) / (M_lv - (s : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hsLtM)]
      have hKSq : (K : ℝ) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
        have hKNN : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hKLe, hKNN, hLogPos]
      have hCplSq : C_pl ^ 2 = ((8 / c_cell) ^ 2) * ((n : ℝ) ^ ((2 / 100000 : ℝ) * certEps0)) := by
        dsimp only [C_pl]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 2; push_cast; ring
      have hW1Up : 8 * (1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) ≤ M_lv := by
        have hPowAdd : ((n : ℝ) ^ ((498 / 100000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ ((2 / 100000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) = M_lv := by
          dsimp only [M_lv]; rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
        have hNw := hNw1 n hnW1
        have hStep1 : 8 * (1000 * C_pl ^ 2 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) ≤
            8 * (1000 * C_pl ^ 2 * (16 * (Real.log (n : ℝ)) ^ 2) *
              (((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hKSq (mul_nonneg (by norm_num) (sq_nonneg _)))
              hTauLe (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))))
            (by norm_num)
        have hStep2 : 8 * (1000 * C_pl ^ 2 * (16 * (Real.log (n : ℝ)) ^ 2) *
              (((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)))) =
            (C_w1 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ ((2 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) := by
          rw [hCplSq]; dsimp only [C_w1]; ring
        have hStep3 : (C_w1 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ ((2 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) ≤
            ((n : ℝ) ^ ((498 / 100000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hNw (Real.rpow_nonneg hnPos.le _))
            (Real.rpow_nonneg hnPos.le _)
        linarith only [hStep1, hStep2, hStep3, hPowAdd]
      linarith
    have hW2Le : 2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8) /
        (M_lv - (s : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hsLtM)]
      have h4L : 4 * Real.log (n : ℝ) + 8 ≤ 12 * Real.log (n : ℝ) := by linarith
      have hW2Up : 8 * (2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)) ≤ M_lv := by
        have hPowAdd : ((n : ℝ) ^ ((499 / 100000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) = M_lv := by
          dsimp only [M_lv]; rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
        have hNw := hNw2 n hnW2; rw [pow_one] at hNw
        have hPreNN : 0 ≤ 2 * Real.sqrt 2 * C_pl := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hCplNN
        have hTauBdNN : 0 ≤ ((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hnPos.le _)
        have hStep1 : 8 * (2 * Real.sqrt 2 * C_pl * (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 8)) ≤
            8 * (2 * Real.sqrt 2 * C_pl *
              (((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0))) *
              (12 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hTauLe hPreNN) h4L (by linarith) (mul_nonneg hPreNN hTauBdNN))
            (by norm_num)
        have hStep2 : 8 * (2 * Real.sqrt 2 * C_pl *
              (((4 : ℝ) ^ ((1 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0))) *
              (12 * Real.log (n : ℝ))) =
            (C_w2 * Real.log (n : ℝ)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) := by
          dsimp only [C_w2, C_pl]; ring
        have hStep3 : (C_w2 * Real.log (n : ℝ)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) ≤
            ((n : ℝ) ^ ((499 / 100000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) *
              ((n : ℝ) ^ ((2 / 1000 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hNw (Real.rpow_nonneg hnPos.le _))
            (Real.rpow_nonneg hnPos.le _)
        linarith only [hStep1, hStep2, hStep3, hPowAdd]
      linarith
    have hMlv27 : 27 ≤ M_lv := hN27 n hn27
    have hMlv3 : 3 * M_lv * (1 + 8 * M_lv) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := by
      have hPow3 : M_lv * M_lv * M_lv = (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := by
        dsimp only [M_lv]; rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      rw [← hPow3]; nlinarith only [hMlv27]
    have hSelf : (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))))) ≤ 1 := by
      have hSf := hNself n hnSelf; rw [Real.rpow_one] at hSf
      have h1 : (((s * 2 : ℕ) : ℝ) * (((s * 3 : ℕ) : ℝ) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))))) =
          (6 * (s : ℝ) ^ 2 * certAlphaDiscDerivMax * Real.log (n : ℝ)) / (n : ℝ) := by push_cast; ring
      rw [h1, div_le_one hnPos]
      have hsSq : (s : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg s) hsLe3 2
        calc (s : ℝ) ^ 2 ≤ (3 * (Real.log (n : ℝ)) ^ 2) ^ 2 := this
          _ = 9 * (Real.log (n : ℝ)) ^ 4 := by ring
      have hLog5 : 6 * (s : ℝ) ^ 2 * certAlphaDiscDerivMax * Real.log (n : ℝ) ≤
          54 * certAlphaDiscDerivMax * (Real.log (n : ℝ)) ^ 5 := by
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsSq (by norm_num : (0 : ℝ) ≤ 6))
          (by unfold certAlphaDiscDerivMax; positivity : 0 ≤ certAlphaDiscDerivMax * Real.log (n : ℝ))
        linarith
      linarith
    have hPair : (N : ℝ) * ((((s * 3 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1 :=
      (hPairBound n hnPair).2
    have hMlv2 : 1 + 4 * M_lv ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
      have hPow2 : M_lv * M_lv = (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
        dsimp only [M_lv]; rw [← Real.rpow_add hnPos]; congr 1; ring
      rw [← hPow2]; nlinarith only [hMlv27]
    exact ⟨h2nLe, hsLtM, hW1Le, hW2Le, hMlv3, hSelf, hPair, hMlv2⟩
  -- Check `hLowPlusSubLe1` and `hLipSmall`:
  have hLipBoth := hNlip n hnLip; rw [pow_one, Real.rpow_one] at hLipBoth
  have hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hnPos]
    have hRestNN : 0 ≤ (20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) := by
      unfold certAlphaDiscDerivMax; positivity
    linarith
  have hLowSubLe1 : ∀ j < N, ∀ v : Fin n × Fin n, spec.hLowMax j + spec.pSub j v ≤ 1 := fun j hj v => by
    have hPSub := concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
    change concreteHLowMax p.C0 165000 p.eta1 n j + concretePSub hn p.R0 M_dir RB2 j v ≤ 1
    unfold concreteHLowMax
    have h1 : (20 * p.C0 * 165000 * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) +
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
        ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) := by ring
    have h2 : ((20 * p.C0 * 165000 * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]
      have hLip0 : 0 ≤ certAlphaDiscStepLip * Real.log (n : ℝ) := by unfold certAlphaDiscStepLip; positivity
      linarith
    linarith
  have hδHalf : 2 * (n : ℝ) * δ_Y ≤ 1 / 2 := by
    have h1 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hLogGe2]
    linarith
  -- Assemble `hGoodAll` on `j < prefixStop rStop' ω`:
  have hGoodAll : ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStop' ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      0 ≤ spec.hLowMax j ∧
      (∀ v, 0 ≤ spec.pSub j v ∧ spec.hLowMax j + spec.pSub j v ≤ 1) ∧
      (∀ z, (∑ c ∈ spec.A_cur j,
          if z ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)
          else 0) ≤ extPStep hn p.R0 M_dir RB2 p.C0 165000 p.eta1 c_cell j z) ∧
      (∀ u v : Fin n × Fin n, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) := by
    intro j hj ω hjI' st
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hNotR' : ¬ rStop' jF (pathPrefix ω jF) := fun hF => by
      have hLe : prefixStop rStop' ω ≤ j :=
        (firstFailure_le_iff (fun t => rStop' t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
      omega
    rcases hNotStop'Imp jF (pathPrefix ω jF) hNotR' with ⟨hNotR, hNotAb⟩
    have hAbF : st.aborted = false := by
      unfold ruleStateAborted at hNotAb; rw [hPtJ] at hNotAb; exact Bool.eq_false_iff.mpr hNotAb
    have hNotCoreJ := hCovCore jF (pathPrefix ω jF) hNotR
    have hNotMacroJ : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCoreJ (Or.inl h)
    have hNotHSJ := hCovHS jF (pathPrefix ω jF) hNotR
    have hNot4CJ := hCov4C jF (pathPrefix ω jF) hNotR
    have hQMinAll : ∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c := by
        by_contra hGt; push Not at hGt
        exact hNotMacroJ ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      have hQRefGe := (hActBase j hj c hc).2.1
      have hQRef0 : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 165000 p.eta1 j c :=
        le_trans (by positivity) hQRefGe
      have hTolQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hAbs).1
      dsimp only [Q_min, c_qRef_eff]
      nlinarith only [hLo, hTolQ, hQRef0, hQRefGe]
    have hColAll : ∀ u v : Fin n × Fin n, u ≠ v →
        RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
          (st.openSet ∩ primLinePts u v) ≤ p_col_max := by
      intro u v huv hHS
      have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF) hNotCoreJ hNotHSJ
        (fun c hc => (hActBase j hj c hc).1)
        (fun c hc => by
          have h1 := (hActBase j hj c hc).2.1
          have hPowPos := Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)
          dsimp only [Q_min, c_qRef_eff]; nlinarith only [h1, hcCellPos, hPowPos])
        huv hHS
      dsimp only at hC; rw [hPtJ] at hC; exact hC
    have hM4All : ∀ u v : Fin n × Fin n, u ≠ v → u ∈ st.openSet → v ∈ st.openSet →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
      intro u v huv _ _
      by_contra hGt; push Not at hGt
      exact hNot4CJ ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩
    refine ⟨hAbF, hQMinAll,
      by change 0 ≤ concreteHLowMax p.C0 165000 p.eta1 n j; unfold concreteHLowMax; positivity,
      fun v => ⟨concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j v, hLowSubLe1 j hj v⟩,
      fun z => by
        have hP := not_ruleGloCore_implies_sitePlaceProb_le_extPStep hn p.R0 M_dir RB2 p.C0 165000 p.eta1
          hcCellPos jF hj (pathPrefix ω jF) hNotCoreJ (fun c hc => (hActBase j hj c hc).1) z
        dsimp only at hP; rw [hPtJ] at hP; exact hP,
      hColAll, hM4All⟩
  -- Invoke `hSubstAll` for `rStop'`:
  have hSubstValid := hSubstAll n hnSub hn rStop' δ_Y hδ0 hδSmall
    (fun k pref hN => (hNotStop'Imp k pref hN).2)
    (fun k pref hN => hCovCore k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovHaz k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovCone k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovGrz k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovSub k pref (hNotStop'Imp k pref hN).1)
    (fun j hj ω hjI' => hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)))
  -- Invoke `concretePaperSpecFull_extActual_firstFailure_tail`!
  have hMain := concretePaperSpecFull_extActual_firstFailure_tail hn3 hR0Pos hRB2GeR0 hRB2Pos
    hM hDiv80k hC0_20 hUMaxC0 hEtaPos hR0Eta hRB2Log hBand2Sharp hDirCap hMSize hnSize hnDir
    rExtExtra rStop'
    (fun k pref hN => hCovEmpty k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN hM => hCovCore k pref (hNotStop'Imp k pref hN).1 (Or.inl hM))
    (fun k pref hN => hCovGrz k pref (hNotStop'Imp k pref hN).1)
    (fun k pref hN => hCovSub k pref (hNotStop'Imp k pref hN).1)
    hcCellPos hcCellPos hQPos hColNN hM40 zero_le_one Real.exp_one_lt_three.le
    hCalGraz hGeomAll hQCellAll hCal (hHbarSmall_of_R0_ge hn hR0Big)
    hGoodAll
    (extHLo hn p.R0 M_dir RB2 p.C0 165000 p.eta1 δ_Y)
    (fun j _ u => extHLo_nonneg hn p.R0 M_dir RB2 p.C0 165000 p.eta1 δ_Y j u)
    (fun j hj u => extHLo_le_max hn3 p.R0 M_dir RB2 hδ0 hj u)
    (fun j hj ω hjI' u huO => extHLo_le_band3_add_pSubLive hn p.R0 M_dir RB2 j _ u
      (hB3Pt j hj ω (lt_of_lt_of_le hjI' (hStop'Le ω)) u huO))
    (fun j hj c hc z hz => concretePaperSpecFull_hCancel_of_pointwiseY hn3 p.R0 M_dir RB2
      hδHalf hLipSmall j hj c hc z hz)
    (fun k hk c hc j hj v hv => concretePaperSpecFull_liveBeforeActive hn p.C0 165000 p.eta1 k hk c hc j hj v hv)
    hSubstValid hExtraTail'
  exact hMain

/-- **MASTER ZERO-PARAMETER `I_ext` FIRST-FAILURE TAIL (`concretePaperSpecFull_extActual_tail_discharged`)**:
    Given ONLY the fixed `M_dir` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`),
    the live-window sharp `qSl` lower bound (which `exists_params_sharp_qSl_lower` supplies from
    `hPhase2Cert`), and ANY stopping rule `rStop` covering `ruleGloCore` and `ruleExtActual` plus
    pointwise depth-1 Band-3 tracking `≤ δ_Y` (`n * δ_Y ≤ 1 / (ln n)²`), discharges the COMPLETE
    actual `I_ext` first-failure tail with explicit vanishing bound `extActualTailBound p.R0 M_dir n + p_extra`! -/
theorem concretePaperSpecFull_extActual_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1 k c) :
    ∃ N_ext : ℕ, 3 ≤ N_ext ∧ ∀ n ≥ N_ext, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec)
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N)
        (δ_Y p_extra : ℝ),
        0 ≤ δ_Y → (n : ℝ) * δ_Y ≤ 1 / (Real.log (n : ℝ)) ^ 2 →
        (∀ k pref, ¬ rStop k pref →
          ¬ ruleGloCore hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 165000 certScheduleBaseActual.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref →
          ¬ ruleExtActual hn certScheduleBaseActual.R0 M_dir RB2
              certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref) →
        (∀ (j : ℕ) (hj : j < N) (ω), j < prefixStop rStop ω →
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          ∀ u ∈ st.openSet,
            |band3DelProb spec j st u -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 j u *
                (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y) →
        μ.probOf (fun ω => prefixStop rExtExtra ω ≤ N ∧ prefixStop rExtExtra ω ≤ prefixStop rStop ω) ≤ p_extra →
        let rExt := ruleExtActual hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra
        μ.probOf (fun ω => prefixStop rExt ω ≤ N ∧ prefixStop rExt ω ≤ prefixStop rStop ω) ≤
          extActualTailBound certScheduleBaseActual.R0 M_dir n + p_extra := by
  exact concretePaperSpecFull_extActual_tail_discharged_gen certScheduleBaseActual
    certScheduleBaseActual_eps0 certScheduleBaseActual_uMaxC0 certScheduleBaseActual_R0_ge
    certScheduleBaseActual_band2_budget_sharp hM hDiv80k hMSize hNqSl3 hQSlLive

end NoThreeInLine.Closure

