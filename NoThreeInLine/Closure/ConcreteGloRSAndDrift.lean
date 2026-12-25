import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.DEM.Ensembles
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteGloEgloInst

/-!
# Concrete `I_glo` Triple-Residual Closure, Exact `coord2` Cancellation & Drift Discharges (`ConcreteGloRSAndDrift`)

Closes the remaining **Step 3 (`I_glo`)** mathematical links directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Concrete Section 7.2 `E_glo` Scale Hierarchy (`egloL`, `egloCR`, `egloCS`, `egloCQ`)**:
   - `egloL n := √(ln n)`, `egloCR n := L^{40}`, `egloCS p q n := ⌈4 C_state / c₀⌉ · c_R`,
     `egloCQ p q n := L^{10} · c_S`;
   - Exact algebraic identities (`egloL_sq_eq_log`, `egloCR_le_egloCS`, `egloCS_div_egloCQ_eq`) and
     asymptotic dominance (`exists_N_eglo_scale_dominance`, `exists_N_eglo_qhat_migration_small`)
     proving `c_S / c_Q = L^{-10} ≪ c₀` and `L · Φ_s(t) / (c_Q · e^{1.2}) ≪ c₀` via `DEM.pointwise_Qhat_migration_dominance`!
2. **Concrete Closed-Basis Linearized Band-3 Triple References (`egloBTrip`, `egloT1`, `egloT2`, `egloT3`,
   `egloWhRho`, `egloTR`, `egloTS`, `egloWhRhoHat`, `egloTRHat`, `egloTSHat`) & Exact Signed Cancellation**:
   - Proves exact micro-cell average conservation (`sum_egloT1_eq_egloBTrip`, `sum_egloT2_eq_egloBTrip`,
     `egloT3_mul_card_eq_egloBTrip`);
   - Proves **`egloBand3_signed_drift_decomp`**: the EXACT 7-term decomposition of
     `|∑_{v ∈ V_k^{(σ₃)}(B₃)} (band3DelProb - α'_disc * ln n / n)|` using
     `sum_egloSOpen_eq_band3TripleCount_sub_self` + `egloCoord2_macro_cancel` + `concreteAlphaDiscDerivGen_mul_log_div_eq`,
     cancelling `ΔQ_k(c₂)` identically against `Q_k(c₂)` with **ZERO `2 ε_Q α_ref` leakage**!!
   - Proves **`sum_egloSHat_eq_weightedBand3TripleCount_sub_self`** and **`egloBand3_char_drift_decomp`**:
     the exact weighted character (`χ ≠ 1`) analogue connecting `egloSHat` directly to
     `∑_{v ∈ V_k^{(σ₃)}(B₃)} wt(v) * band3DelProb`!
3. **Concrete `ruleGloEgloRS` Failure Rule & First-Failure Tail (`concretePaperSpecFull_egloRS_firstFailure_tail`)**:
   - Defines `EgloRSIdx`, the prefix-adapted retired-frozen critical-window barrier `egloRSBarrier`, and
     `ruleGloEgloRS`, discharging its first-failure tail directly via
     `concretePaperSpecFull_conPost_tail_of_certParams` (`PV = 1.2`)!
4. **Concrete `hStepDrift` & `hStepDriftHat` Discharges (`concretePaperSpecFull_egloQ_stepDrift_discharge`,
   `concretePaperSpecFull_egloQHat_stepDrift_discharge`)**:
   - Proves **`concretePaperSpecFull_egloQ_stepDrift_discharge`** directly via
     `concretePaperSpecFull_oneStep_normDrift_err_le_signed` + `egloBand3_signed_drift_decomp` +
     `sum_stateLabeledDriftErr_le_of_bounds`, discharging `hStepDrift` at `c_drift = (1 / 2) * p.c0 < (3 / 5) * p.c0`!
   - Proves **`fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed`** and
     **`concretePaperSpecFull_oneStep_weightedNormDrift_err_le_signed`** (exact weighted signed drift for
     arbitrary `|wt u| ≤ 1`), then proves **`concretePaperSpecFull_egloQHat_stepDrift_discharge`**!
5. **Concrete `Band1LineSubstParamsValid` Discharge (`concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY`)**:
   - Discharges `Band1LineSubstParamsValid` cleanly from pointwise Band-3 deviation `|band3DelProb - α'_disc * ln n / n| ≤ δ_Y`
     (supplied by depth-1 `Y_k` in `I_stk`) + `ruleGloCore` + `hQSlLo`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Concrete Section 7.2 `E_glo` Scale Hierarchy (`egloL`, `egloCR`, `egloCS`, `egloCQ`) -/

/-- Slowly growing scale `L(n) = √(ln n)` (`L(n)² = ln n`). -/
noncomputable def egloL (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ))

/-- Section 7.2 `R_k` barrier constant `c_R(n) = L(n)^{40}`. -/
noncomputable def egloCR (n : ℕ) : ℝ := (egloL n) ^ 40

/-- Section 7.2 `S_k` barrier constant `c_S(n) = ⌈4 C_state / c₀⌉ · c_R(n)`. -/
noncomputable def egloCS (p : ScheduleBase) (q : p.DEMParams) (n : ℕ) : ℝ :=
  (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * egloCR n

/-- Section 7.2 `Q_k, Q̂_k` barrier constant `c_Q(n) = L(n)^{10} · c_S(n)`. -/
noncomputable def egloCQ (p : ScheduleBase) (q : p.DEMParams) (n : ℕ) : ℝ :=
  (egloL n) ^ 10 * egloCS p q n

lemma egloL_pos {n : ℕ} (hn2 : 2 ≤ n) : 0 < egloL n :=
  Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))

lemma egloL_sq_eq_log {n : ℕ} (hn1 : 1 ≤ n) : (egloL n) ^ 2 = Real.log (n : ℝ) :=
  Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn1))

lemma egloL_ge_one {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ egloL n := by
  have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (n : ℝ))]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt hLog1

lemma egloCR_pos {n : ℕ} (hn2 : 2 ≤ n) : 0 < egloCR n :=
  pow_pos (egloL_pos hn2) 40

lemma egloCR_le_egloCS (p : ScheduleBase) (q : p.DEMParams) {n : ℕ} (hn2 : 2 ≤ n) :
    egloCR n ≤ egloCS p q n ∧ (egloCR n / egloCS p q n) * q.Cstate ≤ 1 :=
  cS_creation_dominates q (egloCR_pos hn2)

lemma egloCS_pos (p : ScheduleBase) (q : p.DEMParams) {n : ℕ} (hn2 : 2 ≤ n) :
    0 < egloCS p q n :=
  lt_of_lt_of_le (egloCR_pos hn2) (egloCR_le_egloCS p q hn2).1

lemma egloCQ_pos (p : ScheduleBase) (q : p.DEMParams) {n : ℕ} (hn2 : 2 ≤ n) :
    0 < egloCQ p q n :=
  mul_pos (pow_pos (egloL_pos hn2) 10) (egloCS_pos p q hn2)

lemma egloCS_div_egloCQ_eq (p : ScheduleBase) (q : p.DEMParams) {n : ℕ} (hn2 : 2 ≤ n) :
    egloCS p q n / egloCQ p q n = 1 / (egloL n) ^ 10 := by
  unfold egloCQ
  have hLPos : 0 < egloL n := egloL_pos hn2
  have hSPos : 0 < egloCS p q n := egloCS_pos p q hn2
  field_simp [hLPos.ne', hSPos.ne']

/-- For ANY target `M_L > 0`, `egloL n ≥ M_L` for all `n ≥ max 3 (⌈exp(M_L²)⌉ + 1)`! -/
theorem exists_N_egloL_ge (M_L : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, M_L ≤ egloL n := by
  let B : ℝ := max 1 M_L
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (B ^ 2)) + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hExpLe : Real.exp (B ^ 2) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (B ^ 2)) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hLogGe : B ^ 2 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by have : 3 ≤ n := le_trans (le_max_left _ _) hn; positivity)]
    exact hExpLe
  have hBNN : 0 ≤ B := le_trans (by norm_num) (le_max_left 1 M_L)
  calc M_L ≤ B := le_max_right 1 M_L
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq hBNN).symm
    _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt hLogGe

/-- **EXACT SECTION 7.2 SCALE DOMINANCE**:
    For ANY `K_fac > 0`, `CM, Cfl, Crho > 0`, `K_st : ℕ`, and `ε > 0`, there exists `N₀` such that
    for all `n ≥ N₀`:
    1. `K_fac * (egloCS p q n / egloCQ p q n) ≤ ε`,
    2. `K_fac / (egloL n) ^ 2 ≤ ε`,
    3. for every `s ≤ K_st` and `ePow > 0`,
       `K_fac * (egloL n * PhiStage p.c0 CM Cfl Crho (egloCS p q n) (egloCQ p q n) (egloL n) ePow s) ≤
         ε * (egloCQ p q n * ePow)`! -/
theorem exists_N_eglo_scale_dominance (p : ScheduleBase) (q : p.DEMParams)
    {K_fac CM Cfl Crho ε : ℝ} (hK : 0 < K_fac) (hCM : 0 < CM) (hCfl : 0 < Cfl) (hCrho : 0 < Crho)
    (hε : 0 < ε) (K_st : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n ≥ N₀,
      K_fac * (egloCS p q n / egloCQ p q n) ≤ ε ∧
      K_fac / (egloL n) ^ 2 ≤ ε ∧
      ∀ s ≤ K_st, ∀ {ePow : ℝ}, 0 ≤ ePow →
        K_fac * (egloL n * PhiStage p.c0 CM Cfl Crho (egloCS p q n) (egloCQ p q n) (egloL n) ePow s) ≤
          ε * (egloCQ p q n * ePow) := by
  have hc0 : 0 < p.c0 := p.c0_pos
  let G : ℝ := max 1 (4 * CM / p.c0)
  have hG1 : 1 ≤ G := le_max_left _ _
  let C_mig : ℝ := K_fac * G ^ K_st * (4 * Cfl / p.c0 + 4 * Crho / p.c0 ^ 2)
  let M_L : ℝ := max 1 (max (K_fac / ε) (C_mig / ε))
  obtain ⟨N₁, hN₁⟩ := exists_N_egloL_ge M_L
  refine ⟨max 3 N₁, le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hLGeM : M_L ≤ egloL n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hL1 : 1 ≤ egloL n := le_trans (le_max_left _ _) hLGeM
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hL1
  have hLK : K_fac / ε ≤ egloL n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLGeM)
  have hLC : C_mig / ε ≤ egloL n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLGeM)
  have hLPow10 : egloL n ≤ (egloL n) ^ 10 := le_self_pow₀ hL1 (by decide)
  have hLPow2 : egloL n ≤ (egloL n) ^ 2 := le_self_pow₀ hL1 (by decide)
  have hLPow9 : egloL n ≤ (egloL n) ^ 9 := le_self_pow₀ hL1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [egloCS_div_egloCQ_eq p q (by omega)]
    have hKLe : K_fac ≤ ε * egloL n := by have := (div_le_iff₀ hε).mp hLK; linarith
    calc K_fac * (1 / (egloL n) ^ 10)
        = K_fac / (egloL n) ^ 10 := by ring
      _ ≤ (ε * egloL n) / (egloL n) ^ 10 := div_le_div_of_nonneg_right hKLe (pow_nonneg hLPos.le 10)
      _ ≤ (ε * egloL n) / egloL n :=
          div_le_div_of_nonneg_left (mul_nonneg hε.le hLPos.le) hLPos hLPow10
      _ = ε := by field_simp [hLPos.ne']
  · have hKLe : K_fac ≤ ε * egloL n := by have := (div_le_iff₀ hε).mp hLK; linarith
    calc K_fac / (egloL n) ^ 2
        ≤ (ε * egloL n) / (egloL n) ^ 2 := div_le_div_of_nonneg_right hKLe (pow_nonneg hLPos.le 2)
      _ ≤ (ε * egloL n) / egloL n :=
          div_le_div_of_nonneg_left (mul_nonneg hε.le hLPos.le) hLPos hLPow2
      _ = ε := by field_simp [hLPos.ne']
  · intro s hs ePow he0
    have hDom := pointwise_Qhat_migration_dominance
      (c0 := p.c0) (CM := CM) (Cfl := Cfl) (Crho := Crho) (cS := egloCS p q n) (ePow := ePow) hLPos s
    change egloL n * PhiStage p.c0 CM Cfl Crho (egloCS p q n) (egloCQ p q n) (egloL n) ePow s = _ at hDom
    rw [hDom]
    have hPowG : (4 * CM / p.c0) ^ s ≤ G ^ K_st := by
      have h1 : (4 * CM / p.c0) ^ s ≤ G ^ s := pow_le_pow_left₀ (by positivity) (le_max_right _ _) s
      have h2 : G ^ s ≤ G ^ K_st := pow_le_pow_right₀ hG1 hs
      exact le_trans h1 h2
    have hInner : (4 * Cfl / p.c0) / (egloL n) ^ 9 + (4 * Crho / p.c0 ^ 2) / egloL n ≤
        (4 * Cfl / p.c0 + 4 * Crho / p.c0 ^ 2) / egloL n := by
      rw [add_div]
      refine add_le_add ?_ le_rfl
      exact div_le_div_of_nonneg_left (by positivity) hLPos hLPow9
    have hCQeNN : 0 ≤ egloCQ p q n * ePow := mul_nonneg (egloCQ_pos p q (by omega)).le he0
    have hCLe : C_mig ≤ ε * egloL n := by have := (div_le_iff₀ hε).mp hLC; linarith
    have hCoeffLe : K_fac * ((4 * CM / p.c0) ^ s *
          ((4 * Cfl / p.c0) / (egloL n) ^ 9 + (4 * Crho / p.c0 ^ 2) / egloL n)) ≤ ε := by
      calc K_fac * ((4 * CM / p.c0) ^ s *
              ((4 * Cfl / p.c0) / (egloL n) ^ 9 + (4 * Crho / p.c0 ^ 2) / egloL n))
          ≤ K_fac * (G ^ K_st * ((4 * Cfl / p.c0 + 4 * Crho / p.c0 ^ 2) / egloL n)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hPowG hInner (by positivity) (by positivity)) hK.le
        _ = C_mig / egloL n := by dsimp only [C_mig]; ring
        _ ≤ (ε * egloL n) / egloL n := div_le_div_of_nonneg_right hCLe hLPos.le
        _ = ε := by field_simp [hLPos.ne']
    calc K_fac * ((4 * CM / p.c0) ^ s *
            ((4 * Cfl / p.c0) / (egloL n) ^ 9 + (4 * Crho / p.c0 ^ 2) / egloL n) *
            (egloCQ p q n * ePow))
        = (K_fac * ((4 * CM / p.c0) ^ s *
            ((4 * Cfl / p.c0) / (egloL n) ^ 9 + (4 * Crho / p.c0 ^ 2) / egloL n))) *
          (egloCQ p q n * ePow) := by ring
      _ ≤ ε * (egloCQ p q n * ePow) := mul_le_mul_of_nonneg_right hCoeffLe hCQeNN

/-! ### 2. Concrete Closed-Basis Linearized Triple References & Exact Signed `coord2` Cancellation -/

/-- Total geometric Band-3 ordered collinear triple count `N_0^{glo}(C₁, C₂, B₃)` over `v ∈ B₃`,
    `p ∈ C₁`, `w ∈ C₂`. -/
noncomputable def egloBTrip {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
    (band3CollinearPairs RB2 v
      (paperRefinedCellPts hn R0 M_dir c₁)
      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)

/-- Coordinate-1 micro-cell average `T̄₁(B₁; C₂, B₃) := (1 / |B₁|) ∑_{v ∈ B₃} T_{>RB2}(v; B₁, C₂)`. -/
noncomputable def egloT1 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  let card1 := ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ)
  if card1 = 0 then 0 else
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (microSubCellPts hn R0 M_dir hm B₁)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) / card1

/-- Coordinate-2 micro-cell average `T̄₂(B₂; C₁, B₃) := (1 / |B₂|) ∑_{v ∈ B₃} T_{>RB2}(v; C₁, B₂)`. -/
noncomputable def egloT2 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) : ℝ :=
  let card2 := ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ)
  if card2 = 0 then 0 else
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (paperRefinedCellPts hn R0 M_dir c₁)
        (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) / card2

/-- Coordinate-3 micro-cell average `T̄₃(B₃; C₁, C₂) := N_0^{glo}(C₁, C₂, B₃) / |B₃|`. -/
noncomputable def egloT3 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  let card3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
  if card3 = 0 then 0 else egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / card3

lemma egloBTrip_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    0 ≤ egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma egloT3_mul_card_eq_egloBTrip {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) =
      egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
  unfold egloT3
  by_cases h0 : ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hEmp : microSubCellPts hn R0 M_dir hm B₃ = ∅ :=
      Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h0)
    unfold egloBTrip; rw [hEmp, Finset.sum_empty]
  · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]

/-- Exact micro-cell partition conservation for `band3CollinearPairs` in coordinate 2! -/
lemma sum_egloT2_mul_card_eq_egloBTrip {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    (∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) =
    egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
  have hEach : ∀ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts hn R0 M_dir c₁)
          (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) : ℝ) := by
    intro ij
    unfold egloT2
    by_cases h0 : ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) = 0
    · simp only [h0, ↓reduceIte, zero_mul]
      have hEmp : microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ = ∅ :=
        Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h0)
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
    · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
  rw [Finset.sum_congr rfl fun ij _ => hEach ij, Finset.sum_comm]
  unfold egloBTrip
  refine Finset.sum_congr rfl fun v _ => ?_
  have hDisj : ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) := fun a _ b _ hNe => by
    apply microSubCellPts_disjoint hn R0 M_dir hm
    intro hEq
    exact hNe (Prod.ext (congrArg MicroSubCell.ix hEq) (congrArg MicroSubCell.iy hEq))
  have hBi : (Finset.univ : Finset (Fin m × Fin m)).biUnion
      (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) =
      paperRefinedCellPts hn R0 M_dir c₂ :=
    biUnion_microSubCellPts_eq_cell hn R0 M_dir hm c₂
  have hSing : (({0} : Finset (Fin 1)).biUnion (fun _ => paperRefinedCellPts hn R0 M_dir c₁)) =
      paperRefinedCellPts hn R0 M_dir c₁ := by simp
  have hSplit := band3CollinearPairs_biUnion RB2 v
    ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₁) (by simp)
    (Finset.univ : Finset (Fin m × Fin m)) (fun ij => microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩) hDisj
  rw [hSing, hBi] at hSplit
  simp only [Finset.sum_singleton] at hSplit
  exact hSplit.symm

/-- Exact micro-cell open-site deviation `ΔQ_k^{(σ)}(B) = Q_k^{(σ)}(B) - |B| · q̂_k^{(σ)}(B.cell)`. -/
noncomputable def egloDeltaQ {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (σ : Band1StateSig R0) : ℝ :=
  egloQOpen hn R0 M_dir hm st B σ -
    ((microSubCellPts hn R0 M_dir hm B).card : ℝ) *
      band1SigProbStep M_dir n k B.cell σ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B.cell

/-- Total micro-cell open-site deviation `ΔQ_k(B) = ∑_σ ΔQ_k^{(σ)}(B)`. -/
noncomputable def egloDeltaQTot {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) : ℝ :=
  ∑ σ : Band1StateSig R0, egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B σ

/-- Helper: `∑_σ band1SigProbStep M_dir n k c σ = ∏_d band1BetaTotStep M_dir n k d.1 (c.band1Band d)`. -/
lemma sum_band1SigProbStep_eq_prod {n R0 M_dir : ℕ} (k : ℕ) (c : PaperRefinedCell R0) :
    (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c σ) =
      ∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) := by
  unfold band1SigProbStep band1SigProbStepGen
  rw [← Fintype.prod_sum (fun (d : PaperBand1DirIdx R0) (b : Bool) =>
    if b = true then
      band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
    else
      band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d))]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  unfold band1BetaTotStep band1BetaTotStepGen band1Beta1StepGen band1Beta0StepGen betaTotOf beta0Of beta1Of
  ring

/-- Exact macro-cell open-count sum identity:
    `|st.openSet ∩ cellPts c| = concreteQRef k c + ∑_{ij} egloDeltaQTot k st ⟨c, ij.1, ij.2⟩`! -/
lemma macroOpenCard_eq_qRef_add_sum_deltaQ {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c : PaperRefinedCell R0) :
    ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) =
      concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c +
      ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ := by
  let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hOpen : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) =
      ∑ ij : Fin m × Fin m, ∑ σ : Band1StateSig R0,
        egloQOpen hn R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ := by
    have h1 : ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) =
        ∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      exact_mod_cast (sum_inter_microSubCellPts_card hn R0 M_dir hm c st.openSet).symm
    rw [h1]
    refine Finset.sum_congr rfl fun ij _ => ?_
    unfold egloQOpen
    exact_mod_cast (sum_stateLabeledOpenSet_card st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)).symm
  have hRef : concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c =
      ∑ ij : Fin m × Fin m, ∑ σ : Band1StateSig R0,
        ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          band1SigProbStep M_dir n k c σ * qSl := by
    have hCard : ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) =
        ∑ ij : Fin m × Fin m, ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      have h1 := sum_inter_microSubCellPts_card hn R0 M_dir hm c Finset.univ
      simp only [Finset.univ_inter] at h1
      exact_mod_cast h1.symm
    unfold concreteQRef concreteQRefGen concreteQHatGen
    change ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
        ((∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)) * qSl) = _
    rw [hCard, ← sum_band1SigProbStep_eq_prod k c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  unfold egloDeltaQTot egloDeltaQ
  simp_rw [Finset.sum_sub_distrib]
  change ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) =
    concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c +
    ((∑ ij : Fin m × Fin m, ∑ σ : Band1StateSig R0, egloQOpen hn R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ) -
     (∑ ij : Fin m × Fin m, ∑ σ : Band1StateSig R0,
       ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
         band1SigProbStep M_dir n k c σ * qSl))
  rw [← hOpen, ← hRef]
  ring

/-- Prefix-adapted cumulative linearized placed-intensity `wh_rho(k; C₁, C₂, B₃)` (Section 7.2 Eq. (28)):
    accumulates `1_{c₁ ∈ A_cur j} * (pCell j c₁ / Q_j(c₁)) * (N₀ * qHat_j(c₁) + ∑_{B₁ ⊂ c₁} T̄₁(B₁) ΔQ_j(B₁))` over `j < k`! -/
noncomputable def egloWhRho {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  ∑ j : Fin k.1,
    if c₁ ∈ spec.A_cur j.1 then
      let stj := pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let Qj := ((stj.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
      let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j.1 c₁
      if Qj = 0 then 0 else
        (spec.pCell j.1 c₁ / Qj) *
          (egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
           ∑ ij : Fin m × Fin m,
             egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
               egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 j.1 stj ⟨c₁, ij.1, ij.2⟩)
    else 0

/-- Exact closed-basis linearized reference `T R_k(C₁, C₂, B₃; σ₁, σ₂, σ₃)` (`χ = 1`, Section 7.2)! -/
noncomputable def egloTR {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) : ℝ :=
  let q1 := band1SigProbStep M_dir n k c₁ σ₁ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  let q2 := band1SigProbStep M_dir n k c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
  let q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
  egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ * q1 * q2 * q3 +
  egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
    egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st B₃ σ₃ * q1 * q2 +
  (∑ ij : Fin m × Fin m,
    egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₂, ij.1, ij.2⟩ σ₂) * q1 * q3 +
  (∑ ij : Fin m × Fin m,
    egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c₁, ij.1, ij.2⟩ σ₁) * q2 * q3

/-- Exact closed-basis linearized reference `T S_k(C₁, C₂, B₃; σ₂, σ₃)` (`χ = 1`, Section 7.2):
    when `egloBTrip = 0`, identically `0`; otherwise uses `ρ̂_eff = wh_rho / N₀` so that
    `(pCell / Q_k(c₂)) * ∑_{σ₂} T S_k` cancels `ΔQ_k(c₂)` against `Q_k(c₂)` IDENTICALLY! -/
noncomputable def egloTS {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) : ℝ :=
  let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
  if B0 = 0 then 0 else
    let st := pref (Fin.last k.1)
    let wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
    let ρEff := wh / B0
    let q2 := band1SigProbStep M_dir n k.1 c₂ σ₂ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    wh * q2 * q3 +
    ρEff * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
      egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃ * q2) +
    ρEff * ((∑ ij : Fin m × Fin m,
      egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3)

/-- Resonant Band-3 collinear pairs `(w, z) ∈ S₁ × S₂` with `v`: primitive direction `d = primVec(w - v)`
    satisfies `D₀ ∣ (a.1 * d.1 + a.2 * d.2)`, so `egloCharWeight D₀ a isIm v = egloCharWeight D₀ a isIm w = egloCharWeight D₀ a isIm z`! -/
noncomputable def band3CollinearPairsRes {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) : ℕ :=
  ((S₁ ×ˢ S₂).filter fun wz =>
    let d := primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ))
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec d ∧
    (D₀ : ℤ) ∣ ((a.1.1 : ℤ) * d.1 + (a.1.2 : ℤ) * d.2)).card

/-- Exact Section 3.4 / Section 5.1 cosine-weighted Band-3 collinear pair sum `Re T_χ`:
    for `useFirst = true`, weights each `(p, w) ∈ Band3(v; S₁, S₂)` by `cos(2π a · (v - p) / D₀)`;
    for `useFirst = false`, weights each `(p, w) ∈ Band3(v; S₁, S₂)` by `cos(2π a · (v - w) / D₀)`. -/
noncomputable def band3CollinearPairsCos {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useFirst : Bool) : ℝ :=
  ∑ wz ∈ (S₁ ×ˢ S₂).filter (fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))),
    Real.cos (2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - ((if useFirst then wz.1 else wz.2).1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - ((if useFirst then wz.1 else wz.2).2.1 : ℤ))) : ℝ) / (D₀ : ℝ))

lemma abs_band3CollinearPairsCos_le {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useFirst : Bool) :
    |band3CollinearPairsCos D₀ a RB2 v S₁ S₂ useFirst| ≤ (band3CollinearPairs RB2 v S₁ S₂ : ℝ) := by
  unfold band3CollinearPairsCos band3CollinearPairs
  calc |∑ wz ∈ _, _|
      ≤ ∑ wz ∈ _, |Real.cos _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _wz ∈ _, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact Section 5.1 character (`χ ≠ 1`) micro-cell averages `Re T̄_{1,χ}(B₁)` and `Re T̄_{2,χ}(B₂)` over `v ∈ B₃`! -/
noncomputable def egloT1Hat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (a : NonTrivCharIdx D₀) (_isIm : Bool)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℝ :=
  let card1 := ((microSubCellPts hn R0 M_dir hm B₁).card : ℝ)
  if card1 = 0 then 0 else
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      band3CollinearPairsCos D₀ a RB2 v
        (microSubCellPts hn R0 M_dir hm B₁)
        (paperRefinedCellPts hn R0 M_dir c₂) true) / card1

noncomputable def egloT2Hat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (a : NonTrivCharIdx D₀) (_isIm : Bool)
    (c₁ : PaperRefinedCell R0) (B₂ B₃ : MicroSubCell R0 m) : ℝ :=
  let card2 := ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ)
  if card2 = 0 then 0 else
    (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      band3CollinearPairsCos D₀ a RB2 v
        (paperRefinedCellPts hn R0 M_dir c₁)
        (microSubCellPts hn R0 M_dir hm B₂) false) / card2

/-- Prefix-adapted character-weighted cumulative intensity `wh_rhoHat(k; C₁, C₂, B₃, χ)`! -/
noncomputable def egloWhRhoHat {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  ∑ j : Fin k.1,
    if c₁ ∈ spec.A_cur j.1 then
      let stj := pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let Qj := ((stj.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
      if Qj = 0 then 0 else
        (spec.pCell j.1 c₁ / Qj) *
          (∑ ij : Fin m × Fin m,
            egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (∑ σ₁ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm))
    else 0

/-- Exact closed-basis linearized character reference `T R̂_k` (`χ ≠ 1`, Section 7.2)! -/
noncomputable def egloTRHat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  let q1 := band1SigProbStep M_dir n k c₁ σ₁ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁
  let q2 := band1SigProbStep M_dir n k c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
  let q3 := band1SigProbStep M_dir n k B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
  egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
    egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q1 * q2 +
  (∑ ij : Fin m × Fin m,
    egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q1 * q3 +
  (∑ ij : Fin m × Fin m,
    egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
      egloQHat hn R0 M_dir hm D₀ st ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm) * q2 * q3

/-- Exact closed-basis linearized character reference `T Ŝ_k` (`χ ≠ 1`, Section 7.2)! -/
noncomputable def egloTSHat {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  let st := pref (Fin.last k.1)
  let ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)
  let q2 := band1SigProbStep M_dir n k.1 c₂ σ₂ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
  egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * q2 * q3 +
  ρ1 * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ *
    egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm * q2) +
  ρ1 * ((∑ ij : Fin m × Fin m,
    egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
      egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm) * q3)

/-- Helper: when `egloBTrip = 0`, `egloSOpen = 0` identically (zero division-by-zero edge cases!). -/
lemma egloSOpen_eq_zero_of_btrip_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0)
    (hB0 : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0) :
    egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ = 0 := by
  have hEach0 : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
      band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) = 0 := by
    intro v hv
    have hR0 : (band3CollinearPairs RB2 v
        (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)).mp hB0 v hv
    exact Nat.cast_eq_zero.mp hR0
  unfold egloSOpen
  refine Finset.sum_eq_zero fun v hv => ?_
  have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
  have hSub : band3CollinearPairs RB2 v
      (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) ≤
      band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) := by
    unfold band3CollinearPairs
    refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product
      Finset.inter_subset_right ?_))
    intro u hu; exact (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2
  rw [hEach0 v hvB3] at hSub
  exact_mod_cast Nat.eq_zero_of_le_zero hSub

private lemma egloTS_coord2_alg_id
    {p2 Q2 N2 N3 B0 wh q3 DQ3 DQC2 qHat2 osc : ℝ}
    (hQ2 : Q2 ≠ 0) (hN2 : N2 ≠ 0) (hN3 : N3 ≠ 0) (hB0 : B0 ≠ 0)
    (hQ2Eq : Q2 = N2 * qHat2 + DQC2) :
    (p2 / Q2) * (wh * qHat2 * q3 + (wh / B0) * ((B0 / N3) * DQ3 * qHat2) +
        (wh / B0) * (((B0 / N2) * DQC2 + osc) * q3)) =
      (p2 / N2) * (wh / N3) * (N3 * q3 + DQ3) +
      (p2 / Q2) * (wh / B0) * osc * q3 -
      (p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3 := by
  have hQ2' : N2 * qHat2 + DQC2 ≠ 0 := hQ2Eq ▸ hQ2
  rw [hQ2Eq]
  field_simp [hQ2', hN2, hN3, hB0]
  ring

private lemma sum_scale_double_comm {α β : Type*} [Fintype α] [Fintype β]
    (a b : ℝ) (f : β → ℝ) (g : β → α → ℝ) :
    (∑ x : α, a * ((∑ y : β, f y * g y x) * b)) =
      a * ((∑ y : β, f y * (∑ x : α, g y x)) * b) := by
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm

private lemma sum_triple_swap {α β γ : Type*} [Fintype γ]
    (S : Finset α) (T : Finset β) (f : α → β → γ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ c : γ, f a b c) =
      ∑ b ∈ T, ∑ c : γ, ∑ a ∈ S, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **EXACT SINGLE-PAIR `coord2` MACRO-CANCELLATION IDENTITY FOR `∑_{σ₂} egloTS`**:
    For EVERY active cell `c₂` with `Q_k(c₂) ≠ 0`, `|C₂| ≠ 0`, and EVERY `c₁` with `B0 ≠ 0`:
    ```
    (pCell k c₂ / Q_k(c₂)) * (∑_{σ₂} egloTS c₁ c₂ B₃ σ₂ σ₃)
      = (pCell k c₂ / |C₂|) * (wh / |B₃|) * Q_k^{(σ₃)}(B₃)
        + (pCell k c₂ / Q_k(c₂)) * (wh / B0) * (∑_{B₂ ⊂ c₂} (T̄₂(B₂) - B0/|C₂|) ΔQ_k(B₂)) * q3
        - (pCell k c₂ / |C₂|) * (ΔQ_k(c₂) / Q_k(c₂)) * (wh / |B₃|) * ΔQ_3
    ```
    Notice `ΔQ_k(c₂)` cancels against `Q_k(c₂)` **IDENTICALLY** via `egloCoord2_macro_cancel` —
    ZERO `2 ε_Q α_ref` leakage!! -/
theorem egloTS_coord2_exact_cancel
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0)
    (hQ2Ne : ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0)
    (hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0)
    (hB3Ne : (microSubCellPts hn R0 M_dir hm B₃).card ≠ 0)
    (hB0Ne : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ ≠ 0) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let p2 := spec.pCell k.1 c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
    let wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let DQ3 := egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃
    let Q3 := egloQOpen hn R0 M_dir hm st B₃ σ₃
    let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
    (p2 / Q2) * (∑ σ₂ : Band1StateSig R0, egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) =
      (p2 / N2) * (wh / N3) * Q3 +
      (p2 / Q2) * (wh / B0) *
        (∑ ij : Fin m × Fin m,
          (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
            egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3 -
      (p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3 := by
  intro spec st p2 Q2 N2 N3 B0 wh q3 DQ3 Q3 DQC2
  have hQ2NeR : Q2 ≠ 0 := Nat.cast_ne_zero.mpr hQ2Ne
  have hN2NeR : N2 ≠ 0 := Nat.cast_ne_zero.mpr hC2Ne
  have hN3NeR : N3 ≠ 0 := Nat.cast_ne_zero.mpr hB3Ne
  let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  let qC2 := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
  have hSumQ2 : (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) = qHat2 := by
    rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k.1 c₂]; rfl
  have hQC2Eq : qC2 = N2 * qHat2 := rfl
  have hQ2Decomp : Q2 = qC2 + DQC2 := macroOpenCard_eq_qRef_add_sum_deltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st c₂
  have hQ3Eq : Q3 = N3 * q3 + DQ3 := by dsimp only [Q3, DQ3, egloDeltaQ, q3, N3]; ring
  have hT3Eq : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ = B0 / N3 := by
    unfold egloT3; exact ite_eq_right_iff.mpr fun h => absurd h hN3NeR
  have hSumTS : (∑ σ₂ : Band1StateSig R0, egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) =
      wh * qHat2 * q3 + (wh / B0) * ((B0 / N3) * DQ3 * qHat2) +
      (wh / B0) * ((∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) := by
    have hEach : ∀ σ₂ : Band1StateSig R0,
        egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ =
        wh * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3 +
        (wh / B0) * ((B0 / N3) * DQ3 * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2)) +
        (wh / B0) * ((∑ ij : Fin m × Fin m,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3) := by
      intro σ₂
      unfold egloTS
      change (if B0 = 0 then 0 else _) = _
      rw [ite_eq_right_iff.mpr fun h => absurd h hB0Ne, hT3Eq]
    simp_rw [hEach]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ σ₂ : Band1StateSig R0, wh * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
        wh * qHat2 * q3 := by
      have : (∑ σ₂ : Band1StateSig R0, wh * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
          wh * (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, hSumQ2]
    have h2 : (∑ σ₂ : Band1StateSig R0,
          (wh / B0) * ((B0 / N3) * DQ3 * (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2))) =
        (wh / B0) * ((B0 / N3) * DQ3 * qHat2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hSumQ2]
    have h3 : (∑ σ₂ : Band1StateSig R0,
          (wh / B0) * ((∑ ij : Fin m × Fin m,
            egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂) * q3)) =
        (wh / B0) * ((∑ ij : Fin m × Fin m,
          egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) * q3) := by
      unfold egloDeltaQTot
      exact sum_scale_double_comm (wh / B0) q3
        (fun ij : Fin m × Fin m => egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
        (fun ij σ₂ => egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ σ₂)
    rw [h1, h2, h3]
  rw [hSumTS]
  -- Split `T2(ij) = (B0 / N2) + (T2(ij) - B0 / N2)`!
  have hSplitT2 : (∑ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩) =
      (B0 / N2) * DQC2 +
      ∑ ij : Fin m × Fin m,
        (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ := by
    have hSub : ∀ ij : Fin m × Fin m,
        egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ =
        (B0 / N2) * egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ +
        (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
          egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩ := fun _ => by ring
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hSplitT2, hQ3Eq]
  rw [hQC2Eq] at hQ2Decomp
  exact egloTS_coord2_alg_id hQ2NeR hN2NeR hN3NeR hB0Ne hQ2Decomp

/-- **EXACT 7-TERM SIGNED BAND-3 DRIFT DECOMPOSITION (`egloBand3_signed_drift_decomp`)**:
    On any trajectory state with `FullBand1Invariant`, `StateInvariant`, and nonempty active cells,
    bounds `|∑_{v ∈ V_k^{(σ₃)}(B₃)} (band3DelProb spec k st v - α'_disc(k, v) * ln n / n)|`
    by the sum of the EXACT 7 Section 7.2(1) closed-basis error components (ZERO `2 ε_Q α_ref` leakage!):
    1. `DS_err`: linearized triple-residual error `egloSOpen - egloTS` (scaled by `c_S / c_Q = L^{-10}`),
    2. `self_err`: exact `w = v` self-hit term `O(1 / n)` per site,
    3. `osc2_err`: coordinate-2 micro-oscillation `(T̄₂(B₂) - B₀/|C₂|) ΔQ_k(B₂)` (controlled by `M_dir`),
    4. `quad_err`: quadratic `|ΔQ_k(c₂) / Q_k(c₂)| · |ΔQ_3|` term (`O(c_Q² e^{2.4})`),
    5. `rho_err`: cumulative density discrepancy `|wh_rho - (ρ_k(c₁)/n) * B₀|` (`1 / ln n` integral gain!),
    6. `area_err`: lattice-to-Lebesgue area discrepancy `|polyArea c₂ * n² / |C₂| - 1| ≤ ε_area`,
    7. `alphaOsc_err`: micro-cell `α'_disc` oscillation `max_{v, v' ∈ B₃} |α'_disc(k, v) - α'_disc(k, v')|`! -/
theorem egloBand3_signed_drift_decomp
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1)) (hkN : k.1 ≤ Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
      (pref (Fin.last k.1)))
    (hInvSt : StateInvariant k.1 (pref (Fin.last k.1)).toProcessState)
    (hNonempty : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      ((pref (Fin.last k.1)).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c₂).card ≠ 0)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {ε_area osc_alpha : ℝ} (hε0 : 0 ≤ ε_area) (_hOsc0 : 0 ≤ osc_alpha)
    (hAreaAcc : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0 →
      0 < polyArea R0 M_dir c₂ ∧
      |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area)
    (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0)
    (hB3Ne : (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card ≠ 0)
    (hAlphaOsc : ∀ v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
      ∀ v' ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
        |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v -
         concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v'| ≤ osc_alpha) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let S_v := stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let Q3 := egloQOpen hn R0 M_dir hm st B₃ σ₃
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let DQ3 := egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st B₃ σ₃
    let DS_err := ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
        |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
           egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)|
    let self_err := ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
        ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let osc2_err := ∑ c₂ ∈ spec.A_cur k.1,
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell k.1 c₂ / Q2) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
          if B0 = 0 then 0 else
            (|egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / B0) *
              |∑ ij : Fin m × Fin m,
                (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
                  egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3
    let quad_err := ∑ c₂ ∈ spec.A_cur k.1,
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
      (spec.pCell k.1 c₂ / N2) * (|DQC2| / Q2) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          if egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 then 0 else
            |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / N3) * |DQ3|
    let rho_err := ∑ c₂ ∈ spec.A_cur k.1,
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell k.1 c₂ / N2) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
          let ρ1 := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁
          if B0 = 0 then 0 else
            |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ - (ρ1 / (n : ℝ)) * B0| / N3) * Q3
    let area_err := ε_area * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) * Q3
    let alphaOsc_err := osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * Q3
    |∑ v ∈ S_v,
      (band3DelProb spec k.1 st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      DS_err + self_err + osc2_err + quad_err + rho_err + area_err + alphaOsc_err := by
  intro hn spec st S_v N3 Q3 q3 DQ3 DS_err self_err osc2_err quad_err rho_err area_err alphaOsc_err
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN3Pos : 0 < N3 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB3Ne)
  have hQ3NN : 0 ≤ Q3 := Nat.cast_nonneg _
  have hq3NN : 0 ≤ q3 := by
    dsimp only [q3]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    unfold band1SigProbStep band1SigProbStepGen
    refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of
      have hU := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k.1 d.1 (B₃.cell.band1Band d))
      positivity
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  let α : (Fin n × Fin n) → ℝ := fun v =>
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
  let αAvg : ℝ := (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) / N3
  -- Step 1: Compare `∑_{v ∈ S_v} α v` against `αAvg * Q3` via `hAlphaOsc`!
  have hAvgDiff : |αAvg * Q3 - ∑ v ∈ S_v, α v| ≤ alphaOsc_err := by
    have hQ3Card : Q3 = (S_v.card : ℝ) := rfl
    have hRewrite : αAvg * Q3 - ∑ v ∈ S_v, α v = ∑ v ∈ S_v, (αAvg - α v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, hQ3Card]
    rw [hRewrite]
    calc |∑ v ∈ S_v, (αAvg - α v)|
        ≤ ∑ v ∈ S_v, |αAvg - α v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ S_v, osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
          have hEq : αAvg - α v =
              (∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v' - α v)) / N3 := by
            dsimp only [αAvg]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            change _ - α v = (_ - N3 * α v) / N3
            field_simp [hN3Pos.ne']
          rw [hEq, abs_div, abs_of_pos hN3Pos]
          rw [div_le_iff₀ hN3Pos]
          calc |∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v' - α v)|
              ≤ ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, |α v' - α v| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v' ∈ microSubCellPts hn R0 M_dir hm B₃, osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
                refine Finset.sum_le_sum fun v' hv' => ?_
                dsimp only [α]
                rw [← sub_mul, abs_mul, abs_of_pos (div_pos hLogPos hnPos)]
                exact mul_le_mul_of_nonneg_right (hAlphaOsc v' hv' v hvB3) (div_pos hLogPos hnPos).le
            _ = osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) * N3 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = alphaOsc_err := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  -- Step 2: Expand `αAvg * Q3` via `concreteAlphaDiscDerivGen_mul_log_div_eq` and compare to `R_ideal`!
  let u := unifiedStageCellVelGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n k.1)
  let ρ := unifiedStepCellDensityGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k.1
  let R_ideal : ℝ := ∑ c₂ ∈ spec.A_cur k.1,
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    (spec.pCell k.1 c₂ / N2) *
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset R0 M_dir := by
    intro c₂ hc₂
    change c₂ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir (certStageOfStep n k.1) at hc₂
    unfold unifiedStageActiveCellsGen at hc₂
    by_cases h1 : (certStageOfStep n k.1).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp hc₂).1
  have hAlphaAvgEq : αAvg * Q3 =
      ∑ c₂ ∈ spec.A_cur k.1,
        (1 / ((n : ℝ) ^ 3)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 := by
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        α v = (1 / ((n : ℝ) ^ 3)) *
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun v _ => by
      dsimp only [α]
      rw [concreteAlphaDiscDerivGen_mul_log_div_eq _ _ _ _ (by omega : 2 ≤ n) R0 M_dir RB2 k.1 v]
      congr 1
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
      rw [band3CollinearPairs_symm RB2 v]
    have hSumAlpha : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) =
        ∑ c₂ ∈ spec.A_cur k.1, (1 / ((n : ℝ) ^ 3)) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [Finset.sum_congr rfl hPerV, ← Finset.mul_sum, Finset.sum_comm]
      have hInnerSwap : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := fun c₂ _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl hInnerSwap, Finset.mul_sum]
      symm
      refine Finset.sum_subset hActSub fun c₂ hcMem hcNot => ?_
      by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₂).card = 0
      · have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hC0
        have hB0 : ∀ c₁, egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := fun c₁ => by
          unfold egloBTrip
          refine Finset.sum_eq_zero fun v _ => ?_
          unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
        simp [hB0]
      · have hAreaPos : 0 < polyArea R0 M_dir c₂ := (hAreaAcc c₂ hcMem hC0).1
        have hU0 : u c₂ = 0 :=
          unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ R0 M_dir (certStageOfStep n k.1) hcMem hAreaPos hcNot
        simp [hU0]
    dsimp only [αAvg]
    rw [hSumAlpha, Finset.sum_div, Finset.sum_mul]
  have hAlphaAvgLe : αAvg ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp only [αAvg]
    rw [div_le_iff₀ hN3Pos]
    calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v
        ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃, certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
            (concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hkN v) (div_pos hLogPos hnPos).le
      _ = certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) * N3 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hAreaDiff : |R_ideal - αAvg * Q3| ≤ area_err := by
    rw [hAlphaAvgEq]
    dsimp only [R_ideal]
    rw [← Finset.sum_sub_distrib]
    have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
        (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N3) * Q3 -
        (1 / ((n : ℝ) ^ 3)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 =
        (polyArea R0 M_dir c₂ * (n : ℝ) ^ 2 / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) - 1) *
          ((1 / ((n : ℝ) ^ 3)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3) := by
      intro c₂ hc₂
      have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := by
        intro h0; apply hNonempty c₂ hc₂
        have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
        change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card = 0
        rw [hEmp, Finset.inter_empty, Finset.card_empty]
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      have hPCell : spec.pCell k.1 c₂ = u c₂ * polyArea R0 M_dir c₂ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n k.1) hc₂
      rw [hPCell]
      have hPull : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) =
          u c₂ * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hPull2 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ / N3) =
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / ((n : ℝ) * N3) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => by field_simp [hnPos.ne', hN3Pos.ne']
      rw [hPull, hPull2]
      field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne']
    calc |∑ c₂ ∈ spec.A_cur k.1, _|
        ≤ ∑ c₂ ∈ spec.A_cur k.1, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c₂ ∈ spec.A_cur k.1,
            ε_area * ((1 / ((n : ℝ) ^ 3)) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3) := by
          refine Finset.sum_le_sum fun c₂ hc₂ => ?_
          rw [hPerC2 c₂ hc₂]
          have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := by
            intro h0; apply hNonempty c₂ hc₂
            have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
            change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card = 0
            rw [hEmp, Finset.inter_empty, Finset.card_empty]
          have hBaseNN : 0 ≤ (1 / ((n : ℝ) ^ 3)) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 * Q3 := by
            refine mul_nonneg (div_nonneg (mul_nonneg (by positivity) ?_) hN3Pos.le) hQ3NN
            exact Finset.sum_nonneg fun c₁ _ => mul_nonneg
              (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ c₂) (unifiedStepCellDensityGen_nonneg _ _ _ _ n k.1 c₁))
              (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃)
          rw [abs_mul, abs_of_nonneg hBaseNN]
          exact mul_le_mul_of_nonneg_right (hAreaAcc c₂ (hActSub hc₂) hC2Ne).2 hBaseNN
      _ = ε_area * (αAvg * Q3) := by rw [← Finset.mul_sum, ← hAlphaAvgEq]
      _ ≤ area_err := by
          dsimp only [area_err]
          have h1 := mul_le_mul_of_nonneg_right hAlphaAvgLe hQ3NN
          have h2 := mul_le_mul_of_nonneg_left h1 hε0
          linarith
  -- Step 3: Expand `∑_{v ∈ S_v} band3DelProb` via `sum_band3DelProb_exact_eq_tripleCount` +
  --         `sum_egloSOpen_eq_band3TripleCount_sub_self` + `egloTS_coord2_exact_cancel`!
  have hB3Exact := sum_band3DelProb_exact_eq_tripleCount spec k.1 st hNonempty S_v
  have hB3Diff : |(∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal| ≤
      DS_err + self_err + osc2_err + quad_err + rho_err := by
    rw [hB3Exact]
    dsimp only [R_ideal]
    rw [← Finset.sum_sub_distrib]
    have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
        |(spec.pCell k.1 c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) *
            band3TripleCount spec st S_v (st.openSet ∩ spec.cellPts c₂) -
         (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3| ≤
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
             egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)| +
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
            if B0 = 0 then 0 else
              (|egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / B0) *
                |∑ ij : Fin m × Fin m,
                  (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
                    egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3) +
        (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (|∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            if egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 then 0 else
              |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / N3) * |DQ3| +
        (spec.pCell k.1 c₂ / ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
            if B0 = 0 then 0 else
              |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ - (ρ c₁ / (n : ℝ)) * B0| / N3) * Q3 := by
      intro c₂ hc₂
      have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
      have hQ2Ne : (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := hNonempty c₂ hc₂
      have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ2Ne)
      have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => by
        have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
        exact hQ2Ne (by simp [hEmp])
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      let p2 := spec.pCell k.1 c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
      have hTrip := sum_egloSOpen_eq_band3TripleCount_sub_self hn R0 M_dir RB2 hR0RB2 hm C0 uMax eta1
        st hInv1 hInvSt c₂ B₃ σ₃ hCover
      change |p2 / Q2 * band3TripleCount spec st S_v (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) - _| ≤ _
      rw [hTrip]
      let selfSum := ∑ v ∈ S_v,
        if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0
      have hSelfNN : 0 ≤ selfSum := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hSelfLe : selfSum ≤ ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
        have hCardEq : ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) =
            ∑ v ∈ S_v, if v ∈ paperRefinedCellPts hn R0 M_dir c₂ then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast congrArg Finset.card (by ext v; simp only [Finset.mem_inter, Finset.mem_filter])
        rw [hCardEq]
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
        · norm_num
        · exact le_rfl
      -- Split `∑ c₁, ∑ σ₂, egloSOpen = (∑ c₁, ∑ σ₂, (egloSOpen - egloTS)) + (∑ c₁, ∑ σ₂, egloTS)`!
      have hSplitS : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃) =
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
             egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)) +
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) := by
        simp_rw [Finset.sum_sub_distrib]; ring
      rw [hSplitS]
      let fOsc : PaperRefinedCell R0 → ℝ := fun c₁ =>
        let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
        if B0 = 0 then 0 else
          (|egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / B0) *
            |∑ ij : Fin m × Fin m,
              (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
                egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩| * q3
      let fQuad : PaperRefinedCell R0 → ℝ := fun c₁ =>
        if egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 then 0 else
          |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃| / N3
      let fRho : PaperRefinedCell R0 → ℝ := fun c₁ =>
        let B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
        if B0 = 0 then 0 else
          |egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ - (ρ c₁ / (n : ℝ)) * B0| / N3
      -- Expand `(p2 / Q2) * ∑ c₁, ∑ σ₂, egloTS` minus `R_ideal(c₂)` term-by-term over `c₁` via `egloTS_coord2_exact_cancel`!
      have hTSDiff : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |(p2 / Q2) * (∑ σ₂ : Band1StateSig R0, egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) -
           (p2 / N2) * (((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3| ≤
          (p2 / Q2) * fOsc c₁ + (p2 / N2) * (|DQC2| / Q2) * fQuad c₁ * |DQ3| + (p2 / N2) * fRho c₁ * Q3 := by
        intro c₁ _
        dsimp only [fOsc, fQuad, fRho]
        by_cases hB0 : egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0
        · have hTS0 : (∑ σ₂ : Band1StateSig R0, egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) = 0 :=
            Finset.sum_eq_zero fun σ₂ _ => by unfold egloTS; exact ite_eq_left_iff.mpr fun h => absurd hB0 h
          rw [hTS0, hB0]; simp
        · rw [ite_eq_right_iff.mpr fun h => absurd h hB0,
              ite_eq_right_iff.mpr fun h => absurd h hB0,
              ite_eq_right_iff.mpr fun h => absurd h hB0]
          have hCan := egloTS_coord2_exact_cancel hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₃
            hQ2Ne hC2Ne hB3Ne hB0
          dsimp only at hCan
          change |(p2 / Q2) * (∑ σ₂ : Band1StateSig R0, egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) - _| ≤ _
          rw [hCan]
          set B0 := egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃
          set wh := egloWhRho hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃
          set osc := ∑ ij : Fin m × Fin m,
            (egloT2 hn R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ - B0 / N2) *
              egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
          have hB0Pos : 0 < B0 := lt_of_le_of_ne (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) (Ne.symm hB0)
          have hRe : ((p2 / N2) * (wh / N3) * Q3 + (p2 / Q2) * (wh / B0) * osc * q3 -
                (p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3) -
              (p2 / N2) * (((ρ c₁ / (n : ℝ)) * B0) / N3) * Q3 =
              (p2 / Q2) * (wh / B0) * osc * q3 -
              (p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3 +
              (p2 / N2) * ((wh - (ρ c₁ / (n : ℝ)) * B0) / N3) * Q3 := by ring
          rw [hRe]
          have hT1 := abs_add_le
            ((p2 / Q2) * (wh / B0) * osc * q3 - (p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3)
            ((p2 / N2) * ((wh - (ρ c₁ / (n : ℝ)) * B0) / N3) * Q3)
          have hT2 := abs_sub
            ((p2 / Q2) * (wh / B0) * osc * q3)
            ((p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3)
          have hp2NN' : 0 ≤ p2 := hp2NN
          have hQ2Pos' : 0 < Q2 := hQ2Pos
          have hN2Pos' : 0 < N2 := hN2Pos
          have hA1 : |(p2 / Q2) * (wh / B0) * osc * q3| = (p2 / Q2) * ((|wh| / B0) * |osc| * q3) := by
            simp only [abs_mul, abs_div, abs_of_nonneg hp2NN', abs_of_pos hQ2Pos', abs_of_pos hB0Pos,
              abs_of_nonneg hq3NN]; ring
          have hA2 : |(p2 / N2) * (DQC2 / Q2) * (wh / N3) * DQ3| =
              (p2 / N2) * (|DQC2| / Q2) * (|wh| / N3) * |DQ3| := by
            simp only [abs_mul, abs_div, abs_of_nonneg hp2NN', abs_of_pos hN2Pos', abs_of_pos hQ2Pos',
              abs_of_pos hN3Pos]
          have hA3 : |(p2 / N2) * ((wh - (ρ c₁ / (n : ℝ)) * B0) / N3) * Q3| =
              (p2 / N2) * (|wh - (ρ c₁ / (n : ℝ)) * B0| / N3) * Q3 := by
            simp only [abs_mul, abs_div, abs_of_nonneg hp2NN', abs_of_pos hN2Pos', abs_of_pos hN3Pos,
              abs_of_nonneg hQ3NN]
          linarith only [hT1, hT2, hA1, hA2, hA3]
      have hSumTSDiff :
          |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
              egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃) -
           (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3| ≤
          (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fOsc c₁) +
          (p2 / N2) * (|DQC2| / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fQuad c₁) * |DQ3| +
          (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fRho c₁) * Q3 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        calc |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, _|
            ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, |_ - _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                ((p2 / Q2) * fOsc c₁ + (p2 / N2) * (|DQC2| / Q2) * fQuad c₁ * |DQ3| + (p2 / N2) * fRho c₁ * Q3) :=
              Finset.sum_le_sum hTSDiff
          _ = (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fOsc c₁) +
              (p2 / N2) * (|DQC2| / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fQuad c₁) * |DQ3| +
              (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, fRho c₁) * Q3 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      set dsSum := ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        (egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ -
         egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃)
      set tsSum := ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloTS hn R0 M_dir RB2 hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃
      set idTerm := (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ((ρ c₁ / (n : ℝ)) * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3) * Q3
      have hSplitAll : p2 / Q2 * (selfSum + (dsSum + tsSum)) - idTerm =
          (p2 / Q2) * dsSum + (p2 / Q2) * selfSum + ((p2 / Q2) * tsSum - idTerm) := by ring
      rw [hSplitAll]
      have hT1 := abs_add_le ((p2 / Q2) * dsSum + (p2 / Q2) * selfSum) ((p2 / Q2) * tsSum - idTerm)
      have hT2 := abs_add_le ((p2 / Q2) * dsSum) ((p2 / Q2) * selfSum)
      have hADs : |(p2 / Q2) * dsSum| = (p2 / Q2) * |dsSum| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      have hASelf : |(p2 / Q2) * selfSum| ≤ (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le), abs_of_nonneg hSelfNN]
        exact mul_le_mul_of_nonneg_left hSelfLe (div_nonneg hp2NN hQ2Pos.le)
      linarith only [hT1, hT2, hADs, hASelf, hSumTSDiff]
    calc |∑ c₂ ∈ spec.A_cur k.1, _|
        ≤ ∑ c₂ ∈ spec.A_cur k.1, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c₂ ∈ spec.A_cur k.1, _ := Finset.sum_le_sum hPerC2
      _ = DS_err + self_err + osc2_err + quad_err + rho_err := by
          simp only [Finset.sum_add_distrib]; rfl
  -- Step 4: Triangle inequality combining Steps 1, 2, 3!
  have hTri : (∑ v ∈ S_v, (band3DelProb spec k.1 st v - α v)) =
      ((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal) +
      (R_ideal - αAvg * Q3) +
      (αAvg * Q3 - ∑ v ∈ S_v, α v) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hTri]
  have h1 := abs_add_le
    (((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal) + (R_ideal - αAvg * Q3))
    (αAvg * Q3 - ∑ v ∈ S_v, α v)
  have h2 := abs_add_le
    ((∑ v ∈ S_v, band3DelProb spec k.1 st v) - R_ideal)
    (R_ideal - αAvg * Q3)
  linarith only [h1, h2, hB3Diff, hAreaDiff, hAvgDiff]

/-- **EXACT WEIGHTED CHARACTER LINK BETWEEN `egloSHat` AND WEIGHTED `band3DelProb` (`sum_egloSHat_eq_weightedBand3DelProb_sub_self`)**:
    Under `FullBand1Invariant`, `StateInvariant`, and nonempty active cells, expresses
    `∑_{v ∈ V_k^{(σ₃)}(B₃)} wt(v) * band3DelProb spec k st v` IDENTICALLY via `egloSHat` plus the
    exact `w = v` self-hit term! -/
theorem sum_egloSHat_eq_weightedBand3DelProb_sub_self
    {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (hNonempty : ∀ c₂ ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      (st.openSet ∩ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c₂).card ≠ 0)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let S_v := stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃
    (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k st v) =
    ∑ c₂ ∈ spec.A_cur k,
      (spec.pCell k c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
        ((∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
            if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0) +
         ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
           egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm) := by
  intro spec S_v
  -- Helper: for any single `v ∈ st.openSet`, setting `m := n` turns `microSubCellPts` into `{v}`,
  -- so `sum_egloSOpen_eq_band3TripleCount_sub_self` immediately gives the pointwise identity!
  have hPtId : ∀ c₂ : PaperRefinedCell R0, ∀ v ∈ st.openSet,
      ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) =
      (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0) +
      ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := by
    intro c₂ v hvOpen
    let Bv : MicroSubCell R0 n := ⟨paperRefinedCellOfPt hn R0 M_dir v, v.1, v.2⟩
    have hBvEq : microSubCellPts hn R0 M_dir hn Bv = {v} := by
      ext u
      rw [mem_microSubCellPts_iff_eq_ofPt, Finset.mem_singleton]
      unfold microSubCellOfPt microSquareOfPt
      dsimp only [Bv]
      constructor
      · intro hEq
        have hx : u.1.1 = v.1.1 := by
          have := congrArg (fun b : MicroSubCell R0 n => b.ix.1) hEq
          dsimp only at this; rwa [Nat.mul_div_right _ hn] at this
        have hy : u.2.1 = v.2.1 := by
          have := congrArg (fun b : MicroSubCell R0 n => b.iy.1) hEq
          dsimp only at this; rwa [Nat.mul_div_right _ hn] at this
        exact Prod.ext (Fin.ext hx) (Fin.ext hy)
      · rintro rfl
        apply MicroSubCell.ext
        · rfl
        · ext; dsimp only; exact Nat.mul_div_right _ hn
        · ext; dsimp only; exact Nat.mul_div_right _ hn
    have hSing : stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hn Bv) (siteStateSig st v) = {v} := by
      rw [hBvEq]
      ext u
      simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ hvOpen, h⟩, h ▸ rfl⟩⟩
    have hBase := sum_egloSOpen_eq_band3TripleCount_sub_self hn R0 M_dir RB2 hR0RB2 hn C0 uMax eta1
      st hInv1 hInvSt c₂ Bv (siteStateSig st v) hCover
    dsimp only at hBase
    unfold band3TripleCount egloSOpen at hBase
    rw [hSing] at hBase
    simpa only [Finset.sum_singleton] using hBase
  -- Expand `∑_{v ∈ S_v} wt v * band3DelProb spec k st v` via `band3DelProb` + `realHitProb`!
  have hExpand : (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k st v) =
      ∑ c₂ ∈ spec.A_cur k,
        (spec.pCell k c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          ∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
            ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) := by
    have hTerm : ∀ v ∈ S_v,
        egloCharWeight D₀ a isIm v * band3DelProb spec k st v =
        ∑ c₂ ∈ spec.A_cur k,
          (spec.pCell k c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
            (egloCharWeight D₀ a isIm v *
              ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ)) := by
      intro v _
      unfold band3DelProb realHitProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      have hNe : (st.openSet ∩ spec.cellPts c₂).card ≠ 0 := hNonempty c₂ hc₂
      simp only [hNe, ↓reduceIte]
      change egloCharWeight D₀ a isIm v * (spec.pCell k c₂ *
        (((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) /
          ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ))) = _
      ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [hExpand]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  congr 1
  have hSub : ∀ v ∈ S_v,
      egloCharWeight D₀ a isIm v *
        ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) =
      (egloCharWeight D₀ a isIm v *
        if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0) +
      ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloCharWeight D₀ a isIm v *
          (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) := by
    intro v hv
    have hvOpen : v ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1
    rw [hPtId c₂ v hvOpen, mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun c₁ _ => Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl hSub, Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  unfold egloSHat
  exact sum_triple_swap S_v (paperRefinedCellFinset R0 M_dir)
    (fun v c₁ σ₂ => egloCharWeight D₀ a isIm v *
      (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ))

/-! ### 3. Concrete `ruleGloEgloRS` Failure Rule & First-Failure Tail (`PV = 1.2`) -/

/-- Finite index set of all `E_glo` macro-macro-micro Band-3 triple residuals `(R_k, S_k, R̂_k, Ŝ_k)`. -/
def EgloRSIdx (R0 M_dir D₀ m : ℕ) :=
  ({ c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
   { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
   LiveMicroCellIdx R0 M_dir m) ×
  ((Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0) ⊕
   (Band1StateSig R0 × Band1StateSig R0) ⊕
   (Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) ⊕
   (Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool))

noncomputable instance instFintypeEgloRSIdx (R0 M_dir D₀ m : ℕ) :
    Fintype (EgloRSIdx R0 M_dir D₀ m) := by
  haveI hC : Fintype { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } :=
    Finset.fintypeCoeSort (paperRefinedCellFinset R0 M_dir)
  haveI hL : Fintype (LiveMicroCellIdx R0 M_dir m) :=
    Finset.fintypeCoeSort (liveMicroCellFinset R0 M_dir m)
  haveI hN : Fintype (NonTrivCharIdx D₀) :=
    Finset.fintypeCoeSort (nonTrivCharFinset D₀)
  haveI hS : Fintype (Band1StateSig R0) := inferInstance
  haveI hLeft : Fintype ({ c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
      { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
      LiveMicroCellIdx R0 M_dir m) := inferInstance
  haveI hR1 : Fintype (Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0) := inferInstance
  haveI hR2 : Fintype (Band1StateSig R0 × Band1StateSig R0) := inferInstance
  haveI hR3 : Fintype (Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) :=
    inferInstance
  haveI hR4 : Fintype (Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) := inferInstance
  haveI hR34 : Fintype ((Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) ⊕
      (Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool)) := inferInstance
  haveI hR234 : Fintype ((Band1StateSig R0 × Band1StateSig R0) ⊕
      ((Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) ⊕
       (Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool))) := inferInstance
  haveI hR1234 : Fintype ((Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0) ⊕
      ((Band1StateSig R0 × Band1StateSig R0) ⊕
       ((Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool) ⊕
        (Band1StateSig R0 × Band1StateSig R0 × NonTrivCharIdx D₀ × Bool)))) := inferInstance
  unfold EgloRSIdx
  exact inferInstance

/-- **CONCRETE `E_glo` TRIPLE-RESIDUAL FIRST-FAILURE TAIL (`concretePaperSpecFull_egloRS_firstFailure_tail`)**:
    Wires ANY prefix-adapted retired-frozen `E_glo` triple-residual barrier `Z_RS` on `EgloRSIdx`
    (with bulk exponent `P_V = 1.2`) directly into `concretePaperSpecFull_conPost_tail_of_certParams`! -/
theorem concretePaperSpecFull_egloRS_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hR0 : 1 ≤ R0) (C0 uMax eta1 Cgeo : ℝ)
    (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {m : ℕ}
    (Z_RS : EgloRSIdx R0 M_dir D₀ m → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : EgloRSIdx R0 M_dir D₀ m, ∀ pref0, Z_RS r 0 pref0 = 0)
    (eV oV s1V : EgloRSIdx R0 M_dir D₀ m → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r, oV r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (fV gV Ψ' ln_n θLogDeriv rem : EgloRSIdx R0 M_dir D₀ m → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : EgloRSIdx R0 M_dir D₀ m, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_RS r (j + 1) ω' - liftPrefixProc Z_RS r j ω') ω ≤
      (-(((6 : ℝ) / 5) * p.c0) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 1) * Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : EgloRSIdx R0 M_dir D₀ m, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.60 * ((6 : ℝ) / 5) * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.25 * ((6 : ℝ) / 5) * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow) (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_lam * gv) (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow) (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapGood : ∀ r : EgloRSIdx R0 M_dir D₀ m, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_RS r (j + 1) ω - liftPrefixProc Z_RS r j ω ≤ M_step)
    (hQuadGood : ∀ r : EgloRSIdx R0 M_dir D₀ m, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_RS r (j + 1) ω' - liftPrefixProc Z_RS r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rEgloRS := ruleBarrierExceed Z_RS lam
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rEgloRS ω ≤ N ∧ prefixStop rEgloRS ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EgloRSIdx R0 M_dir D₀ m) : ℝ) * Real.exp (-R_F) :=
  concretePaperSpecFull_conPost_tail_of_certParams hn R0 M_dir RB2 hR0 C0 uMax eta1 Cgeo hCgeo
    rStop Z_RS hZ0 eV oV s1V hES hO (fun _ => (6 : ℝ) / 5) (fun _ => by norm_num)
    fV gV Ψ' ln_n θLogDeriv rem hTrendDecomp hTrendHyp
    hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapGood hQuadGood

/-! ### 4. Concrete `hStepDrift` Discharge for `ruleGloEgloQ` (`c_drift = 0.5 * c₀`) -/

/-- **EXACT SIGNED-BAND-3 DRIFT REDUCTION (`sum_stateLabeledDriftErrSigned_le_of_b3Sum`)**:
    Cleanly splits `∑ σ, stateLabeledDriftErrSigned` into the EXACT signed Band-3 sum
    `∑ σ, |∑_{v ∈ V_k^{(σ)}(A)} (band3DelProb - α'_disc * ln n / n)|` PLUS
    `detSiteDriftErrBudget * |st.openSet ∩ A|` (ZERO `2 ε_Q α_ref` loss!). -/
theorem sum_stateLabeledDriftErrSigned_le_of_b3Sum
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {p_site R1 H_low B3_rate P_sub : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hSite : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') {v} ≤ p_site)
    (hRate : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1)
    (hHLow : 0 ≤ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ≤ H_low)
    (hB2 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ P_sub) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let D := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) ≤
      (∑ σ : Band1StateSig R0,
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD *
        ((st.openSet ∩ A).card : ℝ) := by
  intro spec st D twoPowD
  have hNonB3 := sum_stateLabeledDriftErr_le_of_bounds hn R0 M_dir RB2 C0 uMax eta1 hk c A ω
    hFiber hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
    hSite hRate hHLow hB2 hB3 hPSub
  have hSplitErr : ∀ σ : Band1StateSig R0,
      stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω =
      (∑ v ∈ stateLabeledOpenSet st A σ,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
      (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) := by
    intro σ
    unfold stateLabeledDriftErr stateLabeledDriftErrSigned
    dsimp only; simp only [add_assoc]; rw [Finset.sum_add_distrib]; ring
  have hEqPart :
      (∑ σ : Band1StateSig R0,
        ∑ v ∈ stateLabeledOpenSet st A σ,
          |band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) =
      ∑ v ∈ st.openSet ∩ A,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨siteStateSig st v, hv, rfl⟩⟩
    · intro σ₁ _ σ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hSumSplit :
      (∑ σ : Band1StateSig R0, stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) =
      (∑ v ∈ st.openSet ∩ A,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
      (∑ σ : Band1StateSig R0,
        (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|)) := by
    simp_rw [hSplitErr]; rw [Finset.sum_add_distrib, hEqPart]
  have hFinalSplit :
      (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) =
      (∑ σ : Band1StateSig R0,
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      (∑ σ : Band1StateSig R0,
        (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  dsimp only [st, D, twoPowD, spec] at hNonB3 hSumSplit hFinalSplit ⊢
  linarith

/-- **COMPLETE `hStepDrift` DISCHARGE FOR `concretePaperSpecFull_egloQ_firstFailure_tail`**:
    Combines `concretePaperSpecFull_oneStep_normDrift_err_le_signed`,
    `sum_stateLabeledDriftErrSigned_le_of_b3Sum`, and `egloBand3_signed_drift_decomp` to discharge
    the EXACT `hStepDrift` hypothesis at `c_drift ≤ 0.5 * p.c0 < 0.6 * p.c0`! -/
theorem concretePaperSpecFull_egloQ_stepDrift_discharge
    (p : ScheduleBase) {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (_hR0RB2 : p.R0 ≤ RB2)
    (hC0 : 0 ≤ p.C0) (huMax : 0 ≤ p.uMax) (heta1 : 0 ≤ p.eta1)
    {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
      (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_lt hj⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
          (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v +
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n p.R0,
      ((ω ⟨j, Nat.lt_succ_of_lt hj⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {c_cap L_rate p_site R1 H_low B3_rate P_sub Δ_max c_drift c_Q : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate)
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hΔMaxLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d : PaperBand1DirIdx p.R0,
      band1CumLoadStep M_dir n (j + 1) d.1 (B.1.cell.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx p.R0,
      band1TildeLambda M_dir (certStageOfStep n j) d.1 (B.1.cell.band1Band d) ≤ L_rate)
    (hSite : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).cellPts c') {v} ≤ p_site)
    (hRateAll : ∀ l : PaperBand1LineIdx n p.R0,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).targetRate j l ≤ R1)
    (hHLowLe : (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      band3DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pSub j v ≤ P_sub)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell) *
        Real.log (n : ℝ) ≤ Δ_max)
    (hB3Budget :
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell
      let D : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
      let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
      (1 / qSl_next) *
        (∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) ≤
      c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let c := B.1.cell
    let A := microSubCellPts hn p.R0 M_dir hm B.1
    let rC : PaperBand1DirIdx p.R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
      normStateOpenCount (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c A τ t ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n t c τ)
    let M_m : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
      normStateDoobMartingale (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c A τ t ω
    (∑ σ : Band1StateSig p.R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
        (metzlerOp rC (e j) σ - e j σ)|) ≤
      c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
  intro hn N m hm c A rC e M_m
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
  let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  have hASub : A ⊆ paperRefinedCellPts hn p.R0 M_dir c := microSubCellPts_subset_cell hn p.R0 M_dir hm B.1
  have hSigned := concretePaperSpecFull_oneStep_normDrift_err_le_signed hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj
    hC0 huMax heta1 c A hASub ω hPos hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    hcPos hLPos hR1_0 hΔMaxLe1 hCapNext hRateLeL hRateAll hΔLe
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hTerm : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hTerm]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv : FullBand1Invariant spec st :=
    fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j hj.le
  have hHLow0 : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j
    unfold concreteHLowMax
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hErr := sum_stateLabeledDriftErrSigned_le_of_b3Sum hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj
    c A ω hFib hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
    hSite hRateAll ⟨hHLow0, hHLowLe⟩ (fun v hv => le_trans (hB2Le v hv) hHLowLe) hB3 hPSub
  have hQNextPos : 0 < qSl_next := Real.exp_pos _
  have hMul := mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 1 / qSl_next)
  have hDist :
      (1 / qSl_next) *
        ((∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
         detSiteDriftErrBudget (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) p_site R1 H_low B3_rate P_sub
            (Fintype.card (Band1StateSig p.R0) : ℝ) * ((st.openSet ∩ A).card : ℝ)) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) =
      (1 / qSl_next) *
        (∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (detSiteDriftErrBudget (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) p_site R1 H_low B3_rate P_sub
            (Fintype.card (Band1StateSig p.R0) : ℝ) +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by ring
  dsimp only [spec, st, qSl_next] at hSigned hMul hDist hB3Budget ⊢
  linarith only [hSigned, hMul, hDist, hB3Budget]

/-! ### 5. Concrete `Band1LineSubstParamsValid` Discharge from Pointwise Band-3 Tracking (`Y_k`) -/

/-- **CONCRETE `Band1LineSubstParamsValid` DISCHARGE FROM POINTWISE BAND-3 TRACKING (`Y_k` IN `I_stk`)**:
    Discharges `Band1LineSubstParamsValid` (needed by `concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail`)
    from:
    - uniform live-window `qSl` lower bound (`qSl_min ≤ qSl`),
    - open-count / Band-2 / Band-3 / cone jump / Band-1 slack invariants on `{j < prefixStop rStop ω}`,
    - pointwise Band-3 deviation `|band3DelProb - α'_disc * ln n / n| ≤ δ_Y` (supplied by depth-1 `Y_k` in `I_stk`),
    - explicit Freedman & barrier calibration inequalities! -/
theorem concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {L_ch R_F : ℝ}
    (hPerLC : ∀ (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0),
      c ∈ paperRefinedCellFinset R0 M_dir → paperRefinedCellIsLive R0 c →
      isBand1SubstCell (by omega : 0 < n) R0 M_dir l c →
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card ≠ 0 ∧
      (latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).Nonempty ∧
      ∃ (B_geom M_v M_t B_raw B_scale qSl_min A_max B3_rate U_open V_max lam E_drift p_site E_b3_sum : ℝ),
        0 < B_raw ∧ 0 ≤ B_scale ∧ 0 < qSl_min ∧ 0 ≤ B3_rate ∧ 0 ≤ U_open ∧ 0 < V_max ∧ 0 < lam ∧
        0 ≤ p_site ∧ 0 ≤ E_drift ∧ 0 ≤ E_b3_sum ∧
        (∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n R0 c →
          qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
        (R_F * (2 * (V_max + 2 * (B_raw / qSl_min + B_scale) * lam / 3)) ≤ lam ^ 2) ∧
        (B_geom + (Fintype.card (OtherDir l.dirIdx) : ℝ) + (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw) ∧
        (((latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ) ≤ A_max) ∧
        (((otherBand1LinesMeeting l.dirIdx (latticeLinePts l.dir l.toLatticeIntercept ∩
            paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v) ∧
        (let N := Nat.floor (certMass * (n : ℝ))
         let B_norm : ℝ := B_raw / qSl_min + B_scale
         let stepRate : ℝ :=
           (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
           (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
         (N : ℝ) * (B_norm * (2 * U_open * stepRate + B_scale)) ≤ V_max) ∧
        (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), j ≤ paperRefinedCellExitTick n R0 c →
          ∀ ω, j < prefixStop rStop ω →
            let hn : 0 < n := by omega
            let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
            let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
            let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
            st.aborted = false ∧
            (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
            (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
              w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ st.lineState l = 0 →
              (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
            (((st.openSet ∩ A).card : ℝ) *
              ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
            (((st.openSet ∩ A).card : ℝ) ≤
              U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
            (∀ σ' : OtherSig l.dirIdx,
              |1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
               1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c| *
                ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ B_scale) ∧
            (∀ u ∈ st.openSet ∩ A,
              band2DelProb spec j st u ≤ spec.hLowMax j ∧
              (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
              band3DelProb spec j st u ≤ B3_rate ∧
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {u} ≤ p_site ∧
              |band3DelProb spec j st u -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ E_b3_sum) ∧
            (∀ l' : PaperBand1LineIdx n R0, (st.lineState l').1 < 2 →
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') ≤
                spec.targetRate j l' ∧
              spec.targetRate j l' ≤ 1 ∧
              realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') < 1)) ∧
        (let hn : 0 < n := by omega
         let N := Nat.floor (certMass * (n : ℝ))
         let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
         let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
         let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
         let twoPowDm1 : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ)
         let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
         let L_rate : ℝ := certMaxStageRate
         let R1 : ℝ := certBand1RateConst / (n : ℝ)
         let H_low : ℝ := 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ))
         let P_sub : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
         let Δ_max : ℝ := (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
           (Real.log (n : ℝ) / (n : ℝ))
         let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
         let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
         0 < N ∧ Δ_max ≤ 1 ∧
         (N : ℝ) * (U_open *
           (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
             Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
           (4 * Δ_max * (D * R1)) * U_open +
           (twoPowDm1 + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) ≤ E_drift) ∧
        (∀ (k : ℕ), k < Nat.floor (certMass * (n : ℝ)) → k ≤ paperRefinedCellExitTick n R0 c →
          let N := Nat.floor (certMass * (n : ℝ))
          let p_bad : ℝ := 2 * Real.exp (-L_ch)
          let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
          let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
          let M_max : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ) * (lam + bias)
          let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
          let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          let β : ℝ := band1BetaTotStep M_dir n k l.dir b
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c * B_tot ≤
            certGloCoreRelTol *
              (((A.card : ℝ) / ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ)) *
                (concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c / β)))) :
    Band1LineSubstParamsValid (by omega : 0 < n) (R0 := R0) (M_dir := M_dir) (RB2 := RB2)
      C0 uMax eta1 rStop L_ch R_F := by
  intro l c hcMem hcLive hcSubst
  rcases hPerLC l c hcMem hcLive hcSubst with
    ⟨hCellNE, hANE, B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
     p_site, E_b3_sum, hBrawPos, hBsc0, hqSlPos, hB30, hU0, hVpos, hLamPos, hpSite0, hEDrift0, hEb30,
     hQSlLo, hRatio, hBrawGe, hACard, hMv, hVarBudget, hGoodState, hStepBudget, hBarrierAbsorb⟩
  refine ⟨hCellNE, B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
    hBrawPos, hBsc0, hqSlPos, hB30, hU0, hVpos, hLamPos, hQSlLo, hRatio, hBrawGe, hACard, hMv,
    hVarBudget, ?_, ?_, hBarrierAbsorb⟩
  · intro j hj hjEx ω hjStop
    rcases hGoodState j hj hjEx ω hjStop with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, fun u hu => ⟨(h7 u hu).1, (h7 u hu).2.1, (h7 u hu).2.2.1⟩, h8⟩
  · intro k hkN hkEx ω hkStop hkOpen hPos
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let twoPowDm1 : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ)
    let c_cap : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L_rate : ℝ := certMaxStageRate
    let R1 : ℝ := certBand1RateConst / (n : ℝ)
    let H_low : ℝ := 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ))
    let P_sub : ℝ := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))
    let Δ_max : ℝ := (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
      (Real.log (n : ℝ) / (n : ℝ))
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    let stepCap : ℝ :=
      U_open * (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
        Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * U_open +
      (twoPowDm1 + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)
    have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hStepBudget.1
    have hDeltaLe1 : Δ_max ≤ 1 := hStepBudget.2.1
    have hBudgetTot : (N : ℝ) * stepCap ≤ E_drift := hStepBudget.2.2
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcPos : 0 < c_cap := by dsimp only [c_cap]; unfold certEpsDir; norm_num
    have hLPos : 0 < L_rate := certMaxStageRate_pos
    have hR10 : 0 ≤ R1 := div_nonneg certBand1RateConst_pos.le hnPos.le
    have hLow0 : 0 ≤ H_low := by dsimp only [H_low]; positivity
    have hPSub0 : 0 ≤ P_sub := by dsimp only [P_sub]; unfold certAlphaDiscDerivMax; positivity
    have hDelta0 : 0 ≤ Δ_max := by dsimp only [Δ_max]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    have hEach : ∀ j ∈ Finset.range k,
        let rCO : OtherDir l.dirIdx → ℝ := fun d' => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1)
        let e := fun m τ' =>
          frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω -
            ((A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c τ')
        let M_m := fun m τ' => frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω
        (∑ σ' : OtherSig l.dirIdx,
          max (((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
            (metzlerOp rCO (e j) σ' - e j σ')) 0) ≤ stepCap := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjk hkN
      have hjEx : j ≤ paperRefinedCellExitTick n R0 c := le_trans hjk.le hkEx
      have hjStop : j < prefixStop rStop ω := lt_of_lt_of_le hjk hkStop
      have hjOpen : j < prefixStop (band1LineClosedRule (N := N) l) ω := lt_trans hjk hkOpen
      rcases hGoodState j hjN hjEx ω hjStop with ⟨hNotAb, hNonempty, _, _, hOpenLe, _, hUProps, hSlack⟩
      have hALive : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
          u ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j := fun u hu =>
        mem_concreteLivePts_of_le_exitTick hn R0 M_dir hcLive hjEx
          (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2
      have hCapNext : ∀ d' : PaperBand1DirIdx R0,
          band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤ 2 - c_cap := fun d' => by
        have hMono : band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤
            band1CumLoadStep M_dir n N d'.1 (c.band1Band d') := by
          unfold band1CumLoadStep band1CumLoadStepGen
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hjN))
            (fun i _ _ => (band1TildeLambdaGen_pos _ _ M_dir (certStageOfStep n i) d'.1 (c.band1Band d')).le)
        exact le_trans hMono
          (band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d' (c.band1Band d'))
      have hRateLeL : ∀ d' : PaperBand1DirIdx R0,
          band1TildeLambda M_dir (certStageOfStep n j) d'.1 (c.band1Band d') ≤ L_rate := fun d' =>
        band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d'.1 (c.band1Band d')
      have hRateAll : ∀ l' : PaperBand1LineIdx n R0,
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l' ≤ R1 := fun l' =>
        concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le l'
      have hHLowLe : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j ≤ H_low := by
        change concreteHLowMax C0 uMax eta1 n j ≤ H_low
        unfold concreteHLowMax; dsimp only [H_low]; exact le_of_eq (by ring)
      have hPSubAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j u ≤ P_sub := fun u _ =>
        concretePSub_le_const hn3 R0 M_dir RB2 hjN.le u
      have hΔLe := concreteAlphaTotGen_step_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) hjN.le c
      have hOne := frozenOtherOpen_oneStep_drift_le (N := N) hn3 R0 M_dir RB2 C0 uMax eta1 hjN
        hC0 huMax heta1 l c A Finset.inter_subset_left Finset.inter_subset_right hANE ω hPos hjOpen
        hNotAb hNonempty hALive (fun u hu => (hUProps u hu).1) (fun u hu => (hUProps u hu).2.1)
        hSlack hcPos hLPos hpSite0 hR10 hLow0 hB30 hPSub0 hDeltaLe1
        hCapNext hRateLeL (fun u hu => (hUProps u hu).2.2.2.1) hRateAll hHLowLe
        (fun u hu => (hUProps u hu).2.2.1) hPSubAll hΔLe (fun u hu => (hUProps u hu).2.2.2.2)
      -- Bound `max x 0 ≤ |x|`, `|st.openSet ∩ A| / qSl_next ≤ U_open`, and `|st.openSet ∩ A| / qSl_cur ≤ U_open`!
      have hMaxLeAbs : (∑ σ' : OtherSig l.dirIdx,
            max (((frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n (j + 1) c σ' -
                  frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω) -
                (frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c σ' -
                  frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω)) -
              (metzlerOp (fun d' : OtherDir l.dirIdx => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1))
                (fun τ' => frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c τ') σ' -
                (frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c σ'))) 0) ≤
          ∑ σ' : OtherSig l.dirIdx,
            |((frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n (j + 1) c σ' -
                  frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω) -
                (frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c σ' -
                  frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω)) -
              (metzlerOp (fun d' : OtherDir l.dirIdx => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1))
                (fun τ' => frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c τ') σ' -
                (frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                  (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n j c σ'))| :=
        Finset.sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      have hQNextPos : 0 < qSl_next := Real.exp_pos _
      have hQCurPos : 0 < qSl_cur := Real.exp_pos _
      have hDivNext : (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) / qSl_next ≤ U_open :=
        (div_le_iff₀ hQNextPos).mpr hOpenLe
      have hQNextLeCur : qSl_next ≤ qSl_cur := by
        dsimp only [qSl_next, qSl_cur]; unfold concreteQSlHatGen
        apply Real.exp_le_exp.mpr; apply neg_le_neg
        have hStepNN : 0 ≤ (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
            concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) := by
          have h1 := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c).1
          have h2 : 0 ≤ concreteHLowMax C0 uMax eta1 n j := by unfold concreteHLowMax; positivity
          have h3 : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c := by
            unfold concreteAlphaDiscDerivBarGen finsetMaxReal
            split_ifs with hNe
            · rcases hNe with ⟨v0, hv0⟩
              exact le_trans (concreteAlphaDiscDerivGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v0)
                (Finset.le_sup' (f := fun v => concreteAlphaDiscDerivGen _ _ _ _ hn R0 M_dir RB2 j v) hv0)
            · exact le_rfl
          have h4 : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
          linarith
        linarith
      have hDivCur : (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) / qSl_cur ≤ U_open :=
        le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQNextPos hQNextLeCur) hDivNext
      have hDetNN : 0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
        unfold detSiteDriftErrBudget; positivity
      have hFacNN : 0 ≤ E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
          Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
        unfold certAlphaDiscStepLip; positivity
      have hT1 : ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) / qSl_next) *
            (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
              Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤
          U_open * (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hDivNext hFacNN
      have hT2 : (4 * Δ_max * (D * R1)) *
            ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) / qSl_cur) ≤
          (4 * Δ_max * (D * R1)) * U_open :=
        mul_le_mul_of_nonneg_left hDivCur (by positivity)
      have hComb3 : twoPowDm1 * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) +
            2 * twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) =
          (twoPowDm1 + 2 * twoPowD) * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by ring
      dsimp only at hOne hMaxLeAbs ⊢
      dsimp only [stepCap]
      linarith only [hMaxLeAbs, hOne, hT1, hT2, hComb3]
    have hStepCapNN : 0 ≤ stepCap := by
      have hDetNN : 0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
        unfold detSiteDriftErrBudget; positivity
      have he1NN : 0 ≤ e1 := by dsimp only [e1]; positivity
      have hstNN : 0 ≤ stepB := by dsimp only [stepB]; positivity
      dsimp only [stepCap]; unfold certAlphaDiscStepLip; positivity
    calc _ ≤ ∑ _j ∈ Finset.range k, stepCap := Finset.sum_le_sum hEach
      _ = (k : ℝ) * stepCap := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * stepCap := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hStepCapNN
      _ ≤ E_drift := hBudgetTot

/-! ### 6. Weighted (`χ ≠ 1`) Signed Band-3 Cancellation & `hStepDriftHat` Discharge -/

private lemma band1SigProbStep_nonneg_local (M_dir n k : ℕ) {R0 : ℕ}
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    0 ≤ band1SigProbStep M_dir n k c σ := by
  unfold band1SigProbStep band1SigProbStepGen
  refine Finset.prod_nonneg fun d _ => ?_
  cases σ d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  · simp only [↓reduceIte]
    unfold band1Beta1StepGen beta1Of
    exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le

/-- **EXACT 6-TERM CHARACTER-WEIGHTED (`χ ≠ 1`) SIGNED BAND-3 DRIFT DECOMPOSITION (`egloBand3_char_drift_decomp`)**:
    Cancels the `O(1)` leading term `αAvg * (ln n / n) * Q̂_k^{(σ₃)}(B₃)` **IDENTICALLY** via
    `sum_egloSHat_eq_weightedBand3DelProb_sub_self` + `egloTSHat`, leaving ZERO `O(1)` leakage:
    1. `DSHat_err`: linearized character triple residual `egloSHat - egloTSHat` (`O(c_S / c_Q) = O(L^{-10})`),
    2. `self_err`: `w = v` self-hit (`O(1 / n)`),
    3. `whHat_err`: cumulative character-weighted density `egloWhRhoHat` (controlled by `E_{χ, s} ≤ Φ_s²`),
    4. `t2Hat_err`: coordinate-2 character-weighted migration `∑ ij, egloT2Hat * Q̂_tot` (controlled by `E_{χ, s} ≤ Φ_s²`),
    5. `quad_err`: quadratic `(ΔQ_k(c₂) / Q_k(c₂)) * |Q̂_3|` (`O(c_Q e^{1.2} |Q̂_3|)`),
    6. `area_err + alphaOsc_err`: cell area discrepancy `ε_area` and micro-cell `α'_disc` oscillation `osc_alpha`! -/
theorem egloBand3_char_drift_decomp
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : Fin (N + 1)) (_hkN : k.1 ≤ Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1)
      (pref (Fin.last k.1)))
    (hInvSt : StateInvariant k.1 (pref (Fin.last k.1)).toProcessState)
    (hNonempty : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k.1,
      ((pref (Fin.last k.1)).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c₂).card ≠ 0)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {ε_area osc_alpha : ℝ} (_hε0 : 0 ≤ ε_area) (_hOsc0 : 0 ≤ osc_alpha)
    (hAreaAcc : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0 →
      0 < polyArea R0 M_dir c₂ ∧
      |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area)
    (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hAlphaOsc : ∀ v v' : Fin n × Fin n,
      v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃ →
      v' ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃ →
      |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v -
       concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k.1 v'| ≤ osc_alpha) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := pref (Fin.last k.1)
    let S_v := stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃
    let N3 := ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
    let QHat3 := egloQHat hn R0 M_dir hm D₀ st B₃ σ₃ a isIm
    let q3 := band1SigProbStep M_dir n k.1 B₃.cell σ₃ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 B₃.cell
    let αAvg := if N3 = 0 then 0 else
      (1 / N3) * ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
    |∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
        (band3DelProb spec k.1 st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      (∑ c₂ ∈ spec.A_cur k.1,
        let p2 := spec.pCell k.1 c₂
        let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
        let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) +
        (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) +
        (p2 / N2) * (|DQC2| / Q2) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
              egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3|) +
      ε_area * αAvg * |QHat3| +
      (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
  intro hn spec st S_v N3 QHat3 q3 αAvg
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLogDivNN : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := by positivity
  have hwt : ∀ v, |egloCharWeight (n := n) D₀ a isIm v| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  -- Edge case: empty micro-cell `N3 = 0` (`S_v = ∅`, LHS = 0 ≤ RHS)!
  by_cases hB3Empty : (microSubCellPts hn R0 M_dir hm B₃).card = 0
  · have hEmpB : microSubCellPts hn R0 M_dir hm B₃ = ∅ := Finset.card_eq_zero.mp hB3Empty
    have hEmpS : S_v = ∅ := by dsimp only [S_v]; unfold stateLabeledOpenSet; rw [hEmpB, Finset.inter_empty]; simp
    have hQHat0 : QHat3 = 0 := by dsimp only [QHat3]; unfold egloQHat; change ∑ v ∈ S_v, _ = 0; rw [hEmpS, Finset.sum_empty]
    rw [hEmpS, Finset.sum_empty, abs_zero, hQHat0, abs_zero, mul_zero, add_zero, Finset.card_empty,
        Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_nonneg fun c₂ hc₂ => ?_
    have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
    have hq3NN : 0 ≤ q3 := by
      dsimp only [q3]
      exact mul_nonneg (band1SigProbStep_nonneg_local M_dir n k.1 B₃.cell σ₃) (Real.exp_pos _).le
    have hqHat2NN : 0 ≤ concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂ :=
      mul_nonneg (Finset.prod_nonneg fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le
    have hS1 : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS2 : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂ * q3 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) hqHat2NN) hq3NN
    have hS3 : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
          |∑ ij : Fin m × Fin m,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3 :=
      Finset.sum_nonneg fun c₁ _ => by
        have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 c₁
        positivity
    have hS4 : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁ / (n : ℝ)) *
          egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
      Finset.sum_nonneg fun c₁ _ => by
        have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k.1 c₁
        have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          unfold egloT3; dsimp only; split_ifs
          · exact le_rfl
          · exact div_nonneg (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) (Nat.cast_nonneg _)
        positivity
    positivity
  -- Main case: nonempty micro-cell (`N3 > 0`)!
  have hN3Pos : 0 < N3 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB3Empty)
  have hN3Ne : N3 ≠ 0 := hN3Pos.ne'
  let α : (Fin n × Fin n) → ℝ := fun v =>
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v * (Real.log (n : ℝ) / (n : ℝ))
  let u : PaperRefinedCell R0 → ℝ := unifiedStageCellVelGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1)
  let ρ : PaperRefinedCell R0 → ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n k.1
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset R0 M_dir := by
    intro c₂ hc₂
    change c₂ ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir (certStageOfStep n k.1) at hc₂
    unfold unifiedStageActiveCellsGen at hc₂
    by_cases h1 : (certStageOfStep n k.1).1 < 10000
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
    · simp only [h1, ↓reduceDIte] at hc₂; exact (Finset.mem_filter.mp hc₂).1
  -- Step 1: Split `∑ wt v * α v` into `αAvg * QHat3` + oscillation `≤ |S_v| * osc_alpha * (ln n / n)`!
  have hOscDiff : |∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)| ≤
      (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc |∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)|
        ≤ ∑ v ∈ S_v, |egloCharWeight D₀ a isIm v * (α v - αAvg)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ S_v, (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvB3 : v ∈ microSubCellPts hn R0 M_dir hm B₃ := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
          have hDiff : |α v - αAvg| ≤ osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hAvgEq : αAvg = (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, α v' := by
              dsimp only [αAvg]; exact ite_eq_right_iff.mpr fun h => absurd h hN3Ne
            rw [hAvgEq]
            have hRewrite : α v - (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, α v' =
                (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v - α v') := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              change α v - 1 / N3 * _ = 1 / N3 * (N3 * α v - _)
              field_simp [hN3Ne]
            rw [hRewrite, abs_mul, abs_of_pos (one_div_pos.mpr hN3Pos)]
            calc (1 / N3) * |∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, (α v - α v')|
                ≤ (1 / N3) * ∑ v' ∈ microSubCellPts hn R0 M_dir hm B₃, |α v - α v'| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hN3Pos).le
              _ ≤ (1 / N3) * ∑ _v' ∈ microSubCellPts hn R0 M_dir hm B₃,
                    (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v' hv' => ?_) (one_div_pos.mpr hN3Pos).le
                  have hSub : α v - α v' = (concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v -
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k.1 v') * (Real.log (n : ℝ) / (n : ℝ)) := by
                    dsimp only [α]; ring
                  rw [hSub, abs_mul, abs_of_nonneg hLogDivNN]
                  exact mul_le_mul_of_nonneg_right (hAlphaOsc v v' hvB3 hv') hLogDivNN
              _ = osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  change 1 / N3 * (N3 * _) = _
                  field_simp [hN3Ne]
          rw [abs_mul]
          calc |egloCharWeight D₀ a isIm v| * |α v - αAvg|
              ≤ 1 * (osc_alpha * (Real.log (n : ℝ) / (n : ℝ))) :=
                mul_le_mul (hwt v) hDiff (abs_nonneg _) zero_le_one
            _ = osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := one_mul _
      _ = (S_v.card : ℝ) * osc_alpha * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 2: Express `αAvg * QHat3` and compare with `R_ideal = ∑ c₂, (p2 / N2) * (∑ c₁, ρ1 * T3) * QHat3`!
  let R_ideal : ℝ := ∑ c₂ ∈ spec.A_cur k.1,
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    (spec.pCell k.1 c₂ / N2) *
      (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3
  have hAlphaAvgEq : αAvg =
      ∑ c₂ ∈ spec.A_cur k.1,
        (1 / ((n : ℝ) ^ 3)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3 := by
    have hPerV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        α v = (1 / ((n : ℝ) ^ 3)) *
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := fun v _ => by
      dsimp only [α]
      rw [concreteAlphaDiscDerivGen_mul_log_div_eq _ _ _ _ (by omega : 2 ≤ n) R0 M_dir RB2 k.1 v]
      congr 1
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
      rw [band3CollinearPairs_symm RB2 v]
    have hSumV : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, α v) =
        ∑ c₂ ∈ spec.A_cur k.1, (1 / ((n : ℝ) ^ 3)) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
      rw [Finset.sum_congr rfl hPerV, ← Finset.mul_sum, Finset.sum_comm]
      have hInnerSwap : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * (band3CollinearPairs RB2 v
              (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) =
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := fun c₂ _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => by rw [← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl hInnerSwap, Finset.mul_sum]
      symm
      refine Finset.sum_subset hActSub fun c₂ hcMem hcNot => ?_
      by_cases hC0 : (paperRefinedCellPts hn R0 M_dir c₂).card = 0
      · have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hC0
        have hB0 : ∀ c₁, egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = 0 := fun c₁ => by
          unfold egloBTrip; refine Finset.sum_eq_zero fun v _ => ?_
          unfold band3CollinearPairs; rw [hEmp, Finset.product_empty]; simp
        simp [hB0]
      · have hAreaPos : 0 < polyArea R0 M_dir c₂ := (hAreaAcc c₂ hcMem hC0).1
        have hU0 : u c₂ = 0 :=
          unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ R0 M_dir (certStageOfStep n k.1) hcMem hAreaPos hcNot
        simp [hU0]
    dsimp only [αAvg]
    rw [ite_eq_right_iff.mpr fun h => absurd h hN3Ne, hSumV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by ring
  have hAreaDiff : |R_ideal - αAvg * QHat3| ≤ ε_area * αAvg * |QHat3| := by
    have hFactor : R_ideal - αAvg * QHat3 =
        (∑ c₂ ∈ spec.A_cur k.1,
          let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
          ((spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) -
           (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3)) * QHat3 := by
      dsimp only [R_ideal]
      rw [hAlphaAvgEq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₂ _ => by ring
    rw [hFactor, abs_mul]
    have hInnerLe : |∑ c₂ ∈ spec.A_cur k.1,
          let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
          ((spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) -
           (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3)| ≤ ε_area * αAvg := by
      rw [hAlphaAvgEq, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₂ hc₂ => ?_)
      have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => by
        apply hNonempty c₂ hc₂
        have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
        change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card = 0
        rw [hEmp, Finset.inter_empty, Finset.card_empty]
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      have hAcc := hAreaAcc c₂ (hActSub hc₂) hC2Ne
      have hp2Eq : spec.pCell k.1 c₂ = u c₂ * polyArea R0 M_dir c₂ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n k.1) hc₂
      let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      let W : ℝ := (1 / ((n : ℝ) ^ 3)) *
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) / N3
      have hWNN : 0 ≤ W := by
        dsimp only [W]
        have huNN := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k.1) c₂
        have hSumNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
          Finset.sum_nonneg fun c₁ _ => by
            have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n k.1 c₁
            have hBNN := egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃
            positivity
        positivity
      have hTermEq : (spec.pCell k.1 c₂ / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) =
          (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2) * W := by
        have hSumT3 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) =
            (1 / ((n : ℝ) * N3)) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          unfold egloT3; rw [ite_eq_right_iff.mpr fun h => absurd h hN3Ne]; ring
        have hSumW : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              u c₂ * ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃) =
            u c₂ * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ρ c₁ * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => by ring
        rw [hp2Eq, hSumT3]; dsimp only [W]; rw [hSumW]
        field_simp [hnPos.ne', hN2Pos.ne', hN3Ne]
      change |(spec.pCell k.1 c₂ / N2) * _ - W| ≤ ε_area * W
      rw [hTermEq, show (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2) * W - W =
          (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N2 - 1) * W by ring,
          abs_mul, abs_of_nonneg hWNN]
      exact mul_le_mul_of_nonneg_right hAcc.2 hWNN
    calc _ ≤ (ε_area * αAvg) * |QHat3| := mul_le_mul_of_nonneg_right hInnerLe (abs_nonneg _)
      _ = ε_area * αAvg * |QHat3| := by ring
  -- Step 3: Exact cancellation per active cell `c₂` via `sum_egloSHat_eq_weightedBand3DelProb_sub_self` + `egloTSHat`!
  have hMainDiff : |(∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) - R_ideal| ≤
      ∑ c₂ ∈ spec.A_cur k.1,
        let p2 := spec.pCell k.1 c₂
        let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
        let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
        let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) +
        (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) +
        (p2 / N2) * (|DQC2| / Q2) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3| := by
    rw [sum_egloSHat_eq_weightedBand3DelProb_sub_self (k := k.1) hn R0 M_dir RB2 D₀ hR0RB2 hm C0 uMax eta1
          st hInv1 hInvSt hNonempty hCover B₃ σ₃ a isIm]
    dsimp only [R_ideal]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₂ hc₂ => ?_)
    have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
    have hQ2Ne : (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := hNonempty c₂ hc₂
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ2Ne)
    have hC2Ne : (paperRefinedCellPts hn R0 M_dir c₂).card ≠ 0 := fun h0 => by
      have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp h0
      exact hQ2Ne (by simp [hEmp])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    let p2 := spec.pCell k.1 c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let N2 := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c₂
    let DQC2 := ∑ ij : Fin m × Fin m, egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st ⟨c₂, ij.1, ij.2⟩
    have hSumQ2 : (∑ σ₂ : Band1StateSig R0, band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) = qHat2 := by
      rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod k.1 c₂]; rfl
    have hQ2Decomp : Q2 = N2 * qHat2 + DQC2 :=
      macroOpenCard_eq_qRef_add_sum_deltaQ hn R0 M_dir RB2 hm C0 uMax eta1 k.1 st c₂
    have hDQC2Eq : Q2 - N2 * qHat2 = DQC2 := by linarith
    have hqHat2NN : 0 ≤ qHat2 :=
      mul_nonneg (Finset.prod_nonneg fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le
    have hq3NN : 0 ≤ q3 :=
      mul_nonneg (band1SigProbStep_nonneg_local M_dir n k.1 B₃.cell σ₃) (Real.exp_pos _).le
    -- Bound the self-hit sum `|∑ wt * 1_self| ≤ |S_v ∩ cellPts c₂|`:
    let selfSumHat := ∑ v ∈ S_v, egloCharWeight D₀ a isIm v *
      if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0
    have hSelfHatLe : |selfSumHat| ≤ ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
      have hCardEq : ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) =
          ∑ v ∈ S_v, if v ∈ paperRefinedCellPts hn R0 M_dir c₂ then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card (by ext v; simp only [Finset.mem_inter, Finset.mem_filter])
      rw [hCardEq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
      split_ifs with h1 h2
      · rw [mul_one]; exact hwt v
      · exfalso; exact h2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
      · rw [mul_zero, abs_zero]; norm_num
      · rw [mul_zero, abs_zero]
    -- Compute `∑ σ₂, egloTSHat` explicitly!
    have hSumTSHat : ∀ c₁ : PaperRefinedCell R0,
        (∑ σ₂ : Band1StateSig R0, egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) =
        egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3 +
        (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2) +
        (ρ c₁ / (n : ℝ)) *
          ((∑ ij : Fin m × Fin m,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3) := by
      intro c₁
      unfold egloTSHat
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ σ₂ : Band1StateSig R0,
            egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm *
              (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2) * q3) =
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hSumQ2]
      have h2 : (∑ σ₂ : Band1StateSig R0,
            (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 *
              (band1SigProbStep M_dir n k.1 c₂ σ₂ * qSl2))) =
          (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hSumQ2]
      have h3 := sum_scale_double_comm (ρ c₁ / (n : ℝ)) q3
        (fun ij : Fin m × Fin m => egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
        (fun ij σ₂ => egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    -- Cancel the middle term `(p2 / Q2) * (ρ c₁ / n) * (T3 * QHat3 * qHat2)` against `(p2 / N2) * (ρ c₁ / n) * T3 * QHat3`!
    have hCancel :
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) -
        (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3) +
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) *
            ((∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)) -
        (p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 := by
      simp_rw [hSumTSHat, Finset.sum_add_distrib]
      have hMid : (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2)) -
          (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
          -((p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3) := by
        have hFactor1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * QHat3 * qHat2)) =
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * (QHat3 * qHat2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c₁ _ => by ring
        rw [hFactor1]
        have hAlg : (p2 / Q2) * (QHat3 * qHat2) - (p2 / N2) * QHat3 = -((p2 / N2) * (DQC2 / Q2) * QHat3) := by
          have hQ2NeR : Q2 ≠ 0 := hQ2Pos.ne'
          have hN2NeR : N2 ≠ 0 := hN2Pos.ne'
          rw [← hDQC2Eq]; field_simp [hQ2NeR, hN2NeR]; ring
        set S := ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃
        have hMulS := congrArg (S * ·) hAlg
        linarith only [hMulS]
      linarith only [hMid]
    -- Split `egloSHat = (egloSHat - egloTSHat) + egloTSHat` and apply triangle inequality!
    have hSplitS : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm) =
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
        (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    change |(p2 / Q2) * (selfSumHat + ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm) -
      (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3| ≤ _
    rw [hSplitS]
    have hRearr : (p2 / Q2) * (selfSumHat +
          ((∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
             egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
           ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) -
        (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3 =
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
        (p2 / Q2) * selfSumHat +
        ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
            egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm) -
         (p2 / N2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3) := by ring
    rw [hRearr, hCancel]
    have hB1 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm))| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          |egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
           egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      exact mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (div_nonneg hp2NN hQ2Pos.le)
    have hB2 : |(p2 / Q2) * selfSumHat| ≤ (p2 / Q2) * ((S_v ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      exact mul_le_mul_of_nonneg_left hSelfHatLe (div_nonneg hp2NN hQ2Pos.le)
    have hB3 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3)| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          |egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm| * qHat2 * q3) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun c₁ _ => ?_)) (div_nonneg hp2NN hQ2Pos.le)
      rw [abs_mul, abs_mul, abs_of_nonneg hqHat2NN, abs_of_nonneg hq3NN]
    have hB4 : |(p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
            egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3))| ≤
        (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) *
            |∑ ij : Fin m × Fin m,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hp2NN hQ2Pos.le)]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun c₁ _ => ?_)) (div_nonneg hp2NN hQ2Pos.le)
      have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k.1 c₁
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hρNN hnPos.le), abs_of_nonneg hq3NN, mul_assoc]
    have hB5 : |(p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3| =
        (p2 / N2) * (|DQC2| / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * |QHat3| := by
      have hSNN : 0 ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ :=
        Finset.sum_nonneg fun c₁ _ => by
          have hρNN := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k.1 c₁
          have hT3NN : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
            unfold egloT3; rw [ite_eq_right_iff.mpr fun h => absurd h hN3Ne]
            exact div_nonneg (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) hN3Pos.le
          positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hp2NN hN2Pos.le),
          abs_div, abs_of_pos hQ2Pos, abs_of_nonneg hSNN]
    have hTri1 := abs_add_le
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)) +
       (p2 / Q2) * selfSumHat)
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3) +
       (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)) -
       (p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3)
    have hTri2 := abs_add_le
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        (egloSHat hn R0 M_dir RB2 D₀ hm st c₁ c₂ B₃ σ₂ σ₃ a isIm -
         egloTSHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ σ₂ σ₃ a isIm)))
      ((p2 / Q2) * selfSumHat)
    have hTri3 := abs_sub
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3) +
       (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)))
      ((p2 / N2) * (DQC2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃) * QHat3)
    have hTri4 := abs_add_le
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        egloWhRhoHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k pref c₁ c₂ B₃ a isIm * qHat2 * q3))
      ((p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        (ρ c₁ / (n : ℝ)) * ((∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)) * q3)))
    linarith only [hTri1, hTri2, hTri3, hTri4, hB1, hB2, hB3, hB4, hB5]
  -- Step 4: Final triangle inequality combining `hMainDiff`, `hAreaDiff`, `hOscDiff`!
  have hFinalEq : (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (band3DelProb spec k.1 st v - α v)) =
      ((∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) - R_ideal) +
      (R_ideal - αAvg * QHat3) -
      (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)) := by
    have hQ : αAvg * QHat3 = ∑ v ∈ S_v, egloCharWeight D₀ a isIm v * αAvg := by
      dsimp only [QHat3]; unfold egloQHat; change αAvg * ∑ v ∈ S_v, _ = _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have hR : ((∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) - R_ideal) +
          (R_ideal - ∑ v ∈ S_v, egloCharWeight D₀ a isIm v * αAvg) -
          (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)) =
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) -
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * αAvg) -
        (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg)) := by ring
    rw [hQ, hR, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  change |∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (band3DelProb spec k.1 st v - α v)| ≤ _
  rw [hFinalEq]
  have hT1 := abs_sub
    (((∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) - R_ideal) +
     (R_ideal - αAvg * QHat3))
    (∑ v ∈ S_v, egloCharWeight D₀ a isIm v * (α v - αAvg))
  have hT2 := abs_add_le
    ((∑ v ∈ S_v, egloCharWeight D₀ a isIm v * band3DelProb spec k.1 st v) - R_ideal)
    (R_ideal - αAvg * QHat3)
  linarith only [hT1, hT2, hMainDiff, hAreaDiff, hOscDiff]

private lemma exp_sub_one_le_two_mul_local {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ 2 * x := by
  have hGe : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hLe : Real.exp x ≤ 1 + 2 * x := by
    have hB := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hB
    rw [abs_of_nonneg hx0] at hB
    have hUpper := (abs_le.mp hB).2
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_exp_neg_sub_abs_le_local {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 - Real.exp (-x)) - x| ≤ x ^ 2 := by
  have hNegLe : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hB := Real.exp_bound (x := -x) (n := 2) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hB
  rw [abs_neg, abs_of_nonneg hx0] at hB
  have hUpper := (abs_le.mp hB).2
  rw [abs_le]
  constructor <;> nlinarith

private lemma condExp_le_of_fiber_pos_local {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ)
    (f g : Ω → ℝ) (ω : Ω)
    (hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' → f ω' ≤ g ω') :
    μ.condExp ℱ k f ω ≤ μ.condExp ℱ k g ω := by
  by_cases hFib : μ.fiberProb ℱ k ω = 0
  · unfold FinProbSpace.condExp; simp only [hFib, ↓reduceIte, le_rfl]
  · unfold FinProbSpace.condExp; simp only [hFib, ↓reduceIte]
    have hFibPos : 0 < μ.fiberProb ℱ k ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
        (Ne.symm hFib)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · simp only [hH, ↓reduceIte]
      by_cases hPos : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hPt ω' hH hPos) hPos.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω')
        simp [h0]
    · simp only [hH, ↓reduceIte, le_rfl]

private lemma condExp_finset_sum_rs {Ω : Type*} [Fintype Ω] {β : Type*}
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ)
    (S : Finset β) (F : β → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ b ∈ S, F b ω') ω = ∑ b ∈ S, μ.condExp ℱ k (F b) ω := by
  induction S using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | insert a s ha ih =>
    have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') = fun ω' => F a ω' + ∑ b ∈ s, F b ω' :=
      funext fun ω' => Finset.sum_insert ha
    rw [hEq, μ.condExp_add ℱ k, ih, Finset.sum_insert ha]

/-- **EXACT WEIGHTED (`|wt u| ≤ 1`) ONE-STEP SIGNED `2^D`-STATE DRIFT BOUND**:
    Proves the exact weighted analogue of `fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed`,
    keeping `∑_{v ∈ V_k^{(σ)}(A)} wt(v) * (band3DelProb - α'_disc * ln n / n)` inside ONE absolute
    value so that `egloBand3_char_drift_decomp` cancels `αAvg * egloQHat` identically!
    Uses the singleton trick `A := {v}` on `fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed`
    for entry terms, avoiding any duplication of entry combinatorics! -/
theorem fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ u, |wt u| ≤ 1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let drift : ℝ :=
      (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0) -
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
          weightedStateOpenCount wt st A σ
    let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
    let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
        (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
        bumpLineState (st.lineState (band1LineOfPtDir d v))
    let pairErr : (Fin n × Fin n) → ℝ := fun v =>
      (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
          μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
      (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
          μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
    |μ.condExp ℱ k
        (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                   weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω - drift| ≤
      |∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
      (∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec k st v +
         (spec.hLowMax k + spec.pSub k v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
         pairErr v)) +
      (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) := by
  intro spec μ ℱ st rC barAlphaRate drift died hit pairErr
  have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v') :=
    fun _ _ _ h => h.2.2.2.1
  have hPSubNN : ∀ v ∈ st.openSet ∩ A, 0 ≤ spec.pSub k v := fun v _ =>
    concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v
  have hFiberPath : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
      ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st ∧
      FullBand1Invariant spec st ∧
      FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
      (∀ l, (st.lineState l).1 ≤ ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l).1) ∧
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ st.openSet := by
    intro ω' hH hPos
    have hAtK : ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st :=
      agree_of_pathFiltration_eq hk.le hH ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ le_rfl
    have hInvK : FullBand1Invariant spec st := by
      rw [← hAtK]; exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos k hk.le
    have hInvNext : FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) :=
      fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos (k + 1) hk
    have hStepPos : 0 < fullThreeBandTrans spec k st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
      rw [← hAtK]
      have hProdPos : 0 < (if ω' 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) *
          ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
      by_contra hLe
      have h0 : fullThreeBandTrans spec k (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩)
          (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
        le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
      have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
      rw [hProd0, mul_zero] at hProdPos; exact lt_irrefl 0 hProdPos
    exact ⟨hAtK, hInvK, hInvNext,
      fullThreeBandTrans_lineState_mono spec k st _ hStepPos,
      fullThreeBandTrans_openSet_subset spec k st _ hStepPos⟩
  have hInvSt : FullBand1Invariant spec st := by
    have hPosFib : 0 < μ.fiberProb ℱ k ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
        (Ne.symm hFiber)
    obtain ⟨ω', _, hTermPos⟩ : ∃ ω' ∈ (Finset.univ : Finset _),
        0 < (if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0) := by
      by_contra hAll; push Not at hAll
      exact not_lt_of_ge ((Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero) hPosFib
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · simp only [hH, ↓reduceIte] at hTermPos; exact (hFiberPath ω' hH hTermPos).2.1
    · simp only [hH, ↓reduceIte] at hTermPos; exact (lt_irrefl 0 hTermPos).elim
  let enter : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  let leave : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  have hPairErrNN : ∀ v, 0 ≤ pairErr v := fun v =>
    add_nonneg
      (Finset.sum_nonneg fun d _ => μ.condExp_nonneg ℱ k (fun _ => by split_ifs <;> norm_num) ω)
      (Finset.sum_nonneg fun d₁ _ => Finset.sum_nonneg fun d₂ _ =>
        μ.condExp_nonneg ℱ k (fun _ => by split_ifs <;> norm_num) ω)
  -- Step 1: Exact weighted enter-minus-leave decomposition!
  have hDecomp : μ.condExp ℱ k
      (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                 weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
      (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω) := by
    have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
        weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ =
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
        (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtK, _, _, _, hSubOpen⟩
      rw [hAtK]
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      have hNextSub : stateLabeledOpenSet next A σ ⊆ st.openSet ∩ A := fun v hv =>
        Finset.mem_inter.mpr ⟨hSubOpen (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
          (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2⟩
      have hNextSum : weightedStateOpenCount wt next A σ = ∑ v ∈ st.openSet ∩ A, wt v * enter v ω' := by
        unfold weightedStateOpenCount; dsimp only [enter]
        have hEach : ∀ v ∈ st.openSet ∩ A,
            wt v * (if v ∈ stateLabeledOpenSet next A σ then (1 : ℝ) else 0) =
            if v ∈ stateLabeledOpenSet next A σ then wt v else 0 := fun v _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hEach, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hNextSub h, h⟩, fun h => h.2⟩)
          fun _ _ => rfl
      have hSplit := (Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A)
        (fun v => siteStateSig st v = σ) (fun v => wt v * enter v ω')).symm
      have hStayLeave : (∑ v ∈ stateLabeledOpenSet st A σ, wt v * enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') = weightedStateOpenCount wt st A σ := by
        rw [← Finset.sum_add_distrib]
        unfold weightedStateOpenCount
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [enter, leave]
        by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ <;> simp [hM]
      rw [hNextSum, hSplit]
      change ((∑ v ∈ stateLabeledOpenSet st A σ, wt v * enter v ω') +
          ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
          weightedStateOpenCount wt st A σ = _
      linarith
    have hEqCE : μ.condExp ℱ k
        (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                   weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω =
        μ.condExp ℱ k
          (fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
                     (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω')) ω := by
      exact le_antisymm
        (condExp_le_of_fiber_pos_local μ ℱ k _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
        (condExp_le_of_fiber_pos_local μ ℱ k _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
    rw [hEqCE]
    have hSub : (fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
            (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω')) =
        fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') +
          (-1 : ℝ) * (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') := funext fun _ => by ring
    rw [hSub, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k,
        condExp_finset_sum_rs μ ℱ k, condExp_finset_sum_rs μ ℱ k]
    have hC1 : (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          μ.condExp ℱ k (fun ω' => wt v * enter v ω') ω) =
        ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω :=
      Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (wt v) (enter v) ω
    have hC2 : (∑ v ∈ stateLabeledOpenSet st A σ,
          μ.condExp ℱ k (fun ω' => wt v * leave v ω') ω) =
        ∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω :=
      Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (wt v) (leave v) ω
    rw [hC1, hC2]; ring
  -- Step 2: Entry per-site bound in 15 lines via the singleton trick `A := {v}` on `stateLabeled_drift_bounds_signed`!
  have hEnterBound : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
      |μ.condExp ℱ k (enter v) ω -
          (∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤
        pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigNe : siteStateSig st v ≠ σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    have hSubSing : ({v} : Finset (Fin n × Fin n)) ⊆ paperRefinedCellPts hn R0 M_dir c := by
      intro u hu; rw [Finset.mem_singleton.mp hu]; exact hASub hvA
    have hInterSing : st.openSet ∩ {v} = {v} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hvSt, h⟩⟩
    have hSing := fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed hn R0 M_dir RB2 C0 uMax eta1 hk
      c {v} σ hSubSing ω hFiber hNotAb hNonempty
      (fun u hu => by
        have hEq : u = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2
        rw [hEq]; exact hALive v hvInter)
      (fun u hu => by
        have hEq : u = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2
        rw [hEq]; exact hB2Le v hvInter)
      (fun u hu => by
        have hEq : u = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2
        rw [hEq]; exact hThinLe1 v hvInter)
      hSlackAll
    dsimp only at hSing
    have hEmpSt : stateLabeledOpenSet st {v} σ = ∅ := by
      ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hSigNe
    have hDriftSing :
        (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * ((stateLabeledOpenSet st {v} (Function.update σ d false)).card : ℝ) else 0) -
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
            ((stateLabeledOpenSet st {v} σ).card : ℝ) =
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0 := by
      rw [hEmpSt, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      cases hσd : σ d
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      · by_cases hUpd : siteStateSig st v = Function.update σ d false
        · have hSet : stateLabeledOpenSet st {v} (Function.update σ d false) = {v} := by
            ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hUpd⟩⟩
          simp only [hUpd, and_self, ↓reduceIte, hSet, Finset.card_singleton, Nat.cast_one, mul_one]
        · have hSet : stateLabeledOpenSet st {v} (Function.update σ d false) = ∅ := by
            ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact hUpd
          simp only [hUpd, and_false, ↓reduceIte, hSet, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hErrSing : stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c {v} σ ω = pairErr v := by
      unfold stateLabeledDriftErrSigned
      dsimp only
      rw [hEmpSt, Finset.sum_empty, abs_zero, Finset.sum_empty, add_zero, zero_add, hInterSing, Finset.sum_singleton]
      exact ite_eq_left_iff.mpr fun h => absurd hSigNe h
    have hCESing : μ.condExp ℱ k
        (fun ω' => ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ).card : ℝ) -
                   ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) {v} σ).card : ℝ)) ω =
        μ.condExp ℱ k (enter v) ω := by
      refine le_antisymm
        (condExp_le_of_fiber_pos_local μ ℱ k _ _ ω fun ω' hH hP => ?_)
        (condExp_le_of_fiber_pos_local μ ℱ k _ _ ω fun ω' hH hP => ?_)
      · have hAtK := (hFiberPath ω' hH hP).1
        rw [hAtK, hEmpSt, Finset.card_empty, Nat.cast_zero, sub_zero]
        dsimp only [enter]
        by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · have hS1 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = {v} := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp hM).1).1, h⟩,
              h ▸ (Finset.mem_filter.mp hM).2⟩⟩
          simp only [hM, ↓reduceIte, hS1, Finset.card_singleton, Nat.cast_one, le_rfl]
        · have hS0 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = ∅ := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨huO, rfl⟩ hSig; exact hM (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, hvA⟩, hSig⟩)
          simp only [hM, ↓reduceIte, hS0, Finset.card_empty, Nat.cast_zero, le_rfl]
      · have hAtK := (hFiberPath ω' hH hP).1
        rw [hAtK, hEmpSt, Finset.card_empty, Nat.cast_zero, sub_zero]
        dsimp only [enter]
        by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · have hS1 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = {v} := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp hM).1).1, h⟩,
              h ▸ (Finset.mem_filter.mp hM).2⟩⟩
          simp only [hM, ↓reduceIte, hS1, Finset.card_singleton, Nat.cast_one, le_rfl]
        · have hS0 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = ∅ := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨huO, rfl⟩ hSig; exact hM (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, hvA⟩, hSig⟩)
          simp only [hM, ↓reduceIte, hS0, Finset.card_empty, Nat.cast_zero, le_rfl]
    change |μ.condExp ℱ k _ ω - _| ≤ stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c {v} σ ω at hSing
    rw [hCESing, hDriftSing, hErrSing] at hSing
    exact hSing
  -- Step 3: Per-site leave bound for `v ∈ stateLabeledOpenSet st A σ` (preserving exact Band-3 residual)!
  have hHitProb : ∀ v ∈ st.openSet ∩ A, ∀ d : PaperBand1DirIdx R0,
      μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω = rC d := by
    intro v hv d
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv).2
    have hlOpen : (st.lineState (band1LineOfPtDir d v)).1 < 2 := by
      have hvL : v ∈ spec.linePts (band1LineOfPtDir d v) := mem_latticeLinePts_band1LineOfPtDir d v
      have hNe2 : st.lineState (band1LineOfPtDir d v) ≠ 2 := fun h2 =>
        Finset.disjoint_left.mp (hInvSt.1 _ h2) hvSt hvL
      have hLt3 := (st.lineState (band1LineOfPtDir d v)).2
      have hValNe2 : (st.lineState (band1LineOfPtDir d v)).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
      omega
    have hSl := hSlackAll (band1LineOfPtDir d v) hlOpen
    have hEqT := fullThreeBandKernel_oneStep_lineBump_eq_target spec hk (band1LineOfPtDir d v)
      ω hFiber hNotAb hNonempty hlOpen hSl.1 hSl.2.1 hSl.2.2
    rw [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvCell d] at hEqT
    exact hEqT
  have hLeaveBound : ∀ v ∈ stateLabeledOpenSet st A σ,
      |μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        step3OverlapErr spec k st v +
        (spec.hLowMax k + spec.pSub k v) *
          ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
        pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigEq : siteStateSig st v = σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub hvA
    have hPSubEq : spec.pSub k v = barAlphaRate -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hCellOf : paperRefinedCellOfPt hn R0 M_dir v = c :=
        (Finset.mem_filter.mp hvCell).2
      change concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v = _
      unfold concretePSubGen; rw [hCellOf]
      dsimp only [barAlphaRate]; ring
    have hSlackV : ∀ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate k l ∧ spec.targetRate k l ≤ 1 ∧
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 :=
      fun l hl => hSlackAll l (by rw [(Finset.mem_filter.mp hl).2.1]; decide)
    have hDiedHi := fullThreeBandKernel_oneStep_siteDel_upper_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    have hDiedLo := fullThreeBandKernel_oneStep_siteDel_lower_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    set S0 : Finset (PaperBand1DirIdx R0) := Finset.univ.filter (fun d => σ d = false)
    have hLeaveIff : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        (v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ ↔
          died v ω' ∨ ∃ d ∈ S0, hit v d ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      by_cases hNextOpen : v ∈ next.openSet
      · have hNotDied : ¬ died v ω' := fun h => h hNextOpen
        have hChar := fun d => siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
          hInvSt hInvNext hMono hvSt hNextOpen d
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, hvA,
          true_and, hNotDied, false_or]
        constructor
        · intro hNe
          have hEx : ∃ d : PaperBand1DirIdx R0, siteStateSig next v d ≠ σ d := by
            by_contra hAll; push Not at hAll; exact hNe (funext hAll)
          rcases hEx with ⟨d, hdNe⟩
          cases hSd : σ d
          · have hNextT : siteStateSig next v d = true := by
              cases hN : siteStateSig next v d
              · exact (hdNe (by rw [hN, hSd])).elim
              · rfl
            exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hSd⟩, ((hChar d).2.2 (by rw [hSigEq, hSd])).mp hNextT⟩
          · exact (hdNe (by rw [(hChar d).2.1 (by rw [hSigEq, hSd]), hSd])).elim
        · rintro ⟨d, hdS0, hHit⟩ hEq
          have hSd : σ d = false := (Finset.mem_filter.mp hdS0).2
          have hNextT := ((hChar d).2.2 (by rw [hSigEq, hSd])).mpr hHit
          have := congrFun hEq d; rw [hNextT, hSd] at this; cases this
      · have hDied : died v ω' := hNextOpen
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, false_and,
          not_false_eq_true, hDied, true_or]
    have hLeaveHi : μ.condExp ℱ k (leave v) ω ≤
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        ∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω := by
      have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
          leave v ω' ≤ (if died v ω' then (1 : ℝ) else 0) +
            ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 := by
        intro ω' hH hPos; dsimp only [leave]
        by_cases hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
          rcases (hLeaveIff ω' hH hPos).mp hL with hD | ⟨d, hdS0, hHit⟩
          · have hSNN : 0 ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            rw [ite_eq_left_iff.mpr fun h => absurd hD h]; linarith
          · have hDNN : (0 : ℝ) ≤ if died v ω' then 1 else 0 := by split_ifs <;> norm_num
            have h1 : (1 : ℝ) ≤ ∑ d' ∈ S0, if hit v d' ω' then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = if hit v d ω' then 1 else 0 := (ite_eq_left_iff.mpr fun h => absurd hHit h).symm
                _ ≤ _ := Finset.single_le_sum (f := fun d' => if hit v d' ω' then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hdS0
            linarith
        · rw [ite_eq_right_iff.mpr fun h => absurd h hL]
          have h1 : (0 : ℝ) ≤ if died v ω' then 1 else 0 := by split_ifs <;> norm_num
          have h2 : 0 ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
      calc μ.condExp ℱ k (leave v) ω
          ≤ μ.condExp ℱ k (fun ω' => (if died v ω' then (1 : ℝ) else 0) +
              ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) ω :=
            condExp_le_of_fiber_pos_local μ ℱ k _ _ ω hPt
        _ = _ := by rw [μ.condExp_add ℱ k, condExp_finset_sum_rs μ ℱ k]
    have hLeaveLo :
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) - pairErr v ≤
        μ.condExp ℱ k (leave v) ω := by
      have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
          (if died v ω' then (1 : ℝ) else 0) +
          (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) -
          (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) -
          (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ≤ leave v ω' := by
        intro ω' hH hPos; dsimp only [leave]
        set T := S0.filter (fun d => hit v d ω')
        have hTCard : (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) = (T.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hPairGe : (T.card : ℝ) * ((T.card : ℝ) - 1) ≤
            ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
          have hSub : ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ) ≤
              ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
            calc ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ)
                = ∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
                    (ite_eq_left_iff.mpr fun h => absurd ⟨(Finset.mem_filter.mp hd₁).2,
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd₂)).2⟩ h).symm
              _ ≤ ∑ d₁ ∈ T, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
                    (fun d₂ hd₂ => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd₂, Finset.mem_univ d₂⟩)
                    (fun _ _ _ => by split_ifs <;> norm_num)
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
                    (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          have hT2 : (∑ d₁ ∈ T, ∑ d₂ ∈ T.erase d₁, (1 : ℝ)) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
            by_cases hNe : T.Nonempty
            · have hIn : ∀ d₁ ∈ T, (∑ d₂ ∈ T.erase d₁, (1 : ℝ)) = (T.card : ℝ) - 1 := fun d₁ hd₁ => by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hd₁,
                    Nat.cast_sub (Finset.card_pos.mpr ⟨d₁, hd₁⟩), Nat.cast_one]
              rw [Finset.sum_congr rfl hIn, Finset.sum_const, nsmul_eq_mul]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hNe]; simp
          linarith
        have hDHGe : (if died v ω' then (T.card : ℝ) else 0) ≤
            ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
              if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 := by
          have hTSub0 : T ⊆ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false) :=
            fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ d, by rw [hSigEq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2⟩
          by_cases hD : died v ω'
          · rw [ite_eq_left_iff.mpr fun h => absurd hD h]
            calc (T.card : ℝ) = ∑ d ∈ T, (1 : ℝ) := by simp
              _ = ∑ d ∈ T, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun d hd => (ite_eq_left_iff.mpr fun h => absurd ⟨hD, (Finset.mem_filter.mp hd).2⟩ h).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTSub0 (fun _ _ _ => by split_ifs <;> norm_num)
          · rw [ite_eq_right_iff.mpr fun h => absurd h hD]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        rw [hTCard]
        by_cases hD : died v ω'
        · have hL := (hLeaveIff ω' hH hPos).mpr (Or.inl hD)
          rw [ite_eq_left_iff.mpr fun h => absurd hD h] at hDHGe ⊢
          rw [ite_eq_left_iff.mpr fun h => absurd hL h]
          have hPNN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
              if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_right_iff.mpr fun h => absurd h hD] at hDHGe ⊢
          by_cases hNe : T.Nonempty
          · rcases hNe with ⟨d₀, hd₀⟩
            have hL := (hLeaveIff ω' hH hPos).mpr (Or.inr ⟨d₀, (Finset.mem_filter.mp hd₀).1, (Finset.mem_filter.mp hd₀).2⟩)
            rw [ite_eq_left_iff.mpr fun h => absurd hL h]
            have hTsq : (T.card : ℝ) - (T.card : ℝ) * ((T.card : ℝ) - 1) ≤ 1 := by
              nlinarith only [sq_nonneg ((T.card : ℝ) - 1)]
            linarith only [hTsq, hPairGe, hDHGe]
          · have hCard0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNe)
            rw [hCard0, Nat.cast_zero]
            have hLNN : (0 : ℝ) ≤ if v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then 1 else 0 := by
              split_ifs <;> norm_num
            have hPNN : 0 ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith only [hLNN, hPNN, hDHGe]
      have hSubLin : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
          μ.condExp ℱ k (fun ω' => f ω' - g ω') ω = μ.condExp ℱ k f ω - μ.condExp ℱ k g ω := fun f g => by
        have hEq : (fun ω' => f ω' - g ω') = (fun ω' => f ω' + (-1 : ℝ) * g ω') := funext fun _ => by ring
        rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring
      have hCE := condExp_le_of_fiber_pos_local μ ℱ k _ _ ω hPt
      rw [hSubLin, hSubLin, μ.condExp_add ℱ k, condExp_finset_sum_rs μ ℱ k,
          condExp_finset_sum_rs μ ℱ k, condExp_finset_sum_rs μ ℱ k] at hCE
      have hInner : (∑ d₁ : PaperBand1DirIdx R0,
            μ.condExp ℱ k (fun ω' => ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω) =
          ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
            μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω :=
        Finset.sum_congr rfl fun d₁ _ => condExp_finset_sum_rs μ ℱ k _ _ ω
      rw [hInner] at hCE; dsimp only [pairErr]; linarith
    have hMerge : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) +
        (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
        ∑ d : PaperBand1DirIdx R0, rC d := by
      rw [sum_band1CloseSet_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k st c hvCell, hSigEq,
          Finset.sum_congr rfl fun d _ => hHitProb v hvInter d, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by cases hSd : σ d <;> simp [rC]
    have hStep3ErrNN : 0 ≤ step3OverlapErr spec k st v := by
      unfold step3OverlapErr
      have hHitNN : ∀ S : Finset (Fin n × Fin n),
          0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') S :=
        fun S => (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
          (fun c' => st.openSet ∩ spec.cellPts c') S (spec.hp0 k) (spec.hpSum k).le).1
      have hB2NN : 0 ≤ band2DelProb spec k st v := hHitNN _
      have hB3NN : 0 ≤ band3DelProb spec k st v := hHitNN _
      have hRNN : ∀ l, 0 ≤ spec.targetRate k l := fun l => (concreteTargetRateGen_pos _ _ _ hn k l).le
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => hHitNN _)
        (mul_nonneg (add_nonneg hB2NN hB3NN) (Finset.sum_nonneg fun l _ => hRNN l)))
        (Finset.sum_nonneg fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
          add_nonneg (hHitNN _)
            (by have := hRNN l₁; have := hRNN l₂; positivity))
    have hProdErrNN : 0 ≤ (spec.hLowMax k + spec.pSub k v) *
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) := by
      have hHitNN : ∀ S : Finset (Fin n × Fin n),
          0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') S :=
        fun S => (realHitProb_bounds (spec.A_cur k) (spec.pCell k)
          (fun c' => st.openSet ∩ spec.cellPts c') S (spec.hp0 k) (spec.hpSum k).le).1
      have hB2NN : 0 ≤ band2DelProb spec k st v := hHitNN _
      have hHNN : 0 ≤ spec.hLowMax k := le_trans hB2NN (hB2Le v hvInter)
      have hB3NN : 0 ≤ band3DelProb spec k st v := hHitNN _
      have hS1NN : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l :=
        Finset.sum_nonneg fun l _ => (concreteTargetRateGen_pos _ _ _ hn k l).le
      exact mul_nonneg (add_nonneg hHNN (hPSubNN v hvInter)) (by linarith)
    rw [abs_le]
    constructor <;> linarith [hPairErrNN v]
  -- Step 4: Assemble weighted enter + leave bounds using `|wt v| ≤ 1`!
  have hInflowEq :
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) =
      ∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0 := by
    have hMulIn : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) =
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d * wt v else 0 := fun v _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hMulIn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases hσd : σ d
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [true_and, ↓reduceIte]
      have hNeUpd : Function.update σ d false ≠ σ := fun h => by have := congrFun h d; simp [hσd] at this
      have hFilt : ((st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ)).filter
            (fun v => siteStateSig st v = Function.update σ d false) =
          stateLabeledOpenSet st A (Function.update σ d false) := by
        ext v; simp only [Finset.mem_filter, stateLabeledOpenSet]
        exact ⟨fun ⟨⟨hv, _⟩, hEq⟩ => ⟨hv, hEq⟩, fun ⟨hv, hEq⟩ => ⟨⟨hv, hEq ▸ hNeUpd⟩, hEq⟩⟩
      rw [← Finset.sum_filter, hFilt, ← Finset.mul_sum]; rfl
  have hOutflowEq :
      (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)) =
      ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
        weightedStateOpenCount wt st A σ := by
    unfold weightedStateOpenCount; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hDecomp]; dsimp only [drift]; rw [← hInflowEq, ← hOutflowEq]
  have hDiffEq :
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
       (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω)) -
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) -
       (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)) -
      (∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) := by
    have hE1 : (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * (μ.condExp ℱ k (enter v) ω -
            ∑ d : PaperBand1DirIdx R0,
              if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)) =
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hE2 : (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) =
        (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω) -
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hE1, hE2]
  rw [hDiffEq]
  have hSumEnter :
      |∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤
      ∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0 := by
    calc _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
              |wt v * (μ.condExp ℱ k (enter v) ω -
                ∑ d : PaperBand1DirIdx R0,
                  if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), pairErr v := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul]
            calc |wt v| * _ ≤ 1 * pairErr v := mul_le_mul (hwt v) (hEnterBound v hv) (abs_nonneg _) zero_le_one
              _ = pairErr v := one_mul _
      _ = _ := by rw [Finset.sum_filter]
  have hSumLeave :
      |∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))| ≤
      |∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
      ∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec k st v +
         (spec.hLowMax k + spec.pSub k v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
         pairErr v) := by
    have hSplitL :
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) =
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))) +
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hSplitL]
    calc _ ≤ |∑ v ∈ stateLabeledOpenSet st A σ,
                wt v * (band3DelProb spec k st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| +
              ∑ v ∈ stateLabeledOpenSet st A σ,
                |wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
                  (band3DelProb spec k st v -
                    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))| :=
            le_trans (abs_add_le _ _) (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun v hv => by
            rw [abs_mul]
            calc |wt v| * _ ≤ 1 * _ := mul_le_mul (hwt v) (hLeaveBound v hv) (abs_nonneg _) zero_le_one
              _ = _ := one_mul _)
  have hTri := abs_sub
    (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
      wt v * (μ.condExp ℱ k (enter v) ω -
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0))
    (∑ v ∈ stateLabeledOpenSet st A σ,
      wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)))
  linarith only [hTri, hSumEnter, hSumLeave]

/-- Polymorphic `L¹` bound for the Metzler generator `∑ σ, |metzlerOp r w σ - w σ| ≤ 2 (∑ d, r d) (∑ σ, |w σ|)`. -/
private lemma sum_abs_metzlerOp_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (w : (ι → Bool) → ℝ) (hr0 : ∀ d, 0 ≤ r d) :
    (∑ σ : ι → Bool, |metzlerOp r w σ - w σ|) ≤
      2 * (∑ d : ι, r d) * (∑ σ : ι → Bool, |w σ|) := by
  have hPerM : ∀ σ : ι → Bool,
      |metzlerOp r w σ - w σ| ≤
        (∑ d : ι, r d) * |w σ| +
        ∑ d : ι, if σ d = true then r d * |w (Function.update σ d false)| else 0 := by
    intro σ
    have hUnf : metzlerOp r w σ - w σ =
        (-(∑ d : ι, r d) * w σ) +
        ∑ d : ι, if σ d = true then r d * w (Function.update σ d false) else 0 := by
      unfold metzlerOp; ring
    rw [hUnf]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun d _ => hr0 d)]
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hr0 d)]
      · rw [abs_zero]
  have hFlip : (∑ σ : ι → Bool, ∑ d : ι,
        if σ d = true then r d * |w (Function.update σ d false)| else 0) ≤
      (∑ d : ι, r d) * ∑ τ : ι → Bool, |w τ| := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ => ?_
    have hEach : (∑ σ : ι → Bool, if σ d = true then r d * |w (Function.update σ d false)| else 0) ≤
        ∑ τ : ι → Bool, r d * |w τ| := by
      let S_t : Finset (ι → Bool) := Finset.univ.filter (fun σ : ι → Bool => σ d = true)
      have hInj : Set.InjOn (fun σ : ι → Bool => Function.update σ d false) (S_t : Set (ι → Bool)) := by
        intro σ₁ h₁ σ₂ h₂ hEq
        have hm1 : σ₁ d = true := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hm2 : σ₂ d = true := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        funext d'
        by_cases hd : d' = d
        · rw [hd, hm1, hm2]
        · have := congrFun hEq d'; simpa [Function.update_of_ne hd] using this
      rw [← Finset.sum_filter]
      calc _ = ∑ τ ∈ S_t.image (fun σ => Function.update σ d false), r d * |w τ| :=
              (Finset.sum_image hInj).symm
        _ ≤ ∑ τ : ι → Bool, r d * |w τ| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => mul_nonneg (hr0 d) (abs_nonneg _))
    rw [← Finset.mul_sum] at hEach; exact hEach
  calc _ ≤ (∑ d : ι, r d) * (∑ σ : ι → Bool, |w σ|) +
            (∑ σ : ι → Bool, ∑ d : ι,
              if σ d = true then r d * |w (Function.update σ d false)| else 0) := by
          refine le_trans (Finset.sum_le_sum fun σ _ => hPerM σ) ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (∑ d : ι, r d) * (∑ σ : ι → Bool, |w σ|) := by linarith only [hFlip]

/-- **COMPLETE `hStepDriftHat` DISCHARGE FOR `concretePaperSpecFull_egloQHat_firstFailure_tail`**:
    Combines `fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed` and
    `concreteAlphaTotGen_step_sub_left_le` to discharge `hStepDriftHat` directly (ZERO Euler error
    since `normWeightedStateOpenCount` has no `band1SigProbStep` mean subtraction, and keeping
    `wt * (band3DelProb - α'_disc * ln n / n)` inside ONE abs value for `egloBand3_char_drift_decomp`)! -/
theorem concretePaperSpecFull_egloQHat_stepDrift_discharge
    (p : ScheduleBase) {n M_dir RB2 D₀ : ℕ} (hn3 : 3 ≤ n)
    (hC0 : 0 ≤ p.C0) (huMax : 0 ≤ p.uMax) (heta1 : 0 ≤ p.eta1)
    {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
      (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_lt hj⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
          (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v +
        (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n p.R0,
      ((ω ⟨j, Nat.lt_succ_of_lt hj⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {p_site R1 H_low B3_rate P_sub Δ_max c_drift c_Q : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hΔMaxLe1 : Δ_max ≤ 1)
    (hSite : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).cellPts c') {v} ≤ p_site)
    (hRateAll : ∀ l : PaperBand1LineIdx n p.R0,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).targetRate j l ≤ R1)
    (hHLowLe : (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).hLowMax j ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      band3DelProb (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) B.1,
      (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).pSub j v ≤ P_sub)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell) *
        Real.log (n : ℝ) ≤ Δ_max)
    (hB3HatBudget :
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell
      let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j B.1.cell
      let D : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
      let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
      (1 / qSl_next) *
        (∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            egloCharWeight D₀ a isIm v *
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) ≤
      c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let c := B.1.cell
    let A := microSubCellPts hn p.R0 M_dir hm B.1
    let wt := egloCharWeight (n := n) D₀ a isIm
    let rC : PaperBand1DirIdx p.R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
      normWeightedStateOpenCount (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 wt c A τ t ω
    let M_m : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
      normWeightedStateDoob (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 wt c A τ t ω
    (∑ σ : Band1StateSig p.R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
        (metzlerOp rC (e j) σ - e j σ)|) ≤
      c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
  intro hn N m hm c A wt rC e M_m
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let st := ω ⟨j, Nat.lt_succ_of_lt hj⟩
  let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
  let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
  let barAlphaRate : ℝ :=
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  let D : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  have hASub : A ⊆ paperRefinedCellPts hn p.R0 M_dir c := microSubCellPts_subset_cell hn p.R0 M_dir hm B.1
  have hwt : ∀ u, |wt u| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hTerm : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hTerm]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv : FullBand1Invariant spec st :=
    fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j hj.le
  have hQNextPos : 0 < qSl_next := Real.exp_pos _
  have hQCurPos : 0 < qSl_cur := Real.exp_pos _
  have hHLow0 : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j
    unfold concreteHLowMax
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  -- Exact step quadrature `Δexact = (αTot(j+1) - αTot(j)) * ln n ∈ [Δleft, Δleft + lip/2 * ln n / n²]`!
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2 (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) j c
  dsimp only at hQuad
  set Δexact := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
    concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) * Real.log (n : ℝ)
  set Δleft := spec.hLowMax j + barAlphaRate
  have hQuad' : 0 ≤ Δexact - Δleft ∧ Δexact - Δleft ≤ (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) :=
    hQuad
  have hBarNN : 0 ≤ barAlphaRate := by
    dsimp only [barAlphaRate]
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hMaxNN : 0 ≤ concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c := by
      unfold concreteAlphaDiscDerivBarGen finsetMaxReal
      split_ifs with hNe
      · rcases hNe with ⟨v0, hv0⟩
        exact le_trans (concreteAlphaDiscDerivGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j v0)
          (Finset.le_sup' _ hv0)
      · exact le_rfl
    positivity
  have hΔLeftNN : 0 ≤ Δleft := add_nonneg hHLow0 hBarNN
  have hΔExactNN : 0 ≤ Δexact := by linarith [hQuad'.1]
  have hΔExactLe1 : Δexact ≤ 1 := le_trans hΔLe hΔMaxLe1
  have hRatioNeg : qSl_next / qSl_cur = Real.exp (-Δexact) := by
    dsimp only [qSl_next, qSl_cur, Δexact]; unfold concreteQSlHatGen
    rw [← Real.exp_sub]; congr 1; ring
  have hRatioPos : qSl_cur / qSl_next = Real.exp Δexact := by
    dsimp only [qSl_next, qSl_cur, Δexact]; unfold concreteQSlHatGen
    rw [← Real.exp_sub]; congr 1; ring
  have hTaylor1 : |(1 - qSl_next / qSl_cur) - Δleft| ≤
      Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [hRatioNeg]
    have h1 := one_sub_exp_neg_sub_abs_le_local hΔExactNN hΔExactLe1
    have hSq : Δexact ^ 2 ≤ Δ_max ^ 2 := pow_le_pow_left₀ hΔExactNN hΔLe 2
    have hTri := abs_add_le ((1 - Real.exp (-Δexact)) - Δexact) (Δexact - Δleft)
    have hEq : (1 - Real.exp (-Δexact)) - Δleft = ((1 - Real.exp (-Δexact)) - Δexact) + (Δexact - Δleft) := by ring
    rw [hEq]
    rw [abs_of_nonneg hQuad'.1] at hTri
    linarith only [hTri, h1, hSq, hQuad'.2]
  have hExpStep : 0 ≤ qSl_cur / qSl_next - 1 ∧ qSl_cur / qSl_next - 1 ≤ 2 * Δ_max := by
    rw [hRatioPos]
    have hE := exp_sub_one_le_two_mul_local hΔExactNN hΔExactLe1
    exact ⟨hE.1, le_trans hE.2 (by linarith)⟩
  have hOneDivDiff : |1 / qSl_next - 1 / qSl_cur| ≤ (2 * Δ_max) / qSl_cur := by
    have hEq : 1 / qSl_next - 1 / qSl_cur = (qSl_cur / qSl_next - 1) / qSl_cur := by
      field_simp [hQNextPos.ne', hQCurPos.ne']
    rw [hEq, abs_of_nonneg (div_nonneg hExpStep.1 hQCurPos.le)]
    exact div_le_div_of_nonneg_right hExpStep.2 hQCurPos.le
  -- Bound `∑ σ, |weightedStateOpenCount wt st A σ| ≤ (st.openSet ∩ A).card`!
  have hSumAbsWt : (∑ σ : Band1StateSig p.R0, |weightedStateOpenCount wt st A σ|) ≤ ((st.openSet ∩ A).card : ℝ) := by
    calc _ ≤ ∑ σ : Band1StateSig p.R0, ((stateLabeledOpenSet st A σ).card : ℝ) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            unfold weightedStateOpenCount
            calc |∑ v ∈ stateLabeledOpenSet st A σ, wt v|
                ≤ ∑ v ∈ stateLabeledOpenSet st A σ, |wt v| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _v ∈ stateLabeledOpenSet st A σ, (1 : ℝ) := Finset.sum_le_sum fun v _ => hwt v
              _ = ((stateLabeledOpenSet st A σ).card : ℝ) := by simp
      _ = ((st.openSet ∩ A).card : ℝ) := sum_stateLabeledOpenSet_card st A
  -- Bound `∑ d, rC d ≤ D * R1` (when `st.openSet ∩ A` is nonempty or trivially if empty)!
  have hSumRCLe : (st.openSet ∩ A).Nonempty → (∑ d : PaperBand1DirIdx p.R0, rC d) ≤ D * R1 := by
    rintro ⟨v0, hv0⟩
    have hvCell : v0 ∈ paperRefinedCellPts hn p.R0 M_dir c := hASub (Finset.mem_inter.mp hv0).2
    calc (∑ d : PaperBand1DirIdx p.R0, rC d)
        = ∑ d : PaperBand1DirIdx p.R0, spec.targetRate j (band1LineOfPtDir d v0) :=
          Finset.sum_congr rfl fun d _ => (concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c hvCell d).symm
      _ ≤ ∑ _d : PaperBand1DirIdx p.R0, R1 := Finset.sum_le_sum fun d _ => hRateAll _
      _ = D * R1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- If `st.openSet ∩ A` is empty, `e (j + 1) = e j = 0` and `M_m (j + 1) = M_m j` on positive-prob fiber!
  by_cases hEmpty : st.openSet ∩ A = ∅
  · have hZeroEach : ∀ σ : Band1StateSig p.R0,
        ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ) = 0 := by
      intro σ
      have hEj0 : ∀ τ, e j τ = 0 := fun τ => by
        dsimp only [e]; unfold normWeightedStateOpenCount
        have hjLeN : j ≤ N := hj.le
        simp only [hjLeN, ↓reduceDIte]
        have hS : stateLabeledOpenSet st A τ = ∅ := by unfold stateLabeledOpenSet; rw [hEmpty]; simp
        change weightedStateOpenCount wt st A τ / _ = 0; unfold weightedStateOpenCount; rw [hS, Finset.sum_empty, zero_div]
      have hMet0 : metzlerOp rC (e j) σ = 0 := by unfold metzlerOp; simp [hEj0]
      have hMSub : M_m (j + 1) σ - M_m j σ =
          (1 / qSl_next) * (rawWeightedStateOpenDiff wt A σ j ω - μ.condExp ℱ j (rawWeightedStateOpenDiff wt A σ j) ω) := by
        dsimp only [M_m]; unfold normWeightedStateDoob; rw [Finset.sum_range_succ]; ring
      have hRaw0 : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' → rawWeightedStateOpenDiff wt A σ j ω' = 0 := by
        intro ω' hH hP'
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_lt hj⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_lt hj⟩ le_rfl
        have hStepPos : 0 < fullThreeBandTrans spec j st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
          rw [← hAtJ]
          by_contra hLe
          have h0 : fullThreeBandTrans spec j (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 :=
            le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg j _ _)
          have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
          have hProdPos : 0 < (if ω' 0 = initFullState n (PaperBand1LineIdx n p.R0) then (1 : ℝ) else 0) *
              ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hP'
          rw [hProd0, mul_zero] at hProdPos; exact lt_irrefl 0 hProdPos
        have hSubO := fullThreeBandTrans_openSet_subset spec j st _ hStepPos
        have hNextEmp : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∩ A = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
            Finset.notMem_empty u (hEmpty ▸ Finset.mem_inter.mpr ⟨hSubO (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩)
        have hjLtN : j < N := hj
        unfold rawWeightedStateOpenDiff; simp only [hjLtN, ↓reduceDIte, hAtJ]
        have h1 : stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ = ∅ := by
          unfold stateLabeledOpenSet; rw [hNextEmp]; simp
        have h2 : stateLabeledOpenSet st A σ = ∅ := by unfold stateLabeledOpenSet; rw [hEmpty]; simp
        unfold weightedStateOpenCount; rw [h1, h2, Finset.sum_empty, sub_self]
      have hCE0 : μ.condExp ℱ j (rawWeightedStateOpenDiff wt A σ j) ω = 0 :=
        le_antisymm
          (le_trans (condExp_le_of_fiber_pos_local μ ℱ j _ (fun _ => 0) ω fun ω' hH hP' => (hRaw0 ω' hH hP').le)
            (by unfold FinProbSpace.condExp; simp))
          (le_trans (by unfold FinProbSpace.condExp; simp)
            (condExp_le_of_fiber_pos_local μ ℱ j (fun _ => 0) _ ω fun ω' hH hP' => (hRaw0 ω' hH hP').ge))
      have hRawW0 : rawWeightedStateOpenDiff wt A σ j ω = 0 := hRaw0 ω rfl hPos
      have hEj10 : e (j + 1) σ = 0 := by
        have hjLtN : j < N := hj
        have hjSuccLeN : j + 1 ≤ N := Nat.succ_le_of_lt hj
        have hRawW : weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
            weightedStateOpenCount wt st A σ = 0 := by
          have h0 := hRawW0
          unfold rawWeightedStateOpenDiff at h0
          simp only [hj, ↓reduceDIte] at h0
          exact h0
        have hSt0 : weightedStateOpenCount wt st A σ = 0 := by
          unfold weightedStateOpenCount; have h2 : stateLabeledOpenSet st A σ = ∅ := by unfold stateLabeledOpenSet; rw [hEmpty]; simp
          rw [h2, Finset.sum_empty]
        dsimp only [e]; unfold normWeightedStateOpenCount
        simp only [hjSuccLeN, ↓reduceDIte]
        have hNext0 : weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ = 0 := by linarith
        rw [hNext0, zero_div]
      rw [hRawW0, hCE0, sub_self, mul_zero] at hMSub
      rw [hEj10, hEj0 σ, hMet0]; linarith only [hMSub]
    have hLhs0 : (∑ σ : Band1StateSig p.R0,
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)|) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hZeroEach σ, abs_zero]
    rw [hLhs0]
    have hRHS0 : 0 ≤ (1 / qSl_next) *
          (∑ σ : Band1StateSig p.R0,
            |∑ v ∈ stateLabeledOpenSet st A σ, egloCharWeight D₀ a isIm v *
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
           Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
        (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by
      have hS1 : 0 ≤ ∑ σ : Band1StateSig p.R0, |∑ v ∈ stateLabeledOpenSet st A σ, egloCharWeight D₀ a isIm v *
          (band3DelProb spec j st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hDetNN : 0 ≤ detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD := by
        unfold detSiteDriftErrBudget; positivity
      have hΔNN : 0 ≤ Δ_max := le_trans hΔExactNN hΔLe
      have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      unfold certAlphaDiscStepLip; positivity
    linarith only [hRHS0, hB3HatBudget]
  -- Main case: `st.openSet ∩ A` nonempty!
  have hSumRC : (∑ d : PaperBand1DirIdx p.R0, rC d) ≤ D * R1 := hSumRCLe (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  -- Per-`σ` exact algebraic decomposition of the weighted normalized drift residual!
  let b3Term : Band1StateSig p.R0 → ℝ := fun σ =>
    |∑ v ∈ stateLabeledOpenSet st A σ, wt v *
      (band3DelProb spec j st v -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|
  let detTerm : Band1StateSig p.R0 → ℝ := fun σ =>
    (∑ v ∈ stateLabeledOpenSet st A σ,
      (step3OverlapErr spec j st v +
       (spec.hLowMax j + spec.pSub j v) *
         ((∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + spec.hLowMax j + band3DelProb spec j st v) +
       ((∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => siteStateSig st v d = false),
           μ.condExp ℱ j (fun ω' => if v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∧
             (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
               bumpLineState (st.lineState (band1LineOfPtDir d v)) then (1 : ℝ) else 0) ω) +
        (∑ d₁ : PaperBand1DirIdx p.R0, ∑ d₂ ∈ Finset.univ.erase d₁,
           μ.condExp ℱ j (fun ω' => if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₁ v) =
               bumpLineState (st.lineState (band1LineOfPtDir d₁ v)) ∧
             (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₂ v) =
               bumpLineState (st.lineState (band1LineOfPtDir d₂ v)) then (1 : ℝ) else 0) ω)))) +
    (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then
       ((∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => siteStateSig st v d = false),
           μ.condExp ℱ j (fun ω' => if v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∧
             (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
               bumpLineState (st.lineState (band1LineOfPtDir d v)) then (1 : ℝ) else 0) ω) +
        (∑ d₁ : PaperBand1DirIdx p.R0, ∑ d₂ ∈ Finset.univ.erase d₁,
           μ.condExp ℱ j (fun ω' => if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₁ v) =
               bumpLineState (st.lineState (band1LineOfPtDir d₁ v)) ∧
             (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₂ v) =
               bumpLineState (st.lineState (band1LineOfPtDir d₂ v)) then (1 : ℝ) else 0) ω)) else 0)
  have hPerSig : ∀ σ : Band1StateSig p.R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)| ≤
      (1 / qSl_next) * (b3Term σ + detTerm σ) +
      (1 / qSl_next) * (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) *
        |weightedStateOpenCount wt st A σ| +
      ((2 * Δ_max) / qSl_cur) *
        |metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - weightedStateOpenCount wt st A σ| := by
    intro σ
    have hMSub : M_m (j + 1) σ - M_m j σ =
        (1 / qSl_next) * (rawWeightedStateOpenDiff wt A σ j ω - μ.condExp ℱ j (rawWeightedStateOpenDiff wt A σ j) ω) := by
      dsimp only [M_m]; unfold normWeightedStateDoob; rw [Finset.sum_range_succ]; ring
    have hjLtN : j < N := hj
    have hjLeN : j ≤ N := hj.le
    have hjSuccLeN : j + 1 ≤ N := Nat.succ_le_of_lt hj
    have hRawEq : rawWeightedStateOpenDiff wt A σ j ω =
        weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ - weightedStateOpenCount wt st A σ := by
      unfold rawWeightedStateOpenDiff; simp only [hj, ↓reduceDIte]; rfl
    have hCEEq : μ.condExp ℱ j (rawWeightedStateOpenDiff wt A σ j) ω =
        μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
          weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω := by
      have hFn : rawWeightedStateOpenDiff wt A σ j = fun ω' =>
          weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
          weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ := funext fun ω' => by
        unfold rawWeightedStateOpenDiff; simp only [hj, ↓reduceDIte]
      rw [hFn]
    have hEj1 : e (j + 1) σ = weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ / qSl_next := by
      dsimp only [e]; unfold normWeightedStateOpenCount
      simp only [hjSuccLeN, ↓reduceDIte]; rfl
    have hEj0 : ∀ τ, e j τ = weightedStateOpenCount wt st A τ / qSl_cur := fun τ => by
      dsimp only [e]; unfold normWeightedStateOpenCount
      simp only [hjLeN, ↓reduceDIte]; rfl
    have hMetScale : metzlerOp rC (e j) σ - e j σ =
        (1 / qSl_cur) * (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - weightedStateOpenCount wt st A σ) := by
      unfold metzlerOp
      have hSumS : (∑ d : PaperBand1DirIdx p.R0, if σ d = true then rC d * e j (Function.update σ d false) else 0) =
          (1 / qSl_cur) * ∑ d : PaperBand1DirIdx p.R0,
            if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs
        · rw [hEj0]; ring
        · ring
      rw [hSumS, hEj0 σ]; ring
    set W_sig := weightedStateOpenCount wt st A σ
    set drift_sig := (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig) - Δleft * W_sig
    have hDriftUnf : drift_sig =
        (∑ d : PaperBand1DirIdx p.R0,
          if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0) -
        ((∑ d : PaperBand1DirIdx p.R0, rC d) + spec.hLowMax j + barAlphaRate) * W_sig := by
      dsimp only [drift_sig, Δleft]; unfold metzlerOp; ring
    have hSplitAlg : ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ) =
        (1 / qSl_next) * (μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
            weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω - drift_sig) +
        (1 / qSl_next) * ((1 - qSl_next / qSl_cur) - Δleft) * W_sig +
        (1 / qSl_next - 1 / qSl_cur) *
          (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig) := by
      rw [hMetScale]
      have hSub : (e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ) =
          weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ / qSl_next - W_sig / qSl_cur -
          (1 / qSl_next) * (rawWeightedStateOpenDiff wt A σ j ω - μ.condExp ℱ j (rawWeightedStateOpenDiff wt A σ j) ω) := by
        rw [hEj1, hEj0 σ]; linarith only [hMSub]
      rw [hRawEq, hCEEq] at hSub
      dsimp only [drift_sig]
      have hKey : (weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ / qSl_next - W_sig / qSl_cur -
            (1 / qSl_next) * ((weightedStateOpenCount wt (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ - W_sig) -
              μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
                weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω)) -
            (1 / qSl_cur) * (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig) =
          (1 / qSl_next) * (μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
              weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω -
            ((metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig) - Δleft * W_sig)) +
          (1 / qSl_next) * ((1 - qSl_next / qSl_cur) - Δleft) * W_sig +
          (1 / qSl_next - 1 / qSl_cur) *
            (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig) := by
        field_simp [hQNextPos.ne', hQCurPos.ne']; ring
      rw [← hKey]; linarith only [hSub]
    rw [hSplitAlg]
    have hDr := fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj
      wt hwt c A σ hASub ω hFib hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    dsimp only at hDr
    rw [← hDriftUnf] at hDr
    have hT1 : |(1 / qSl_next) * (μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
          weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω - drift_sig)| ≤
        (1 / qSl_next) * (b3Term σ + detTerm σ) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hQNextPos)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hQNextPos).le
      dsimp only [b3Term, detTerm]; linarith only [hDr]
    have hT2 : |(1 / qSl_next) * ((1 - qSl_next / qSl_cur) - Δleft) * W_sig| ≤
        (1 / qSl_next) * (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) * |W_sig| := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hQNextPos)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTaylor1 (one_div_pos.mpr hQNextPos).le) (abs_nonneg _)
    have hT3 : |(1 / qSl_next - 1 / qSl_cur) *
          (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig)| ≤
        ((2 * Δ_max) / qSl_cur) * |metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hOneDivDiff (abs_nonneg _)
    have hTri1 := abs_add_le
      ((1 / qSl_next) * (μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
          weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω - drift_sig) +
       (1 / qSl_next) * ((1 - qSl_next / qSl_cur) - Δleft) * W_sig)
      ((1 / qSl_next - 1 / qSl_cur) *
        (metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - W_sig))
    have hTri2 := abs_add_le
      ((1 / qSl_next) * (μ.condExp ℱ j (fun ω' => weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
          weightedStateOpenCount wt (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) A σ) ω - drift_sig))
      ((1 / qSl_next) * ((1 - qSl_next / qSl_cur) - Δleft) * W_sig)
    linarith only [hTri1, hTri2, hT1, hT2, hT3]
  -- Sum `hPerSig` over `σ : Band1StateSig p.R0`!
  have hDetSum : (∑ σ : Band1StateSig p.R0, detTerm σ) ≤
      detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD * ((st.openSet ∩ A).card : ℝ) := by
    have hBase := sum_stateLabeledDriftErrSigned_le_of_b3Sum hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj
      c A ω hFib hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
      hSite hRateAll ⟨hHLow0, hHLowLe⟩ (fun v hv => le_trans (hB2Le v hv) hHLowLe) hB3 hPSub
    dsimp only at hBase
    unfold stateLabeledDriftErrSigned at hBase
    dsimp only at hBase
    have hExpand : (∑ σ : Band1StateSig p.R0,
        (|∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
          detTerm σ)) =
        (∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
        (∑ σ : Band1StateSig p.R0, detTerm σ) := Finset.sum_add_distrib
    have hAssoc : (∑ σ : Band1StateSig p.R0,
        (|∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
          detTerm σ)) ≤
        (∑ σ : Band1StateSig p.R0,
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))|) +
        detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD * ((st.openSet ∩ A).card : ℝ) := by
      have hEqL : (∑ σ : Band1StateSig p.R0,
          (|∑ v ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
            detTerm σ)) =
          ∑ σ : Band1StateSig p.R0,
            (|∑ v ∈ stateLabeledOpenSet st A σ,
                (band3DelProb spec j st v -
                  concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
              (detTerm σ)) := rfl
      have hEqBase : ∀ σ : Band1StateSig p.R0,
          (|∑ v ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
            detTerm σ) =
          (|∑ v ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec j st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| +
            (∑ v ∈ stateLabeledOpenSet st A σ,
              (step3OverlapErr spec j st v +
               (spec.hLowMax j + spec.pSub j v) *
                 ((∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + spec.hLowMax j + band3DelProb spec j st v) +
               ((∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => siteStateSig st v d = false),
                   μ.condExp ℱ j (fun ω' => if v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∧
                     (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d v)) then (1 : ℝ) else 0) ω) +
                (∑ d₁ : PaperBand1DirIdx p.R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                   μ.condExp ℱ j (fun ω' => if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₁ v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d₁ v)) ∧
                     (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₂ v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d₂ v)) then (1 : ℝ) else 0) ω))))) +
            (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then
               ((∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => siteStateSig st v d = false),
                   μ.condExp ℱ j (fun ω' => if v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ∧
                     (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d v)) then (1 : ℝ) else 0) ω) +
                (∑ d₁ : PaperBand1DirIdx p.R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                   μ.condExp ℱ j (fun ω' => if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₁ v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d₁ v)) ∧
                     (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d₂ v) =
                       bumpLineState (st.lineState (band1LineOfPtDir d₂ v)) then (1 : ℝ) else 0) ω)) else 0) :=
        fun σ => by dsimp only [detTerm]; ring
      rw [Finset.sum_congr rfl fun σ _ => hEqBase σ]; exact hBase
    linarith only [hAssoc, hExpand]
  have hMetSum : (∑ σ : Band1StateSig p.R0,
        |metzlerOp rC (fun τ => weightedStateOpenCount wt st A τ) σ - weightedStateOpenCount wt st A σ|) ≤
      2 * (D * R1) * ((st.openSet ∩ A).card : ℝ) := by
    have hrC0 : ∀ d : PaperBand1DirIdx p.R0, 0 ≤ rC d := fun d => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have hT := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
      have hB := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
      positivity
    exact le_trans (sum_abs_metzlerOp_sub_le rC (fun τ => weightedStateOpenCount wt st A τ) hrC0)
      (mul_le_mul (mul_le_mul_of_nonneg_left hSumRC zero_le_two) hSumAbsWt
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hTotalSum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hPerSig σ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hTotalSum
  have hΔNN : 0 ≤ Δ_max := le_trans hΔExactNN hΔLe
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hT2NN : 0 ≤ (1 / qSl_next) * (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
    unfold certAlphaDiscStepLip; positivity
  have hTerm1 : (1 / qSl_next) * (∑ σ : Band1StateSig p.R0, (b3Term σ + detTerm σ)) ≤
      (1 / qSl_next) * (∑ σ : Band1StateSig p.R0, b3Term σ) +
      (1 / qSl_next) * (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD * ((st.openSet ∩ A).card : ℝ)) := by
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDetSum (one_div_pos.mpr hQNextPos).le)
  have hTerm2 := mul_le_mul_of_nonneg_left hSumAbsWt hT2NN
  have hTerm3 := mul_le_mul_of_nonneg_left hMetSum (div_nonneg (mul_nonneg zero_le_two hΔNN) hQCurPos.le)
  have hAlgComb :
      (1 / qSl_next) * (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD * ((st.openSet ∩ A).card : ℝ)) +
      (1 / qSl_next) * (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) *
        ((st.openSet ∩ A).card : ℝ) +
      ((2 * Δ_max) / qSl_cur) * (2 * (D * R1) * ((st.openSet ∩ A).card : ℝ)) =
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) := by ring
  have hB3BudgetEq : (1 / qSl_next) * (∑ σ : Band1StateSig p.R0, b3Term σ) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) ≤
      c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m :=
    hB3HatBudget
  linarith only [hTotalSum, hTerm1, hTerm2, hTerm3, hAlgComb, hB3BudgetEq]

end NoThreeInLine.Closure
