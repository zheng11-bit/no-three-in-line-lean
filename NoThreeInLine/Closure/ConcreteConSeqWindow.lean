import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConSeqHelpers
import NoThreeInLine.Closure.ConcreteGloRSTailSetup
import NoThreeInLine.Closure.ConcreteMissingHelpers

/-!
# Activation-Window Bounds, Zero-Calculus `β₁` Envelopes & Upper-Only `SeqGrid` (`ConcreteConSeqWindow`)

Establishes the analytic and probabilistic engine for **Definition 5.3 & Theorem 8.5** across
BOTH `ConResIdx` (`E_con`, `E_con^+`) and `StkResIdx` (`E_stk`) with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Zero-Calculus Band-1 `β₁` Linear Envelopes (`beta1Of_band1ParamOfLoad_bounds`,
   `concreteBeta1Cell_bounds`, `concreteBeta1Cell_step_le_two_mul`)**:
   Uses ONLY `Real.add_one_le_exp` to prove `((0.45 * certEpsDir)² / 8) * Λ ≤ β₁(u(Λ)) ≤ Λ`
   and `concreteBeta1Cell (k + 1) ≤ 2 * concreteBeta1Cell k` for all `k ≥ K_β`;
2. **Exact Single-Stage Frozen/Active Placed-Slot Dichotomy (`concreteRhoCell_le_330000`,
   `concreteRhoCell_frozen_lower_of_lt_entryTick`, `concreteRhoCell_step_le_two_mul`)**:
   Every live cell with `entryTick c < k₀` has `exitTick c ≤ k₀` and constant
   `ρ(k) ≥ 1 / (20000 * certMassDen)`;
3. **Unified Activation-Window & One-Sided Pre-Activation Sufficiency
   (`conResKAct_window_bounds`, `stkResKAct_window_bounds`)**:
   Proves simultaneously for EVERY `r` with `s_pl + s_1 ≥ 1`:
   - `n^{1 - 0.30 η₁} ≤ k_act - k_0 ≤ ⌊n^{1 - η₁ / (16 M_fac)}⌋ ≤ n / certMassDen` and `k_act ≤ N`;
   - `(2 * exp q.K1)^{-M_fac} / egloL n ≤ g_V(r; k_act)` (and `1 / egloL n < g_V(r; k)` for `k_0 < k < k_act`);
   - **`0 ≤ v_ref(r; k) ≤ (1 / 100) * g_V(r; k) * v_scale(r; k)` for ALL `k ∈ (k_0, k_act]`**,
     eliminating `H_lo` / `D1..D5` completely!;
4. **Unified Upper-Only `SeqGridFailEvent` Discharge (`seqGrid_upperOnly_params_discharge`)**:
   Setting `D_lo := 0`, `L_lo := 0`, `ρ_min := 1/2`, `m_eff := max m₁ m_pad` (`m_pad = ⌊n^{1/3}⌋`),
   `D_hi c := ⌈8 * m_eff * p_const c⌉`, `L_mid c := ⌈16 * m_eff * p_const c * n^{100}⌉`, proves
   `F4 = F5 = F6 = False` and `μ_grid.probOf (SeqGridFailEvent ...) ≤ m₁ * (1/2)^R_rej + 2 * |A_win| * exp(-p_min * m_pad / 8)`
   UNIFORMLY for ALL `1 ≤ m₁ ≤ n / certMassDen` with `seqGridProbHi ≤ 17 * m_eff * p_const c / |F_c|`!
5. **Deterministic `k ≤ k_0` Equality (`conRes_eq_vRef_of_le_k0`, `stkRes_eq_vRef_of_le_k0`)**!
-/

namespace NoThreeInLine.Closure

set_option maxRecDepth 4096

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Zero-Calculus Band-1 `β₁` Linear Envelopes -/

/-- Exact zero-calculus linear sandwich for `β₁(u(Λ))`:
    for every `0 ≤ Λ ≤ 2 - 0.45 * certEpsDir`,
    `((0.45 * certEpsDir)² / 8) * Λ ≤ beta1Of (band1ParamOfLoad Λ) ≤ Λ` and `≤ 1`! -/
theorem beta1Of_band1ParamOfLoad_bounds {Λ : ℝ} (h0 : 0 ≤ Λ) (hCap : Λ ≤ 2 - 0.45 * certEpsDir) :
    ((0.45 * certEpsDir) ^ 2 / 8) * Λ ≤ beta1Of (band1ParamOfLoad Λ) ∧
    beta1Of (band1ParamOfLoad Λ) ≤ Λ ∧
    beta1Of (band1ParamOfLoad Λ) ≤ 1 := by
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hLt2 : Λ < 2 := by linarith
  rcases band1ParamOfLoad_spec h0 hLt2 with ⟨hu0, hCapEq⟩
  set u := band1ParamOfLoad Λ
  unfold band1Cap at hCapEq
  unfold beta1Of
  have hExpPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h1pLe : (1 + u) * Real.exp (-u) ≤ 1 := by
    have h1 := Real.add_one_le_exp u
    have hM := mul_le_mul_of_nonneg_right h1 hExpPos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM
    linarith
  have hBetaLe1 : u * Real.exp (-u) ≤ 1 := by linarith [hExpPos]
  have hBetaLeLam : u * Real.exp (-u) ≤ Λ := by linarith [hCapEq, h1pLe]
  have hLamLe2u : Λ ≤ 2 * u := by
    have hE := Real.add_one_le_exp (-u)
    have huE : 0 ≤ u * Real.exp (-u) := mul_nonneg hu0 hExpPos.le
    linarith [hCapEq, hE, huE]
  have hExpHalf : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have h1 := Real.add_one_le_exp (u / 2)
    have hSq := pow_le_pow_left₀ (by linarith) h1 2
    have hE2 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hTwoPlusLe : 2 + u ≤ 4 / (0.45 * certEpsDir) := by
    have hPos2u : 0 < 2 + u := by linarith
    have hCapLo : 0.45 * certEpsDir ≤ (2 + u) * Real.exp (-u) := by linarith [hCapEq]
    have hExpInv : Real.exp (-u) ≤ 1 / ((1 + u / 2) ^ 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hExpHalf
    have hUp : (2 + u) * Real.exp (-u) ≤ 4 / (2 + u) := by
      calc (2 + u) * Real.exp (-u) ≤ (2 + u) * (1 / ((1 + u / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hExpInv hPos2u.le
        _ = 4 / (2 + u) := by field_simp [hPos2u.ne'] <;> ring
    have h4 : 0.45 * certEpsDir ≤ 4 / (2 + u) := le_trans hCapLo hUp
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hPos2u).mp h4
    linarith
  have hExpLo : (0.45 * certEpsDir) ^ 2 / 4 ≤ Real.exp (-u) := by
    have hPos2u : 0 < 2 + u := by linarith
    have hCapLo : 0.45 * certEpsDir ≤ (2 + u) * Real.exp (-u) := by linarith [hCapEq]
    have h1 : 0.45 * certEpsDir / (2 + u) ≤ Real.exp (-u) := (div_le_iff₀' hPos2u).mpr hCapLo
    have h2 : 0.45 * certEpsDir / (4 / (0.45 * certEpsDir)) ≤ 0.45 * certEpsDir / (2 + u) :=
      div_le_div_of_nonneg_left (by positivity) hPos2u hTwoPlusLe
    have hEq : 0.45 * certEpsDir / (4 / (0.45 * certEpsDir)) = (0.45 * certEpsDir) ^ 2 / 4 := by
      field_simp [hEpsPos.ne'] <;> ring
    linarith
  have hLo : ((0.45 * certEpsDir) ^ 2 / 8) * Λ ≤ u * Real.exp (-u) := by
    calc ((0.45 * certEpsDir) ^ 2 / 8) * Λ = (Λ / 2) * ((0.45 * certEpsDir) ^ 2 / 4) := by ring
      _ ≤ u * Real.exp (-u) := mul_le_mul (by linarith) hExpLo (by positivity) hu0
  exact ⟨hLo, hBetaLeLam, hBetaLe1⟩

/-- Concrete `n`-independent positive lower constant for `concreteBeta1Cell`. -/
noncomputable def certBeta1LoConst : ℝ := ((0.45 * certEpsDir) ^ 2 / 8) * ((1 / 100 : ℝ) * certEpsDir)

lemma certBeta1LoConst_pos : 0 < certBeta1LoConst := by
  unfold certBeta1LoConst certEpsDir; norm_num

/-- Concrete `cert_M400_g2.5.txt` closed-form Band-1 state-0 occupancy `β_d^{(0)}(t_k, b)`. -/
noncomputable def band1Beta0Step (M_dir n k : ℕ) (d : ℤ × ℤ) (b : ℤ) : ℝ :=
  band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n k d b

lemma band1Cap_band1ParamOfLoad {Λ : ℝ} (h0 : 0 ≤ Λ) (h2 : Λ < 2) :
    band1Cap (band1ParamOfLoad Λ) = 2 - Λ :=
  (band1ParamOfLoad_spec h0 h2).2

lemma band1ParamOfLoad_mono {Λ₀ Λ₁ : ℝ} (h0 : 0 ≤ Λ₀) (hLe : Λ₀ ≤ Λ₁) (h2 : Λ₁ < 2) :
    band1ParamOfLoad Λ₀ ≤ band1ParamOfLoad Λ₁ := by
  have hS0 := band1ParamOfLoad_spec h0 (lt_of_le_of_lt hLe h2)
  have hS1 := band1ParamOfLoad_spec (le_trans h0 hLe) h2
  by_contra hLt; push Not at hLt
  have hAnti := band1Cap_strictAntiOn hS1.1 hS0.1 hLt
  linarith [hS0.2, hS1.2]

lemma band1CumLoadStep_le_cap {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    band1CumLoadStep M_dir n k d.1 b ≤ 2 - 0.45 * certEpsDir := by
  have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
    (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1)
    hMSize hnSize d b
  have hMono : band1CumLoadStep M_dir n k d.1 b ≤
      band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b := by
    unfold band1CumLoadStep band1CumLoadStepGen
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
        fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
      (by positivity)
  have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
  rw [h45] at hEnd
  exact le_trans hMono hEnd

lemma band1CumLoadStep_le_steps_mul_rate {n : ℕ} (_hn3 : 3 ≤ n) (M_dir k : ℕ)
    (_hk : k ≤ Nat.floor (certMass * (n : ℝ))) (d : ℤ × ℤ) (b : ℤ) :
    band1CumLoadStep M_dir n k d b ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
  unfold band1CumLoadStep band1CumLoadStepGen
  calc (1 / (n : ℝ)) * ∑ j ∈ Finset.range k, band1TildeLambdaGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) M_dir (certStageOfStep n j) d b
      ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, certMaxStageRate :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d b)
          (by positivity)
    _ = certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma band1BetaTotStep_bounds_all {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    0.225 * certEpsDir ≤ band1BetaTotStep M_dir n k d.1 b ∧ band1BetaTotStep M_dir n k d.1 b ≤ 1 := by
  unfold band1BetaTotStep band1BetaTotStepGen
  exact ⟨betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
    (band1CumLoadStep_le_cap hn hM hDiv80k hMSize hnSize hkN d b),
    betaTotOf_band1ParamOfLoad_le_one _⟩

/-- Exact nonnegativity of `concreteBeta1Cell M_dir n k c d`. -/
lemma concreteBeta1Cell_nonneg {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0) :
    0 ≤ concreteBeta1Cell M_dir n k c d := by
  unfold concreteBeta1Cell band1Beta1StepGen beta1Of
  exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le

/-- Exact two-sided linear bounds on `concreteBeta1Cell M_dir n k c d` for all `k ≤ ⌊certMass * n⌋`! -/
theorem concreteBeta1Cell_bounds {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0) :
    certBeta1LoConst * ((k : ℝ) / (n : ℝ)) ≤ concreteBeta1Cell M_dir n k c d ∧
    concreteBeta1Cell M_dir n k c d ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) ∧
    concreteBeta1Cell M_dir n k c d ≤ 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Λ := band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
  have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hΛLo : ((1 / 100 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ)) ≤ Λ := by
    dsimp only [Λ]; unfold band1CumLoadStepGen
    calc ((1 / 100 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ))
        = (1 / (n : ℝ)) * ((k : ℝ) * ((1 / 100 : ℝ) * certEpsDir)) := by ring
      _ = (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, ((1 / 100 : ℝ) * certEpsDir) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => band1TildeLambdaGen_ge_slack _ _ _ _ _ _) (by positivity)
  have hΛHi : Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
    dsimp only [Λ]; unfold band1CumLoadStepGen
    calc _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, certMaxStageRate :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d))
            (by positivity)
      _ = certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := by
    have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
      (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1)
      hMSize hnSize d (c.band1Band d)
    have hMono : Λ ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
      dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
        (by positivity)
    have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
    rw [h45] at hEnd
    exact le_trans hMono hEnd
  have hB := beta1Of_band1ParamOfLoad_bounds hΛ0 hΛCap
  unfold concreteBeta1Cell band1Beta1StepGen
  refine ⟨?_, le_trans hB.2.1 hΛHi, hB.2.2⟩
  have hC : 0 ≤ (0.45 * certEpsDir) ^ 2 / 8 := by positivity
  calc certBeta1LoConst * ((k : ℝ) / (n : ℝ))
      = ((0.45 * certEpsDir) ^ 2 / 8) * (((1 / 100 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ))) := by
          unfold certBeta1LoConst; ring
    _ ≤ ((0.45 * certEpsDir) ^ 2 / 8) * Λ := mul_le_mul_of_nonneg_left hΛLo hC
    _ ≤ _ := hB.1

/-- Positive-entry-tick lower bound `certBeta1LoConst / (2 * certMassDen) ≤ concreteBeta1Cell`. -/
lemma concreteBeta1Cell_ge_lo_of_pos_entryTick {n R0 M_dir : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (_hnDen : 2 * certMassDen ≤ n)
    (cStar : PaperRefinedCell R0) (hLiveStar : paperRefinedCellIsLive R0 cStar)
    (hEntPos : 0 < paperRefinedCellEntryTick n R0 cStar)
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0)
    {k : ℕ} (hkGe : paperRefinedCellEntryTick n R0 cStar ≤ k)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ))) :
    certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ concreteBeta1Cell M_dir n k c d := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hStPos : 0 < (paperRefinedCellStage cStar hLiveStar).1 := by
    by_contra h0; push Not at h0
    have hEq0 : (paperRefinedCellStage cStar hLiveStar).castSucc = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [paperRefinedCellEntryTick_eq_stageTick cStar hLiveStar, hEq0, unifiedCumMassNum_zero] at hEntPos
    unfold certTick at hEntPos
    have hd : 0 < certMassDen := by unfold certMassDen; omega
    have hZ : (0 * n + certMassDen - 1) / certMassDen = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have hNumGe : 1 ≤ unifiedCumMassNum (paperRefinedCellStage cStar hLiveStar).castSucc := by
    have hMono := unifiedCumMassNum_strictMono (a := ⟨0, by omega⟩) (b := (paperRefinedCellStage cStar hLiveStar).castSucc)
      (Fin.lt_def.mpr hStPos)
    rw [unifiedCumMassNum_zero] at hMono; omega
  have hkGeDiv : (1 : ℝ) / (2 * (certMassDen : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
    have hTickGe : certTick 1 n ≤ k := by
      have h1 : certTick 1 n ≤ certTick (unifiedCumMassNum (paperRefinedCellStage cStar hLiveStar).castSucc) n := by
        unfold certTick
        exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right n hNumGe; omega)
      rw [← paperRefinedCellEntryTick_eq_stageTick cStar hLiveStar] at h1
      exact le_trans h1 hkGe
    have hMul : n ≤ k * certMassDen := by
      have hNotLt : ¬ k < certTick 1 n := Nat.not_lt.mpr hTickGe
      have := mt lt_certTick_iff.mpr hNotLt
      omega
    have hMulR : (n : ℝ) ≤ (k : ℝ) * (certMassDen : ℝ) := by exact_mod_cast hMul
    rw [div_le_div_iff₀ (by positivity) hnPos]; linarith
  have hB := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN c d).1
  calc certBeta1LoConst / (2 * (certMassDen : ℝ))
      = certBeta1LoConst * ((1 : ℝ) / (2 * (certMassDen : ℝ))) := by ring
    _ ≤ certBeta1LoConst * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hkGeDiv certBeta1LoConst_pos.le
    _ ≤ concreteBeta1Cell M_dir n k c d := hB

/-- Zero-calculus one-step doubling bound for `concreteBeta1Cell`:
    whenever `k ≥ certMaxStageRate / certBeta1LoConst` and `k + 1 ≤ N`,
    `concreteBeta1Cell (k + 1) ≤ 2 * concreteBeta1Cell k`! -/
theorem concreteBeta1Cell_step_le_two_mul {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {k : ℕ} (hkBig : certMaxStageRate / certBeta1LoConst ≤ (k : ℝ))
    (hk1N : k + 1 ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0) :
    concreteBeta1Cell M_dir n (k + 1) c d ≤ 2 * concreteBeta1Cell M_dir n k c d := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  set Λk := band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
  set Λ1 := band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n (k + 1) d.1 (c.band1Band d)
  have hCap1 : Λ1 ≤ 2 - 0.45 * certEpsDir := by
    have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
      (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1)
      hMSize hnSize d (c.band1Band d)
    have hMono : Λ1 ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
      dsimp only [Λ1]; unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk1N)
          fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
    have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
    rw [h45] at hEnd; exact le_trans hMono hEnd
  have hStepEq : Λ1 = Λk + (1 / (n : ℝ)) * band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) := by
    dsimp only [Λ1, Λk]; unfold band1CumLoadStepGen band1TildeLambda
    rw [Finset.sum_range_succ, mul_add]
  have hΛkLe1 : Λk ≤ Λ1 := by
    rw [hStepEq]; unfold band1TildeLambda
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n k) d.1 (c.band1Band d)).le]
  have hΔΛ : Λ1 - Λk ≤ certMaxStageRate / (n : ℝ) := by
    rw [hStepEq, add_sub_cancel_left, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (band1TildeLambda_le_certMaxStageRate M_dir _ _ _) hnPos.le
  set uk := band1ParamOfLoad Λk
  set u1 := band1ParamOfLoad Λ1
  have hΛk0 : 0 ≤ Λk := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hΛ10 : 0 ≤ Λ1 := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hSpecK : 0 ≤ uk ∧ band1Cap uk = 2 - Λk := band1ParamOfLoad_spec hΛk0 (by linarith)
  have hSpec1 : 0 ≤ u1 ∧ band1Cap u1 = 2 - Λ1 := band1ParamOfLoad_spec hΛ10 (by linarith)
  rcases hSpecK with ⟨huk0, hCapK⟩
  rcases hSpec1 with ⟨hu10, hCap1Eq⟩
  have hUkLeU1 : uk ≤ u1 := by
    by_contra hGt; push Not at hGt
    have hE : 1 + (uk - u1) ≤ Real.exp (uk - u1) := by linarith [Real.add_one_le_exp (uk - u1)]
    have h1 : 2 + uk < (2 + u1) * (1 + (uk - u1)) := by nlinarith
    have h2 : 2 + uk < (2 + u1) * Real.exp (uk - u1) :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hE (by linarith))
    have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-uk))
    have h4 : (2 + u1) * Real.exp (uk - u1) * Real.exp (-uk) = (2 + u1) * Real.exp (-u1) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    unfold band1Cap at hCapK hCap1Eq; linarith
  -- Lower bound `e^{-u1} ≥ (0.45 * certEpsDir)^2 / 4`:
  have hExpU1Lo : (0.45 * certEpsDir) ^ 2 / 4 ≤ Real.exp (-u1) := by
    have hPos2u : 0 < 2 + u1 := by linarith
    have hExpHalf : (1 + u1 / 2) ^ 2 ≤ Real.exp u1 := by
      have h1 := Real.add_one_le_exp (u1 / 2)
      have hSq := pow_le_pow_left₀ (by linarith) h1 2
      have hE2 : (Real.exp (u1 / 2)) ^ 2 = Real.exp u1 := by rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    have hCapLo : 0.45 * certEpsDir ≤ (2 + u1) * Real.exp (-u1) := by unfold band1Cap at hCap1Eq; linarith
    have hTwoPlus : 2 + u1 ≤ 4 / (0.45 * certEpsDir) := by
      have hExpInv : Real.exp (-u1) ≤ 1 / ((1 + u1 / 2) ^ 2) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hExpHalf
      have hUp : (2 + u1) * Real.exp (-u1) ≤ 4 / (2 + u1) := by
        calc (2 + u1) * Real.exp (-u1) ≤ (2 + u1) * (1 / ((1 + u1 / 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left hExpInv hPos2u.le
          _ = 4 / (2 + u1) := by field_simp [hPos2u.ne'] <;> ring
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hPos2u).mp (le_trans hCapLo hUp); linarith
    have h1 : 0.45 * certEpsDir / (2 + u1) ≤ Real.exp (-u1) := (div_le_iff₀' hPos2u).mpr hCapLo
    have h2 : 0.45 * certEpsDir / (4 / (0.45 * certEpsDir)) ≤ 0.45 * certEpsDir / (2 + u1) :=
      div_le_div_of_nonneg_left (by positivity) hPos2u hTwoPlus
    have hEq : 0.45 * certEpsDir / (4 / (0.45 * certEpsDir)) = (0.45 * certEpsDir) ^ 2 / 4 := by
      field_simp [hEpsPos.ne'] <;> ring
    linarith
  -- `Λ1 - Λk = e^{-u1} * ((2 + uk) e^{u1 - uk} - (2 + u1)) ≥ e^{-u1} * (u1 - uk)`!
  have hDiffU : ((0.45 * certEpsDir) ^ 2 / 4) * (u1 - uk) ≤ Λ1 - Λk := by
    have hE : 1 + (u1 - uk) ≤ Real.exp (u1 - uk) := by linarith [Real.add_one_le_exp (u1 - uk)]
    have hMul := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 + uk by linarith)
    have hAlg : u1 - uk ≤ (2 + uk) * Real.exp (u1 - uk) - (2 + u1) := by nlinarith
    have hEq : Real.exp (-u1) * ((2 + uk) * Real.exp (u1 - uk) - (2 + u1)) = Λ1 - Λk := by
      unfold band1Cap at hCapK hCap1Eq
      have hComb : Real.exp (-u1) * Real.exp (u1 - uk) = Real.exp (-uk) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-u1) * ((2 + uk) * Real.exp (u1 - uk) - (2 + u1))
          = (2 + uk) * (Real.exp (-u1) * Real.exp (u1 - uk)) - (2 + u1) * Real.exp (-u1) := by ring
        _ = (2 + uk) * Real.exp (-uk) - (2 + u1) * Real.exp (-u1) := by rw [hComb]
        _ = Λ1 - Λk := by linarith
    calc ((0.45 * certEpsDir) ^ 2 / 4) * (u1 - uk)
        ≤ Real.exp (-u1) * (u1 - uk) := mul_le_mul_of_nonneg_right hExpU1Lo (by linarith)
      _ ≤ Real.exp (-u1) * ((2 + uk) * Real.exp (u1 - uk) - (2 + u1)) :=
          mul_le_mul_of_nonneg_left hAlg (Real.exp_pos _).le
      _ = Λ1 - Λk := hEq
  -- Meanwhile `uk ≥ Λk / 2 ≥ ((1/200) * certEpsDir) * (k / n)`:
  have hUkLo : ((1 / 200 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ)) ≤ uk := by
    have hΛLo : ((1 / 100 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ)) ≤ Λk := by
      dsimp only [Λk]; unfold band1CumLoadStepGen
      calc ((1 / 100 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ))
          = (1 / (n : ℝ)) * ((k : ℝ) * ((1 / 100 : ℝ) * certEpsDir)) := by ring
        _ = (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, ((1 / 100 : ℝ) * certEpsDir) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => band1TildeLambdaGen_ge_slack _ _ _ _ _ _) (by positivity)
    have hLam2u : Λk ≤ 2 * uk := by
      unfold band1Cap at hCapK
      have hE := Real.add_one_le_exp (-uk)
      have huE : 0 ≤ uk * Real.exp (-uk) := mul_nonneg huk0 (Real.exp_pos _).le
      linarith
    linarith
  have hU1Le2Uk : u1 ≤ 2 * uk := by
    have h1 : certMaxStageRate ≤ (k : ℝ) * certBeta1LoConst :=
      (div_le_iff₀ certBeta1LoConst_pos).mp hkBig
    have h2 : certMaxStageRate / (n : ℝ) ≤
        ((0.45 * certEpsDir) ^ 2 / 4) * (((1 / 200 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ hnPos]
      have hEq : ((0.45 * certEpsDir) ^ 2 / 4) * (((1 / 200 : ℝ) * certEpsDir) * ((k : ℝ) / (n : ℝ))) * (n : ℝ) =
          (k : ℝ) * certBeta1LoConst := by
        unfold certBeta1LoConst; field_simp [hnPos.ne'] <;> ring
      linarith
    have h3 : ((0.45 * certEpsDir) ^ 2 / 4) * (u1 - uk) ≤ ((0.45 * certEpsDir) ^ 2 / 4) * uk := by
      have hM := mul_le_mul_of_nonneg_left hUkLo (by positivity : (0 : ℝ) ≤ (0.45 * certEpsDir) ^ 2 / 4)
      linarith
    have hPosC : 0 < (0.45 * certEpsDir) ^ 2 / 4 := by positivity
    nlinarith
  unfold concreteBeta1Cell band1Beta1StepGen beta1Of
  have hExpDec : Real.exp (-u1) ≤ Real.exp (-uk) := Real.exp_le_exp.mpr (by linarith)
  calc u1 * Real.exp (-u1) ≤ (2 * uk) * Real.exp (-uk) :=
        mul_le_mul hU1Le2Uk hExpDec (Real.exp_pos _).le (by linarith)
    _ = 2 * (uk * Real.exp (-uk)) := by ring

/-! ### 2. Single-Stage Placed-Cell Density Bounds & Frozen/Active Dichotomy -/

lemma concreteRhoCell_nonneg {n R0 : ℕ} (k : ℕ) (c : PaperRefinedCell R0) :
    0 ≤ concreteRhoCell n k c :=
  unifiedStepCellDensityGen_nonneg _ _ _ _ n k c

lemma concreteRhoCell_le_330000 {n R0 k : ℕ} (hn : 0 < n) (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) :
    concreteRhoCell n k c ≤ 330000 :=
  le_trans (unifiedStepCellDensity_le hn hkN c) (by norm_num)

/-- `concreteRhoCell` is monotone increasing in `k`! -/
lemma concreteRhoCell_mono {n R0 : ℕ} (c : PaperRefinedCell R0) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    concreteRhoCell n k₁ c ≤ concreteRhoCell n k₂ c := by
  unfold concreteRhoCell unifiedStepCellDensityGen
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12) fun j _ _ =>
    unifiedStageCellVelGen_nonneg _ _ _ _ c

/-- If `n ≥ 2 * certMassDen`, `c` and `cStar` are live cells with `entryTick c < entryTick cStar`,
    then `exitTick c ≤ entryTick cStar` AND `1 / (20000 * certMassDen) ≤ concreteRhoCell n k c`
    for ALL `k ≥ entryTick cStar` (with `k ≤ ⌊certMass * n⌋`)! -/
theorem concreteRhoCell_frozen_of_lt_entryTick {n R0 : ℕ} (hnBig : 2 * certMassDen ≤ n)
    {c cStar : PaperRefinedCell R0}
    (hLive : paperRefinedCellIsLive R0 c) (hLiveStar : paperRefinedCellIsLive R0 cStar)
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    (hLt : paperRefinedCellEntryTick n R0 c < paperRefinedCellEntryTick n R0 cStar) :
    paperRefinedCellExitTick n R0 c ≤ paperRefinedCellEntryTick n R0 cStar ∧
    ∀ k, paperRefinedCellEntryTick n R0 cStar ≤ k → k ≤ Nat.floor (certMass * (n : ℝ)) →
      1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k c := by
  have hStLt : (paperRefinedCellStage c hLive).1 < (paperRefinedCellStage cStar hLiveStar).1 := by
    by_contra hGe; push Not at hGe
    have hTickGe : paperRefinedCellEntryTick n R0 cStar ≤ paperRefinedCellEntryTick n R0 c := by
      rw [paperRefinedCellEntryTick_eq_stageTick c hLive, paperRefinedCellEntryTick_eq_stageTick cStar hLiveStar]
      exact certTick_monotone n (unifiedCumMassNum_strictMono.monotone (Fin.le_iff_val_le_val.mpr hGe))
    omega
  have hExLe : paperRefinedCellExitTick n R0 c ≤ paperRefinedCellEntryTick n R0 cStar := by
    rw [paperRefinedCellExitTick_eq_stageTick c hLive, paperRefinedCellEntryTick_eq_stageTick cStar hLiveStar]
    exact certTick_monotone n (unifiedCumMassNum_strictMono.monotone
      (Fin.le_iff_val_le_val.mpr (by change (paperRefinedCellStage c hLive).1 + 1 ≤ (paperRefinedCellStage cStar hLiveStar).1; omega)))
  refine ⟨hExLe, fun k hkGe hkN => ?_⟩
  have hExLeN : paperRefinedCellExitTick n R0 c ≤ Nat.floor (certMass * (n : ℝ)) := le_trans (le_trans hExLe hkGe) hkN
  have hLin := concreteRhoCell_eq_linear_in_stage hExLeN hLive hCons (paperRefinedCellEntryTick_le_exitTick c hLive) le_rfl
  have hVelLo := (unifiedStageCellVel_bounds_of_live hLive hCons).1
  have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) c hLive
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hnPos : (0 : ℝ) < (n : ℝ) := by unfold certMassDen at hnBig; exact_mod_cast (by omega : 0 < n)
  have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
    have h1 : n - certMassDen < (n / certMassDen) * certMassDen := by
      have := Nat.div_add_mod n certMassDen
      have hComm : certMassDen * (n / certMassDen) = (n / certMassDen) * certMassDen := mul_comm _ _
      have := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen)
      omega
    have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
      have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
      have hMul : (((n / certMassDen) * certMassDen : ℕ) : ℝ) = ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) :=
        Nat.cast_mul _ _
      rw [← hSub, ← hMul]; exact Nat.cast_le.mpr h1.le
    have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by
      have hM : ((2 * certMassDen : ℕ) : ℝ) = 2 * (certMassDen : ℝ) := by push_cast; rfl
      rw [← hM]; exact Nat.cast_le.mpr hnBig
    rw [div_le_iff₀ (by positivity)]
    linarith only [h2, hnGe2,
      show ((n / certMassDen : ℕ) : ℝ) * (2 * (certMassDen : ℝ)) =
        2 * (((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ)) by ring]
  have hDiffLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤
      ((paperRefinedCellExitTick n R0 c - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) :=
    le_trans hDivLo (by exact_mod_cast (by omega : n / certMassDen ≤ paperRefinedCellExitTick n R0 c - paperRefinedCellEntryTick n R0 c))
  have hAtEx : 1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n (paperRefinedCellExitTick n R0 c) c := by
    rw [hLin]
    have hFrac : 1 / (2 * (certMassDen : ℝ)) ≤
        ((paperRefinedCellExitTick n R0 c - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnPos]
      calc 1 / (2 * (certMassDen : ℝ)) * (n : ℝ) = (n : ℝ) / (2 * (certMassDen : ℝ)) := by ring
        _ ≤ _ := hDiffLo
    calc 1 / (20000 * (certMassDen : ℝ))
        = (1 / (2 * (certMassDen : ℝ))) * (1 / 10000 : ℝ) := by ring
      _ ≤ _ := mul_le_mul hFrac hVelLo (by norm_num) (by positivity)
  exact le_trans hAtEx (concreteRhoCell_mono c (le_trans hExLe hkGe))

/-- For ANY live cell `c` with `entryTick c = k₀` and ANY `k ∈ [k₀ + 1, k₀ + n / certMassDen]`
    (with `k + 1 ≤ N`), `concreteRhoCell n (k + 1) c ≤ 2 * concreteRhoCell n k c`! -/
lemma concreteRhoCell_step_le_two_mul {n R0 : ℕ} (hnBig : 2 * certMassDen ≤ n)
    {c : PaperRefinedCell R0} (hLive : paperRefinedCellIsLive R0 c)
    (hCons : ∀ j₁ : Fin 10000, c.phase1Slice = some j₁ → c.coarseCell.2.1 < 150)
    {k : ℕ} (hkLo : paperRefinedCellEntryTick n R0 c + 1 ≤ k)
    (hk1N : k + 1 ≤ Nat.floor (certMass * (n : ℝ))) :
    concreteRhoCell n (k + 1) c ≤ 2 * concreteRhoCell n k c := by
  by_cases hEx : k + 1 ≤ paperRefinedCellExitTick n R0 c
  · have h1 := concreteRhoCell_eq_linear_in_stage hk1N hLive hCons (by omega) hEx
    have h0 := concreteRhoCell_eq_linear_in_stage (Nat.le_of_succ_le hk1N) hLive hCons (by omega) (by omega)
    rw [h1, h0]
    have hVel0 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (paperRefinedCellStage c hLive) c :=
      le_trans (by norm_num) (unifiedStageCellVel_bounds_of_live hLive hCons).1
    have hnPos : (0 : ℝ) < (n : ℝ) := by unfold certMassDen at hnBig; exact_mod_cast (by omega : 0 < n)
    have hNum : ((k + 1 - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) ≤
        2 * ((k - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 - paperRefinedCellEntryTick n R0 c ≤ 2 * (k - paperRefinedCellEntryTick n R0 c))
    calc (((k + 1 - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) / (n : ℝ)) * _
        ≤ ((2 * ((k - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ)) / (n : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNum hnPos.le) hVel0
      _ = 2 * ((((k - paperRefinedCellEntryTick n R0 c : ℕ) : ℝ) / (n : ℝ)) * _) := by ring
  · -- `paperRefinedCellExitTick n R0 c ≤ k`: cell is ALREADY frozen at step `k`, so `ρ(k+1) = ρ(k)`!
    have hEq : concreteRhoCell n (k + 1) c = concreteRhoCell n k c := by
      unfold concreteRhoCell unifiedStepCellDensityGen
      rw [Finset.sum_range_succ]
      have hVel0 : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k) c = 0 :=
        unifiedStageCellVel_eq_zero_of_ge_exitTick hLive hCons (by omega) (Nat.lt_of_succ_le hk1N)
      rw [hVel0, add_zero]
    rw [hEq]; linarith [concreteRhoCell_nonneg (n := n) k c]

/-! ### 3. Unified Activation-Window Bounds & One-Sided Pre-Activation Sufficiency -/

set_option maxHeartbeats 1600000 in
/-- Generic activation-window & one-sided pre-activation theorem for ANY finite family of placed
    slots `P` and state-1 Band-1 slots `S1` (`P.card + S1.card ≤ q.Mfac`, `1 ≤ P.card + S1.card`)!
    Instantiated immediately to BOTH `ConResIdx` (`c_pre = 1`) and `StkResIdx` (`c_pre = stkCV q n m`). -/
theorem abstract_gV_activation_window_bounds
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    ∃ N_act : ℕ, 8 ≤ N_act ∧ ∀ n ≥ N_act, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      ∀ {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
        (P : Finset ι₁) (cellP : ι₁ → PaperRefinedCell p.R0)
        (S1 : Finset ι₂) (cellS : ι₂ → PaperRefinedCell p.R0) (dirS : ι₂ → PaperBand1DirIdx p.R0)
        (c_pre : ℝ),
        1 ≤ P.card + S1.card → P.card + S1.card ≤ q.Mfac →
        (1 : ℝ) ≤ c_pre → c_pre ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) →
        (∀ i ∈ P, paperRefinedCellIsLive p.R0 (cellP i)) →
        (∀ i ∈ P, ∀ j₁ : Fin 10000, (cellP i).phase1Slice = some j₁ → (cellP i).coarseCell.2.1 < 150) →
        let k0 : ℕ := P.sup fun i => paperRefinedCellEntryTick n p.R0 (cellP i)
        let gV : ℕ → ℝ := fun k =>
          c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
              (1 + 1 / concreteRhoCell n k (cellP i))) *
            (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
              (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)))
        let S_act := (Finset.range (N + 1)).filter fun k => k0 + 1 ≤ k ∧ gV k ≤ 1 / egloL n
        let k_act : ℕ := if h : S_act.Nonempty then S_act.min' h else N
        m_hi + 2 ≤ n / certMassDen ∧
        k0 + m_hi ≤ N ∧
        S_act.Nonempty ∧
        k_act ≤ k0 + m_hi ∧
        (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((k_act - k0 : ℕ) : ℝ) ∧
        c_step_g / egloL n ≤ gV k_act ∧
        (∀ k, k0 < k → k < k_act → 1 / egloL n < gV k) ∧
        (∀ k, k0 < k → k ≤ k_act →
          c_step_g / egloL n ≤ gV k ∧
          (∏ i ∈ P, concreteRhoCell n k (cellP i)) *
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ≤ (1 / 100 : ℝ) * gV k) := by
  let p := certScheduleBaseActual
  let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hMfacPos : (0 : ℝ) < (q.Mfac : ℝ) := q.Mfac_pos
  have hMfacGe1 : 1 ≤ q.Mfac := by have := q.Mfac_ge_66; omega
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hRatePos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hBetaPos : 0 < certBeta1LoConst := certBeta1LoConst_pos
  have hK20 : 0 ≤ q.K2 := by
    unfold ScheduleBase.DEMParams.K2
    have h1 := q.Cstate_pos; have h2 := p.Cdir_pos
    have h3 : (0 : ℝ) ≤ p.uMax := by linarith [p.huMax_ge1]
    positivity
  -- Uniform `n`-independent upper constant for `1 + 1/x` across all placed & Band-1 factors:
  let C_inv : ℝ := max (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst) + 1
  have hCinvPos : 0 < C_inv := by dsimp only [C_inv]; positivity
  let C_pre_const : ℝ := ((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2) * (Real.exp q.K1) ^ q.Mfac
  have hCprePos : 0 < C_pre_const := by have := q.Bstk_pos; positivity
  let C_g_hi : ℝ := C_pre_const * (2 * C_inv) ^ q.Mfac
  let C_g_lo : ℝ := max 165000 certMaxStageRate
  let C_step_pos : ℝ := (2 * Real.exp q.K1) ^ q.Mfac
  have hCstepPos : 0 < C_step_pos := by positivity
  -- Thresholds on `n`:
  obtain ⟨N1, _, hN1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_g_hi * 2 ^ q.Mfac + 1) (δ := p.eta1 / 16) (by positivity) 16
  obtain ⟨N2, _, hN2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_g_lo + 1) (δ := (5 / 100 : ℝ) * p.eta1) (by positivity) (2 * q.Mfac + 2)
  obtain ⟨N3, _, hN3⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 100 * (330001 : ℝ) ^ q.Mfac * C_pre_const * C_step_pos ^ 2 + 1) (δ := p.eta1 / 8) (by positivity) 17
  obtain ⟨N4, hN4⟩ := exists_N_rpow_ge (δ := p.eta1 / (16 * (q.Mfac : ℝ))) (by positivity) (4 * (certMassDen : ℝ) + 4)
  obtain ⟨N5, hN5⟩ := exists_N_rpow_ge (δ := 1 - (30 / 100 : ℝ) * p.eta1)
    (by linarith [p.eta1_lt_one_div_seven]) (certMaxStageRate / certBeta1LoConst + 4)
  let N_sn : ℕ := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_act : ℕ := max (max 8 (max (2 * certMassDen + 4) N_sn)) (max (max N1 N2) (max N3 (max N4 N5)))
  refine ⟨N_act, by omega, fun n hnGe hn => ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnDen : 2 * certMassDen + 4 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hnSn : N_sn ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe))
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hn3 : N3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hn4 : N4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hn5 : N5 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE2 : Real.exp 2 ≤ (n : ℝ) := by
      have hE1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hSq]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      nlinarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hE2
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hLGe1 : (1 : ℝ) ≤ egloL n := by
    unfold egloL; exact Real.one_le_sqrt.mpr (by linarith)
  have hLLeLog : egloL n ≤ Real.log (n : ℝ) := by
    unfold egloL; exact (Real.sqrt_le_iff).mpr ⟨hLogPos.le, by nlinarith⟩
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have h1 : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by dsimp only [N_sn] at hnSn; omega : Nat.ceil _ ≤ n))
    have hDenEps : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    exact (div_le_iff₀' hDenEps).mp h1
  intro N m_hi ι₁ ι₂ _ _ P cellP S1 cellS dirS c_pre hCardGe1 hCardLe hCpre1 hCpreLe hLiveP hConsP k0 gV S_act k_act
  -- Step A: `m_hi + 2 ≤ n / certMassDen` and `k0 + m_hi ≤ N`!
  have hmHiPos : 2 ≤ m_hi := by
    have hExp : 1 - (30 / 100 : ℝ) * p.eta1 ≤ 1 - p.eta1 / (16 * (q.Mfac : ℝ)) := by
      have : (16 : ℝ) * (q.Mfac : ℝ) ≥ 100 := by have := q.Mfac_ge_66; exact_mod_cast (by omega : 100 ≤ 16 * q.Mfac)
      have : p.eta1 / (16 * (q.Mfac : ℝ)) ≤ p.eta1 / 100 :=
        div_le_div_of_nonneg_left hEtaPos.le (by norm_num) this
      linarith
    have hPow := le_trans (hN5 n hn5) (Real.rpow_le_rpow_of_exponent_le hnGe1 hExp)
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) := by linarith [div_pos hRatePos hBetaPos]
    exact Nat.le_floor (by linarith)
  have hmHiGap : m_hi + 2 ≤ n / certMassDen := by
    have h4 : 4 * (certMassDen : ℝ) + 4 ≤ (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := hN4 n hn4
    have hPowEq : (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) = (n : ℝ) / (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by
      rw [Real.rpow_sub hnPos, Real.rpow_one]
    have hmLe : (m_hi : ℝ) ≤ (n : ℝ) / (4 * (certMassDen : ℝ)) := by
      calc (m_hi : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) := Nat.floor_le (by positivity)
        _ = (n : ℝ) / (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := hPowEq
        _ ≤ (n : ℝ) / (4 * (certMassDen : ℝ)) :=
            div_le_div_of_nonneg_left hnPos.le (by positivity) (by linarith)
    have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
      have h1 : n - certMassDen < (n / certMassDen) * certMassDen := by
        have := Nat.div_add_mod n certMassDen
        have hComm : certMassDen * (n / certMassDen) = (n / certMassDen) * certMassDen := mul_comm _ _
        have := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); omega
      have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
        have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
        have hMul : (((n / certMassDen) * certMassDen : ℕ) : ℝ) = ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) :=
          Nat.cast_mul _ _
        rw [← hSub, ← hMul]; exact Nat.cast_le.mpr h1.le
      have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by
        have hM : ((2 * certMassDen : ℕ) : ℝ) = 2 * (certMassDen : ℝ) := by push_cast; rfl
        rw [← hM]; exact Nat.cast_le.mpr (by omega : 2 * certMassDen ≤ n)
      rw [div_le_iff₀ (by positivity)]
      linarith only [h2, hnGe2,
        show ((n / certMassDen : ℕ) : ℝ) * (2 * (certMassDen : ℝ)) =
          2 * (((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ)) by ring]
    have hR : ((m_hi + 2 : ℕ) : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) := by
      push_cast
      have h2 : (2 : ℝ) ≤ (n : ℝ) / (4 * (certMassDen : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 8 * (certMassDen : ℝ) ≤ (n : ℝ) := by
          have : 4 * (certMassDen : ℝ) ≤ (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by linarith
          have hExp1 : p.eta1 / (16 * (q.Mfac : ℝ)) ≤ 1 / 2 := by
            have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hMfacGe1
            have h1 : p.eta1 / (16 * (q.Mfac : ℝ)) ≤ p.eta1 := div_le_self hEtaPos.le (by linarith)
            linarith [p.eta1_lt_one_div_seven]
          have hSqrt : (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnGe1 hExp1
          have hSq : (4 * (certMassDen : ℝ)) ^ 2 ≤ (n : ℝ) := by
            have := pow_le_pow_left₀ (by positivity) (le_trans this hSqrt) 2
            have hE : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
            linarith
          have hDen1 : (1 : ℝ) ≤ (certMassDen : ℝ) := by unfold certMassDen; norm_num
          set D : ℝ := (certMassDen : ℝ)
          have hD1 : 1 ≤ D := hDen1
          nlinarith only [hD1, hSq]
        linarith
      linarith [show (n : ℝ) / (4 * (certMassDen : ℝ)) + (n : ℝ) / (4 * (certMassDen : ℝ)) =
        (n : ℝ) / (2 * (certMassDen : ℝ)) by ring]
    exact_mod_cast hR
  have hk0AddLeN : k0 + m_hi ≤ N := by
    by_cases hPNE : P.Nonempty
    · obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup P hPNE (fun i => paperRefinedCellEntryTick n p.R0 (cellP i))
      have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (cellP iStar) (hLiveP iStar hiStar)
      have hExLe : paperRefinedCellExitTick n p.R0 (cellP iStar) ≤ N + 1 := by
        rw [paperRefinedCellExitTick_eq_stageTick (cellP iStar) (hLiveP iStar hiStar)]
        have hStLe : (paperRefinedCellStage (cellP iStar) (hLiveP iStar hiStar)).succ ≤ Fin.last 10594 :=
          Fin.le_iff_val_le_val.mpr (by
            change (paperRefinedCellStage (cellP iStar) (hLiveP iStar hiStar)).1 + 1 ≤ 10594
            exact Nat.succ_le_of_lt (paperRefinedCellStage (cellP iStar) (hLiveP iStar hiStar)).2)
        have hM := certTick_monotone n (unifiedCumMassNum_strictMono.monotone hStLe)
        have hLast : unifiedCumMassNum (Fin.last 10594) = certMassNum := unifiedCumMassNum_last
        have hTickLe : certTick certMassNum n ≤ N + 1 := by
          unfold certTick
          have hDenP : 0 < certMassDen := by unfold certMassDen; omega
          have hDivLe : (certMassNum * n + certMassDen - 1) / certMassDen ≤ (certMassNum * n) / certMassDen + 1 := by
            set a := certMassNum * n
            set d := certMassDen
            have h1 := Nat.div_add_mod a d
            have h2 := Nat.mod_lt a hDenP
            have h3 : d * (a / d + 1) = d * (a / d) + d := Nat.mul_succ d (a / d)
            exact (Nat.div_le_iff_le_mul_add_pred hDenP).mpr (by omega)
          have hFlGe : (certMassNum * n) / certMassDen ≤ N := by
            dsimp only [N]; apply Nat.le_floor
            have hMassEq : certMass = (certMassNum : ℝ) / (certMassDen : ℝ) := by
              unfold certMass certMassNum certMassDen; norm_num
            rw [hMassEq, div_mul_eq_mul_div, le_div_iff₀ hDenPos]
            have hNat := Nat.div_mul_le_self (certMassNum * n) certMassDen
            have hCast : (((certMassNum * n) / certMassDen * certMassDen : ℕ) : ℝ) ≤ ((certMassNum * n : ℕ) : ℝ) :=
              Nat.cast_le.mpr hNat
            push_cast at hCast; exact hCast
          omega
        exact le_trans hM (hLast ▸ hTickLe)
      change P.sup (fun i => paperRefinedCellEntryTick n p.R0 (cellP i)) + m_hi ≤ N
      dsimp only [p] at hGap hExLe hSup ⊢
      rw [hSup]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hPNE
      have hk00 : k0 = 0 := by dsimp only [k0]; rw [hPNE]; simp
      have hNGe : n / certMassDen ≤ N := by
        dsimp only [N]; apply Nat.le_floor
        have hM1 : (1 : ℝ) ≤ certMass := by unfold certMass; norm_num
        have hD : ((n / certMassDen : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n certMassDen
        nlinarith
      omega
  -- Step B: At `k = k0 + m_hi`, prove `gV (k0 + m_hi) ≤ 1 / egloL n` (so `S_act.Nonempty` & `k_act ≤ k0 + m_hi`)!
  have hFactorLo : ∀ k, k0 < k → k ≤ k0 + m_hi →
      (∀ i ∈ P, (1 / C_inv) * (((k - k0 : ℕ) : ℝ) / (n : ℝ)) ≤ concreteRhoCell n k (cellP i)) ∧
      (∀ e ∈ S1, (1 / C_inv) * (((k - k0 : ℕ) : ℝ) / (n : ℝ)) ≤ concreteBeta1Cell M_dir n k (cellS e) (dirS e)) := by
    intro k hkLo hkHi
    have hkN : k ≤ N := le_trans hkHi hk0AddLeN
    have hkDiffLe : ((k - k0 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]; exact_mod_cast (by
        have : k - k0 ≤ m_hi := by omega
        have : m_hi ≤ n / certMassDen := by omega
        have : n / certMassDen ≤ n := Nat.div_le_self n certMassDen; omega)
    constructor
    · intro i hi
      have hLeK0 : paperRefinedCellEntryTick n p.R0 (cellP i) ≤ k0 :=
        Finset.le_sup (f := fun j => paperRefinedCellEntryTick n p.R0 (cellP j)) hi
      by_cases hEq : paperRefinedCellEntryTick n p.R0 (cellP i) = k0
      · have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (cellP i) (hLiveP i hi)
        have hLin := concreteRhoCell_eq_linear_in_stage hkN (hLiveP i hi) (hConsP i hi)
          (by rw [hEq]; exact hkLo.le) (by rw [hEq] at hGap; omega)
        rw [hLin, hEq]
        have hVel := (unifiedStageCellVel_bounds_of_live (hLiveP i hi) (hConsP i hi)).1
        have hInv : 1 / C_inv ≤ (1 / 10000 : ℝ) := by
          rw [div_le_div_iff₀ hCinvPos (by norm_num)]
          have hDen1 : (1 : ℝ) ≤ (certMassDen : ℝ) := by unfold certMassDen; norm_num
          have h1 : 20000 * (certMassDen : ℝ) ≤ C_inv := by dsimp only [C_inv]; linarith [le_max_left (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst)]
          linarith
        have hFracNN : 0 ≤ ((k - k0 : ℕ) : ℝ) / (n : ℝ) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right hInv hFracNN) (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVel hFracNN)
      · have hLt : paperRefinedCellEntryTick n p.R0 (cellP i) < k0 := lt_of_le_of_ne hLeK0 hEq
        have hPNE : P.Nonempty := ⟨i, hi⟩
        obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup P hPNE (fun j => paperRefinedCellEntryTick n p.R0 (cellP j))
        have hK0Eq : k0 = paperRefinedCellEntryTick n p.R0 (cellP iStar) := hSup
        have hFroz := (concreteRhoCell_frozen_of_lt_entryTick (by omega) (hLiveP i hi) (hLiveP iStar hiStar)
          (hConsP i hi) (hK0Eq ▸ hLt)).2 k (hK0Eq ▸ hkLo.le) hkN
        have hInv : 1 / C_inv ≤ 1 / (20000 * (certMassDen : ℝ)) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          dsimp only [C_inv]; linarith [le_max_left (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst)]
        calc (1 / C_inv) * (((k - k0 : ℕ) : ℝ) / (n : ℝ)) ≤ (1 / C_inv) * 1 :=
              mul_le_mul_of_nonneg_left hkDiffLe (by positivity)
          _ = 1 / C_inv := mul_one _
          _ ≤ 1 / (20000 * (certMassDen : ℝ)) := hInv
          _ ≤ concreteRhoCell n k (cellP i) := hFroz
    · intro e _
      have hB := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN (cellS e) (dirS e)).1
      have hInv : 1 / C_inv ≤ certBeta1LoConst := by
        rw [div_le_iff₀ hCinvPos]
        have h1 : 1 / certBeta1LoConst ≤ C_inv := by
          dsimp only [C_inv]; linarith [le_max_right (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst)]
        have h2 := mul_le_mul_of_nonneg_left h1 hBetaPos.le
        rw [mul_one_div_cancel hBetaPos.ne'] at h2; linarith
      have hkGe : ((k - k0 : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k k0) hnPos.le
      exact le_trans (mul_le_mul hInv hkGe (by positivity) hBetaPos.le) hB
  have hAtMhi : gV (k0 + m_hi) ≤ 1 / egloL n := by
    set km := k0 + m_hi
    have hE := (egloEClock_bounds p (by omega : 1 < n) le_rfl hk0AddLeN).2.1
    have hExpK2 : Real.exp (q.K2 * ((km : ℝ) / (n : ℝ))) ≤ Real.exp (2 * q.K2) := by
      apply Real.exp_le_exp.mpr
      have hkm2 : (km : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have h1 : (km : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk0AddLeN
        have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
        have h3 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith
      nlinarith only [hkm2, hK20]
    have hLNeg : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := by
      rw [Real.rpow_neg hLPos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hLGe1 (by positivity))
    have hmGeHalf : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) ≤ (m_hi : ℝ) := by
      have hFl := (Nat.sub_one_lt_floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))).le
      have hm2R : (2 : ℝ) ≤ (m_hi : ℝ) := by exact_mod_cast hmHiPos
      linarith
    have hRatLe : (n : ℝ) / (m_hi : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by
      have hmPos : (0 : ℝ) < (m_hi : ℝ) := by exact_mod_cast (by omega : 0 < m_hi)
      rw [div_le_iff₀ hmPos]
      have hProd : 2 * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ)))) = (n : ℝ) := by
        have : (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) * (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) = (n : ℝ) := by
          rw [← Real.rpow_add hnPos, add_sub_cancel, Real.rpow_one]
        linarith [show 2 * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ)))) =
          (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) * (n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))) by ring]
      exact le_trans (le_of_eq hProd.symm) (mul_le_mul_of_nonneg_left hmGeHalf (by positivity))
    have hEachFac : ∀ x : ℝ, (1 / C_inv) * ((m_hi : ℝ) / (n : ℝ)) ≤ x →
        localAmp q.K1 (Real.log (n : ℝ)) x * (1 + 1 / x) ≤
          Real.exp q.K1 * (4 * C_inv * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ)))) := by
      intro x hx
      have hmPos : (0 : ℝ) < (m_hi : ℝ) := by exact_mod_cast (by omega : 0 < m_hi)
      have hxPos : 0 < x := lt_of_lt_of_le (by positivity) hx
      have hAmp := (localAmp_bounds q.K1_pos.le hLogPos hxPos.le).2
      have h1x : 1 / x ≤ C_inv * ((n : ℝ) / (m_hi : ℝ)) := by
        rw [div_le_iff₀ hxPos]
        have hM := mul_le_mul_of_nonneg_left hx (show 0 ≤ C_inv * ((n : ℝ) / (m_hi : ℝ)) by positivity)
        have hEq : C_inv * ((n : ℝ) / (m_hi : ℝ)) * ((1 / C_inv) * ((m_hi : ℝ) / (n : ℝ))) = 1 := by
          field_simp [hCinvPos.ne', hnPos.ne', hmPos.ne']
        linarith
      have h1Le : (1 : ℝ) ≤ 2 * C_inv * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by
        have hC1 : (1 : ℝ) ≤ C_inv := by dsimp only [C_inv]; linarith [le_max_left (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst)]
        have hP1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := Real.one_le_rpow hnGe1 (by positivity)
        nlinarith
      have hSum : 1 + 1 / x ≤ 4 * C_inv * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by
        have h2 := mul_le_mul_of_nonneg_left hRatLe hCinvPos.le
        linarith
      exact mul_le_mul hAmp hSum (by positivity) (Real.exp_pos _).le
    have hFL := hFactorLo km (by dsimp only [km]; omega) le_rfl
    have hSubEq : km - k0 = m_hi := Nat.add_sub_cancel_left k0 m_hi
    set F_bd := Real.exp q.K1 * (4 * C_inv * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))))
    have hFGe1 : 1 ≤ F_bd := by
      dsimp only [F_bd]
      have hE1 : 1 ≤ Real.exp q.K1 := Real.one_le_exp q.K1_pos.le
      have hC1 : 1 ≤ C_inv := by dsimp only [C_inv]; linarith [le_max_left (20000 * (certMassDen : ℝ)) (1 / certBeta1LoConst)]
      have hP1 : 1 ≤ (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := Real.one_le_rpow hnGe1 (by positivity)
      have h4C : 1 ≤ 4 * C_inv * (n : ℝ) ^ (p.eta1 / (16 * (q.Mfac : ℝ))) := by nlinarith
      nlinarith
    have hProd1 : (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n km (cellP i)) *
        (1 + 1 / concreteRhoCell n km (cellP i))) ≤ F_bd ^ P.card := by
      calc _ ≤ ∏ _i ∈ P, F_bd := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg km (cellP i)))))
            (fun i hi => hEachFac _ (hSubEq ▸ hFL.1 i hi))
        _ = F_bd ^ P.card := Finset.prod_const _
    have hProd2 : (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n km (cellS e) (dirS e)) *
        (1 + 1 / concreteBeta1Cell M_dir n km (cellS e) (dirS e))) ≤ F_bd ^ S1.card := by
      calc _ ≤ ∏ _e ∈ S1, F_bd := Finset.prod_le_prod₀ (fun e _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n km (cellS e) (dirS e)))))
            (fun e he => hEachFac _ (hSubEq ▸ hFL.2 e he))
        _ = F_bd ^ S1.card := Finset.prod_const _
    have hProdAll :
        (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n km (cellP i)) *
          (1 + 1 / concreteRhoCell n km (cellP i))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n km (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n km (cellS e) (dirS e))) ≤
        (Real.exp q.K1) ^ q.Mfac * (4 * C_inv) ^ q.Mfac * (n : ℝ) ^ (p.eta1 / 16) := by
      have h1 : F_bd ^ P.card * F_bd ^ S1.card ≤ F_bd ^ q.Mfac := by
        rw [← pow_add]; exact pow_le_pow_right₀ hFGe1 hCardLe
      have h2 : F_bd ^ q.Mfac = (Real.exp q.K1) ^ q.Mfac * (4 * C_inv) ^ q.Mfac * (n : ℝ) ^ (p.eta1 / 16) := by
        dsimp only [F_bd]
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnPos.le]
        have hExpEq : p.eta1 / (16 * (q.Mfac : ℝ)) * (q.Mfac : ℝ) = p.eta1 / 16 := by
          field_simp [hMfacPos.ne']
        rw [hExpEq]; ring
      exact le_trans (mul_le_mul hProd1 hProd2 (Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n km (cellS e) (dirS e))))) (by positivity))
        (h2 ▸ h1)
    have hPre : c_pre * egloEClock p n km * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((km : ℝ) / (n : ℝ))) ≤
        ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2)) * (n : ℝ) ^ (-(p.eta1 / 8)) := by
      have h1 : c_pre * egloEClock p n km ≤ ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
        mul_le_mul hCpreLe hE (egloEClock_pos p n km).le (by have := q.Bstk_pos; positivity)
      have h2 : c_pre * egloEClock p n km * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤
          ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
        le_trans (mul_le_mul_of_nonneg_left hLNeg (mul_nonneg (by linarith) (egloEClock_pos p n km).le)) (by linarith)
      have h3 := mul_le_mul h2 hExpK2 (Real.exp_pos _).le (by have := q.Bstk_pos; positivity)
      linarith only [h3]
    have hComb : gV km ≤ C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 16)) := by
      dsimp only [gV]
      have hMul := mul_le_mul hPre hProdAll (mul_nonneg
        (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg km (cellP i)))))
        (Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n km (cellS e) (dirS e))))))
        (by have := q.Bstk_pos; positivity)
      have hExpAdd : (n : ℝ) ^ (-(p.eta1 / 8)) * (n : ℝ) ^ (p.eta1 / 16) = (n : ℝ) ^ (-(p.eta1 / 16)) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      have h4Eq : (4 * C_inv) ^ q.Mfac = (2 * C_inv) ^ q.Mfac * 2 ^ q.Mfac := by
        rw [← mul_pow]; congr 1; ring
      have hRHS : ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2)) * (n : ℝ) ^ (-(p.eta1 / 8)) *
            ((Real.exp q.K1) ^ q.Mfac * (4 * C_inv) ^ q.Mfac * (n : ℝ) ^ (p.eta1 / 16)) =
          C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 16)) := by
        dsimp only [C_g_hi, C_pre_const]; rw [h4Eq]
        calc _ = ((q.Bstk : ℝ) ^ p.Mstk * Real.exp (2 * q.K2) * (Real.exp q.K1) ^ q.Mfac * (2 * C_inv) ^ q.Mfac) *
              2 ^ q.Mfac * (egloL n) ^ 15 * ((n : ℝ) ^ (-(p.eta1 / 8)) * (n : ℝ) ^ (p.eta1 / 16)) := by ring
          _ = _ := by rw [hExpAdd]
      linarith only [hMul, hRHS]
    have hFin : C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 15 * (n : ℝ) ^ (-(p.eta1 / 16)) ≤ 1 / egloL n := by
      rw [le_div_iff₀ hLPos]
      have hN1b := hN1 n hn1
      have hL16 : (egloL n) ^ 16 ≤ (Real.log (n : ℝ)) ^ 16 := pow_le_pow_left₀ hLPos.le hLLeLog 16
      have hMul : C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 16 ≤ (n : ℝ) ^ (p.eta1 / 16) := by
        have h1 : C_g_hi * 2 ^ q.Mfac ≤ C_g_hi * 2 ^ q.Mfac + 1 := by linarith
        exact le_trans (mul_le_mul h1 hL16 (by positivity) (by positivity)) hN1b
      rw [Real.rpow_neg hnPos.le]
      have hEq : C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 15 * ((n : ℝ) ^ (p.eta1 / 16))⁻¹ * egloL n =
          (C_g_hi * 2 ^ q.Mfac * (egloL n) ^ 16) / (n : ℝ) ^ (p.eta1 / 16) := by
        rw [div_eq_mul_inv]; ring
      rw [hEq, div_le_one (Real.rpow_pos_of_pos hnPos _)]; exact hMul
    exact le_trans hComb hFin
  have hSActNE : S_act.Nonempty := ⟨k0 + m_hi, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk0AddLeN),
    by omega, hAtMhi⟩⟩
  have hkActMem : k_act ∈ S_act := by dsimp only [k_act]; rw [dif_pos hSActNE]; exact Finset.min'_mem S_act hSActNE
  have hkActLe : k_act ≤ k0 + m_hi := by
    dsimp only [k_act]; rw [dif_pos hSActNE]
    exact Finset.min'_le S_act (k0 + m_hi) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk0AddLeN),
      by omega, hAtMhi⟩)
  have hkActLo : k0 + 1 ≤ k_act := (Finset.mem_filter.mp hkActMem).2.1
  have hgVActLe : gV k_act ≤ 1 / egloL n := (Finset.mem_filter.mp hkActMem).2.2
  have hkActLeN : k_act ≤ N := le_trans hkActLe hk0AddLeN
  -- Step C: Lower bound `k_act - k0 ≥ n^{1 - 0.30 * p.eta1}`!
  have hkActGap : (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((k_act - k0 : ℕ) : ℝ) := by
    -- At least ONE factor in `P ∪ S1` satisfies `0 < x ≤ C_g_lo * ((k_act - k0) / n)`!
    have hExSmall : ∃ x : ℝ, 0 < x ∧ x ≤ C_g_lo * (((k_act - k0 : ℕ) : ℝ) / (n : ℝ)) ∧
        (1 + 1 / x) ≤
          (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
            (1 + 1 / concreteRhoCell n k_act (cellP i))) *
          (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
            (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) := by
      have hPGe1 : ∀ i ∈ P, (1 : ℝ) ≤ localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
          (1 + 1 / concreteRhoCell n k_act (cellP i)) := fun i _ => by
        have hA := (localAmp_bounds q.K1_pos.le hLogPos (concreteRhoCell_nonneg (n := n) k_act (cellP i))).1
        have h0 := concreteRhoCell_nonneg (n := n) k_act (cellP i)
        have h1 : (1 : ℝ) ≤ 1 + 1 / concreteRhoCell n k_act (cellP i) := by linarith [div_nonneg zero_le_one h0]
        nlinarith
      have hSGe1 : ∀ e ∈ S1, (1 : ℝ) ≤ localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := fun e _ => by
        have h0 := concreteBeta1Cell_nonneg M_dir n k_act (cellS e) (dirS e)
        have hA := (localAmp_bounds q.K1_pos.le hLogPos h0).1
        have h1 : (1 : ℝ) ≤ 1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) := by linarith [div_nonneg zero_le_one h0]
        nlinarith
      have hProdP1 : (1 : ℝ) ≤ ∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
          (1 + 1 / concreteRhoCell n k_act (cellP i)) := by
        calc (1 : ℝ) = ∏ _i ∈ P, (1 : ℝ) := (Finset.prod_const_one).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hPGe1
      have hProdS1 : (1 : ℝ) ≤ ∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
        calc (1 : ℝ) = ∏ _e ∈ S1, (1 : ℝ) := (Finset.prod_const_one).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hSGe1
      by_cases hPNE : P.Nonempty
      · obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup P hPNE (fun i => paperRefinedCellEntryTick n p.R0 (cellP i))
        have hEqK0 : paperRefinedCellEntryTick n p.R0 (cellP iStar) = k0 := hSup.symm
        have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (cellP iStar) (hLiveP iStar hiStar)
        have hLin := concreteRhoCell_eq_linear_in_stage hkActLeN (hLiveP iStar hiStar) (hConsP iStar hiStar)
          (by rw [hEqK0]; omega) (by rw [hEqK0] at hGap; omega)
        have hVel := unifiedStageCellVel_bounds_of_live (hLiveP iStar hiStar) (hConsP iStar hiStar)
        refine ⟨concreteRhoCell n k_act (cellP iStar), ?_, ?_, ?_⟩
        · rw [hLin, hEqK0]
          have hDiffPos : (0 : ℝ) < ((k_act - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k_act - k0)
          exact mul_pos (div_pos hDiffPos hnPos) (lt_of_lt_of_le (by norm_num) hVel.1)
        · rw [hLin, hEqK0]
          have hC : (165000 : ℝ) ≤ C_g_lo := le_max_left _ _
          exact le_trans (mul_le_mul_of_nonneg_left hVel.2 (by positivity))
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC (by positivity))
        · have h1 : localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP iStar)) *
              (1 + 1 / concreteRhoCell n k_act (cellP iStar)) ≤
              ∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
                (1 + 1 / concreteRhoCell n k_act (cellP i)) := by
            rw [← Finset.mul_prod_erase P _ hiStar]
            have hRest : (1 : ℝ) ≤ ∏ i ∈ P.erase iStar, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
                (1 + 1 / concreteRhoCell n k_act (cellP i)) := by
              calc (1 : ℝ) = ∏ _i ∈ P.erase iStar, (1 : ℝ) := (Finset.prod_const_one).symm
                _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i hi => hPGe1 i (Finset.mem_of_mem_erase hi)
            exact le_mul_of_one_le_right (le_trans zero_le_one (hPGe1 iStar hiStar)) hRest
          have hA := (localAmp_bounds q.K1_pos.le hLogPos (concreteRhoCell_nonneg (n := n) k_act (cellP iStar))).1
          have hOne : 1 + 1 / concreteRhoCell n k_act (cellP iStar) ≤
              localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP iStar)) *
                (1 + 1 / concreteRhoCell n k_act (cellP iStar)) :=
            le_mul_of_one_le_left (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg (n := n) k_act (cellP iStar)))) hA
          exact le_trans (le_trans hOne h1) (le_mul_of_one_le_right (by linarith) hProdS1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hPNE
        have hk00 : k0 = 0 := by dsimp only [k0]; rw [hPNE]; simp
        have hS1NE : S1.Nonempty := Finset.card_pos.mp (by rw [hPNE, Finset.card_empty, zero_add] at hCardGe1; omega)
        obtain ⟨eStar, heStar⟩ := hS1NE
        have hB := concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkActLeN (cellS eStar) (dirS eStar)
        refine ⟨concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar), ?_, ?_, ?_⟩
        · have hkPos : (0 : ℝ) < (k_act : ℝ) := by exact_mod_cast (by omega : 0 < k_act)
          exact lt_of_lt_of_le (by positivity) hB.1
        · rw [hk00, Nat.sub_zero]
          exact le_trans hB.2.1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · have h1 : localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar)) *
              (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar)) ≤
              ∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
                (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
            rw [← Finset.mul_prod_erase S1 _ heStar]
            have hRest : (1 : ℝ) ≤ ∏ e ∈ S1.erase eStar, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
                (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
              calc (1 : ℝ) = ∏ _e ∈ S1.erase eStar, (1 : ℝ) := (Finset.prod_const_one).symm
                _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun e he => hSGe1 e (Finset.mem_of_mem_erase he)
            exact le_mul_of_one_le_right (le_trans zero_le_one (hSGe1 eStar heStar)) hRest
          have h0 : 0 ≤ concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) := le_trans (by positivity) hB.1
          have hA := (localAmp_bounds q.K1_pos.le hLogPos h0).1
          have hOne : 1 + 1 / concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) ≤
              localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar)) *
                (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar)) :=
            le_mul_of_one_le_left (add_nonneg zero_le_one (div_nonneg zero_le_one h0)) hA
          exact le_trans (le_trans hOne h1) (le_mul_of_one_le_left (by linarith) hProdP1)
    rcases hExSmall with ⟨x, hxPos, hxLe, hProdGe⟩
    have hELo := (egloEClock_bounds p (by omega : 1 < n) le_rfl hkActLeN).1
    have hK2Ge1 : 1 ≤ Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) := by
      apply Real.one_le_exp; positivity
    have hLGeInv : (Real.log (n : ℝ)) ^ (-(2 * (q.Mfac : ℝ))) ≤ (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := by
      have hSq : (egloL n) ^ (2 : ℝ) = Real.log (n : ℝ) := by
        rw [Real.rpow_two]; unfold egloL; exact Real.sq_sqrt hLogPos.le
      rw [← hSq, ← Real.rpow_mul hLPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hLGe1 (by linarith)
    have hGVLo : (n : ℝ) ^ (-(p.eta1 / 4)) * (Real.log (n : ℝ)) ^ (-(2 * (q.Mfac : ℝ))) *
        ((n : ℝ) / (C_g_lo * ((k_act - k0 : ℕ) : ℝ))) ≤ gV k_act := by
      have hInvGe : (n : ℝ) / (C_g_lo * ((k_act - k0 : ℕ) : ℝ)) ≤ 1 + 1 / x := by
        have hDiffPos : (0 : ℝ) < ((k_act - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k_act - k0)
        have hCglPos : 0 < C_g_lo := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have h1 : 1 / (C_g_lo * (((k_act - k0 : ℕ) : ℝ) / (n : ℝ))) ≤ 1 / x :=
          div_le_div_of_nonneg_left zero_le_one hxPos hxLe
        have hEq : 1 / (C_g_lo * (((k_act - k0 : ℕ) : ℝ) / (n : ℝ))) = (n : ℝ) / (C_g_lo * ((k_act - k0 : ℕ) : ℝ)) := by
          field_simp [hnPos.ne', hCglPos.ne', hDiffPos.ne']
        linarith
      have hPre0 : 0 ≤ c_pre * egloEClock p n k_act :=
        mul_nonneg (by linarith) (egloEClock_pos p n k_act).le
      have hPreGe : (n : ℝ) ^ (-(p.eta1 / 4)) * (Real.log (n : ℝ)) ^ (-(2 * (q.Mfac : ℝ))) ≤
          c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) := by
        have h1 : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ c_pre * egloEClock p n k_act :=
          le_trans hELo (le_mul_of_one_le_left (egloEClock_pos p n k_act).le hCpre1)
        have h2 := mul_le_mul h1 hLGeInv (Real.rpow_nonneg hLogPos.le _) hPre0
        exact le_trans h2 (le_mul_of_one_le_right (mul_nonneg hPre0 (Real.rpow_nonneg hLPos.le _)) hK2Ge1)
      dsimp only [gV]
      have hCglPos : 0 < C_g_lo := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have h3 := mul_le_mul hPreGe (le_trans hInvGe hProdGe) (by positivity)
        (mul_nonneg (mul_nonneg hPre0 (Real.rpow_nonneg hLPos.le _)) (Real.exp_pos _).le)
      linarith only [h3]
    have hIneq := le_trans hGVLo hgVActLe
    have hDiffPos : (0 : ℝ) < ((k_act - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k_act - k0)
    have hCglPos : 0 < C_g_lo := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hRe : (n : ℝ) ^ (1 - p.eta1 / 4) ≤ C_g_lo * (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) * ((k_act - k0 : ℕ) : ℝ) := by
      have hPow1 : (n : ℝ) ^ (-(p.eta1 / 4)) * (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) := by
        calc (n : ℝ) ^ (-(p.eta1 / 4)) * (n : ℝ)
            = (n : ℝ) ^ (-(p.eta1 / 4)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (-(p.eta1 / 4) + 1) := (Real.rpow_add hnPos _ _).symm
          _ = (n : ℝ) ^ (1 - p.eta1 / 4) := by congr 1; ring
      have hPowL : (Real.log (n : ℝ)) ^ (-(2 * (q.Mfac : ℝ))) = ((Real.log (n : ℝ)) ^ (2 * q.Mfac))⁻¹ := by
        rw [Real.rpow_neg hLogPos.le]; congr 1
        rw [show (2 : ℝ) * (q.Mfac : ℝ) = ((2 * q.Mfac : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      have h1 : (n : ℝ) ^ (1 - p.eta1 / 4) / ((Real.log (n : ℝ)) ^ (2 * q.Mfac) * (C_g_lo * ((k_act - k0 : ℕ) : ℝ))) ≤
          1 / egloL n := by
        have hEq : (n : ℝ) ^ (-(p.eta1 / 4)) * (Real.log (n : ℝ)) ^ (-(2 * (q.Mfac : ℝ))) *
              ((n : ℝ) / (C_g_lo * ((k_act - k0 : ℕ) : ℝ))) =
            (n : ℝ) ^ (1 - p.eta1 / 4) / ((Real.log (n : ℝ)) ^ (2 * q.Mfac) * (C_g_lo * ((k_act - k0 : ℕ) : ℝ))) := by
          rw [hPowL, ← hPow1]; field_simp [hLogPos.ne', hCglPos.ne', hDiffPos.ne'] <;> ring
        linarith
      have h2 := (div_le_div_iff₀ (by positivity) hLPos).mp h1
      have hLogMul : (Real.log (n : ℝ)) ^ (2 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hLLeLog (by positivity)
      have h3 : (n : ℝ) ^ (1 - p.eta1 / 4) * egloL n ≤ C_g_lo * (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) * ((k_act - k0 : ℕ) : ℝ) * egloL n := by
        have hM := mul_le_mul_of_nonneg_left hLogMul (show 0 ≤ C_g_lo * ((k_act - k0 : ℕ) : ℝ) by positivity)
        have h4 : (n : ℝ) ^ (1 - p.eta1 / 4) * egloL n ≤ (Real.log (n : ℝ)) ^ (2 * q.Mfac) * (C_g_lo * ((k_act - k0 : ℕ) : ℝ)) := by
          linarith
        have h5 : (Real.log (n : ℝ)) ^ (2 * q.Mfac) * (C_g_lo * ((k_act - k0 : ℕ) : ℝ)) ≤
            (Real.log (n : ℝ)) ^ (2 * q.Mfac) * (C_g_lo * ((k_act - k0 : ℕ) : ℝ)) * egloL n :=
          le_mul_of_one_le_right (by positivity) hLGe1
        nlinarith [h4, h5, hM]
      exact le_of_mul_le_mul_right h3 hLPos
    have hLogBd : C_g_lo * (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) ≤ (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) := by
      have hN2b := hN2 n hn2
      have hP : (Real.log (n : ℝ)) ^ (2 * q.Mfac + 1) ≤ (Real.log (n : ℝ)) ^ (2 * q.Mfac + 2) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
      exact le_trans (mul_le_mul (by linarith : C_g_lo ≤ C_g_lo + 1) hP (by positivity) (by positivity)) hN2b
    have hExpSplit : (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) =
        (n : ℝ) ^ (1 - p.eta1 / 4) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    have h4 : (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) ≤
        (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * ((k_act - k0 : ℕ) : ℝ) :=
      le_trans (le_of_eq hExpSplit) (le_trans hRe (mul_le_mul_of_nonneg_right hLogBd hDiffPos.le))
    exact le_of_mul_le_mul_right
      (by linarith only [h4, show (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) * ((k_act - k0 : ℕ) : ℝ) =
        ((k_act - k0 : ℕ) : ℝ) * (n : ℝ) ^ ((5 / 100 : ℝ) * p.eta1) by ring])
      (Real.rpow_pos_of_pos hnPos ((5 / 100 : ℝ) * p.eta1))
  -- Step D: Minimality of `k_act` + one-step doubling gives `c_step_g / egloL n ≤ gV k_act`!
  have hGtBefore : ∀ k, k0 < k → k < k_act → 1 / egloL n < gV k := by
    intro k hkLo hkLt
    by_contra hLe; push Not at hLe
    have hkMem : k ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hkLt.le hkActLeN)),
      by omega, hLe⟩
    have hMin : k_act ≤ k := by dsimp only [k_act]; rw [dif_pos hSActNE]; exact Finset.min'_le S_act k hkMem
    omega
  have hkPrevGe : certMaxStageRate / certBeta1LoConst ≤ ((k_act - 1 : ℕ) : ℝ) ∧ k0 + 1 ≤ k_act - 1 := by
    have h5 := hN5 n hn5
    have hBig : certMaxStageRate / certBeta1LoConst + 4 ≤ ((k_act - k0 : ℕ) : ℝ) := le_trans h5 hkActGap
    have hk2 : k0 + 2 ≤ k_act := by
      have : (2 : ℝ) ≤ ((k_act - k0 : ℕ) : ℝ) := by linarith [div_pos hRatePos hBetaPos]
      have : 2 ≤ k_act - k0 := by exact_mod_cast this
      omega
    refine ⟨?_, by omega⟩
    have h1 : ((k_act - k0 : ℕ) : ℝ) ≤ ((k_act - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k_act - k0 ≤ (k_act - 1) + 1)
    linarith
  have hgVActLo : c_step_g / egloL n ≤ gV k_act := by
    set k' := k_act - 1
    have hk'Succ : k' + 1 = k_act := by omega
    have hPrevGt : 1 / egloL n < gV k' := hGtBefore k' (by omega) (by omega)
    have hEInc : egloEClock p n k' ≤ egloEClock p n k_act :=
      egloEClock_mono p (by omega : 1 ≤ n) (by omega)
    have hK2Inc : Real.exp (q.K2 * ((k' : ℝ) / (n : ℝ))) ≤ Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k' ≤ k_act)) hnPos.le) hK20
    have hStepFac : ∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ → x₂ ≤ 2 * x₁ →
        (1 / (2 * Real.exp q.K1)) * (localAmp q.K1 (Real.log (n : ℝ)) x₁ * (1 + 1 / x₁)) ≤
        localAmp q.K1 (Real.log (n : ℝ)) x₂ * (1 + 1 / x₂) := by
      intro x₁ x₂ hx1 hx2 hx12
      have hA1 := (localAmp_bounds q.K1_pos.le hLogPos hx1.le).2
      have hA2 := (localAmp_bounds q.K1_pos.le hLogPos hx2.le).1
      have hInv : (1 / 2 : ℝ) * (1 + 1 / x₁) ≤ 1 + 1 / x₂ := by
        have h1 : 1 / (2 * x₁) ≤ 1 / x₂ := div_le_div_of_nonneg_left zero_le_one hx2 hx12
        have hEq : (1 / 2 : ℝ) * (1 + 1 / x₁) = 1 / 2 + 1 / (2 * x₁) := by field_simp [hx1.ne'] <;> ring
        linarith
      have h1 : (1 / (2 * Real.exp q.K1)) * (localAmp q.K1 (Real.log (n : ℝ)) x₁ * (1 + 1 / x₁)) ≤
          (1 / 2 : ℝ) * (1 + 1 / x₁) := by
        have hEq : (1 / (2 * Real.exp q.K1)) * (Real.exp q.K1 * (1 + 1 / x₁)) = (1 / 2 : ℝ) * (1 + 1 / x₁) := by
          field_simp [(Real.exp_pos q.K1).ne']
        calc _ ≤ (1 / (2 * Real.exp q.K1)) * (Real.exp q.K1 * (1 + 1 / x₁)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 (by positivity)) (by positivity)
          _ = _ := hEq
      exact le_trans h1 (le_trans hInv (le_mul_of_one_le_left (by positivity) hA2))
    have hFL' := hFactorLo k' (by omega) (by omega)
    have hFL0 := hFactorLo k_act (by omega) hkActLe
    have hProdP : (1 / (2 * Real.exp q.K1)) ^ P.card *
          (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k' (cellP i)) *
            (1 + 1 / concreteRhoCell n k' (cellP i))) ≤
        ∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
          (1 + 1 / concreteRhoCell n k_act (cellP i)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (mul_nonneg (localAmp_pos _ _ _).le
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg (n := n) k' (cellP i)))))) fun i hi => ?_
      have hx1 : 0 < concreteRhoCell n k' (cellP i) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k' - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k' - k0)
        positivity) (hFL'.1 i hi)
      have hx2 : 0 < concreteRhoCell n k_act (cellP i) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k_act - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k_act - k0)
        positivity) (hFL0.1 i hi)
      have hLe2 : concreteRhoCell n k_act (cellP i) ≤ 2 * concreteRhoCell n k' (cellP i) := by
        rw [← hk'Succ]
        have hEntLe : paperRefinedCellEntryTick n p.R0 (cellP i) ≤ k0 :=
          Finset.le_sup (f := fun j => paperRefinedCellEntryTick n p.R0 (cellP j)) hi
        dsimp only [p] at hEntLe ⊢
        exact concreteRhoCell_step_le_two_mul (by omega) (hLiveP i hi) (hConsP i hi) (by omega) (by omega)
      exact hStepFac _ _ hx1 hx2 hLe2
    have hProdS : (1 / (2 * Real.exp q.K1)) ^ S1.card *
          (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (cellS e) (dirS e)) *
            (1 + 1 / concreteBeta1Cell M_dir n k' (cellS e) (dirS e))) ≤
        ∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun e _ => mul_nonneg (by positivity) (mul_nonneg (localAmp_pos _ _ _).le
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k' (cellS e) (dirS e)))))) fun e he => ?_
      have hx1 : 0 < concreteBeta1Cell M_dir n k' (cellS e) (dirS e) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k' - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k' - k0)
        positivity) (hFL'.2 e he)
      have hx2 : 0 < concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k_act - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k_act - k0)
        positivity) (hFL0.2 e he)
      have hLe2 : concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) ≤ 2 * concreteBeta1Cell M_dir n k' (cellS e) (dirS e) := by
        rw [← hk'Succ]
        exact concreteBeta1Cell_step_le_two_mul hn hM hDiv80k hMSize hnSize hkPrevGe.1 (by omega) (cellS e) (dirS e)
      exact hStepFac _ _ hx1 hx2 hLe2
    have hCstepEq : c_step_g ≤ (1 / (2 * Real.exp q.K1)) ^ (P.card + S1.card) := by
      dsimp only [c_step_g]
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
      have hBaseLe : 1 / (2 * Real.exp q.K1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.one_le_exp q.K1_pos.le]
      exact pow_le_pow_of_le_one (by positivity) hBaseLe hCardLe
    have hGVStep : c_step_g * gV k' ≤ gV k_act := by
      dsimp only [gV]
      have hPreActNN : 0 ≤ c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) :=
        mul_nonneg (mul_nonneg (by linarith) (egloEClock_pos p n k_act).le) (Real.rpow_nonneg hLPos.le _)
      have hPreLe : c_pre * egloEClock p n k' * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k' : ℝ) / (n : ℝ))) ≤
          c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEInc (by linarith)) (Real.rpow_nonneg hLPos.le _))
          hK2Inc (Real.exp_pos _).le hPreActNN
      have hProdBoth := mul_le_mul hProdP hProdS (by
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k' (cellS e) (dirS e)))))
        (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg (n := n) k_act (cellP i)))))
      have hMulPre := mul_le_mul hPreLe hProdBoth (by
        apply mul_nonneg
        · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg (n := n) k' (cellP i)))))
        · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k' (cellS e) (dirS e))))))
        (mul_nonneg hPreActNN (Real.exp_pos _).le)
      have hReL : (1 / (2 * Real.exp q.K1)) ^ (P.card + S1.card) *
          (c_pre * egloEClock p n k' * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k' : ℝ) / (n : ℝ))) *
            (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k' (cellP i)) *
              (1 + 1 / concreteRhoCell n k' (cellP i))) *
            (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k' (cellS e) (dirS e)) *
              (1 + 1 / concreteBeta1Cell M_dir n k' (cellS e) (dirS e)))) ≤
          c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) *
            (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
              (1 + 1 / concreteRhoCell n k_act (cellP i))) *
            (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
              (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) := by
        rw [pow_add]; linarith only [hMulPre]
      have hgV'NN : 0 ≤ gV k' := by linarith [div_pos zero_lt_one hLPos, hPrevGt]
      have hStep1 : c_step_g * gV k' ≤ (1 / (2 * Real.exp q.K1)) ^ (P.card + S1.card) * gV k' :=
        mul_le_mul_of_nonneg_right hCstepEq hgV'NN
      exact le_trans hStep1 hReL
    have hCstepNN : 0 ≤ c_step_g := by dsimp only [c_step_g]; positivity
    calc c_step_g / egloL n = c_step_g * (1 / egloL n) := by ring
      _ ≤ c_step_g * gV k' := mul_le_mul_of_nonneg_left hPrevGt.le hCstepNN
      _ ≤ gV k_act := hGVStep
  -- Step E: For EVERY `k ∈ (k0, k_act]`, `P_fac(k) ≤ (1 / 100) * gV k`!
  refine ⟨hmHiGap, hk0AddLeN, hSActNE, hkActLe, hkActGap, hgVActLo, hGtBefore, fun k hkLo hkLe => ?_⟩
  have hCstepLe1 : c_step_g ≤ 1 := by
    dsimp only [c_step_g]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.one_le_exp q.K1_pos.le]))
  have hgVKLo : c_step_g / egloL n ≤ gV k := by
    by_cases hEq : k = k_act
    · exact hEq ▸ hgVActLo
    · exact le_trans (div_le_div_of_nonneg_right hCstepLe1 hLPos.le) (hGtBefore k hkLo (lt_of_le_of_ne hkLe hEq)).le
  refine ⟨hgVKLo, ?_⟩
  have hkN : k ≤ N := le_trans hkLe hkActLeN
  have hFL := hFactorLo k hkLo (le_trans hkLe hkActLe)
  -- Product identity `P_fac(k) * A_fac(k) ≤ 330001 ^ M_fac`!
  set A_fac : ℝ :=
    (∏ i ∈ P, (1 + 1 / concreteRhoCell n k (cellP i))) *
    (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)))
  set P_fac : ℝ :=
    (∏ i ∈ P, concreteRhoCell n k (cellP i)) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (cellS e) (dirS e))
  have hPA : P_fac * A_fac ≤ (330001 : ℝ) ^ q.Mfac := by
    have hP1 : (∏ i ∈ P, concreteRhoCell n k (cellP i)) * (∏ i ∈ P, (1 + 1 / concreteRhoCell n k (cellP i))) ≤
        (330001 : ℝ) ^ P.card := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (concreteRhoCell_nonneg k (cellP i))
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i))))) fun i hi => ?_
      have hxPos : 0 < concreteRhoCell n k (cellP i) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - k0)
        positivity) (hFL.1 i hi)
      have hxLe := concreteRhoCell_le_330000 hn hkN (cellP i)
      have hEq : concreteRhoCell n k (cellP i) * (1 + 1 / concreteRhoCell n k (cellP i)) =
          concreteRhoCell n k (cellP i) + 1 := by field_simp [hxPos.ne']
      linarith
    have hS1 : (∏ e ∈ S1, concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
          (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) ≤
        (330001 : ℝ) ^ S1.card := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun e he => by
        have h0 : 0 ≤ concreteBeta1Cell M_dir n k (cellS e) (dirS e) := le_trans (by positivity) (hFL.2 e he)
        positivity) fun e he => ?_
      have hxPos : 0 < concreteBeta1Cell M_dir n k (cellS e) (dirS e) := lt_of_lt_of_le (by
        have : (0 : ℝ) < ((k - k0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - k0)
        positivity) (hFL.2 e he)
      have hxLe := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkN (cellS e) (dirS e)).2.2
      have hEq : concreteBeta1Cell M_dir n k (cellS e) (dirS e) * (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)) =
          concreteBeta1Cell M_dir n k (cellS e) (dirS e) + 1 := by field_simp [hxPos.ne']
      linarith
    have hM := mul_le_mul hP1 hS1 (mul_nonneg
      (Finset.prod_nonneg fun e he => le_trans (by positivity) (hFL.2 e he))
      (Finset.prod_nonneg fun e he => by have := le_trans (by positivity) (hFL.2 e he); positivity))
      (by positivity)
    calc P_fac * A_fac ≤ (330001 : ℝ) ^ P.card * (330001 : ℝ) ^ S1.card := by dsimp only [P_fac, A_fac]; linarith only [hM]
      _ = (330001 : ℝ) ^ (P.card + S1.card) := (pow_add _ _ _).symm
      _ ≤ (330001 : ℝ) ^ q.Mfac := pow_le_pow_right₀ (by norm_num) hCardLe
  -- Upper bound `gV k ≤ (egloL n)^15 * C_pre_const * n^{-p.eta1 / 8} * A_fac`:
  have hgVUp : gV k ≤ (egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) * A_fac := by
    have hE := (egloEClock_bounds p (by omega : 1 < n) le_rfl hkN).2.1
    have hExpK2 : Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤ Real.exp (2 * q.K2) := by
      apply Real.exp_le_exp.mpr
      have hk2 : (k : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have h1 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
        have h3 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith
      nlinarith only [hk2, hK20]
    have hLNeg : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := by
      rw [Real.rpow_neg hLPos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hLGe1 (by positivity))
    have hP_amp : (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
          (1 + 1 / concreteRhoCell n k (cellP i))) ≤
        (Real.exp q.K1) ^ P.card * (∏ i ∈ P, (1 + 1 / concreteRhoCell n k (cellP i))) := by
      rw [Finset.prod_mul_distrib]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ =>
        add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i))))
      calc _ ≤ ∏ _i ∈ P, Real.exp q.K1 := Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le)
              (fun i _ => (localAmp_bounds q.K1_pos.le hLogPos (concreteRhoCell_nonneg k (cellP i))).2)
        _ = (Real.exp q.K1) ^ P.card := Finset.prod_const _
    have hS_amp : (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) ≤
        (Real.exp q.K1) ^ S1.card * (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) := by
      rw [Finset.prod_mul_distrib]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun e _ =>
        add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k (cellS e) (dirS e))))
      calc _ ≤ ∏ _e ∈ S1, Real.exp q.K1 := Finset.prod_le_prod₀ (fun _ _ => (localAmp_pos _ _ _).le)
              (fun e he => (localAmp_bounds q.K1_pos.le hLogPos (le_trans (by positivity) (hFL.2 e he))).2)
        _ = (Real.exp q.K1) ^ S1.card := Finset.prod_const _
    have hExpPow : (Real.exp q.K1) ^ P.card * (Real.exp q.K1) ^ S1.card ≤ (Real.exp q.K1) ^ q.Mfac := by
      rw [← pow_add]; exact pow_le_pow_right₀ (Real.one_le_exp q.K1_pos.le) hCardLe
    have hProdA :
        (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
          (1 + 1 / concreteRhoCell n k (cellP i))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
          (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) ≤
        (Real.exp q.K1) ^ q.Mfac * A_fac := by
      have h1 := mul_le_mul hP_amp hS_amp
        (Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k (cellS e) (dirS e)))))
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
          add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i)))))
      have hANN : 0 ≤ A_fac := mul_nonneg
        (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i))))
        (Finset.prod_nonneg fun e _ => add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k (cellS e) (dirS e))))
      have h2 := mul_le_mul_of_nonneg_right hExpPow hANN
      have hAlg :
          ((Real.exp q.K1) ^ P.card * ∏ i ∈ P, (1 + 1 / concreteRhoCell n k (cellP i))) *
          ((Real.exp q.K1) ^ S1.card * ∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) =
          ((Real.exp q.K1) ^ P.card * (Real.exp q.K1) ^ S1.card) * A_fac := by
        dsimp only [A_fac]; ring
      linarith only [h1, h2, hAlg]
    have hPre : c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) ≤
        (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2) * (n : ℝ) ^ (-(p.eta1 / 8)) := by
      have h1 : c_pre * egloEClock p n k ≤ ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
        mul_le_mul hCpreLe hE (egloEClock_pos p n k).le (by have := q.Bstk_pos; positivity)
      have h2 : c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤
          ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
        le_trans (mul_le_mul_of_nonneg_left hLNeg (mul_nonneg (by linarith) (egloEClock_pos p n k).le)) (by linarith)
      have h3 := mul_le_mul h2 hExpK2 (Real.exp_pos _).le (by have := q.Bstk_pos; positivity)
      have hEq3 : ((egloL n) ^ 15 * (q.Bstk : ℝ) ^ p.Mstk) * (n : ℝ) ^ (-(p.eta1 / 8)) * Real.exp (2 * q.K2) =
          (egloL n) ^ 15 * (q.Bstk : ℝ) ^ p.Mstk * Real.exp (2 * q.K2) * (n : ℝ) ^ (-(p.eta1 / 8)) := by ring
      linarith only [h3, hEq3]
    dsimp only [gV, C_pre_const]
    have hM := mul_le_mul hPre hProdA (mul_nonneg
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i)))))
      (Finset.prod_nonneg fun e _ => mul_nonneg (localAmp_pos _ _ _).le
        (add_nonneg zero_le_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k (cellS e) (dirS e))))))
      (by have := q.Bstk_pos; positivity)
    have hEqL : c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          ((∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
            (1 + 1 / concreteRhoCell n k (cellP i))) *
           (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
            (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)))) =
        c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
          (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
            (1 + 1 / concreteRhoCell n k (cellP i))) *
          (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
            (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))) := by ring
    have hEqR : ((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2) * (n : ℝ) ^ (-(p.eta1 / 8))) *
          ((Real.exp q.K1) ^ q.Mfac * A_fac) =
        (egloL n) ^ 15 * (((q.Bstk : ℝ) ^ p.Mstk) * Real.exp (2 * q.K2) * (Real.exp q.K1) ^ q.Mfac) *
          (n : ℝ) ^ (-(p.eta1 / 8)) * A_fac := by ring
    linarith only [hM, hEqL, hEqR]
  -- Combine `P_fac * A_fac ≤ 330001^Mfac` + `c_step_g / L ≤ gV k ≤ L^15 C_pre n^{-η₁/8} A_fac`!
  have hAPos : 0 < A_fac := mul_pos
    (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (concreteRhoCell_nonneg k (cellP i))))
    (Finset.prod_pos fun e _ => add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (concreteBeta1Cell_nonneg M_dir n k (cellS e) (dirS e))))
  have hCstepInv : c_step_g * C_step_pos = 1 := by
    dsimp only [c_step_g, C_step_pos]; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hN3b := hN3 n hn3
  have hL17 : (egloL n) ^ 17 ≤ (Real.log (n : ℝ)) ^ 17 := pow_le_pow_left₀ hLPos.le hLLeLog 17
  have hBig : 100 * (330001 : ℝ) ^ q.Mfac * C_pre_const * C_step_pos ^ 2 * (egloL n) ^ 17 ≤ (n : ℝ) ^ (p.eta1 / 8) :=
    le_trans (mul_le_mul (by linarith : 100 * (330001 : ℝ) ^ q.Mfac * C_pre_const * C_step_pos ^ 2 ≤
      100 * (330001 : ℝ) ^ q.Mfac * C_pre_const * C_step_pos ^ 2 + 1) hL17 (by positivity) (by positivity)) hN3b
  have hProdBound : P_fac * (gV k) ≤ (1 / 100 : ℝ) * (gV k) ^ 2 := by
    have h1 : P_fac * ((egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) * A_fac) ≤
        (330001 : ℝ) ^ q.Mfac * (egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) := by
      have hM := mul_le_mul_of_nonneg_right hPA (show 0 ≤ (egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) by positivity)
      linarith only [hM]
    have hPNN : 0 ≤ P_fac := mul_nonneg
      (Finset.prod_nonneg fun i _ => concreteRhoCell_nonneg k (cellP i))
      (Finset.prod_nonneg fun e he => le_trans (by positivity) (hFL.2 e he))
    have h2 : P_fac * gV k ≤ (330001 : ℝ) ^ q.Mfac * (egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) :=
      le_trans (mul_le_mul_of_nonneg_left hgVUp hPNN) h1
    have h3 : (330001 : ℝ) ^ q.Mfac * (egloL n) ^ 15 * C_pre_const * (n : ℝ) ^ (-(p.eta1 / 8)) ≤
        (1 / 100 : ℝ) * (c_step_g / egloL n) ^ 2 := by
      rw [Real.rpow_neg hnPos.le]
      have hMul := mul_le_mul_of_nonneg_left hBig (show 0 ≤ (c_step_g ^ 2 / (100 * (egloL n) ^ 2 * (n : ℝ) ^ (p.eta1 / 8))) by
        dsimp only [c_step_g]; positivity)
      have hCstepInv2 : c_step_g ^ 2 * C_step_pos ^ 2 = 1 := by
        rw [← mul_pow, hCstepInv, one_pow]
      have hLHS : c_step_g ^ 2 / (100 * (egloL n) ^ 2 * (n : ℝ) ^ (p.eta1 / 8)) *
            (100 * (330001 : ℝ) ^ q.Mfac * C_pre_const * C_step_pos ^ 2 * (egloL n) ^ 17) =
          (330001 : ℝ) ^ q.Mfac * (egloL n) ^ 15 * C_pre_const * ((n : ℝ) ^ (p.eta1 / 8))⁻¹ := by
        have h17 : (egloL n) ^ 17 = (egloL n) ^ 2 * (egloL n) ^ 15 := by ring
        rw [h17, div_eq_mul_inv, mul_inv, mul_inv]
        calc _ = (c_step_g ^ 2 * C_step_pos ^ 2) * (100 * 100⁻¹) * ((egloL n) ^ 2 * ((egloL n) ^ 2)⁻¹) *
              ((330001 : ℝ) ^ q.Mfac * (egloL n) ^ 15 * C_pre_const * ((n : ℝ) ^ (p.eta1 / 8))⁻¹) := by ring
          _ = _ := by rw [hCstepInv2, mul_inv_cancel₀ (by norm_num), mul_inv_cancel₀ (sq_pos_of_pos hLPos).ne', one_mul, one_mul, one_mul]
      have hRHS : c_step_g ^ 2 / (100 * (egloL n) ^ 2 * (n : ℝ) ^ (p.eta1 / 8)) * (n : ℝ) ^ (p.eta1 / 8) =
          (1 / 100 : ℝ) * (c_step_g / egloL n) ^ 2 := by
        field_simp [hLPos.ne', (Real.rpow_pos_of_pos hnPos (p.eta1 / 8)).ne']
      linarith only [hMul, hLHS, hRHS]
    have h4 : (1 / 100 : ℝ) * (c_step_g / egloL n) ^ 2 ≤ (1 / 100 : ℝ) * (gV k) ^ 2 := by
      have hC0 : 0 ≤ c_step_g / egloL n := by dsimp only [c_step_g]; positivity
      have hSq := pow_le_pow_left₀ hC0 hgVKLo 2
      linarith only [hSq]
    exact le_trans h2 (le_trans h3 h4)
  exact le_of_mul_le_mul_right (by linarith only [hProdBound]) (lt_of_lt_of_le (by dsimp only [c_step_g]; positivity) hgVKLo)

/-- Helper: `band1SigProbStep ≤ ∏_{σ d = true} concreteBeta1Cell` (since `0 ≤ β₀ ≤ 1`)! -/
lemma band1SigProbStep_le_prod_beta1 {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    band1SigProbStep M_dir n k c σ ≤
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
        concreteBeta1Cell M_dir n k c d := by
  unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun d : PaperBand1DirIdx R0 => σ d = true)]
  have hTrue : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
      if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
      else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) =
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
        band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d.1 (c.band1Band d) :=
    Finset.prod_congr rfl fun d hd => by simp [(Finset.mem_filter.mp hd).2]
  have hFalseLe1 : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => ¬ σ d = true),
      if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
      else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun d hd => ?_) (fun d hd => ?_)
    · rw [if_neg (Finset.mem_filter.mp hd).2]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · rw [if_neg (Finset.mem_filter.mp hd).2]; unfold band1Beta0StepGen beta0Of
      exact Real.exp_le_one_iff.mpr (by linarith [band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d))])
  have hTrueNN : 0 ≤ ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
      band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d.1 (c.band1Band d) :=
    Finset.prod_nonneg fun d _ => by
      unfold band1Beta1StepGen beta1Of
      exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  rw [hTrue]
  exact mul_le_of_le_one_right hTrueNN hFalseLe1

/-- Exact `ConResIdx` instantiation of `abstract_gV_activation_window_bounds`:
    for EVERY `r : ConResIdx ... M` (`M ≤ p.Mstk`) with `s_pl + s_1 ≥ 1` and live placed slots,
    proves `k_act ≤ k_0 + m_hi ≤ N`, `k_act - k_0 ≥ n^{1 - 0.30 η₁}`, and
    **`0 ≤ conResVRef r k ≤ (1 / 100) * conResGV q r k * conResVScale r k` for ALL `k ∈ (k_0, k_act]`**! -/
theorem conResKAct_window_bounds
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    ∃ N_act : ℕ, 8 ≤ N_act ∧ ∀ n ≥ N_act, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      ∀ (RB2 R_bdy m_micro D₀ M : ℕ) (hm : 0 < m_micro), M ≤ p.Mstk →
        ∀ (r : ConResIdx n p.R0 M_dir m_micro D₀ M),
          1 ≤ r.template.placedSlots.card + r.freeState1Count →
          (∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
          (∀ i ∈ r.template.placedSlots, ∀ j₁ : Fin 10000,
            (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
            (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150) →
          let k0 := conResK0 r
          let k_act := conResKAct (N := N) q r
          m_hi + 2 ≤ n / certMassDen ∧
          k0 + m_hi ≤ N ∧
          k_act ≤ k0 + m_hi ∧
          (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((k_act - k0 : ℕ) : ℝ) ∧
          (∀ k, k0 < k → k ≤ k_act →
            c_step_g / egloL n ≤ conResGV q r k ∧
            0 ≤ conResVRef hn M_dir RB2 R_bdy hm D₀ r k ∧
            conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤
              (1 / 100 : ℝ) * conResGV q r k * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
  let p := certScheduleBaseActual
  obtain ⟨N_act, hN8, hAbs⟩ := abstract_gV_activation_window_bounds hM hDiv80k hMSize q
  refine ⟨N_act, hN8, fun n hnGe hn => ?_⟩
  intro N m_hi RB2 R_bdy m_micro D₀ M hm hMLe r hCard1 hLiveP hConsP k0 k_act
  let S1 : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) :=
    r.freeOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  have hS1Card : S1.card = r.freeState1Count := by
    dsimp only [S1]; rw [Finset.card_sigma]; rfl
  have hS1Le : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    rw [hS1Card]
    have hPlLe : r.template.placedSlots.card ≤ r.pathLen := r.template.placedSlots_card_le
    have hPathLe : r.pathLen ≤ p.Mstk := by
      dsimp only [p] at hMLe ⊢; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    have hS1B : r.freeState1Count ≤ r.freeOpenSlots.card * q.D := by
      unfold ConResIdx.freeState1Count
      calc _ ≤ ∑ _i ∈ r.freeOpenSlots, q.D := Finset.sum_le_sum fun i _ =>
              le_trans (Finset.card_le_univ _) hQD
        _ = r.freeOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
    unfold ScheduleBase.DEMParams.Mfac
    have hMul : r.freeOpenSlots.card * q.D ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D hOpLe
    nlinarith
  have hLGe1 : (1 : ℝ) ≤ egloL n := by
    unfold egloL; apply Real.one_le_sqrt.mpr
    have hE1 : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE1
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have h1 : 1 ≤ q.Bstk := by
      have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast h1
  have h1Le : (1 : ℝ) ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1)
      (mul_le_mul (one_le_pow₀ hLGe1) (one_le_pow₀ hBGe1) zero_le_one (by positivity))
  have hProdS1Eq : ∀ k, (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
        (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) =
      ∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := fun k => by
    dsimp only [S1]; rw [Finset.prod_sigma]
  have hProdBetaEq : ∀ k, (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) =
      ∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d := fun k => by
    dsimp only [S1]; rw [Finset.prod_sigma]
  have hGVEq : ∀ k, conResGV q r k =
      (1 : ℝ) * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.placedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := fun k => by
    unfold conResGV; rw [one_mul, hProdS1Eq k]
  have hNotZero : ¬ (conResK0 r = 0 ∧ r.template.placedSlots.card = 0 ∧ r.freeState1Count = 0) := by
    rintro ⟨_, h1, h2⟩; omega
  have hKActEq : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k => k0 + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := by
    dsimp only [k_act]; unfold conResKAct; rw [if_neg hNotZero]
  have hMain := hAbs n hnGe hn r.template.placedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) 1
    (by omega) hS1Le le_rfl h1Le hLiveP hConsP
  dsimp only [p] at hGVEq hMain
  simp_rw [← hGVEq] at hMain
  have hKActEq' : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k =>
          (r.template.placedSlots.sup fun i =>
            paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) + 1 ≤ k ∧
          conResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := hKActEq
  rw [← hKActEq'] at hMain
  rcases hMain with ⟨hGap, hAddN, _, hActLe, hActGap, _, _, hAllK⟩
  refine ⟨hGap, hAddN, hActLe, hActGap, fun k hkLo hkLe => ?_⟩
  rcases hAllK k hkLo hkLe with ⟨hgLo, hPF⟩
  refine ⟨hgLo, ?_, ?_⟩
  · unfold conResVRef
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg n)))
    refine Finset.prod_nonneg fun i _ => mul_nonneg ?_ (Real.exp_pos _).le
    unfold band1SigProbStep
    refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  · unfold conResVRef conResVScale
    have hPlSplit : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOpSplit : (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      rw [Finset.prod_mul_distrib, hProdBetaEq k]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => band1SigProbStep_le_prod_beta1 M_dir n k _ _)
      unfold band1SigProbStep; refine Finset.prod_nonneg fun d _ => ?_
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    have hFloor0 : 0 ≤ conResGeoFloor r := by
      have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      cases r <;> unfold conResGeoFloor <;> positivity
    have hCardLe : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) ≤
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by linarith
    have hScaleNN : 0 ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hPlSplit]
    calc ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.freeOpenSlots,
              band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))
        ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
            ((∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
             (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
          apply mul_le_mul _ hOpSplit
            (Finset.prod_nonneg fun i _ => mul_nonneg (by
              unfold band1SigProbStep; refine Finset.prod_nonneg fun d _ => ?_
              split_ifs
              · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
              · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
              (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)
                (Finset.prod_nonneg fun _ _ => by positivity)))
          exact mul_le_mul_of_nonneg_right hCardLe (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)
            (Finset.prod_nonneg fun _ _ => by positivity))
      _ = ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) *
            ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
             (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by ring
      _ ≤ ((1 / 100 : ℝ) * conResGV q r k) * _ := mul_le_mul_of_nonneg_right hPF hScaleNN
      _ = _ := by ring

/-- Exact `StkResIdx` instantiation of `abstract_gV_activation_window_bounds`! -/
theorem stkResKAct_window_bounds
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    ∃ N_act : ℕ, 8 ≤ N_act ∧ ∀ n ≥ N_act, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      ∀ (RB2 m_micro D₀ : ℕ) (hm : 0 < m_micro),
        ∀ (r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
          1 ≤ r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count →
          (∀ i ∈ r.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
          (∀ i ∈ r.template.nonRootPlacedSlots, ∀ j₁ : Fin 10000,
            (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
            (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150) →
          let k0 := stkResK0 r
          let k_act := stkResKAct (N := N) q r
          m_hi + 2 ≤ n / certMassDen ∧
          k0 + m_hi ≤ N ∧
          k_act ≤ k0 + m_hi ∧
          (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((k_act - k0 : ℕ) : ℝ) ∧
          (∀ k, k0 < k → k ≤ k_act →
            c_step_g / egloL n ≤ stkResGV q r k ∧
            0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ∧
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ≤
              (1 / 100 : ℝ) * stkResGV q r k * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
  let p := certScheduleBaseActual
  obtain ⟨N_act, hN8, hAbs⟩ := abstract_gV_activation_window_bounds hM hDiv80k hMSize q
  refine ⟨N_act, hN8, fun n hnGe hn => ?_⟩
  intro N m_hi RB2 m_micro D₀ hm r hCard1 hLiveP hConsP k0 k_act
  let S1 : Finset (Σ _ : Fin (2 * (r.len.1 + 1) + 1), PaperBand1DirIdx p.R0) :=
    r.template.nonRootOpenSlots.sigma fun i => Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  have hS1Card : S1.card = r.template.nonRootState1Count := by
    dsimp only [S1]; rw [Finset.card_sigma]; rfl
  have hS1Le : r.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac := by
    rw [hS1Card]
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ r.pathLen := by
      rw [r.template.nonRootPlacedSlots_eq_placedSlots]; exact r.template.placedSlots_card_le
    have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p]; unfold StkResIdx.pathLen; have := r.len.2; omega
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp only [p]; have := r.len.2; omega)
    have hS1B : r.template.nonRootState1Count ≤ r.template.nonRootOpenSlots.card * q.D := by
      unfold Band3PathTemplateRes.nonRootState1Count
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun i _ =>
              le_trans (Finset.card_le_univ _) hQD
        _ = r.template.nonRootOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
    unfold ScheduleBase.DEMParams.Mfac
    have hMul : r.template.nonRootOpenSlots.card * q.D ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right q.D hOpLe
    nlinarith
  have hLGe1 : (1 : ℝ) ≤ egloL n := by
    unfold egloL; apply Real.one_le_sqrt.mpr
    have hE1 : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE1
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have h1 : 1 ≤ q.Bstk := by have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast h1
  have hCpre1 : (1 : ℝ) ≤ stkCV q n r.pathLen := by
    unfold stkCV
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul (one_le_pow₀ hLGe1) (one_le_pow₀ hBGe1) zero_le_one (by positivity))
  have hCpreLe : stkCV q n r.pathLen ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) := by
    unfold stkCV
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBGe1 (Nat.sub_le p.Mstk r.pathLen)) (by positivity)
  have hProdS1Eq : ∀ k, (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
        (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) =
      ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := fun k => by
    dsimp only [S1]; rw [Finset.prod_sigma]
  have hProdBetaEq : ∀ k, (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) =
      ∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d := fun k => by
    dsimp only [S1]; rw [Finset.prod_sigma]
  have hGVEq : ∀ k, stkResGV q r k =
      stkCV q n r.pathLen * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := fun k => by
    unfold stkResGV; rw [hProdS1Eq k]
  have hNotZero : ¬ (stkResK0 r = 0 ∧ r.template.nonRootPlacedSlots.card = 0 ∧ r.template.nonRootState1Count = 0) := by
    rintro ⟨_, h1, h2⟩; omega
  have hKActEq : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k => k0 + 1 ≤ k ∧ stkResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := by
    dsimp only [k_act]; unfold stkResKAct; rw [if_neg hNotZero]
  have hMain := hAbs n hnGe hn r.template.nonRootPlacedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (stkCV q n r.pathLen)
    (by omega) hS1Le hCpre1 hCpreLe hLiveP hConsP
  dsimp only [p] at hGVEq hMain
  simp_rw [← hGVEq] at hMain
  have hKActEq' : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k =>
          (r.template.nonRootPlacedSlots.sup fun i =>
            paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) + 1 ≤ k ∧
          stkResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := hKActEq
  rw [← hKActEq'] at hMain
  rcases hMain with ⟨hGap, hAddN, _, hActLe, hActGap, _, _, hAllK⟩
  refine ⟨hGap, hAddN, hActLe, hActGap, fun k hkLo hkLe => ?_⟩
  rcases hAllK k hkLo hkLe with ⟨hgLo, hPF⟩
  refine ⟨hgLo, ?_, ?_⟩
  · unfold stkResVRef
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg n)))
    refine Finset.prod_nonneg fun i _ => mul_nonneg ?_ (Real.exp_pos _).le
    unfold band1SigProbStep
    refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  · unfold stkResVRef stkResVScale
    have hPlSplit : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hOpSplit : (∏ i ∈ r.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      rw [Finset.prod_mul_distrib, hProdBetaEq k]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => band1SigProbStep_le_prod_beta1 M_dir n k _ _)
      unfold band1SigProbStep; refine Finset.prod_nonneg fun d _ => ?_
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    have hFloor0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r
    have hCardLe : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by linarith
    have hScaleNN : 0 ≤ (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
        (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hPlSplit]
    calc ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
            ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
            (∏ i ∈ r.template.nonRootOpenSlots,
              band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))
        ≤ (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
            ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
            ((∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
          apply mul_le_mul _ hOpSplit
            (Finset.prod_nonneg fun i _ => mul_nonneg (by
              unfold band1SigProbStep; refine Finset.prod_nonneg fun d _ => ?_
              split_ifs
              · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
              · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
              (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)
                (Finset.prod_nonneg fun _ _ => by positivity)))
          exact mul_le_mul_of_nonneg_right hCardLe (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _)
            (Finset.prod_nonneg fun _ _ => by positivity))
      _ = ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) *
            ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
             (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by ring
      _ ≤ ((1 / 100 : ℝ) * stkResGV q r k) * _ := mul_le_mul_of_nonneg_right hPF hScaleNN
      _ = _ := by ring

/-! ### 4. Unified Upper-Only `SeqGridFailEvent` Discharge (All `1 ≤ m₁ ≤ m_hi`!) -/

/-- **UNIFIED UPPER-ONLY `SeqGridFailEvent` & COORDINATE PROBABILITY DISCHARGE**:
    Works for EVERY window length `1 ≤ m₁ ≤ mFull` with `m_eff := max m₁ m_pad`!
    Sets `D_lo := 0`, `L_lo := 0`, `ρ_min := 1/2`, `D_hi c := ⌈8 * μ_hi c⌉`,
    `L_mid c := ⌈16 * μ_hi c * n^{100}⌉` (where `μ_c c ≤ μ_hi c` and `μ_lo_min ≤ μ_hi c` with `2 ≤ μ_lo_min`),
    giving `F4 = F5 = F6 = False`, `μ_grid.probOf (SeqGridFailEvent ...) ≤ m₁ * (1/2)^R_rej + 2 * |A_win| * exp(-μ_lo_min / 8)`,
    and `seqGridProbHi ≤ 17 * μ_hi c / |F_c|` for every `c ∈ A_win`! -/
theorem seqGrid_upperOnly_params_discharge
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (hn10 : 10 ≤ n)
    (μ_hi : {c : C // c ∈ A_win} → ℝ) {μ_lo_min : ℝ} (hMin2 : 2 ≤ μ_lo_min)
    (hμLo : ∀ c, μ_lo_min ≤ μ_hi c)
    (hμDom : ∀ c : {c : C // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ μ_hi c)
    (R_rej : ℕ) :
    let ρ_min : ℝ := 1 / 2
    let p_c : {c : C // c ∈ A_win} → ℝ := fun c =>
      1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))
    let D_lo : {c : C // c ∈ A_win} → ℕ := fun _ => 0
    let D_hi : {c : C // c ∈ A_win} → ℕ := fun c => Nat.ceil (8 * μ_hi c)
    let L_lo : {c : C // c ∈ A_win} → ℕ := fun _ => 0
    let L_mid : {c : C // c ∈ A_win} → ℕ := fun c => Nat.ceil (16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ)))
    have hpc0 : ∀ c, 0 ≤ p_c c := fun c => by dsimp only [p_c]; positivity
    have hpc1 : ∀ c, p_c c ≤ 1 := fun c => by
      dsimp only [p_c]
      have hF1 : (1 : ℝ) ≤ ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
        exact_mod_cast (hFNe c.1 c.2).card_pos
      have hn100 : (1 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      rw [div_le_one (by positivity)]; nlinarith
    let μ_grid := seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤
      (m₁ : ℝ) * (1 / 2 : ℝ) ^ R_rej +
      2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) ∧
    (∀ (c : {c : C // c ∈ A_win}) (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ≤
        17 * μ_hi c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) := by
  intro ρ_min p_c D_lo D_hi L_lo L_mid hpc0 hpc1 μ_grid
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn100Pos : (0 : ℝ) < (n : ℝ) ^ (100 : ℕ) := pow_pos hnPos 100
  have hn100Ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := by
    have h1 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    calc (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (10 : ℝ) ^ (100 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (n : ℝ) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 100
  constructor
  · -- Bound `F1`, `F2`, `F3` directly (`F4 = F5 = F6 = False` since `D_lo = 0, L_lo = 0`)!
    have hF1 : μ_grid.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
        (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ≤ (m₁ : ℝ) * (1 / 2 : ℝ) ^ R_rej := by
      have hEq := seqGridProbSpace_seq_marginal_eq spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe L_lo L_mid
        p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
        (fun ω => (ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
          ∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
            (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st)
      have hSwap : μ_grid.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
            (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ≤
          μ_grid.probOf (fun s => (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true ∧
            ∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
              (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) :=
        μ_grid.probOf_mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
      have hEx := seqRejPathSpace_exhaust_prob_le spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin (m₁ * R_rej)
        (ρ_min := ρ_min) (by dsimp only [ρ_min]; norm_num) (by dsimp only [ρ_min]; norm_num)
      have h12 : (1 - ρ_min) = (1 / 2 : ℝ) := by dsimp only [ρ_min]; norm_num
      rw [h12] at hEx
      exact le_trans hSwap (le_of_eq_of_le hEq hEx)
    have hF2 : μ_grid.probOf (fun s => ∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧
        D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ≤
        (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) := by
      have hExpQuarter : Real.exp (1 / 4 : ℝ) ≤ 1 + 1 / 4 + (1 / 4 : ℝ) ^ 2 := by
        by_contra hGt; push Not at hGt
        have hPow : (1 + 1 / 4 + (1 / 4 : ℝ) ^ 2) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hGt (by norm_num) (by norm_num)
        have hE4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hE4] at hPow
        have := Real.exp_one_lt_d9
        norm_num at hPow
        linarith
      have hDom : (1 - ρ_min) * Real.exp (1 / 4 : ℝ) < 1 := by dsimp only [ρ_min]; linarith
      have hMLe2 : (ρ_min * Real.exp (1 / 4 : ℝ)) / (1 - (1 - ρ_min) * Real.exp (1 / 4 : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; dsimp only [ρ_min]; linarith
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(μ_lo_min / 8)) := by
            refine le_trans (μ_grid.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
            have hEq := seqGridProbSpace_seq_marginal_eq spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe L_lo L_mid
              p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
              (fun ω => (∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
                (ω ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
                (D_hi c : ℝ) ≤ (((ω ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 : ℝ))
            have hSub : μ_grid.probOf (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧
                  D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ≤
                μ_grid.probOf (fun s => (∀ t : Fin m₁, SeqGridGoodDens spec st₀ k₀ ρ_min t.1
                  (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st) ∧
                  (D_hi c : ℝ) ≤ (((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1 : ℝ)) :=
              μ_grid.probOf_mono fun _ ⟨h1, h2⟩ => ⟨h1, Nat.cast_le.mpr h2⟩
            have hPtr := seqRejPathSpace_ptr_upper_prob_le spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin (m₁ * R_rej) c
              (ρ_min := ρ_min) (lam := 1 / 4) (D_hi := (D_hi c : ℝ))
              (by dsimp only [ρ_min]; norm_num) (by dsimp only [ρ_min]; norm_num)
              (by norm_num : (0 : ℝ) ≤ 1 / 4) hDom
            refine le_trans (le_trans hSub (le_of_eq_of_le hEq hPtr)) (Real.exp_le_exp.mpr ?_)
            have hDGe : 8 * μ_hi c ≤ (D_hi c : ℝ) := Nat.le_ceil _
            have hμ0 : 0 ≤ ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0 :=
              Finset.sum_nonneg fun t _ => by split_ifs with h; exact spec.hp0 _ _ h; exact le_rfl
            have hMGe1 : 1 ≤ (ρ_min * Real.exp (1 / 4 : ℝ)) / (1 - (1 - ρ_min) * Real.exp (1 / 4 : ℝ)) := by
              rw [le_div_iff₀ (by linarith)]; dsimp only [ρ_min]
              linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
            have hTerm2 : ((ρ_min * Real.exp (1 / 4 : ℝ)) / (1 - (1 - ρ_min) * Real.exp (1 / 4 : ℝ)) - 1) *
                (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ μ_hi c := by
              calc _ ≤ (2 - 1) * μ_hi c := mul_le_mul (by linarith) (hμDom c) hμ0 (by norm_num)
                _ = μ_hi c := by ring
            have hμHi := hμLo c
            linarith
        _ = (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hF3 : μ_grid.probOf (fun s => ∃ c : {c : C // c ∈ A_win},
        (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ≤
        (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(μ_lo_min / 8)) := by
            refine le_trans (μ_grid.probOf_exists_univ_le _) (Finset.sum_le_sum fun c _ => ?_)
            have hSub : μ_grid.probOf (fun s => (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c) ≤
                μ_grid.probOf (fun s => ((extractSF (L_lo c + L_mid c) (s.grid c)).length : ℝ) ≤ (D_hi c : ℝ)) :=
              μ_grid.probOf_mono fun _ h => Nat.cast_le.mpr h.le
            refine le_trans hSub ?_
            dsimp only [μ_grid]
            rw [seqGridProbSpace_grid_marginal_one spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
              p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 c
              (fun gc => ((extractSF (L_lo c + L_mid c) gc).length : ℝ) ≤ (D_hi c : ℝ))]
            have hFPos : 0 < Fintype.card {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1} := by
              rw [Fintype.card_coe]; exact (hFNe c.1 c.2).card_pos
            have hCh := bernGrid_extractSF_lower hFPos (L_lo c + L_mid c) (hpc0 c) (hpc1 c)
              (by norm_num : (0 : ℝ) ≤ 1 / 4) (D_hi c : ℝ)
            simp only [Fintype.card_coe] at hCh
            refine le_trans hCh (Real.exp_le_exp.mpr ?_)
            have hFPosR : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos
            have hPowLo : 1 - ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c ≤
                (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1) := by
              have h1 := one_sub_pow_le_linear (hpc0 c) (hpc1 c) ((st₀.openSet ∩ spec.cellPts c.1).card - 1)
              have hSubLe : (((st₀.openSet ∩ spec.cellPts c.1).card - 1 : ℕ) : ℝ) ≤
                  ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by exact_mod_cast Nat.sub_le _ 1
              have hMul := mul_le_mul_of_nonneg_right hSubLe (hpc0 c)
              linarith
            have hFpEq : ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c = 1 / ((n : ℝ) ^ (100 : ℕ)) := by
              dsimp only [p_c]; field_simp [hFPosR.ne', hn100Pos.ne']
            have hQsfLo : (3 / 4 : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤
                ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                  (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)) := by
              rw [← mul_assoc, hFpEq]
              have hInvLe : 1 / ((n : ℝ) ^ (100 : ℕ)) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn100Ge4
              have h1 : (3 / 4 : ℝ) ≤ (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1) := by
                rw [hFpEq] at hPowLo; linarith
              calc (3 / 4 : ℝ) / ((n : ℝ) ^ (100 : ℕ)) = (1 / ((n : ℝ) ^ (100 : ℕ))) * (3 / 4 : ℝ) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
            have hLmidGe : 16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ)) ≤ (((L_lo c + L_mid c : ℕ) : ℝ)) := by
              dsimp only [L_lo, L_mid]; rw [zero_add]; exact Nat.le_ceil _
            have hProdGe : 12 * μ_hi c ≤ (((L_lo c + L_mid c : ℕ) : ℝ)) *
                (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                  (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))) := by
              have hμNN : 0 ≤ μ_hi c := by linarith [hμLo c]
              calc 12 * μ_hi c = (16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ))) * ((3 / 4 : ℝ) / ((n : ℝ) ^ (100 : ℕ))) := by
                    field_simp [hn100Pos.ne'] <;> ring
                _ ≤ _ := mul_le_mul hLmidGe hQsfLo (by positivity) (by positivity)
            have hDLe : (D_hi c : ℝ) ≤ 8 * μ_hi c + 1 := (Nat.ceil_lt_add_one (by have := hμLo c; linarith)).le
            have hExpNeg : Real.exp (-(1 / 4 : ℝ)) - 1 ≤ -(3 / 16 : ℝ) := by
              have := exp_neg_le_one_sub_add_sq (t := 1 / 4) (by norm_num); linarith
            have hTerm1 : (Real.exp (-(1 / 4 : ℝ)) - 1) *
                ((((L_lo c + L_mid c : ℕ) : ℝ)) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                  (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)))) ≤
                -(3 / 16 : ℝ) * (12 * μ_hi c) := by
              have hA := mul_le_mul_of_nonpos_left hProdGe (by linarith : Real.exp (-(1 / 4 : ℝ)) - 1 ≤ 0)
              have hB := mul_le_mul_of_nonneg_right hExpNeg (show 0 ≤ 12 * μ_hi c by have := hμLo c; linarith)
              linarith
            have hμHi := hμLo c
            linarith
        _ = (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hSub : μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤
        μ_grid.probOf (fun s =>
          (SeqGridGoodDensAll hmLe ρ_min s ∧ (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true) ∨
          (∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧ D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ∨
          (∃ c : {c : C // c ∈ A_win}, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c)) :=
      μ_grid.probOf_mono fun s h => by
        unfold SeqGridFailEvent at h
        rcases h with h1 | h2 | h3 | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, t, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · exact absurd hc (Nat.not_lt_zero _)
        · have hLen : (extractSF 0 (seqGridLeftBlock s.grid c)).length = 0 := rfl
          dsimp only [D_lo, L_lo] at hc; rw [hLen] at hc; exact absurd hc (Nat.lt_irrefl 0)
        · exact Fin.elim0 t
    have hU1 := μ_grid.probOf_or_le
      (fun s => SeqGridGoodDensAll hmLe ρ_min s ∧ (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).anyExhaust = true)
      (fun s => (∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧ D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1) ∨
        (∃ c : {c : C // c ∈ A_win}, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c))
    have hU2 := μ_grid.probOf_or_le
      (fun s => ∃ c : {c : C // c ∈ A_win}, SeqGridGoodDensAll hmLe ρ_min s ∧ D_hi c ≤ ((s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).ptr c).1)
      (fun s => ∃ c : {c : C // c ∈ A_win}, (extractSF (L_lo c + L_mid c) (s.grid c)).length < D_hi c)
    linarith
  · -- Coordinate upper probability bound `seqGridProbHi ≤ 17 * μ_hi c / |F_c|`!
    intro c x
    change 1 - (1 - p_c c) ^ (L_lo c + L_mid c) ≤ 17 * μ_hi c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
    have hLin := one_sub_pow_le_linear (hpc0 c) (hpc1 c) (L_lo c + L_mid c)
    have hFPosR : (0 : ℝ) < ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos
    have hLmidLe : (((L_lo c + L_mid c : ℕ) : ℝ)) ≤ 16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ)) + 1 := by
      dsimp only [L_lo, L_mid]; rw [zero_add]
      have hμNN : 0 ≤ μ_hi c := by linarith [hμLo c]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h1Le : (1 : ℝ) ≤ μ_hi c * ((n : ℝ) ^ (100 : ℕ)) := by have := hμLo c; nlinarith
    have hProd : (((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c ≤ 17 * μ_hi c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
      dsimp only [p_c]
      calc (((L_lo c + L_mid c : ℕ) : ℝ)) * (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ))))
          ≤ (17 * μ_hi c * ((n : ℝ) ^ (100 : ℕ))) * (1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 17 * μ_hi c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := by
            field_simp [hFPosR.ne', hn100Pos.ne']
    exact le_trans hLin hProd

/-! ### 5. Exact Deterministic `k ≤ k_0` Equality (`V = v_ref`) -/

/-- For EVERY positive-weight trajectory `ω` and EVERY `k ≤ conResK0 r`, `conResRawCount r (ω k) = conResVRef r k`
    identically (both `= 0` when `s_pl + s_1 ≥ 1`, and both `= |conResGeo r|` at `k = 0` when `s_pl = 0 ∧ s_1 = 0`)! -/
theorem conRes_eq_vRef_of_le_k0 {n N : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M : ℕ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hCons : ∀ i ∈ r.template.placedSlots, ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) (hkLe : k.1 ≤ conResK0 r) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) =
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 := by
  have hInit : ω 0 = initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0) := by
    by_contra hNe; unfold pathWeight at hPos; rw [if_neg hNe, zero_mul] at hPos; exact lt_irrefl 0 hPos
  by_cases hPlNE : r.template.placedSlots.Nonempty
  · rw [conRes_eq_zero_of_le_k0 hn M_dir RB2 R_bdy hm D₀ M hN r hPlNE ω hPos k hkLe]
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
      (fun i => paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    have hkLeStar : k.1 ≤ paperRefinedCellEntryTick n certScheduleBaseActual.R0
        (band3RegionResCell (r.template.region iStar)) := by
      unfold conResK0 at hkLe; rw [hSup] at hkLe; exact hkLe
    have hRho0 : concreteRhoCell n k.1 (band3RegionResCell (r.template.region iStar)) = 0 :=
      concreteRhoCell_eq_zero_of_le_entryTick (le_trans (Nat.le_of_lt_succ k.2) hN) (hCons iStar hiStar) hkLeStar
    unfold conResVRef
    rw [Finset.prod_eq_zero hiStar (by rw [hRho0, zero_div]), mul_zero, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hPlNE
    have hk00 : conResK0 r = 0 := by unfold conResK0; rw [hPlNE]; simp
    have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hk0; rw [hInit]; simp only [Fin.val_zero]
    by_cases hS1 : r.freeState1Count = 0
    · -- `s_pl = 0 ∧ s_1 = 0` at `k = 0`: every `f ∈ conResGeo` is valid in `initFullState`, and `v_ref = |conResGeo|`!
      have hAllFalse : ∀ i ∈ r.freeOpenSlots, ∀ d, r.template.sig i d = false := by
        intro i hi d
        have hCard0 : (Finset.univ.filter fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d' = true).card = 0 := by
          unfold ConResIdx.freeState1Count at hS1
          exact (Finset.sum_eq_zero_iff.mp hS1) i hi
        have hNotT : r.template.sig i d ≠ true := fun hT => by
          have : d ∈ Finset.univ.filter (fun d' => r.template.sig i d' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, hT⟩
          rw [Finset.card_eq_zero.mp hCard0] at this; exact Finset.notMem_empty _ this
        cases h : r.template.sig i d <;> simp_all
      have hLHS : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) =
          ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) := by
        unfold conResRawCount band3PathCountRes
        have hAllV : ∀ f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r,
            IsBand3StateValidRes r.template r.isPinnedSlot
              (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) f := fun f _ => by
          refine ⟨fun i _ hT => ?_, fun i hNP hF => ?_⟩
          · exfalso; have hM : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT⟩
            rw [hPlNE] at hM; exact Finset.notMem_empty _ hM
          · refine ⟨Finset.mem_univ _, ?_⟩
            funext d
            have hiOp : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩, hNP⟩
            rw [hAllFalse i hiOp d]
            unfold siteStateSig initFullState; simp
        rw [Finset.sum_congr rfl (fun f hf => by rw [if_pos (hAllV f hf)]), Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have hRHS : conResVRef hn M_dir RB2 R_bdy hm D₀ r 0 =
          ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) := by
        unfold conResVRef
        rw [hPlNE, Finset.prod_empty, mul_one,
            Finset.prod_eq_one (fun i hi => by
              rw [band1SigProbStep_zero_false_eq_one M_dir n _ _ (hAllFalse i hi), concreteQSlCell_zero_eq_one, mul_one]),
            mul_one]
      rw [hLHS, hRHS]
    · -- `s_pl = 0 ∧ s_1 ≥ 1` at `k = 0`: both `conResRawCount` and `conResVRef` vanish!
      have hEx : ∃ i ∈ r.freeOpenSlots, ∃ d, r.template.sig i d = true := by
        by_contra hNone; push Not at hNone
        apply hS1; unfold ConResIdx.freeState1Count
        refine Finset.sum_eq_zero fun i hi => Finset.card_eq_zero.mpr ?_
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact hNone i hi d
      rcases hEx with ⟨iStar, hiStar, dStar, hdStar⟩
      have hLHS : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) = 0 := by
        unfold conResRawCount band3PathCountRes
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [if_neg]; intro hV
        have hNP : ¬ r.isPinnedSlot iStar := (Finset.mem_filter.mp hiStar).2
        have hF : r.template.isPlaced iStar = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2
        have hSig := congrFun (hV.2 iStar hNP hF).2 dStar
        rw [hdStar] at hSig; unfold siteStateSig initFullState at hSig; simp at hSig
      have hRHS : conResVRef hn M_dir RB2 R_bdy hm D₀ r 0 = 0 := by
        unfold conResVRef
        have hSig0 : band1SigProbStep M_dir n 0 (band3RegionResCell (r.template.region iStar)) (r.template.sig iStar) = 0 := by
          unfold band1SigProbStep
          refine Finset.prod_eq_zero (Finset.mem_univ dStar) ?_
          rw [if_pos hdStar]; unfold band1Beta1StepGen
          rw [band1CumLoadStepGen_zero, band1ParamOfLoad_zero]; unfold beta1Of; simp
        rw [Finset.prod_eq_zero hiStar (by rw [hSig0, zero_mul]), mul_zero]
      rw [hLHS, hRHS]

/-- Exact deterministic `k ≤ stkResK0 r` equality for `StkResIdx` (`stkResRawCount r (ω k) = stkResVRef r k`)! -/
theorem stkRes_eq_vRef_of_le_k0 {n N : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (hN : N ≤ Nat.floor (certMass * (n : ℝ)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hCons : ∀ i ∈ r.template.nonRootPlacedSlots, ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < pathWeight (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N ω)
    (k : Fin (N + 1)) (hkLe : k.1 ≤ stkResK0 r) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r (ω k) =
      stkResVRef hn M_dir RB2 hm D₀ M_stk r k.1 := by
  have hInit : ω 0 = initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0) := by
    by_contra hNe; unfold pathWeight at hPos; rw [if_neg hNe, zero_mul] at hPos; exact lt_irrefl 0 hPos
  by_cases hPlNE : r.template.nonRootPlacedSlots.Nonempty
  · rw [stkRes_eq_zero_of_le_k0 hn M_dir RB2 hm D₀ M_stk hN r hPlNE ω hPos k hkLe]
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
      (fun i => paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    have hkLeStar : k.1 ≤ paperRefinedCellEntryTick n certScheduleBaseActual.R0
        (band3RegionResCell (r.template.region iStar)) := by
      unfold stkResK0 at hkLe; rw [hSup] at hkLe; exact hkLe
    have hRho0 : concreteRhoCell n k.1 (band3RegionResCell (r.template.region iStar)) = 0 :=
      concreteRhoCell_eq_zero_of_le_entryTick (le_trans (Nat.le_of_lt_succ k.2) hN) (hCons iStar hiStar) hkLeStar
    unfold stkResVRef
    rw [Finset.prod_eq_zero hiStar (by rw [hRho0, zero_div]), mul_zero, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hPlNE
    have hk00 : stkResK0 r = 0 := by unfold stkResK0; rw [hPlNE]; simp
    have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hk0; rw [hInit]; simp only [Fin.val_zero]
    by_cases hS1 : r.template.nonRootState1Count = 0
    · have hAllFalse : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d, r.template.sig i d = false := by
        intro i hi d
        have hCard0 : (Finset.univ.filter fun d' : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d' = true).card = 0 := by
          unfold Band3PathTemplateRes.nonRootState1Count at hS1
          exact (Finset.sum_eq_zero_iff.mp hS1) i hi
        have hNotT : r.template.sig i d ≠ true := fun hT => by
          have : d ∈ Finset.univ.filter (fun d' => r.template.sig i d' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, hT⟩
          rw [Finset.card_eq_zero.mp hCard0] at this; exact Finset.notMem_empty _ this
        cases h : r.template.sig i d <;> simp_all
      have hLHS : stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) =
          ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) := by
        unfold stkResRawCount
        have hAllV : ∀ f ∈ stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r,
            IsStkStateValidRes r.template (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) f := fun f _ => by
          refine ⟨fun i hi0 hT => ?_, fun i hi0 hF => ?_⟩
          · exfalso
            have hM : i ∈ r.template.nonRootPlacedSlots :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT⟩, hi0⟩
            rw [hPlNE] at hM; exact Finset.notMem_empty _ hM
          · refine ⟨Finset.mem_univ _, ?_⟩
            funext d
            have hiOp : i ∈ r.template.nonRootOpenSlots :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩, hi0⟩
            rw [hAllFalse i hiOp d]; unfold siteStateSig initFullState; simp
        rw [Finset.sum_congr rfl (fun f hf => by rw [if_pos (hAllV f hf)]), Finset.sum_const, nsmul_eq_mul, mul_one]
      have hRHS : stkResVRef hn M_dir RB2 hm D₀ M_stk r 0 =
          ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) := by
        unfold stkResVRef
        rw [hPlNE, Finset.prod_empty, mul_one,
            Finset.prod_eq_one (fun i hi => by
              rw [band1SigProbStep_zero_false_eq_one M_dir n _ _ (hAllFalse i hi), concreteQSlCell_zero_eq_one, mul_one]),
            mul_one]
      rw [hLHS, hRHS]
    · have hEx : ∃ i ∈ r.template.nonRootOpenSlots, ∃ d, r.template.sig i d = true := by
        by_contra hNone; push Not at hNone
        apply hS1; unfold Band3PathTemplateRes.nonRootState1Count
        refine Finset.sum_eq_zero fun i hi => Finset.card_eq_zero.mpr ?_
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact hNone i hi d
      rcases hEx with ⟨iStar, hiStar, dStar, hdStar⟩
      have hLHS : stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) = 0 := by
        unfold stkResRawCount
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [if_neg]; intro hV
        have hi0 : iStar.1 ≠ 0 := (Finset.mem_filter.mp hiStar).2
        have hF : r.template.isPlaced iStar = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2
        have hSig := congrFun (hV.2 iStar hi0 hF).2 dStar
        rw [hdStar] at hSig; unfold siteStateSig initFullState at hSig; simp at hSig
      have hRHS : stkResVRef hn M_dir RB2 hm D₀ M_stk r 0 = 0 := by
        unfold stkResVRef
        have hSig0 : band1SigProbStep M_dir n 0 (band3RegionResCell (r.template.region iStar)) (r.template.sig iStar) = 0 := by
          unfold band1SigProbStep
          refine Finset.prod_eq_zero (Finset.mem_univ dStar) ?_
          rw [if_pos hdStar]; unfold band1Beta1StepGen
          rw [band1CumLoadStepGen_zero, band1ParamOfLoad_zero]; unfold beta1Of; simp
        rw [Finset.prod_eq_zero hiStar (by rw [hSig0, zero_mul]), mul_zero]
      rw [hLHS, hRHS]

end NoThreeInLine.Closure
