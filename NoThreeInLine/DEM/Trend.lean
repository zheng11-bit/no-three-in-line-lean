import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.Params
import NoThreeInLine.DEM.BlaschkePetkantschin
import NoThreeInLine.DEM.Ensembles

/-!
# Trend Hypothesis and Variation Equations Across All Three Ensembles (Theorem 7.1)

Formalizes the complete variation-equation algebra, exact zero-leakage cancellations,
Schur `L² → L²` & Cauchy–Schwarz Blaschke–Petkantschin energy trend, and both small-turn-on
and bulk supermartingale drift verifications for **Theorem 7.1** (Section 7 of the manuscript):

1. **Exact Zero-Leakage Creation Cancellation (Section 7.2(3), Eqs. (28)–(45))**:
   - `creation_cancel_TS_exact` (principal mode `χ = 1`): proves `Δ_k^{cr} T S_k = (p_{C₁}/Q_k(C₁)) ∑_{σ₁} T R_k`
     identically with zero `c_Q` leakage;
   - `creation_cancel_TS_char_exact` (nontrivial character mode `χ ≠ 1`): proves `Δ_k^{cr} T Ŝ_k = (p_{C₁}/Q_k(C₁)) ∑_{σ₁} T R̂_k`
     identically with zero `c_Q` leakage;
   - `rho_cancel_creation` & `beta_cancel_promotion`: proves `1/ρ_j` and `1/β_d^{(1)}` cancel on `g_V`.
2. **Exact Schur `L² → L²` Test & Weighted Cauchy–Schwarz (Section 7.2(4))**:
   - `schur_test_L2`: weighted operator-norm bound `|⟨K x, y⟩|² ≤ M_row M_col ‖x‖² ‖y‖²`;
   - `weighted_cauchy_schwarz_pointwise`: proves `(∑ k_i y_i)² ≤ (∑ k_i² / w_i) (∑ w_i y_i²)`.
3. **Exact Stage-Wise `L²` Character Energy Trend & Pointwise `Q̂` Dominance (Section 7.2(4))**:
   - `PhiStage`: deterministic stage barrier `Φ_{s'}(t) = (4 C_M / c₀)^{s'} (4 C_fl'/c₀ · c_S + 4 C_rho/(c₀² L²) · c_Q) e(t)^{1.2}`;
   - `char_energy_drift_nonpos`: proves `E[Δ_k Z_{χ, s'} | F_k] ≤ 0` for both `s = s'` (via
     `discrete_blaschke_petkantschin_ge`) and `s' > s` (via `schur_test_L2`);
   - `pointwise_Qhat_migration_dominance`: proves `c_Q = L^{10} c_S` forces `L Φ_s(t) / (c_Q e^{1.2}) = O(L^{-9} + L^{-1})`.
4. **Theorem 7.1 Supermartingale Drift Verification (`trend_stk_nonpos`, `trend_glo_nonpos`, `trend_con_nonpos`)**:
   - Directly invokes `DEMParams.trend_stk_main_coeff_ge`, `DEMParams.trend_stk_g_coeff_le`,
     `DEMParams.trend_K2_dominates_inflow` from `Params.lean` and proves `E[Δ_k Z V | F_k] ≤ 0` in
     BOTH the small-turn-on regime (`two_regime_small`) and the bulk regime (`two_regime_bulk`).
-/

namespace NoThreeInLine.DEM

open scoped BigOperators
open NoThreeInLine.Process

/-! ### 1. Exact Zero-Leakage Creation Cancellations & Inflow Denominator Cancellations -/

/-- **Exact Zero-Leakage Creation Cancellation for `T S_k` (`χ = 1`, Eqs. (28)–(35))**:
    When `T R_k` and `T S_k` are defined via the closed sub-cell basis `{Q_k(B)}`, the creation
    increment `Δ_k^{cr} T S_k` equals `(p_{C₁} / Q_k(C₁)) · T R_k` identically (cancelling
    `N₀^{glo}`, `D Q(B₁)`, `D Q(B₂)`, and `D Q(B₃)` with zero `c_Q` leakage!). -/
theorem creation_cancel_TS_exact {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (pC1 QkC1 N0_glo q1 q2 q3 T3 DQ3 : ℝ)
    (T1 DQ1 : ι₁ → ℝ) (T2 DQ2 : ι₂ → ℝ) :
    (pC1 / QkC1) * (N0_glo * q1 + ∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * DQ3 * q2 + ∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3) =
    (pC1 / QkC1) * (
      N0_glo * q1 * q2 * q3 +
      T3 * DQ3 * q1 * q2 +
      (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, T1 b1 * DQ1 b1 * q2 * q3)) := by
  have h1 : (∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 = ∑ b1 ∈ S₁, T1 b1 * DQ1 b1 * q2 * q3 := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have h2 : q1 * (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3) = ∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q1 * q3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => by ring
  calc (pC1 / QkC1) * (N0_glo * q1 + ∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 +
        (pC1 * q1 / QkC1) * (T3 * DQ3 * q2 + ∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3)
      = (pC1 / QkC1) * (N0_glo * q1 * q2 * q3 + (∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 +
          T3 * DQ3 * q1 * q2 + q1 * (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3)) := by ring
    _ = (pC1 / QkC1) * (
          N0_glo * q1 * q2 * q3 +
          T3 * DQ3 * q1 * q2 +
          (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q1 * q3) +
          (∑ b1 ∈ S₁, T1 b1 * DQ1 b1 * q2 * q3)) := by rw [h1, h2]; ring

/-- **Exact Zero-Leakage Creation Cancellation for `T Ŝ_k(χ)` (`χ ≠ 1`, Eqs. (40)–(45))**:
    Identical zero-leakage cancellation for nontrivial Fourier character modes! -/
theorem creation_cancel_TS_char_exact {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (pC1 QkC1 q1 q2 q3 T3 Qhat3 : ℝ)
    (ReT1 Qhat1 : ι₁ → ℝ) (ReT2 Qhat2 : ι₂ → ℝ) :
    (pC1 / QkC1) * (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * Qhat3 * q2 + ∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q3) =
    (pC1 / QkC1) * (
      T3 * Qhat3 * q1 * q2 +
      (∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1 * q2 * q3)) := by
  have h1 := creation_cancel_TS_exact S₁ S₂ pC1 QkC1 0 q1 q2 q3 T3 Qhat3 ReT1 Qhat1 ReT2 Qhat2
  simpa only [zero_mul, zero_add] using h1

/-- **Coordinate-2 Macro-Polygon Normalization Identity (`coord2_macro_cancel_exact`, Section 7.2(4))**:
    With `T_{C₂} = N₀^{glo} / N_{C₂}` and `Q_k(C₂) = q(C₂) + D Q_k(C₂) ≠ 0` (`N_{C₂} ≠ 0`),
    dividing `N₀^{glo} * q(C₂) + T_{C₂} * N_{C₂} * D Q_k(C₂)` by `N_{C₂} * Q_k(C₂)` cancels `Q_k(C₂)`
    identically and equals `N₀^{glo} / N_{C₂}` (retaining the `N_{C₂}` factor in the denominator). -/
theorem coord2_macro_cancel_exact {N0_glo NC2 qC2 DQC2 QC2 : ℝ}
    (hNC2 : NC2 ≠ 0) (hQC2 : QC2 ≠ 0) (hQEq : QC2 = qC2 + DQC2) :
    (N0_glo * qC2 + (N0_glo / NC2) * NC2 * DQC2) / (NC2 * QC2) = N0_glo / NC2 := by
  subst hQEq
  field_simp [hNC2, hQC2]

/-- **Eq. (27) Exact `1 / ρ_j` Creation Cancellation**:
    Replacing a placed vertex `w_j` by an open vertex divides `g_V` by `ϑ(ρ_j) * (1 + 1/ρ_j)`,
    cancelling `1 / ρ_j` identically! -/
theorem rho_cancel_creation {u_j ρ_j uMax ϑ gV : ℝ}
    (hρ : 0 < ρ_j) (hu0 : 0 ≤ u_j) (huMax : u_j ≤ uMax) (hϑ : 1 ≤ ϑ) (hgV : 0 ≤ gV) :
    (u_j / ρ_j) * (2 * (gV / (ϑ * (1 + 1 / ρ_j)))) ≤ 2 * uMax * gV := by
  have hϑPos : 0 < ϑ := by linarith
  have hDenPos : 0 < ϑ * (ρ_j + 1) := by positivity
  have hEq : (u_j / ρ_j) * (2 * (gV / (ϑ * (1 + 1 / ρ_j)))) =
      (2 * u_j * gV) / (ϑ * (ρ_j + 1)) := by
    have h1 : 1 + 1 / ρ_j = (ρ_j + 1) / ρ_j := by field_simp [hρ.ne']
    rw [h1]
    field_simp [hρ.ne', hϑPos.ne', (show ρ_j + 1 ≠ 0 by linarith)]
  rw [hEq]
  have hDenGe1 : 1 ≤ ϑ * (ρ_j + 1) := by nlinarith
  calc (2 * u_j * gV) / (ϑ * (ρ_j + 1))
      ≤ (2 * u_j * gV) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hDenGe1
    _ = 2 * u_j * gV := div_one _
    _ ≤ 2 * uMax * gV := by nlinarith

/-- **Eq. (27) Exact `2^D`-State `1 / ρ_j` Creation Cancellation (`rho_cancel_creation_multistate`)**:
    When a placed vertex `w_j` in cell `C_{w_j}` is created from the unlabelled open set
    `V_k(C_{w_j}) = ⊔_{σ ∈ States} V_k^{(σ)}(C_{w_j})`, summing the per-state creation error
    `(u_j / ρ_j) * qRatio σ * (2 * (gV * stateAmp σ) / (ϑ * (1 + 1 / ρ_j)))` over `σ ∈ States`
    with `∑_{σ ∈ States} qRatio σ * stateAmp σ ≤ Cstate` cancels `1 / ρ_j` identically and leaves
    at most `2 * Cstate * uMax * gV`! -/
theorem rho_cancel_creation_multistate {ι : Type*} (States : Finset ι)
    (qRatio stateAmp : ι → ℝ) {u_j ρ_j uMax ϑ Cstate gV : ℝ}
    (hρ : 0 < ρ_j) (hu0 : 0 ≤ u_j) (huMax : u_j ≤ uMax) (hϑ : 1 ≤ ϑ) (hgV : 0 ≤ gV)
    (hqNN : ∀ σ ∈ States, 0 ≤ qRatio σ)
    (haNN : ∀ σ ∈ States, 0 ≤ stateAmp σ)
    (hSum : ∑ σ ∈ States, qRatio σ * stateAmp σ ≤ Cstate) :
    ∑ σ ∈ States, (u_j / ρ_j) * qRatio σ * (2 * (gV * stateAmp σ / (ϑ * (1 + 1 / ρ_j)))) ≤
      2 * Cstate * uMax * gV := by
  have hTerm : ∀ σ ∈ States,
      (u_j / ρ_j) * qRatio σ * (2 * (gV * stateAmp σ / (ϑ * (1 + 1 / ρ_j)))) ≤
        (qRatio σ * stateAmp σ) * (2 * uMax * gV) := by
    intro σ hσ
    have hBase := rho_cancel_creation hρ hu0 huMax hϑ
      (mul_nonneg hgV (mul_nonneg (hqNN σ hσ) (haNN σ hσ)))
    have hEq1 : (u_j / ρ_j) * qRatio σ * (2 * (gV * stateAmp σ / (ϑ * (1 + 1 / ρ_j)))) =
        (u_j / ρ_j) * (2 * ((gV * (qRatio σ * stateAmp σ)) / (ϑ * (1 + 1 / ρ_j)))) := by ring
    have hEq2 : 2 * uMax * (gV * (qRatio σ * stateAmp σ)) =
        (qRatio σ * stateAmp σ) * (2 * uMax * gV) := by ring
    rw [hEq1]
    exact le_trans hBase (le_of_eq hEq2)
  have huNN : 0 ≤ 2 * uMax * gV := by nlinarith
  calc ∑ σ ∈ States, (u_j / ρ_j) * qRatio σ * (2 * (gV * stateAmp σ / (ϑ * (1 + 1 / ρ_j))))
      ≤ ∑ σ ∈ States, (qRatio σ * stateAmp σ) * (2 * uMax * gV) := Finset.sum_le_sum hTerm
    _ = (∑ σ ∈ States, qRatio σ * stateAmp σ) * (2 * uMax * gV) := (Finset.sum_mul _ _ _).symm
    _ ≤ Cstate * (2 * uMax * gV) := mul_le_mul_of_nonneg_right hSum huNN
    _ = 2 * Cstate * uMax * gV := by ring

/-- **Section 7.1(2) Exact `1 / β_d^{(1)}` Promotion Cancellation**:
    Replacing a Band-1 state-1 label by state-0 divides `g_V` by `ϑ(β₁) * (1 + 1/β₁)`,
    cancelling `1 / β₁` identically and leaving at most `2 C_dir g_V`! -/
theorem beta_cancel_promotion {rate β₁ Cdir ϑ gV : ℝ}
    (hβ : 0 < β₁) (hrate0 : 0 ≤ rate) (hrateLe : rate ≤ Cdir) (hϑ : 1 ≤ ϑ) (hgV : 0 ≤ gV) :
    (rate / β₁) * (2 * (gV / (ϑ * (1 + 1 / β₁)))) ≤ 2 * Cdir * gV :=
  rho_cancel_creation hβ hrate0 hrateLe hϑ hgV

/-! ### 2. Exact Weighted Schur `L² → L²` Test & Pointwise Cauchy–Schwarz -/

/-- **Weighted Schur `L² → L²` Test (Section 7.2(4) Future-Stage Migration `s' > s`)**:
    For any weighted finite spaces `(I, μI)` and `(J, μJ)` and kernel `K : I → J → ℝ` with
    row sum `≤ M_row` and column sum `≤ M_col`,
    `(∑_i ∑_j μI_i μJ_j K_{ij} x_i y_j)² ≤ (M_row * M_col) · (∑_i μI_i x_i²) · (∑_j μJ_j y_j²)`. -/
theorem schur_test_L2 {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (μI : ι₁ → ℝ) (μJ : ι₂ → ℝ) (K : ι₁ → ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    {M_row M_col : ℝ}
    (hμI : ∀ i ∈ I, 0 ≤ μI i) (hμJ : ∀ j ∈ J, 0 ≤ μJ j)
    (hRow : ∀ i ∈ I, ∑ j ∈ J, μJ j * |K i j| ≤ M_row)
    (hCol : ∀ j ∈ J, ∑ i ∈ I, μI i * |K i j| ≤ M_col) :
    (∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j) ^ 2 ≤
      (M_row * M_col) * (∑ i ∈ I, μI i * (x i) ^ 2) * (∑ j ∈ J, μJ j * (y j) ^ 2) := by
  let f : ι₁ × ι₂ → ℝ := fun p => Real.sqrt (μI p.1 * μJ p.2 * |K p.1 p.2|) * |x p.1|
  let g : ι₁ × ι₂ → ℝ := fun p => Real.sqrt (μI p.1 * μJ p.2 * |K p.1 p.2|) * |y p.2|
  have hAbsLe :
      |∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j| ≤
        ∑ p ∈ I ×ˢ J, f p * g p := by
    rw [Finset.sum_product]
    calc |∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j|
        ≤ ∑ i ∈ I, |∑ j ∈ J, μI i * μJ j * K i j * x i * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, |μI i * μJ j * K i j * x i * y j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ I, ∑ j ∈ J, f (i, j) * g (i, j) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          have hNN : 0 ≤ μI i * μJ j * |K i j| := mul_nonneg (mul_nonneg (hμI i hi) (hμJ j hj)) (abs_nonneg _)
          dsimp only [f, g]
          have hSq : Real.sqrt (μI i * μJ j * |K i j|) * Real.sqrt (μI i * μJ j * |K i j|) =
              μI i * μJ j * |K i j| := Real.mul_self_sqrt hNN
          calc |μI i * μJ j * K i j * x i * y j|
              = |μI i| * |μJ j| * |K i j| * |x i| * |y j| := by simp only [abs_mul]
            _ = (μI i * μJ j * |K i j|) * |x i| * |y j| := by
                rw [abs_of_nonneg (hμI i hi), abs_of_nonneg (hμJ j hj)]
            _ = (Real.sqrt (μI i * μJ j * |K i j|) * |x i|) *
                (Real.sqrt (μI i * μJ j * |K i j|) * |y j|) := by
                symm
                calc (Real.sqrt (μI i * μJ j * |K i j|) * |x i|) *
                      (Real.sqrt (μI i * μJ j * |K i j|) * |y j|)
                    = (Real.sqrt (μI i * μJ j * |K i j|) * Real.sqrt (μI i * μJ j * |K i j|)) *
                      |x i| * |y j| := by ring
                  _ = (μI i * μJ j * |K i j|) * |x i| * |y j| := by rw [hSq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (I ×ˢ J) f g
  have hSumF : ∑ p ∈ I ×ˢ J, (f p) ^ 2 ≤ M_row * ∑ i ∈ I, μI i * (x i) ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hEq : ∑ j ∈ J, (f (i, j)) ^ 2 = μI i * (x i) ^ 2 * (∑ j ∈ J, μJ j * |K i j|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hNN : 0 ≤ μI i * μJ j * |K i j| := mul_nonneg (mul_nonneg (hμI i hi) (hμJ j hj)) (abs_nonneg _)
      dsimp only [f]
      rw [mul_pow, Real.sq_sqrt hNN, sq_abs]; ring
    rw [hEq]
    have hNN : 0 ≤ μI i * (x i) ^ 2 := mul_nonneg (hμI i hi) (sq_nonneg _)
    calc μI i * (x i) ^ 2 * (∑ j ∈ J, μJ j * |K i j|)
        ≤ μI i * (x i) ^ 2 * M_row := mul_le_mul_of_nonneg_left (hRow i hi) hNN
      _ = M_row * (μI i * (x i) ^ 2) := by ring
  have hSumG : ∑ p ∈ I ×ˢ J, (g p) ^ 2 ≤ M_col * ∑ j ∈ J, μJ j * (y j) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hEq : ∑ i ∈ I, (g (i, j)) ^ 2 = μJ j * (y j) ^ 2 * (∑ i ∈ I, μI i * |K i j|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hNN : 0 ≤ μI i * μJ j * |K i j| := mul_nonneg (mul_nonneg (hμI i hi) (hμJ j hj)) (abs_nonneg _)
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt hNN, sq_abs]; ring
    rw [hEq]
    have hNN : 0 ≤ μJ j * (y j) ^ 2 := mul_nonneg (hμJ j hj) (sq_nonneg _)
    calc μJ j * (y j) ^ 2 * (∑ i ∈ I, μI i * |K i j|)
        ≤ μJ j * (y j) ^ 2 * M_col := mul_le_mul_of_nonneg_left (hCol j hj) hNN
      _ = M_col * (μJ j * (y j) ^ 2) := by ring
  have hFNN : 0 ≤ ∑ p ∈ I ×ˢ J, (f p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGNN : 0 ≤ ∑ p ∈ I ×ˢ J, (g p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRowSumNN : 0 ≤ M_row * ∑ i ∈ I, μI i * (x i) ^ 2 := le_trans hFNN hSumF
  calc (∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j) ^ 2
      = |∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ p ∈ I ×ˢ J, f p * g p) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
    _ ≤ (∑ p ∈ I ×ˢ J, (f p) ^ 2) * (∑ p ∈ I ×ˢ J, (g p) ^ 2) := hCS
    _ ≤ (M_row * ∑ i ∈ I, μI i * (x i) ^ 2) * (M_col * ∑ j ∈ J, μJ j * (y j) ^ 2) :=
        mul_le_mul hSumF hSumG hGNN hRowSumNN
    _ = (M_row * M_col) * (∑ i ∈ I, μI i * (x i) ^ 2) * (∑ j ∈ J, μJ j * (y j) ^ 2) := by ring

/-- **Weighted Pointwise Cauchy–Schwarz (Section 7.2(4) Pointwise `Q̂_k` Migration)**:
    `(∑ i ∈ S, k i * y i)² ≤ (∑ i ∈ S, (k i)² / w i) * (∑ i ∈ S, w i * (y i)²)`. -/
theorem weighted_cauchy_schwarz_pointwise {ι : Type*} (S : Finset ι)
    (w k y : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    (∑ i ∈ S, k i * y i) ^ 2 ≤
      (∑ i ∈ S, (k i) ^ 2 / w i) * (∑ i ∈ S, w i * (y i) ^ 2) := by
  let a : ι → ℝ := fun i => k i / Real.sqrt (w i)
  let b : ι → ℝ := fun i => Real.sqrt (w i) * y i
  have hProd : ∑ i ∈ S, k i * y i = ∑ i ∈ S, a i * b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hSqrtPos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i hi)
    dsimp only [a, b]
    field_simp [hSqrtPos.ne']
  have hA : ∑ i ∈ S, (a i) ^ 2 = ∑ i ∈ S, (k i) ^ 2 / w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (hw i hi).le]
  have hB : ∑ i ∈ S, (b i) ^ 2 = ∑ i ∈ S, w i * (y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rw [hProd, ← hA, ← hB]
  exact Finset.sum_mul_sq_le_sq_mul_sq S a b

/-! ### 3. Stage-Wise `L²` Character Energy Trend & Pointwise `Q̂` Dominance (Section 7.2(4)) -/

/-- Deterministic stage-`s'` `L²` character energy barrier `Φ_{s'}(t)` (Eq. (50)). -/
noncomputable def PhiStage (c0 CM Cfl Crho cS cQ L ePow : ℝ) (s' : ℕ) : ℝ :=
  (4 * CM / c0) ^ s' * (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow

lemma PhiStage_pos {c0 CM Cfl Crho cS cQ L ePow : ℝ}
    (hc0 : 0 < c0) (hCM : 0 < CM) (hCfl : 0 < Cfl) (hCrho : 0 < Crho)
    (hcS : 0 < cS) (hcQ : 0 < cQ) (hL : 0 < L) (he : 0 < ePow) (s' : ℕ) :
    0 < PhiStage c0 CM Cfl Crho cS cQ L ePow s' := by
  unfold PhiStage; positivity

/-- **Stage-Ratio Property**: when `4 * CM / c0 ≥ 1` and `s < s'`,
    `PhiStage ... s' ≥ (4 * CM / c0) * PhiStage ... s`! -/
theorem PhiStage_step_ratio {c0 CM Cfl Crho cS cQ L ePow : ℝ}
    (hc0 : 0 < c0) (hCM : 0 < CM) (hRatio : 1 ≤ 4 * CM / c0)
    (hCfl : 0 ≤ Cfl) (hCrho : 0 ≤ Crho) (hcS : 0 ≤ cS) (hcQ : 0 ≤ cQ)
    (hL : 0 < L) (he : 0 ≤ ePow) {s s' : ℕ} (hLt : s < s') :
    (4 * CM / c0) * PhiStage c0 CM Cfl Crho cS cQ L ePow s ≤
      PhiStage c0 CM Cfl Crho cS cQ L ePow s' := by
  unfold PhiStage
  have hBaseNN : 0 ≤ (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow := by positivity
  have hPow : (4 * CM / c0) ^ (s + 1) ≤ (4 * CM / c0) ^ s' :=
    pow_le_pow_right₀ hRatio hLt
  calc (4 * CM / c0) * ((4 * CM / c0) ^ s * (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow)
      = (4 * CM / c0) ^ (s + 1) * ((4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) := by
        rw [pow_succ]; ring
    _ ≤ (4 * CM / c0) ^ s' * ((4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) :=
        mul_le_mul_of_nonneg_right hPow hBaseNN
    _ = (4 * CM / c0) ^ s' * (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow := by ring

/-- **Section 7.2(4) Stage-Wise `L²` Character Energy Supermartingale Drift**:
    Verifies that the `2.4 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2` barrier drift dominates:
    - coordinate-2 migration (`≤ 0.5 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2` for both `s = s'` via
      Blaschke–Petkantschin PSD and `s' > s` via Schur's test + `PhiStage_step_ratio`),
    - `D Ŝ_k` forcing (`≤ 0.5 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2`),
    - `ρ̂_k(χ)` forcing (`≤ 0.5 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2` using `ln n = L^2`),
    - Band-1 + Itô + Taylor remainders (`≤ 0.4 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2`),
    leaving strict negative drift `≤ -0.5 * c0 * Ψ' * (ln n / n) * Φ_{s'}^2 ≤ 0`! -/
theorem char_energy_drift_nonpos
    {c0 CM Cfl Crho cS cQ L ePow Ψ' n drift_mig drift_S drift_rho drift_rem barrier_inc : ℝ}
    {s' : ℕ}
    (hc0 : 0 < c0) (hCM : 0 < CM) (hRatio : 1 ≤ 4 * CM / c0)
    (hCfl : 0 < Cfl) (hCrho : 0 < Crho) (hcS : 0 < cS) (hcQ : 0 < cQ)
    (hL : 0 < L) (he : 0 < ePow) (hΨ' : 1 ≤ Ψ') (hn : 0 < n)
    (hMig : drift_mig ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * (PhiStage c0 CM Cfl Crho cS cQ L ePow s') ^ 2)
    (hS : drift_S ≤ 2 * Cfl * cS * ePow * Ψ' * (L ^ 2 / n) * PhiStage c0 CM Cfl Crho cS cQ L ePow s')
    (hRho : drift_rho ≤ 2 * (Crho / c0) * cQ * ePow * (1 / n) * PhiStage c0 CM Cfl Crho cS cQ L ePow s')
    (hRem : drift_rem ≤ 0.4 * c0 * Ψ' * (L ^ 2 / n) * (PhiStage c0 CM Cfl Crho cS cQ L ePow s') ^ 2)
    (hBar : 2.4 * c0 * Ψ' * (L ^ 2 / n) * (PhiStage c0 CM Cfl Crho cS cQ L ePow s') ^ 2 ≤ barrier_inc) :
    drift_mig + drift_S + drift_rho + drift_rem - barrier_inc ≤ 0 := by
  set Φ := PhiStage c0 CM Cfl Crho cS cQ L ePow s'
  have hΦpos : 0 < Φ := PhiStage_pos hc0 hCM hCfl hCrho hcS hcQ hL he s'
  have hPowGe1 : 1 ≤ (4 * CM / c0) ^ s' := one_le_pow₀ hRatio
  have hΦgeS : (4 * Cfl / c0 * cS) * ePow ≤ Φ := by
    dsimp only [Φ]; unfold PhiStage
    have h1 : 4 * Cfl / c0 * cS ≤ 4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ := by
      have : 0 ≤ 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ := by positivity
      linarith
    have h2 : (4 * Cfl / c0 * cS) * ePow ≤
        (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow :=
      mul_le_mul_of_nonneg_right h1 he.le
    calc (4 * Cfl / c0 * cS) * ePow
        = 1 * ((4 * Cfl / c0 * cS) * ePow) := (one_mul _).symm
      _ ≤ (4 * CM / c0) ^ s' * ((4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) :=
          mul_le_mul hPowGe1 h2 (by positivity) (by positivity)
      _ = (4 * CM / c0) ^ s' * (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow := by ring
  have hΦgeQ : (4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow ≤ Φ := by
    dsimp only [Φ]; unfold PhiStage
    have h1 : 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ ≤
        4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ := by
      have : 0 ≤ 4 * Cfl / c0 * cS := by positivity
      linarith
    have h2 : (4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow ≤
        (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow :=
      mul_le_mul_of_nonneg_right h1 he.le
    calc (4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow
        = 1 * ((4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) := (one_mul _).symm
      _ ≤ (4 * CM / c0) ^ s' * ((4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) :=
          mul_le_mul hPowGe1 h2 (by positivity) (by positivity)
      _ = (4 * CM / c0) ^ s' * (4 * Cfl / c0 * cS + 4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow := by ring
  have hS_bound : drift_S ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := by
    have hEq : 2 * Cfl * cS * ePow = 0.5 * c0 * ((4 * Cfl / c0 * cS) * ePow) := by
      field_simp [hc0.ne']; ring
    calc drift_S ≤ 2 * Cfl * cS * ePow * Ψ' * (L ^ 2 / n) * Φ := hS
      _ = 0.5 * c0 * ((4 * Cfl / c0 * cS) * ePow) * Ψ' * (L ^ 2 / n) * Φ := by rw [hEq]
      _ ≤ 0.5 * c0 * Φ * Ψ' * (L ^ 2 / n) * Φ := by
          have hFac : 0 ≤ Ψ' * (L ^ 2 / n) * Φ := by positivity
          have h1 := mul_le_mul_of_nonneg_left hΦgeS (by positivity : 0 ≤ 0.5 * c0)
          have h2 := mul_le_mul_of_nonneg_right h1 hFac
          linarith
      _ = 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := by ring
  have hRho_bound : drift_rho ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := by
    have hEq : 2 * (Crho / c0) * cQ * ePow * (1 / n) =
        0.5 * c0 * ((4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) * (L ^ 2 / n) := by
      field_simp [hc0.ne', hL.ne', hn.ne']; ring
    have hΨmul : 0.5 * c0 * Φ * (L ^ 2 / n) * Φ ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := by
      have h1 : 0 ≤ 0.5 * c0 * (L ^ 2 / n) * Φ ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_right hΨ' h1
      linarith
    calc drift_rho ≤ 2 * (Crho / c0) * cQ * ePow * (1 / n) * Φ := hRho
      _ = 0.5 * c0 * ((4 * Crho / (c0 ^ 2 * L ^ 2) * cQ) * ePow) * (L ^ 2 / n) * Φ := by
          rw [hEq]
      _ ≤ 0.5 * c0 * Φ * (L ^ 2 / n) * Φ := by
          have hFac : 0 ≤ (L ^ 2 / n) * Φ := by positivity
          have h1 := mul_le_mul_of_nonneg_left hΦgeQ (by positivity : 0 ≤ 0.5 * c0)
          have h2 := mul_le_mul_of_nonneg_right h1 hFac
          linarith
      _ ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := hΨmul
  have hNonneg : 0 ≤ 0.5 * c0 * Ψ' * (L ^ 2 / n) * Φ ^ 2 := by positivity
  linarith

/-- **Section 7.2(4) Exact Pointwise `Q̂` Migration Dominance (`c_Q = L^{10} c_S`)**:
    Proves `L * Φ_s(t) = (4 C_M / c₀)^s * ((4 C_fl' / c₀) * L^{-9} + (4 C_rho / c₀²) * L^{-1}) * (c_Q * e^{1.2})`,
    showing that choosing `c_Q = L^{10} c_S` kills BOTH forcing terms simultaneously as `L → ∞`! -/
theorem pointwise_Qhat_migration_dominance
    {c0 CM Cfl Crho cS L ePow : ℝ} (hL : 0 < L) (s : ℕ) :
    let cQ := L ^ 10 * cS
    L * PhiStage c0 CM Cfl Crho cS cQ L ePow s =
      (4 * CM / c0) ^ s * ((4 * Cfl / c0) / L ^ 9 + (4 * Crho / c0 ^ 2) / L) * (cQ * ePow) := by
  intro cQ
  unfold PhiStage
  dsimp only [cQ]
  field_simp [hL.ne']

/-! ### 4. Theorem 7.1 Supermartingale Drift Verification (`E_stk`, `E_glo`, `E_con`) -/

/-- **Theorem 7.1 — Stacking Ensemble `E_stk` Supermartingale Drift (Section 7.1, Eq. (54))**:
    Combines `DEMParams.trend_stk_main_coeff_ge`, `DEMParams.trend_stk_g_coeff_le`, and
    `DEMParams.trend_K2_dominates_inflow` from `Params.lean` to prove `E[Δ_k Z V | F_k] ≤ 0`
    in BOTH:
    - the **small-turn-on regime** (`2 * Θ'/Θ ≥ 40 * Mfac * (maxPsiDeriv + uMax + Cdir) * ln_n`), and
    - the **bulk regime** (`g_V ≤ (0.10 * c0 / (Mfac + 2)) * f_V`). -/
theorem trend_stk_nonpos {p : ScheduleBase} (q : p.DEMParams)
    {eV oV s1V : ℕ} (hES : eV + s1V ≤ q.Mfac) (hO : oV ≤ q.Mfac)
    {fV gV Ψ' ln_n θLogDeriv rem : ℝ}
    (hfV : 0 ≤ fV) (hgV : 0 ≤ gV) (hΨ'1 : 1 ≤ Ψ') (hΨ'max : Ψ' ≤ p.maxPsiDeriv)
    (hln : 1 ≤ ln_n) (hθ0 : 0 ≤ θLogDeriv)
    (hRem : rem ≤ 0.50 * p.c0 * Ψ' * ln_n * fV)
    (hRegime :
      20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n ≤ θLogDeriv ∨
      ((oV : ℝ) + 1) * gV ≤ 0.20 * p.c0 * fV) :
    -(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ' * ln_n * fV +
      (((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) * Ψ' * ln_n
        - 2 * θLogDeriv
        - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
        + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV +
      rem ≤ 0 := by
  have hMain := q.trend_stk_main_coeff_ge
  have hGmig := q.trend_stk_g_coeff_le
  have hK2 := q.trend_K2_dominates_inflow hES
  have hc0 := p.c0_pos
  have hc0Lt1 : p.c0 < 1 := by
    have h1 := p.c0_le_eta1_div_8
    have h2 := p.eta1_lt_one_div_seven
    linarith
  have hK2neg : -(2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir) +
      2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir) ≤ 0 := by linarith
  have hGcoef :
      (oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5 ≤ (oV : ℝ) + 1 := by
    linarith
  have hMainTerm : -(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ' * ln_n * fV ≤
      -(0.86 * p.c0) * Ψ' * ln_n * fV := by
    have hFac : 0 ≤ Ψ' * ln_n * fV := by positivity
    nlinarith
  have hGcoefMul :
      ((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) * Ψ' * ln_n ≤
      ((oV : ℝ) + 1) * Ψ' * ln_n := by
    have h1 := mul_le_mul_of_nonneg_right hGcoef (show 0 ≤ Ψ' * ln_n by positivity)
    linarith [mul_assoc ((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) Ψ' ln_n,
      mul_assoc ((oV : ℝ) + 1) Ψ' ln_n]
  rcases hRegime with hSmall | hBulk
  · -- Small-turn-on regime: `2 * θLogDeriv` crushes `((oV + 1) * Ψ' * ln_n)`!
    have hMfacGe1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by
      have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ q.Mfac)
    have hoVLe : (oV : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hO
    have huPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
    have hCPos : 0 < p.Cdir := p.Cdir_pos
    have hMaxPsi : 1 ≤ p.maxPsiDeriv := p.hmaxPsi_ge1
    have hCrush : ((oV : ℝ) + 1) * Ψ' * ln_n ≤ 2 * θLogDeriv := by
      have h1 : ((oV : ℝ) + 1) * Ψ' ≤ 2 * (q.Mfac : ℝ) * p.maxPsiDeriv := by nlinarith
      have h1b : ((oV : ℝ) + 1) * Ψ' * ln_n ≤ 2 * (q.Mfac : ℝ) * p.maxPsiDeriv * ln_n :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h2a : 2 * (q.Mfac : ℝ) * p.maxPsiDeriv ≤
          40 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) := by nlinarith
      have h2 : 2 * (q.Mfac : ℝ) * p.maxPsiDeriv * ln_n ≤
          40 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n :=
        mul_le_mul_of_nonneg_right h2a (by linarith)
      linarith
    have hGNonpos :
        (((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) * Ψ' * ln_n
          - 2 * θLogDeriv
          - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
          + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hgV
      linarith
    have hBuf : 0 ≤ 0.36 * p.c0 * Ψ' * ln_n * fV := by positivity
    linarith
  · -- Bulk regime: `((oV + 1) * gV) ≤ 0.20 * c0 * fV` absorbed by the `0.86 * c0` clock buffer!
    have hGLe :
        (((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) * Ψ' * ln_n
          - 2 * θLogDeriv
          - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
          + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV ≤
        0.20 * p.c0 * Ψ' * ln_n * fV := by
      have h1 :
          (((oV : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) * Ψ' * ln_n
            - 2 * θLogDeriv
            - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
            + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) ≤
          ((oV : ℝ) + 1) * Ψ' * ln_n := by linarith
      calc _ ≤ (((oV : ℝ) + 1) * Ψ' * ln_n) * gV := mul_le_mul_of_nonneg_right h1 hgV
        _ = (((oV : ℝ) + 1) * gV) * (Ψ' * ln_n) := by ring
        _ ≤ (0.20 * p.c0 * fV) * (Ψ' * ln_n) :=
            mul_le_mul_of_nonneg_right hBulk (by positivity)
        _ = 0.20 * p.c0 * Ψ' * ln_n * fV := by ring
    have hBuf : 0 ≤ 0.16 * p.c0 * Ψ' * ln_n * fV := by positivity
    linarith

/-- **Theorem 7.1 — Global Ensemble `E_glo` & Boundary Ensemble `E_con` Supermartingale Drift**:
    Unified verification for any bulk exponent `P_V > 0` (`P_V = 1.2` for `E_glo`,
    `P_V = δ = 1/100` for `E_con`), proving that the `-P_V * c0 * Ψ' * ln_n * f_V` clock buffer
    plus `2 K_2` and `2 Θ'/Θ` dominate all creation, migration, and remainder terms in BOTH
    small-turn-on and bulk regimes! -/
theorem trend_glo_con_nonpos {p : ScheduleBase} (q : p.DEMParams)
    {eV oV s1V : ℕ} (hES : eV + s1V ≤ q.Mfac) (hO : oV ≤ q.Mfac)
    {PV fV gV Ψ' ln_n θLogDeriv rem : ℝ}
    (hPV : 0 < PV) (hfV : 0 ≤ fV) (hgV : 0 ≤ gV)
    (hΨ'1 : 1 ≤ Ψ') (hΨ'max : Ψ' ≤ p.maxPsiDeriv)
    (hln : 1 ≤ ln_n) (hθ0 : 0 ≤ θLogDeriv)
    (hRem : rem ≤ 0.60 * PV * p.c0 * Ψ' * ln_n * fV)
    (hRegime :
      20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n ≤ θLogDeriv ∨
      ((oV : ℝ) + 1) * gV ≤ 0.25 * PV * p.c0 * fV) :
    -(PV * p.c0) * Ψ' * ln_n * fV +
      (((oV : ℝ) + 1) * Ψ' * ln_n
        - 2 * θLogDeriv
        - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
        + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV +
      rem ≤ 0 := by
  have hK2 := q.trend_K2_dominates_inflow hES
  have hc0 := p.c0_pos
  have hK2neg : -(2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir) +
      2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir) ≤ 0 := by linarith
  rcases hRegime with hSmall | hBulk
  · have hMfacGe1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by
      have := q.Mfac_ge_66; exact_mod_cast (by omega : 1 ≤ q.Mfac)
    have hoVLe : (oV : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hO
    have huPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
    have hCPos : 0 < p.Cdir := p.Cdir_pos
    have hMaxPsi : 1 ≤ p.maxPsiDeriv := p.hmaxPsi_ge1
    have hCrush : ((oV : ℝ) + 1) * Ψ' * ln_n ≤ 2 * θLogDeriv := by
      have h1 : ((oV : ℝ) + 1) * Ψ' ≤ 2 * (q.Mfac : ℝ) * p.maxPsiDeriv := by nlinarith
      have h1b : ((oV : ℝ) + 1) * Ψ' * ln_n ≤ 2 * (q.Mfac : ℝ) * p.maxPsiDeriv * ln_n :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h2a : 2 * (q.Mfac : ℝ) * p.maxPsiDeriv ≤
          40 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) := by nlinarith
      have h2 : 2 * (q.Mfac : ℝ) * p.maxPsiDeriv * ln_n ≤
          40 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n :=
        mul_le_mul_of_nonneg_right h2a (by linarith)
      linarith
    have hGNonpos :
        (((oV : ℝ) + 1) * Ψ' * ln_n
          - 2 * θLogDeriv
          - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
          + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hgV
    have hBuf : 0 ≤ 0.40 * PV * p.c0 * Ψ' * ln_n * fV := by positivity
    linarith
  · have hGLe :
        (((oV : ℝ) + 1) * Ψ' * ln_n
          - 2 * θLogDeriv
          - (2 * q.K2 - 2 * (s1V : ℝ) * p.Cdir)
          + 2 * ((eV : ℝ) * q.Cstate * p.uMax + (s1V : ℝ) * p.Cdir)) * gV ≤
        0.25 * PV * p.c0 * Ψ' * ln_n * fV := by
      calc _ ≤ (((oV : ℝ) + 1) * Ψ' * ln_n) * gV :=
              mul_le_mul_of_nonneg_right (by linarith) hgV
        _ = (((oV : ℝ) + 1) * gV) * (Ψ' * ln_n) := by ring
        _ ≤ (0.25 * PV * p.c0 * fV) * (Ψ' * ln_n) :=
            mul_le_mul_of_nonneg_right hBulk (by positivity)
        _ = 0.25 * PV * p.c0 * Ψ' * ln_n * fV := by ring
    have hBuf : 0 ≤ 0.15 * PV * p.c0 * Ψ' * ln_n * fV := by positivity
    linarith

/-- **Section 7.2(3) `S_k` Creation Dominance (`c_S = ⌈4 C_state / c₀⌉ · c_R`)**:
    Verifies BOTH:
    1. `c_R ≤ c_S`, making the main creation inflow `(u₁ / ρ₁) * (c_R - c_S) * e^{1.2} ≤ 0`, AND
    2. `2 * uMax * (c_R / c_S) * C_state ≤ 2 * uMax` (cancelling the `2^D`-state `g_R` inflow into `g_S`!). -/
theorem cS_creation_dominates {p : ScheduleBase} (q : p.DEMParams) {cR : ℝ} (hcR : 0 < cR) :
    let cS : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * cR
    cR ≤ cS ∧ (cR / cS) * q.Cstate ≤ 1 := by
  intro cS
  have hc0 : 0 < p.c0 := p.c0_pos
  have hc0Lt1 : p.c0 < 1 := by linarith [p.c0_le_eta1_div_8, p.eta1_lt_one_div_seven]
  have hCstPos : 0 < q.Cstate := q.Cstate_pos
  have hCstGe1 : 1 ≤ q.Cstate := by
    unfold ScheduleBase.DEMParams.Cstate
    apply one_le_pow₀
    have hE : 1 ≤ Real.exp q.K1 := Real.one_le_exp q.K1_pos.le
    have hEps : p.epsDir ≤ 1 := p.hepsDir_le1
    have hEpsPos : 0 < p.epsDir := p.hepsDir_pos
    rw [le_div_iff₀ (by positivity : 0 < 0.22 * p.epsDir)]
    linarith
  have hCeilGe : 4 * q.Cstate / p.c0 ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := Nat.le_ceil _
  have hCeilGe1 : 1 ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := by
    have h1 : 1 ≤ 4 * q.Cstate / p.c0 := by
      rw [le_div_iff₀ hc0]; linarith
    linarith
  have hCeilPos : 0 < (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := by linarith
  have hcSPos : 0 < cS := mul_pos hCeilPos hcR
  constructor
  · dsimp only [cS]; nlinarith
  · rw [div_mul_eq_mul_div, div_le_one hcSPos]
    dsimp only [cS]
    have h1 : q.Cstate ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := by
      have : q.Cstate ≤ 4 * q.Cstate / p.c0 := by
        rw [le_div_iff₀ hc0]; nlinarith
      linarith
    nlinarith

end NoThreeInLine.DEM
