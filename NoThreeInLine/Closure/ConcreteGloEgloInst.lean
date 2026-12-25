import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.DEM.Ensembles
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteMicroSubcell
import NoThreeInLine.Closure.ConcreteExtFamilyInst
import NoThreeInLine.Closure.ConcreteGloBand1LineTrack
import NoThreeInLine.Closure.ConcreteStkFullWiring

/-!
# Concrete `I_glo` Full Sub-Cell Fourier Ensemble (`E_glo`) & Unified First-Failure Tail (`ConcreteGloEgloInst`)

Completes **Step 3 (`I_glo`)** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Concrete Dominant Clock, Micro-Grid Scale & `D₀`-Character Weights**:
   - `egloMicroGridM p n := max 1 ⌈n^{η₁/3}⌉`, `egloEClock p n k := DEM.eClock p n (k / n)`,
     proving `egloEClock_bounds`, `egloEClock_mono`, and exact `1 / (P c₀)` discrete integral
     cancellation `egloEClock_rpow_sum_le` via `DEM.eClock_discrete_integral_le`;
   - `NonTrivCharIdx D₀` and `egloCharWeight` (`|w| ≤ 1`, `¬ (D₀ ∣ a.1 ∧ D₀ ∣ a.2)`);
   - `egloScaleB n m := (n / m + 1)²` and `exists_N_nonEmptySq_scaleB_le_three_card` (purely discrete
     proof from `card_nonempty_microSubCells_in_cell_le` + `card_bdySq_in_cell_le` that summing
     `egloScaleB` across nonempty micro-cells of ANY positive-area refined cell `c` yields `≤ 3 |c_pts|`,
     eliminating sliver pathology and measure-theoretic triangulation completely!).
2. **Concrete `E_glo` Observables (`Q_k, Q̂_k, R_k, S_k, R̂_k, Ŝ_k`) & Exact Identities**:
   - Exact algebraic triple-count partition `sum_egloSOpen_eq_band3TripleCount` matching
     `ConcreteStkDischarge.sum_band3DelProb_exact_eq_tripleCount` verbatim;
   - Exact zero-leakage creation cancellations `egloTS_creation_cancel` / `egloTSHat_creation_cancel`
     (`ConcreteStkFullWiring.concrete_band3_creation_cancel_exact` / `char_exact`) and coordinate-2
     macro-cancellation `egloCoord2_macro_cancel` (`DEM.coord2_macro_cancel_exact`).
3. **Concrete `E_glo` Failure Rules & Deterministic Subsumption of `ruleGloCore`**:
   - Defines `ruleGloEgloQ`, `ruleGloEgloQHat`, `ruleGloEgloRS`, `rGloEglo`, and the unified actual
     `I_glo` stopping rule `rGloActual`;
   - Proves **`not_ruleGloMacroOpenTrack_of_not_egloQ`** and **`not_ruleGloCore_of_not_gloActual`**,
     discharging ALL THREE deterministic `ConcretePaperFullFourTails` obligations (`hTrackImpliesNoEmpty`,
     `hTrackImpliesSlack`, `hTrackImpliesTarget`) via `exists_params_gloCore_implies_all_three`!
4. **Time-Varying `e(t_k)^{1.2}` Metzler–Doob First-Failure Tails (`ruleGloEgloQ` & `ruleGloEgloQHat`)**:
   - Proves `concretePaperSpecFull_egloQ_firstFailure_tail` via `concretePaperSpecFull_truncated_stateDoob_twoSided_tail`
     + `ruleOrCut` + `metzler_2D_doob_l1_bound` + `egloEClock_rpow_sum_le`;
   - Proves `metzler_2D_doob_l1_bound_init` and `concretePaperSpecFull_egloQHat_firstFailure_tail`
     using `ConcreteMicroSubcell.microSubCell_char_re_im_le` for the `k = 0` initial discrepancy!
5. **Unified Complete `I_glo` First-Failure Tail (`concretePaperSpecFull_gloActual_firstFailure_tail`)**:
   - Combines `ruleGloBand1ODE`, `ruleGloBand1LineOpenTrack`, `ruleGloEgloQ`, `ruleGloEgloQHat`,
     and `ruleGloEgloRS` (via `concretePaperSpecFull_conPost_tail_of_certParams`, `PV = 1.2`) into
     ONE genuine first-failure tail bound directly on `concretePaperSpecFull`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Concrete Micro-Cell Clock, `D₀`-Character Index & Discrete Area-Scale Bound -/

/-- Concrete micro-grid resolution `m_n = max 1 ⌈n^{η₁ / 3}⌉` (`h_n = 1 / m_n ≈ n^{-η₁/3}`). -/
noncomputable def egloMicroGridM (p : ScheduleBase) (n : ℕ) : ℕ :=
  max 1 (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)))

lemma egloMicroGridM_pos (p : ScheduleBase) (n : ℕ) : 0 < egloMicroGridM p n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Discrete clock coordinate `Ψ_k = k / n` (`Ψ' = 1 ∈ [1, maxPsiDeriv]`). -/
noncomputable def egloPsiStep (n k : ℕ) : ℝ := (k : ℝ) / (n : ℝ)

/-- Concrete dominant-clock scale `e_k = e(k / n) = n^{-η₁/4} exp(c₀ (k / n) ln n)`. -/
noncomputable def egloEClock (p : ScheduleBase) (n k : ℕ) : ℝ :=
  eClock p (n : ℝ) (egloPsiStep n k)

lemma egloEClock_pos (p : ScheduleBase) (n k : ℕ) : 0 < egloEClock p n k :=
  eClock_pos p (n : ℝ) (egloPsiStep n k)

lemma egloEClock_mono (p : ScheduleBase) {n : ℕ} (hn : 1 ≤ n) {j k : ℕ} (hjk : j ≤ k) :
    egloEClock p n j ≤ egloEClock p n k := by
  unfold egloEClock eClock egloPsiStep
  apply Real.exp_le_exp.mpr
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hDiv : (j : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (Nat.cast_nonneg n)
  have hc0 : 0 ≤ p.c0 := p.c0_pos.le
  have hMul : p.c0 * ((j : ℝ) / (n : ℝ)) ≤ p.c0 * ((k : ℝ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hDiv hc0
  exact mul_le_mul_of_nonneg_right (by linarith) hLog0

lemma egloEClock_bounds (p : ScheduleBase) {n k : ℕ} (hn : 1 < n)
    (hTPsi : p.T ≤ p.psiT) (hk : k ≤ Nat.floor (p.T * (n : ℝ))) :
    (n : ℝ) ^ (-(p.eta1 / 4)) ≤ egloEClock p n k ∧
    egloEClock p n k ≤ (n : ℝ) ^ (-(p.eta1 / 8)) ∧
    egloEClock p n k ≤ 1 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hPsi0 : 0 ≤ egloPsiStep n k := by unfold egloPsiStep; positivity
  have hPsiT : egloPsiStep n k ≤ p.psiT := by
    unfold egloPsiStep
    have hFl : (k : ℝ) ≤ p.T * (n : ℝ) :=
      le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (mul_nonneg p.hT_pos.le hnPos.le))
    exact le_trans ((div_le_iff₀ hnPos).mpr hFl) hTPsi
  exact eClock_bounds p hn1 hPsi0 hPsiT

/-- **EXACT DISCRETE `1 / ln n` INTEGRAL CANCELLATION FOR `egloEClock`**:
    For every `1 < n`, `0 < P`, and `k : ℕ`:
    `∑ j ∈ Finset.range k, (Real.log n / n) * (egloEClock p n j) ^ P ≤ (egloEClock p n k) ^ P / (P * p.c0)`! -/
theorem egloEClock_rpow_sum_le (p : ScheduleBase) {n : ℕ} (hn : 1 < n) {P : ℝ} (hP : 0 < P) (k : ℕ) :
    (∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ P) ≤
      (egloEClock p n k) ^ P / (P * p.c0) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hBase := eClock_discrete_integral_le p hn1 hP k (egloPsiStep n) (egloPsiStep n)
    (fun i _ => div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hnPos.le)
    (fun _ _ => le_rfl)
  have hDiff : ∀ i : ℕ, egloPsiStep n (i + 1) - egloPsiStep n i = 1 / (n : ℝ) := fun i => by
    unfold egloPsiStep; push_cast; ring
  have hLHS : (∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ P) =
      Real.log (n : ℝ) * ∑ j ∈ Finset.range k,
        (egloPsiStep n (j + 1) - egloPsiStep n j) * (eClock p (n : ℝ) (egloPsiStep n j)) ^ P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hDiff j]; unfold egloEClock; ring
  rw [hLHS]
  calc Real.log (n : ℝ) * ∑ j ∈ Finset.range k,
          (egloPsiStep n (j + 1) - egloPsiStep n j) * (eClock p (n : ℝ) (egloPsiStep n j)) ^ P
      ≤ Real.log (n : ℝ) * ((eClock p (n : ℝ) (egloPsiStep n k)) ^ P / (P * p.c0 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hBase hLogPos.le
    _ = (egloEClock p n k) ^ P / (P * p.c0) := by
        unfold egloEClock
        have hDen : P * p.c0 ≠ 0 := (mul_pos hP p.c0_pos).ne'
        field_simp [hLogPos.ne', hDen]

/-- Finite index set of nontrivial 2D additive characters mod `D₀` (`a ∈ [0, D₀)² \ {(0, 0)}`). -/
def nonTrivCharFinset (D₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range D₀ ×ˢ Finset.range D₀).filter fun a => a ≠ (0, 0)

abbrev NonTrivCharIdx (D₀ : ℕ) := { a : ℕ × ℕ // a ∈ nonTrivCharFinset D₀ }

lemma nonTrivCharIdx_not_dvd {D₀ : ℕ} (a : NonTrivCharIdx D₀) :
    ¬ ((D₀ : ℤ) ∣ (a.1.1 : ℤ) ∧ (D₀ : ℤ) ∣ (a.1.2 : ℤ)) := by
  have hM := Finset.mem_filter.mp a.2
  have hP := Finset.mem_product.mp hM.1
  have h1 : a.1.1 < D₀ := Finset.mem_range.mp hP.1
  have h2 : a.1.2 < D₀ := Finset.mem_range.mp hP.2
  rintro ⟨hd1, hd2⟩
  have hZ1 : a.1.1 = 0 := by
    have hNat : D₀ ∣ a.1.1 := Int.natCast_dvd_natCast.mp hd1
    rcases hNat with ⟨k, hk⟩
    cases k with
    | zero => simpa using hk
    | succ k' => have : D₀ ≤ D₀ * (k' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  have hZ2 : a.1.2 = 0 := by
    have hNat : D₀ ∣ a.1.2 := Int.natCast_dvd_natCast.mp hd2
    rcases hNat with ⟨k, hk⟩
    cases k with
    | zero => simpa using hk
    | succ k' => have : D₀ ≤ D₀ * (k' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  exact hM.2 (Prod.ext hZ1 hZ2)

/-- Real/imaginary `D₀`-character weight on lattice site `u ∈ [0, n)²` (`|w| ≤ 1`). -/
noncomputable def egloCharWeight {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (u : Fin n × Fin n) : ℝ :=
  if isIm then (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ u)).im
  else (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ u)).re

lemma egloCharWeight_abs_le_one {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (u : Fin n × Fin n) :
    |egloCharWeight D₀ a isIm u| ≤ 1 := by
  unfold egloCharWeight
  have hN := addChar2D_norm D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ u)
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_trans (Complex.abs_re_le_norm _) hN.le
  · simp only [↓reduceIte]
    exact le_trans (Complex.abs_im_le_norm _) hN.le

/-- Uniform micro-cell barrier scale `(n / m + 1)²` (eliminates sliver pathology!). -/
noncomputable def egloScaleB (n m : ℕ) : ℝ := (((n / m + 1) ^ 2 : ℕ) : ℝ)

lemma egloScaleB_pos (n m : ℕ) : 0 < egloScaleB n m := by
  unfold egloScaleB; positivity

lemma microSubCellPts_card_le_egloScaleB {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    ((microSubCellPts hn R0 M_dir hm B).card : ℝ) ≤ egloScaleB n m := by
  unfold egloScaleB
  exact_mod_cast microSubCellPts_card_le hn R0 M_dir hm B

/-- **PURELY DISCRETE NO-SLIVER AREA-SCALE BOUND (`exists_N_nonEmptySq_scaleB_le_three_card`)**:
    For every `p : ScheduleBase` and `0 < M_dir`, there exists `N_sq ≥ 3` such that for all
    `n ≥ N_sq` (`m = egloMicroGridM p n`) and EVERY positive-area refined cell `c`:
    ```
      #{nonempty micro-cells B ⊆ c} * (n / m + 1)² ≤ 3 * (paperRefinedCellPts c).card!
    ```
    Zero polygon triangulation and zero sliver assumptions needed! -/
theorem exists_N_nonEmptySq_scaleB_le_three_card (p : ScheduleBase) {M_dir : ℕ} (hM : 0 < M_dir) :
    ∃ N_sq : ℕ, 3 ≤ N_sq ∧ ∀ n ≥ N_sq, ∀ (hn : 0 < n),
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
        let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
        (nonEmptySq.card : ℝ) * egloScaleB n m ≤
          3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
  obtain ⟨a_min, haPos, haLe⟩ := exists_min_pos_polyArea p.R0 M_dir
  let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
  let C_area : ℝ := 10 * (3 + (Fintype.card (PaperBand1DirIdx p.R0) : ℝ))
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaLt : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
  have hExpPos : 0 < p.eta1 / 3 := by positivity
  have hExpRemPos : 0 < 1 - p.eta1 / 3 := by linarith
  -- Choose `N_sq` so that: (1) `C_area / n ≤ a_min / 2`, (2) `2 * K_bdy / a_min ≤ n^{η₁/3}`,
  -- and (3) `20 * (n^{η₁/3} + 1) ≤ n` (so `n / m ≥ 10`, hence `(n/m + 1)² ≤ (3/2) * (n/m)²`).
  let T1 : ℝ := max 2 (2 * C_area / a_min + 1)
  let T2 : ℝ := max 2 ((2 * (K_bdy : ℝ) / a_min + 1) ^ (3 / p.eta1) + 1)
  let T3 : ℝ := max 2 ((40 : ℝ) ^ (1 / (1 - p.eta1 / 3)) + 1)
  let N_sq : ℕ := max 3 (max (Nat.ceil T1) (max (Nat.ceil T2) (Nat.ceil T3)))
  refine ⟨N_sq, le_max_left _ _, fun n hnGe hn => ?_⟩
  intro m hm c hcMem hcArea nonEmptySq
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hT1Le : T1 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil T1) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe))
  have hT2Le : T2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil T2) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  have hT3Le : T3 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil T3) (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)))
  -- Step 1: Lower bound `(a_min / 2) * n² ≤ |cellPts c|`!
  have hCardGe : (a_min / 2) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
    have hDiff := paperRefinedCellPts_card_sub_polyArea_mul_sq_le hn hM c
    have hLo : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) - C_area * (n : ℝ) ≤
        ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      dsimp only [C_area]; linarith [(abs_le.mp hDiff).1]
    have hAreaGe : a_min ≤ polyArea p.R0 M_dir c := haLe c hcMem hcArea
    have hC1 : 2 * C_area / a_min ≤ (n : ℝ) := le_trans (by linarith [le_max_right (2 : ℝ) (2 * C_area / a_min + 1)]) hT1Le
    have hC2 : C_area * (n : ℝ) ≤ (a_min / 2) * ((n : ℝ) ^ 2) := by
      have h1 : 2 * C_area ≤ a_min * (n : ℝ) := by
        have := (div_le_iff₀ haPos).mp hC1; linarith
      nlinarith
    have hA2 : a_min * ((n : ℝ) ^ 2) ≤ polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hAreaGe (sq_nonneg _)
    linarith
  -- Step 2: Bound `m = egloMicroGridM p n` between `n^{η₁/3}` and `2 * n^{η₁/3}`!
  have hrpowGe1 : 1 ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 hExpPos.le
  have hmGeRpow : (n : ℝ) ^ (p.eta1 / 3) ≤ (m : ℝ) := by
    have hCeil : (n : ℝ) ^ (p.eta1 / 3) ≤ (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) : ℝ) := Nat.le_ceil _
    have hMax : (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)))
    exact le_trans hCeil hMax
  have hmLe2Rpow : (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    have hCeilGe1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil ((n : ℝ) ^ (p.eta1 / 3)); rw [h0, Nat.cast_zero] at this; linarith)
    have hmEq : m = Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) := max_eq_right hCeilGe1
    rw [hmEq]
    have hLt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3))
    linarith
  -- Step 3: Show `10 ≤ n / m`, hence `(n / m + 1)² ≤ (3 / 2) * (n / m)²`!
  have hNmGe10 : 10 ≤ n / m := by
    have hBase3 : (40 : ℝ) ^ (1 / (1 - p.eta1 / 3)) ≤ (n : ℝ) :=
      le_trans (by linarith [le_max_right (2 : ℝ) ((40 : ℝ) ^ (1 / (1 - p.eta1 / 3)) + 1)]) hT3Le
    have hPow40 : (40 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := by
      calc (40 : ℝ) = ((40 : ℝ) ^ (1 / (1 - p.eta1 / 3))) ^ (1 - p.eta1 / 3) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 40), one_div_mul_cancel hExpRemPos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 - p.eta1 / 3) := Real.rpow_le_rpow (by positivity) hBase3 hExpRemPos.le
    have hSplit : (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ (p.eta1 / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos]; simp
    have h20m : (20 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      calc (20 : ℝ) * (m : ℝ) ≤ 20 * (2 * (n : ℝ) ^ (p.eta1 / 3)) := mul_le_mul_of_nonneg_left hmLe2Rpow (by norm_num)
        _ = 40 * (n : ℝ) ^ (p.eta1 / 3) := by ring
        _ ≤ (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ (p.eta1 / 3) :=
            mul_le_mul_of_nonneg_right hPow40 (by positivity)
        _ = (n : ℝ) := hSplit
    have h20mN : 20 * m ≤ n := by exact_mod_cast h20m
    have hDiv := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega : 10 * m ≤ n)
    exact hDiv
  have hScaleRatio : egloScaleB n m ≤ (3 / 2 : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ) := by
    unfold egloScaleB
    have h10 : (10 : ℝ) ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast hNmGe10
    push_cast; nlinarith
  -- Step 4: Bound `K_bdy * m * (n / m)² ≤ |cellPts c|`!
  have hBdyTerm : (K_bdy : ℝ) * (m : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ) ≤
      ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
    have hBase2 : (2 * (K_bdy : ℝ) / a_min + 1) ^ (3 / p.eta1) ≤ (n : ℝ) :=
      le_trans (by linarith [le_max_right (2 : ℝ) ((2 * (K_bdy : ℝ) / a_min + 1) ^ (3 / p.eta1) + 1)]) hT2Le
    have hRpowGe : 2 * (K_bdy : ℝ) / a_min ≤ (n : ℝ) ^ (p.eta1 / 3) := by
      have hInv : (3 / p.eta1) * (p.eta1 / 3) = 1 := by field_simp [hEtaPos.ne']
      calc 2 * (K_bdy : ℝ) / a_min ≤ 2 * (K_bdy : ℝ) / a_min + 1 := by linarith
        _ = ((2 * (K_bdy : ℝ) / a_min + 1) ^ (3 / p.eta1)) ^ (p.eta1 / 3) := by
              rw [← Real.rpow_mul (by positivity), hInv, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.rpow_le_rpow (by positivity) hBase2 hExpPos.le
    have hmGeK : 2 * (K_bdy : ℝ) / a_min ≤ (m : ℝ) := le_trans hRpowGe hmGeRpow
    have hKLe : (K_bdy : ℝ) ≤ (a_min / 2) * (m : ℝ) := by
      have := (div_le_iff₀ haPos).mp hmGeK; linarith
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hDivLe : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hDivSq : (((n / m) ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) ^ 2) / ((m : ℝ) ^ 2) := by
      push_cast; rw [← div_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hDivLe 2
    calc (K_bdy : ℝ) * (m : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ)
        ≤ (K_bdy : ℝ) * (m : ℝ) * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hDivSq (by positivity)
      _ = ((K_bdy : ℝ) / (m : ℝ)) * ((n : ℝ) ^ 2) := by field_simp [hmPos.ne']
      _ ≤ (a_min / 2) * ((n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hmPos).mpr hKLe) (sq_nonneg _)
      _ ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := hCardGe
  -- Step 5: Combine `card_nonempty_microSubCells_in_cell_le` + `card_bdySq_in_cell_le`!
  have hNonEmptyNat := card_nonempty_microSubCells_in_cell_le hn p.R0 M_dir hm c
  have hBdyNat := card_bdySq_in_cell_le hn p.R0 hM hm c
  have hCombNat : nonEmptySq.card * (n / m) ^ 2 ≤
      (paperRefinedCellPts hn p.R0 M_dir c).card + (K_bdy * m) * (n / m) ^ 2 :=
    le_trans hNonEmptyNat (Nat.add_le_add_left (Nat.mul_le_mul_right _ hBdyNat) _)
  have hCombR : (nonEmptySq.card : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ) ≤
      ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) +
      (K_bdy : ℝ) * (m : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hCombNat
  calc (nonEmptySq.card : ℝ) * egloScaleB n m
      ≤ (nonEmptySq.card : ℝ) * ((3 / 2 : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hScaleRatio (Nat.cast_nonneg _)
    _ = (3 / 2 : ℝ) * ((nonEmptySq.card : ℝ) * (((n / m) ^ 2 : ℕ) : ℝ)) := by ring
    _ ≤ (3 / 2 : ℝ) * (2 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) := by linarith
    _ = 3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by ring

/-! ### 2. Concrete `E_glo` Observables (`Q_k, Q̂_k, R_k, S_k, R̂_k, Ŝ_k`) & Exact Identities -/

/-- Sub-cell state-labeled open count `Q_k^{(σ)}(B)`. -/
noncomputable def egloQOpen {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (σ : Band1StateSig R0) : ℝ :=
  ((stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ).card : ℝ)

/-- Sub-cell state-labeled `D₀`-character open mode `Q̂_k^{(σ)}(B; a, isIm)`. -/
noncomputable def egloQHat {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (D₀ : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (σ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  ∑ u ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ, egloCharWeight D₀ a isIm u

/-- Macro-macro-micro Band-3 open-open-open collinear triple count `R_k(C₁, C₂, B₃; σ₁, σ₂, σ₃)`. -/
noncomputable def egloROpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    (band3CollinearPairs RB2 v
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)

/-- Macro-macro-micro Band-3 placed-open-open collinear triple count `S_k(C₁, C₂, B₃; σ₂, σ₃)`. -/
noncomputable def egloSOpen {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    (band3CollinearPairs RB2 v
      (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)

/-- Character-weighted Band-3 triple counts `R̂_k` and `Ŝ_k`. -/
noncomputable def egloRHat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    egloCharWeight D₀ a isIm v *
      (band3CollinearPairs RB2 v
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)

noncomputable def egloSHat {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₂ σ₃ : Band1StateSig R0) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
    egloCharWeight D₀ a isIm v *
      (band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)

/-- Exact partition of `band3CollinearPairs RB2 v (S₁) (S₂)` when `S₁ = ⊔_{i ∈ I} A i` and `S₂ = ⊔_{j ∈ J} B j`. -/
lemma band3CollinearPairs_biUnion {n : ℕ} {ι₁ ι₂ : Type*} (RB2 : ℕ) (v : Fin n × Fin n)
    (I : Finset ι₁) (A : ι₁ → Finset (Fin n × Fin n))
    (hDisjA : (I : Set ι₁).PairwiseDisjoint A)
    (J : Finset ι₂) (B : ι₂ → Finset (Fin n × Fin n))
    (hDisjB : (J : Set ι₂).PairwiseDisjoint B) :
    (band3CollinearPairs RB2 v (I.biUnion A) (J.biUnion B) : ℝ) =
      ∑ i ∈ I, ∑ j ∈ J, (band3CollinearPairs RB2 v (A i) (B j) : ℝ) := by
  let pred : (Fin n × Fin n) × (Fin n × Fin n) → Prop := fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))
  have hEqSet : ((I.biUnion A ×ˢ J.biUnion B).filter pred) =
      (I ×ˢ J).biUnion fun ij => (A ij.1 ×ˢ B ij.2).filter pred := by
    ext ⟨w, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨⟨i, hi, hw⟩, ⟨j, hj, hz⟩⟩, hp⟩
      exact ⟨(i, j), ⟨hi, hj⟩, ⟨hw, hz⟩, hp⟩
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, ⟨hw, hz⟩, hp⟩
      exact ⟨⟨⟨i, hi, hw⟩, ⟨j, hj, hz⟩⟩, hp⟩
  have hDisjProd : ((I ×ˢ J : Finset (ι₁ × ι₂)) : Set (ι₁ × ι₂)).PairwiseDisjoint
      (fun ij => (A ij.1 ×ˢ B ij.2).filter pred) := by
    intro p₁ hp₁ p₂ hp₂ hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro wz h1 h2
    have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
    have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
    have hP1 := Finset.mem_product.mp hp₁
    have hP2 := Finset.mem_product.mp hp₂
    by_cases h1Eq : p₁.1 = p₂.1
    · have h2Ne : p₁.2 ≠ p₂.2 := fun h2Eq => hNe (Prod.ext h1Eq h2Eq)
      exact Finset.disjoint_left.mp (hDisjB hP1.2 hP2.2 h2Ne) hm1.2 hm2.2
    · exact Finset.disjoint_left.mp (hDisjA hP1.1 hP2.1 h1Eq) hm1.1 hm2.1
  have hCardNat : band3CollinearPairs RB2 v (I.biUnion A) (J.biUnion B) =
      ∑ i ∈ I, ∑ j ∈ J, band3CollinearPairs RB2 v (A i) (B j) := by
    unfold band3CollinearPairs
    change ((I.biUnion A ×ˢ J.biUnion B).filter pred).card =
      ∑ i ∈ I, ∑ j ∈ J, ((A i ×ˢ B j).filter pred).card
    rw [hEqSet, Finset.card_biUnion hDisjProd, Finset.sum_product]
  exact_mod_cast hCardNat

private lemma mem_band3KillerSet_of_props
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) {v w : Fin n × Fin n}
    (hwO : w ∈ st.openSet)
    (hGeo : v ∈ geometricBlocked st.placed w)
    (hNotB2 : w ∉ band2KillerSet spec st v)
    (hNotB1 : ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l) :
    w ∈ band3KillerSet spec st v := by
  unfold band3KillerSet
  exact Finset.mem_filter.mpr ⟨hwO, hGeo, hNotB2, hNotB1⟩

private lemma mem_geometricBlocked_of_collinear
    {n : ℕ} {placed : Finset (Fin n × Fin n)} {v w p : Fin n × Fin n}
    (hp : p ∈ placed) (hCol : Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v)) :
    v ∈ geometricBlocked placed w := by
  unfold geometricBlocked
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨p, hp, hCol⟩⟩

/-- Polymorphic off-self Band-3 killer bijection: completely independent of `certStageGrid` so `whnf` is instant! -/
private lemma band3KillerSet_offSelf_sum_eq_band3CollinearPairs_gen
    {n k R0 RB2 : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {v : Fin n × Fin n} (hvOpen : v ∈ st.openSet)
    (S_w : Finset (Fin n × Fin n)) (hSwOpen : S_w ⊆ st.openSet) :
    (∑ p ∈ st.placed,
      ((band3KillerSet spec st v ∩ S_w).filter
        (fun w => w ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))).card) =
    band3CollinearPairs RB2 v st.placed S_w := by
  have hLhsEq : (∑ p ∈ st.placed,
        ((band3KillerSet spec st v ∩ S_w).filter
          (fun w => w ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))).card) =
      ((st.placed ×ˢ S_w).filter fun pw =>
        pw.2 ∈ band3KillerSet spec st v ∧ pw.2 ≠ v ∧
        Collinear (Process.toZ pw.1) (Process.toZ pw.2) (Process.toZ v)).card := by
    have hPart : ((st.placed ×ˢ S_w).filter fun pw =>
          pw.2 ∈ band3KillerSet spec st v ∧ pw.2 ≠ v ∧
          Collinear (Process.toZ pw.1) (Process.toZ pw.2) (Process.toZ v)) =
        st.placed.biUnion fun p =>
          ((band3KillerSet spec st v ∩ S_w).filter
            (fun w => w ≠ v ∧ Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v))).image
            (fun w => (p, w)) := by
      ext ⟨p, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hp, hw⟩, hwB3, hwv, hCol⟩
        exact ⟨p, hp, w, ⟨⟨hwB3, hw⟩, hwv, hCol⟩, rfl, rfl⟩
      · rintro ⟨p', hp', w', ⟨⟨hwB3, hw⟩, hwv, hCol⟩, rfl, rfl⟩
        exact ⟨⟨hp', hw⟩, hwB3, hwv, hCol⟩
    rw [hPart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact (Finset.card_image_of_injective _ fun w₁ w₂ h => (Prod.mk.inj h).2).symm
    · intro p₁ _ p₂ _ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨p, w⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w₁, _, hE1⟩
      rcases Finset.mem_image.mp h2 with ⟨w₂, _, hE2⟩
      exact hNe ((Prod.mk.inj hE1).1.trans (Prod.mk.inj hE2).1.symm)
  rw [hLhsEq]
  unfold band3CollinearPairs
  congr 1; ext ⟨p, w⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hp, hw⟩, hwB3, hwv, hCol⟩
    have hwOpen : w ∈ st.openSet := hSwOpen hw
    have hDisj : Disjoint st.openSet st.placed := hInvSt.2.1
    have hvp : v ≠ p := fun h => Finset.disjoint_left.mp hDisj (h ▸ hvOpen) hp
    have hpw : p ≠ w := fun h => Finset.disjoint_left.mp hDisj hwOpen (h ▸ hp)
    have hCol' : Collinear (Process.toZ v) (Process.toZ p) (Process.toZ w) := by
      rw [collinear_symm_12, collinear_symm_23]; exact hCol
    rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hvOpen hwB3 hwv with
      ⟨_, _, _, _, _, hR_wv⟩
    have hu1 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hwv
      have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
    have hu2 : ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvp
      have h1 : (p.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (p.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))
        ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol'
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    exact ⟨⟨hp, hw⟩, hvp, hwv.symm, hpw, hCol', (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hR_wv⟩
  · rintro ⟨⟨hp, hw⟩, hvp, hvw, hpw, hCol', hR_pv⟩
    have hwOpen : w ∈ st.openSet := hSwOpen hw
    have hCol : Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v) := by
      rw [collinear_symm_23, collinear_symm_12]; exact hCol'
    have hu1 : ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvp
      have h1 : (p.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (p.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvw
      have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
        ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 :=
      (collinear_iff_det2_eq_zero _ _ _).mp hCol'
    have hR_wv : RB2 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) :=
      (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hR_pv
    refine ⟨⟨hp, hw⟩, ?_, hvw.symm, hCol⟩
    refine mem_band3KillerSet_of_props spec st hwOpen
      (mem_geometricBlocked_of_collinear hp hCol) ?_ ?_
    · intro hMemB2
      rcases band2KillerSet_rInf_bounds_gen spec hB2 st hMemB2 with ⟨_, _, _, _, _, _, hLeRB2⟩
      exact Nat.not_lt_of_ge hLeRB2 hR_wv
    · intro l hl hwLine
      have hvLine : v ∈ spec.linePts l := (Finset.mem_filter.mp hl).2.2
      rw [hLine l] at hwLine hvLine
      have hEqL : l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) = l.dir.1 * (v.2 : ℤ) - l.dir.2 * (v.1 : ℤ) := by
        have h1 := (Finset.mem_filter.mp hwLine).2
        have h2 := (Finset.mem_filter.mp hvLine).2
        linarith
      have hDetL : det2 l.dir ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      have hEqDir := primVec_rInf_eq_of_det2_zero l.dir_ne_zero hu2 hDetL
      have hDirMem : isPaperBand1Dir R0 l.dir := by
        change isPaperBand1Dir R0 l.dirIdx.1
        exact (Finset.mem_filter.mp l.dirIdx.2).2
      have hPrimL : IsPrimitiveVec l.dir := by
        rcases hDirMem with ⟨_, h10 | h01⟩ | ⟨hP, _⟩
        · rw [h10]; unfold IsPrimitiveVec; decide
        · rw [h01]; unfold IsPrimitiveVec; decide
        · exact hP
      have hPrimEq : rInfVec (primVec l.dir) = rInfVec l.dir := by
        unfold primVec gcdVec
        have hG : l.dir.1.natAbs.gcd l.dir.2.natAbs = 1 := hPrimL
        rw [hG]; simp
      have hDirLeR0 : rInfVec l.dir ≤ R0 := by
        rcases hDirMem with ⟨hR1, h10 | h01⟩ | ⟨_, _, hLe, _⟩
        · rw [h10]; unfold rInfVec; simpa using hR1
        · rw [h01]; unfold rInfVec; simpa using hR1
        · exact hLe
      exact Nat.not_lt_of_ge (le_trans (by rw [← hEqDir, hPrimEq]; exact hDirLeR0) hR0RB2) hR_wv

/-- **EXACT ALGEBRAIC LINK BETWEEN `egloSOpen` AND `band3TripleCount` (`sum_egloSOpen_eq_band3TripleCount_sub_self`)**:
    Under `FullBand1Invariant spec st` and `StateInvariant k st.toProcessState`, summing `egloSOpen`
    over all placed cells `c₁ ∈ paperRefinedCellFinset` and state labels `σ₂` reproduces
    `band3TripleCount` identically up to the exact self-hit (`w = v`) indicator! -/
theorem sum_egloSOpen_eq_band3TripleCount_sub_self {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hR0RB2 : R0 ≤ RB2) {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₃ : Band1StateSig R0)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    band3TripleCount spec st (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
      (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) =
    (∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
      if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) then (1 : ℝ) else 0) +
    ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
      egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃ := by
  intro spec
  have hPlacedUnion : (paperRefinedCellFinset R0 M_dir).biUnion
      (fun c₁ => st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁) = st.placed := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      exact ⟨paperRefinedCellOfPt hn R0 M_dir p, hCover p, hp,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  have hOpenUnion : (Finset.univ : Finset (Band1StateSig R0)).biUnion
      (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) =
      st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂ := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨siteStateSig st p, hp, rfl⟩⟩
  have hDisjPl : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
      (fun c₁ => st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁) := fun a _ b _ hNe =>
    (paperRefinedCellPts_disjoint hn R0 M_dir hNe).mono Finset.inter_subset_right Finset.inter_subset_right
  have hDisjSig : ((Finset.univ : Finset (Band1StateSig R0)) : Set _).PairwiseDisjoint
      (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) := fun σ₁ _ σ₂ _ hNe => by
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hSwap : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
        egloSOpen hn R0 M_dir RB2 hm st c₁ c₂ B₃ σ₂ σ₃) =
      ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
        (band3CollinearPairs RB2 v st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
    unfold egloSOpen
    have hSwap1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ σ₂ : Band1StateSig R0,
          ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
              (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ)) =
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃,
            ∑ σ₂ : Band1StateSig R0,
              (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
                (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) :=
      Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    rw [hSwap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← band3CollinearPairs_biUnion RB2 v _ _ hDisjPl _ _ hDisjSig, hPlacedUnion, hOpenUnion]
  rw [hSwap, ← Finset.sum_add_distrib]
  unfold band3TripleCount
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvOpen : v ∈ st.openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1
  rw [band3KillerSet_card_exact_eq_sum_placed spec st hInvSt hvOpen]
  congr 1
  exact_mod_cast band3KillerSet_offSelf_sum_eq_band3CollinearPairs_gen hR0RB2 spec
    (fun _ => rfl) rfl st hInv1 hInvSt hvOpen (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂)
    Finset.inter_subset_left

/-- Direct concrete creation cancellation wrapper (`E_glo`, `χ = 1`, zero `c_Q` leakage). -/
theorem egloTS_creation_cancel {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {ι₁ ι₂ : Type*} (j : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (C₁ : PaperRefinedCell R0) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (N0_glo q1 q2 q3 T3 DQ3 : ℝ) (T1 DQ1 : ι₁ → ℝ) (T2 DQ2 : ι₂ → ℝ) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let pC1 := spec.pCell j C₁
    let QkC1 := ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    (pC1 / QkC1) * (N0_glo * q1 + ∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * DQ3 * q2 + ∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3) =
    (pC1 / QkC1) * (
      N0_glo * q1 * q2 * q3 +
      T3 * DQ3 * q1 * q2 +
      (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, T1 b1 * DQ1 b1 * q2 * q3)) :=
  concrete_band3_creation_cancel_exact (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    j st C₁ S₁ S₂ N0_glo q1 q2 q3 T3 DQ3 T1 DQ1 T2 DQ2

/-- Direct concrete creation cancellation wrapper (`E_glo`, `χ ≠ 1`, zero `c_Q` leakage). -/
theorem egloTSHat_creation_cancel {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {ι₁ ι₂ : Type*} (j : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (C₁ : PaperRefinedCell R0) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (q1 q2 q3 T3 Qhat3 : ℝ) (ReT1 Qhat1 : ι₁ → ℝ) (ReT2 Qhat2 : ι₂ → ℝ) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let pC1 := spec.pCell j C₁
    let QkC1 := ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    (pC1 / QkC1) * (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * Qhat3 * q2 + ∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q3) =
    (pC1 / QkC1) * (
      T3 * Qhat3 * q1 * q2 +
      (∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1 * q2 * q3)) :=
  concrete_band3_creation_cancel_char_exact (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    j st C₁ S₁ S₂ q1 q2 q3 T3 Qhat3 ReT1 Qhat1 ReT2 Qhat2

/-- Direct concrete coordinate-2 macro-polygon normalization cancellation (`DEM.coord2_macro_cancel_exact`). -/
theorem egloCoord2_macro_cancel {N0_glo NC2 qC2 DQC2 QC2 : ℝ}
    (hNC2 : NC2 ≠ 0) (hQC2 : QC2 ≠ 0) (hQEq : QC2 = qC2 + DQC2) :
    (N0_glo * qC2 + (N0_glo / NC2) * NC2 * DQC2) / (NC2 * QC2) = N0_glo / NC2 :=
  coord2_macro_cancel_exact hNC2 hQC2 hQEq

/-! ### 3. Concrete `E_glo` Failure Rules & Deterministic Subsumption of `ruleGloCore` -/

/-- Live micro-cell index type `LiveMicroCellIdx R0 M_dir m` (automatic `Fintype`). -/
noncomputable def liveMicroCellFinset (R0 M_dir m : ℕ) : Finset (MicroSubCell R0 m) :=
  (microSubCellFinset R0 M_dir m).filter fun B => paperRefinedCellIsLive R0 B.cell

abbrev LiveMicroCellIdx (R0 M_dir m : ℕ) :=
  { B : MicroSubCell R0 m // B ∈ liveMicroCellFinset R0 M_dir m }

lemma LiveMicroCellIdx.isLive {R0 M_dir m : ℕ} (B : LiveMicroCellIdx R0 M_dir m) :
    paperRefinedCellIsLive R0 B.1.cell :=
  (Finset.mem_filter.mp B.2).2

/-- Concrete prefix-adapted `E_glo` micro-cell `L¹` open-count tracking rule (`ruleGloEgloQ`):
    fires at `k ≤ N` iff some live micro-cell `B` on its inclusive live window `k ≤ exitTick(B.cell)`
    deviates in `2^D`-state `L¹` norm beyond `qSl_k * c_Q * e_k^{1.2} * egloScaleB n m`. -/
def ruleGloEgloQ (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) (c_Q : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ B : LiveMicroCellIdx p.R0 M_dir m,
      k.1 ≤ paperRefinedCellExitTick n p.R0 B.1.cell ∧
      let c := B.1.cell
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0,
          |egloQOpen hn p.R0 M_dir hm st B.1 σ -
            ((A.card : ℝ) * band1SigProbStep M_dir n k.1 c σ * qSl)|

/-- Concrete prefix-adapted `E_glo` micro-cell `D₀`-character tracking rule (`ruleGloEgloQHat`). -/
def ruleGloEgloQHat (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (c_Q : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ B : LiveMicroCellIdx p.R0 M_dir m, ∃ a : NonTrivCharIdx D₀, ∃ isIm : Bool,
      k.1 ≤ paperRefinedCellExitTick n p.R0 B.1.cell ∧
      let c := B.1.cell
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st B.1 σ a isIm|

/-- **EXACT DETERMINISTIC MACRO-CELL SUBSUMPTION (`not_ruleGloMacroOpenTrack_of_not_egloQ`)**:
    Whenever every active cell `c` satisfies:
    1. `#{nonempty B ⊆ c} * egloScaleB ≤ 3 * |cellPts c|` (from `exists_N_nonEmptySq_scaleB_le_three_card`),
    2. `∏_d β_tot(d) ≥ (0.225 * certEpsDir)^D` (from `hDirCap`), and
    3. `3 * c_Q * (egloEClock p n k)^{6/5} ≤ certGloCoreRelTol * (0.225 * certEpsDir)^D`,
    `¬ ruleGloEgloQ` DETERMINISTICALLY IMPLIES `¬ ruleGloMacroOpenTrack`!! -/
theorem not_ruleGloMacroOpenTrack_of_not_egloQ (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {c_Q : ℝ} (hcQ0 : 0 ≤ c_Q)
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) ≤
        ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hTolCal : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref) :
    ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref := by
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  rintro ⟨hkLt, c, hcAct, hGt⟩
  have hcProp := paperRefinedCell_active_properties hkLt hcAct
  have hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir := hcProp.1
  have hcArea : 0 < polyArea p.R0 M_dir c := hcProp.2.1
  have hcLive : paperRefinedCellIsLive p.R0 c := hcProp.2.2.1
  have hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c := hcProp.2.2.2
  let st := pref (Fin.last k.1)
  let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
  have hqSlPos : 0 < qSl := Real.exp_pos _
  -- Partition `|openSet ∩ cellPts c - concreteQRef|` across all `m²` micro-cells `⟨c, i, j⟩`!
  let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
    (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
  have hCellPtsEq : (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1).cellPts c =
      paperRefinedCellPts hn p.R0 M_dir c := rfl
  rw [hCellPtsEq] at hGt
  have hOpenPart : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
      ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
        egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ := by
    have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c st.openSet
    have h1R : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
        ∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      exact_mod_cast h1.symm
    rw [h1R]
    have hFilt : (∑ ij : Fin m × Fin m,
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) =
        ∑ ij ∈ nonEmptySq, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
      have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hNE; exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
      rw [hEmp, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    rw [hFilt]
    refine Finset.sum_congr rfl fun ij _ => ?_
    unfold egloQOpen
    exact_mod_cast (sum_stateLabeledOpenSet_card st (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩)).symm
  have hRefPart : concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c =
      ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
        (((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          band1SigProbStep M_dir n k.1 c σ * qSl) := by
    have hCardPart : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
        ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c Finset.univ
      simp only [Finset.univ_inter] at h1
      have h1R : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
          ∑ ij : Fin m × Fin m, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
        exact_mod_cast h1.symm
      rw [h1R]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
      have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hNE; exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
      rw [hEmp, Finset.card_empty, Nat.cast_zero]
    have hSigSum : (∑ σ : Band1StateSig p.R0, band1SigProbStep M_dir n k.1 c σ) =
        ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d) := by
      unfold band1SigProbStep band1SigProbStepGen
      rw [← Fintype.prod_sum (fun (d : PaperBand1DirIdx p.R0) (b : Bool) =>
        if b = true then
          band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d)
        else
          band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d))]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      unfold band1BetaTotStep band1BetaTotStepGen band1Beta1StepGen band1Beta0StepGen betaTotOf beta0Of beta1Of
      ring
    unfold concreteQRef concreteQRefGen concreteQHatGen
    change ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d)) * qSl) = _
    rw [hCardPart, ← hSigSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  -- Bound each micro-cell `ij ∈ nonEmptySq` using `¬ ruleGloEgloQ`!
  have hPerSq : ∀ ij ∈ nonEmptySq,
      |∑ σ : Band1StateSig p.R0,
          (egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ -
           ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
             band1SigProbStep M_dir n k.1 c σ * qSl)| ≤
        qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
    intro ij _
    have hMemB : (⟨c, ij.1, ij.2⟩ : MicroSubCell p.R0 m) ∈ liveMicroCellFinset p.R0 M_dir m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, ij), Finset.mem_product.mpr ⟨hcFin, Finset.mem_univ ij⟩, rfl⟩, hcLive⟩
    have hNotGt : ¬ qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0,
          |egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ -
            ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
              band1SigProbStep M_dir n k.1 c σ * qSl| := fun h =>
      hNotQ ⟨⟨⟨c, ij.1, ij.2⟩, hMemB⟩, hkEx, h⟩
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (not_lt.mp hNotGt)
  have hDiffLe : |((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c| ≤
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) := by
    rw [hOpenPart, hRefPart, ← Finset.sum_sub_distrib]
    calc |∑ ij ∈ nonEmptySq,
            ((∑ σ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ) -
             ∑ σ : Band1StateSig p.R0,
               ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                 band1SigProbStep M_dir n k.1 c σ * qSl)|
        ≤ ∑ ij ∈ nonEmptySq,
            |(∑ σ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ) -
             ∑ σ : Band1StateSig p.R0,
               ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                 band1SigProbStep M_dir n k.1 c σ * qSl| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ij ∈ nonEmptySq, qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
            refine Finset.sum_le_sum fun ij hij => ?_
            rw [← Finset.sum_sub_distrib]
            exact hPerSq ij hij
      _ = (nonEmptySq.card : ℝ) * (qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) := by ring
  have hEClockNN : 0 ≤ (egloEClock p n k.1) ^ ((6 : ℝ) / 5) :=
    Real.rpow_nonneg (egloEClock_pos p n k.1).le _
  have hBetaProd := hBetaLo k.1 hkLt c
  have hQRefGe : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
      (((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) * qSl) ≤
      concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c := by
    unfold concreteQRef concreteQRefGen concreteQHatGen
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaProd hqSlPos.le) (Nat.cast_nonneg _)
  have hFinal : |((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c| ≤
      certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c := by
    calc |((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c|
        ≤ qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) := hDiffLe
      _ ≤ qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * (3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hScaleSum c hcFin hcArea) (by positivity)
      _ = (3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * qSl) := by ring
      _ ≤ (certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))) *
            (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * qSl) :=
            mul_le_mul_of_nonneg_right (hTolCal k.1 hkLt) (by positivity)
      _ = certGloCoreRelTol * (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            (((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) * qSl)) := by ring
      _ ≤ certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c :=
            mul_le_mul_of_nonneg_left hQRefGe certGloCoreRelTol_pos.le
  exact not_lt_of_ge hFinal hGt

/-- Unified actual `I_glo` stopping rule combining Band-1 block ODE, Band-1 line-cell open tracking,
    micro-cell `E_glo` open/character tracking (`ruleGloEgloQ`, `ruleGloEgloQHat`), and macro-macro-micro
    Band-3 triple tracking (`rEgloRS`). -/
def ruleGloActual (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (a_ode c_Q : ℝ)
    (rEgloRS : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule (ruleGloBand1ODE n p.R0 M_dir a_ode)
    (orFailureRule (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1)
      (orFailureRule (ruleGloEgloQ p hn M_dir RB2 c_Q)
        (orFailureRule (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) rEgloRS)))

/-- **DETERMINISTIC DISCHARGE OF `¬ ruleGloCore` FROM `¬ ruleGloActual`**:
    Because `¬ ruleGloEgloQ → ¬ ruleGloMacroOpenTrack` and `ruleGloActual` includes both
    `ruleGloBand1LineOpenTrack` and `ruleGloEgloQ`, `¬ ruleGloActual` deterministically implies
    `¬ ruleGloCore` (and hence all three deterministic obligations of `ConcretePaperFullFourTails`)! -/
theorem not_ruleGloCore_of_not_gloActual (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) {a_ode c_Q : ℝ} (hcQ0 : 0 ≤ c_Q)
    (rEgloRS : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ))
    (hBetaLo : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell p.R0,
      ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)) ≤
        ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d))
    (hTolCal : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotAct : ¬ ruleGloActual p hn M_dir RB2 D₀ a_ode c_Q rEgloRS k pref) :
    ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref := by
  have hNotLine : ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref :=
    fun h => hNotAct (Or.inr (Or.inl h))
  have hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref :=
    fun h => hNotAct (Or.inr (Or.inr (Or.inl h)))
  have hNotMacro := not_ruleGloMacroOpenTrack_of_not_egloQ p hn M_dir RB2 hcQ0 hScaleSum hBetaLo hTolCal k pref hNotQ
  rintro (hM | hL)
  · exact hNotMacro hM
  · exact hNotLine hL

/-! ### 4. Time-Varying `e(t_k)^{1.2}` Metzler–Doob Tails (`ruleGloEgloQ` & `ruleGloEgloQHat`) -/

/-- Polymorphic `2^D`-state Metzler–Doob `L¹` bound allowing nonzero initial discrepancy `e 0`
    (used for `egloQHat` where `|e 0| ≤ O(D₀ (n/m + D₀))` via `microSubCell_char_re_im_le`). -/
theorem metzler_2D_doob_l1_bound_init {D : Type*} [Fintype D] [DecidableEq D]
    (r : ℕ → D → ℝ) (e M δ : ℕ → (D → Bool) → ℝ) {M_max : ℝ}
    (hM0 : ∀ σ, M 0 σ = 0) :
    ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ,
        |((e (j + 1) σ - M (j + 1) σ) - (e j σ - M j σ)) -
          (metzlerOp (r j) (e j) σ - e j σ)| ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, |e k σ|) ≤
        (∑ σ : D → Bool, |e 0 σ|) +
        (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
  let u : ℕ → (D → Bool) → ℝ := fun j σ => e j σ - M j σ
  have hU : ∀ k : ℕ,
      (∀ j < k, ∀ d, 0 ≤ r j d) →
      (∀ j < k, ∑ d : D, r j d ≤ 1) →
      (∀ j < k, ∀ σ, |(u (j + 1) σ - u j σ) - (metzlerOp (r j) (e j) σ - e j σ)| ≤ δ j σ) →
      (∀ j ≤ k, (∑ σ : D → Bool, |M j σ|) ≤ M_max) →
      (∑ σ : D → Bool, |u k σ|) ≤
        (∑ σ : D → Bool, |e 0 σ|) +
        (2 * ∑ j ∈ Finset.range k, ∑ d : D, r j d) * M_max +
        ∑ j ∈ Finset.range k, ∑ σ : D → Bool, δ j σ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _
      simp [u, hM0]
    | succ k ih =>
      intro hr0 hrSum hStep hMBd
      have hPrev := ih
        (fun j hj => hr0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrSum j (Nat.lt_succ_of_lt hj))
        (fun j hj => hStep j (Nat.lt_succ_of_lt hj))
        (fun j hj => hMBd j (Nat.le_succ_of_le hj))
      have hEj : e k = fun τ => u k τ + M k τ := funext fun τ => by dsimp only [u]; ring
      have hUstep : ∀ σ : D → Bool,
          |u (k + 1) σ| ≤ |metzlerOp (r k) (u k) σ| + |metzlerOp (r k) (M k) σ - M k σ| + δ k σ := by
        intro σ
        have hMetAdd : metzlerOp (r k) (e k) σ = metzlerOp (r k) (u k) σ + metzlerOp (r k) (M k) σ := by
          rw [hEj]; exact metzlerOp_add (r k) (u k) (M k) σ
        have hId : u (k + 1) σ =
            metzlerOp (r k) (u k) σ + (metzlerOp (r k) (M k) σ - M k σ) +
            ((u (k + 1) σ - u k σ) - (metzlerOp (r k) (e k) σ - e k σ)) := by
          rw [hMetAdd]; dsimp only [u]; ring
        rw [hId]
        exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (hStep k (Nat.lt_succ_self k) σ))
      have hContr := metzlerOp_l1_contraction (r k) (u k)
        (hr0 k (Nat.lt_succ_self k)) (hrSum k (Nat.lt_succ_self k))
      have hOp := metzlerOp_sub_id_l1_le (r k) (M k) (hr0 k (Nat.lt_succ_self k))
      have hMk := hMBd k (Nat.le_succ k)
      have hSumR0 : 0 ≤ ∑ d : D, r k d := Finset.sum_nonneg fun d _ => hr0 k (Nat.lt_succ_self k) d
      have hOpM : 2 * (∑ d : D, r k d) * (∑ σ : D → Bool, |M k σ|) ≤
          2 * (∑ d : D, r k d) * M_max :=
        mul_le_mul_of_nonneg_left hMk (by linarith)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ σ : D → Bool, |u (k + 1) σ|)
          ≤ (∑ σ : D → Bool, |metzlerOp (r k) (u k) σ|) +
            (∑ σ : D → Bool, |metzlerOp (r k) (M k) σ - M k σ|) +
            (∑ σ : D → Bool, δ k σ) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun σ _ => hUstep σ
        _ ≤ (∑ σ : D → Bool, |u k σ|) + 2 * (∑ d : D, r k d) * M_max +
            (∑ σ : D → Bool, δ k σ) := by linarith
        _ ≤ _ := by linarith
  intro k hr0 hrSum hStep hMBd
  have hUk := hU k hr0 hrSum hStep hMBd
  have hMk := hMBd k le_rfl
  have hTri : (∑ σ : D → Bool, |e k σ|) ≤ (∑ σ : D → Bool, |u k σ|) + (∑ σ : D → Bool, |M k σ|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hEq : e k σ = u k σ + M k σ := by dsimp only [u]; ring
    rw [hEq]; exact abs_add_le _ _
  linarith

/-- **EXACT FIRST-FAILURE TAIL FOR `ruleGloEgloQ` WITH GROWING `e(t_k)^{1.2}` BARRIER**:
    Discharges `ruleGloEgloQ` directly on `concretePaperSpecFull` using:
    - `concretePaperSpecFull_truncated_stateDoob_twoSided_tail` + `ruleOrCut` (one Freedman + Chernoff
      bound per micro-cell `B`, uniform across ALL `k ≤ min(N, exitTick(B.cell), I)`!),
    - `egloEClock_rpow_sum_le` (exact `1 / (1.2 c₀)` discrete integral cancellation of `ln n`!),
    - `metzler_2D_doob_l1_bound`, and `egloEClock_mono` (`e_0 ≤ e_k`)! -/
theorem concretePaperSpecFull_egloQ_firstFailure_tail
    (p : ScheduleBase) {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hC0 : 0 ≤ p.C0) (huMax : 0 ≤ p.uMax) (heta1 : 0 ≤ p.eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_Q c_drift B_geom M_v M_t L_ch B_raw qSl_min B3_rate U_open V_max lam R_F : ℝ}
    (hcQPos : 0 < c_Q) (hcDrift0 : 0 ≤ c_drift) (hcDrift : c_drift ≤ (6 / 10 : ℝ) * p.c0)
    (hLch0 : 0 ≤ L_ch)
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe :
      let m := egloMicroGridM p n
      B_geom + ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * ((n / m + 1 : ℕ) : ℝ)) +
        ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hMv :
      ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
        (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hQSlLo : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n)),
      ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
        qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    (hMartAbsorb :
      let m := egloMicroGridM p n
      let N := Nat.floor (certMass * (n : ℝ))
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst
      let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
      (1 + 2 * R_tot) * ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) ≤
        (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m)
    (hGoodState : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
      (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
      ∀ ω, j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (((st.openSet ∩ A).card : ℝ) *
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (((st.openSet ∩ A).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell) ∧
      (∀ v ∈ st.openSet ∩ A,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    -- Per-step `E_glo` drift bound at scale `c_drift * c_Q * (ln n / n) * e_j^{1.2} * egloScaleB`:
    (hStepDrift : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
      (j : ℕ), j < Nat.floor (certMass * (n : ℝ)) →
      j ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
      ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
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
        c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let m := egloMicroGridM p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω =>
        prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ N ∧
        prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ prefixStop rStop ω) ≤
      2 * (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N m spec μ p_bad
  let hm : 0 < m := egloMicroGridM_pos p n
  let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst
  let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
  let EvB : LiveMicroCellIdx p.R0 M_dir m →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun B ω =>
    ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ paperRefinedCellExitTick n p.R0 B.1.cell ∧ k ≤ prefixStop rStop ω ∧
      let c := B.1.cell
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c
      qSl * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0,
          |egloQOpen hn p.R0 M_dir hm (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ -
            ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)|
  have hSubUnion : μ.probOf (fun ω =>
        prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ N ∧
        prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ B : LiveMicroCellIdx p.R0 M_dir m, EvB B ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω
    have hF : ruleGloEgloQ p hn M_dir RB2 c_Q ⟨k0, Nat.lt_succ_of_le hLeN⟩
        (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => ruleGloEgloQ p hn M_dir RB2 c_Q j (pathPrefix ω j))
        ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    have hPt : pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ (Fin.last k0) = ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ := by
      unfold pathPrefix; congr 1
    unfold ruleGloEgloQ at hF; rw [hPt] at hF
    rcases hF with ⟨B, hkEx, hGt⟩
    exact ⟨B, k0, hLeN, hkEx, hLeStop, hGt⟩
  have hPerB : ∀ B : LiveMicroCellIdx p.R0 M_dir m, μ.probOf (EvB B) ≤
      2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
    intro B
    let c := B.1.cell
    let A := microSubCellPts hn p.R0 M_dir hm B.1
    let T_B := paperRefinedCellExitTick n p.R0 c
    let rStopB := ruleOrCut rStop T_B
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    have hMaxInter : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.sup_le fun l _ => by
        rw [Finset.inter_comm]
        exact microSubCellPts_band1Line_inter_le hn p.R0 M_dir hm B.1 l :
          maxBand1LineInterCard (R0 := p.R0) A ≤ n / m + 1)
    have hMv0 : 0 ≤ M_v :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))) hMv
    have hBrawB : B_geom +
        ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ)) +
        (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw := by
      have h1 : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤
          (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * ((n / m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hMaxInter (Nat.cast_nonneg _)
      have h2 : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) ≤
          ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) :=
        mul_le_mul_of_nonneg_right hMaxInter (by linarith)
      linarith [hBrawGe]
    have hMvB : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v := by
      have hSubM : band1LinesMeeting (R0 := p.R0) A ⊆
          band1LinesMeeting (R0 := p.R0) (paperRefinedCellPts hn p.R0 M_dir c) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hU, v, hv⟩
        exact Finset.mem_filter.mpr ⟨hU, v, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2⟩⟩
      have hCardLe : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) ≤
          ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubM) (card_band1LinesMeeting_cell_le hn hM c)
      exact le_trans (mul_le_mul_of_nonneg_right hCardLe (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))) hMv
    have hDoobTail := concretePaperSpecFull_truncated_stateDoob_twoSided_tail (N := N)
      hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 rStopB (ι := Unit) (fun _ => c) (fun _ => A)
      (B_geom := B_geom) (a_virt := 2 * M_v + L_ch) (a_thin := 2 * M_t + L_ch)
      (θ_v := 1) (θ_t := 1) (qSl_min := qSl_min) (A_max := egloScaleB n m) (p_bad := p_bad)
      (V_max := V_max) (lam := lam) (R_F := R_F)
      (by norm_num) (by norm_num) hqSlPos hVpos hLamPos (by dsimp only [p_bad]; positivity)
      (fun _ => microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B.1)
      (fun _ j hj ω hI =>
        hQSlLo B j hj (Nat.succ_le_of_lt ((lt_prefixStop_ruleOrCut_iff rStop T_B ω hj.le).mp hI).2))
      (fun j hj ω hI => by
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hj.le).mp hI
        rcases hGoodState B j hj hBoth.2.le ω hBoth.1 with ⟨hNA, hNE, hG, _, _, _, _⟩
        exact ⟨hNA, hNE, fun _ => hG⟩)
      (fun _ j hj ω hI => by
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hj.le).mp hI
        rcases hGoodState B j hj hBoth.2.le ω hBoth.1 with ⟨_, _, _, hMtG, _, _, _⟩
        exact concretePaperSpecFull_chernoff_le_of_dirCap hn3 hM hDiv80k hC0 huMax heta1
          hDirCap hMSize hnSize hj.le _ A hMvB hMtG)
      hBrawPos (fun _ => hBrawB) hRatio
      (fun _ σ k hkN ω hkI => by
        let stepRate : ℝ :=
          (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
          (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
        have hStepRateNN : 0 ≤ stepRate := by
          dsimp only [stepRate]
          have h1 : 0 ≤ (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))
          have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          have h2 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
            unfold certAlphaDiscDerivMax; positivity
          linarith
        have hPerStep : ∀ j ∈ Finset.range k,
            (if j < prefixStop rStopB ω then
              (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c) ^ 2 *
              μ.condExp ℱ j (fun ω' =>
                (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω') ^ 2) ω
            else 0) ≤ B_raw * U_open * stepRate / qSl_min := by
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hjN : j < N := lt_of_lt_of_le hjk hkN
          by_cases hjI : j < prefixStop rStopB ω
          · rw [ite_eq_left_iff.mpr fun h => absurd hjI h]
            have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hjN.le).mp hjI
            rcases hGoodState B j hjN hBoth.2.le ω hBoth.1 with ⟨hNA, hNE, _, _, hOpenU, hSiteG, hSlackG⟩
            set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
            have hq1Pos : 0 < q1 := Real.exp_pos _
            have hq1Ge : qSl_min ≤ q1 := hQSlLo B j hjN (Nat.succ_le_of_lt hBoth.2)
            have hVarJ := fullThreeBandKernel_oneStep_goodPart_sq_le_entry_exit hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
              hjN c A (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1) σ hBrawPos.le ω hNA hNE
              (fun v hv => mem_concreteLivePts_of_le_exitTick hn p.R0 M_dir B.isLive hBoth.2.le
                (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2))
              (fun v hv => (hSiteG v hv).1) (fun v hv => (hSiteG v hv).2.1) hSlackG
            have hSiteSum :
                (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
                  ((∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) +
                    spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) v + spec.pSub j v)) ≤
                (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate := by
              calc _ ≤ ∑ _v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A, stepRate := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    have hSumD : (∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤
                        (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                      calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, certBand1RateConst / (n : ℝ) :=
                            Finset.sum_le_sum fun d _ =>
                              band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d _
                        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    have hPSubV : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                      concretePSub_le_const hn3 p.R0 M_dir RB2 hjN.le v
                    have hB3V : band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) v ≤ B3_rate :=
                      (hSiteG v hv).2.2
                    have hLowEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                      change concreteHLowMax p.C0 p.uMax p.eta1 n j + _ = _; unfold concreteHLowMax; ring
                    dsimp only [stepRate]; linarith
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            calc (1 / q1) ^ 2 * μ.condExp ℱ j (fun ω' =>
                    (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω') ^ 2) ω
                ≤ (1 / q1) ^ 2 * (B_raw * ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate)) :=
                  mul_le_mul_of_nonneg_left (le_trans hVarJ (mul_le_mul_of_nonneg_left hSiteSum hBrawPos.le)) (sq_nonneg _)
              _ ≤ (1 / q1) ^ 2 * (B_raw * ((U_open * q1) * stepRate)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hOpenU hStepRateNN) hBrawPos.le) (sq_nonneg _)
              _ = B_raw * U_open * stepRate / q1 := by field_simp [hq1Pos.ne']
              _ ≤ B_raw * U_open * stepRate / qSl_min :=
                  div_le_div_of_nonneg_left (by positivity) hqSlPos hq1Ge
          · exact absurd (lt_of_lt_of_le hjk hkI) hjI
        calc (∑ j ∈ Finset.range k, _)
            ≤ ∑ _j ∈ Finset.range k, (B_raw * U_open * stepRate / qSl_min) := Finset.sum_le_sum hPerStep
          _ = (k : ℝ) * (B_raw * U_open * stepRate / qSl_min) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
          _ ≤ V_max := hVarBudget)
    -- Step 2: Deterministic Metzler–Doob inclusion `EvB B ⊆ {∃ σ, ∃ k ≤ min(N, I_B), lam + bias < |M_m(k, σ)|}`!
    have hInc : μ.probOf (EvB B) ≤
        μ.probOf (fun ω => ∃ _ : Unit, ∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ prefixStop rStopB ω ∧
          lam + bias < |normStateDoobMartingale (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c A σ k ω|) := by
      unfold FinProbSpace.probOf
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hPos : 0 < μ.prob ω
      · split_ifs with hE hMart
        · exact le_rfl
        · exfalso; push Not at hMart
          rcases hE with ⟨k, hkN, hkEx, hkI, hGt⟩
          have hkIB : k ≤ prefixStop rStopB ω := le_prefixStop_ruleOrCut_of_le rStop T_B ω hkN hkEx hkI
          let rC : ℕ → PaperBand1DirIdx p.R0 → ℝ := fun j d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
          let e : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
            normStateOpenCount (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c A τ t ω -
            ((A.card : ℝ) * band1SigProbStep M_dir n t c τ)
          let M_m : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
            normStateDoobMartingale (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 c A τ t ω
          have hInit : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
            by_contra hNe
            have h0 : μ.prob ω = 0 := by
              change pathWeight (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N ω = 0
              unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hNe, zero_mul]
            linarith
          have he0 : ∀ σ, e 0 σ = 0 := fun σ => by
            dsimp only [e, normStateOpenCount]
            simp only [Nat.zero_le, ↓reduceDIte]
            have hQ0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 c = 1 := by
              unfold concreteQSlHatGen concreteAlphaTotGen; simp
            have hSig0 : band1SigProbStep M_dir n 0 c σ = if σ = (fun _ => false) then (1 : ℝ) else 0 :=
              band1SigProbStepGen_zero _ _ _ M_dir n c σ
            rw [hQ0, div_one, hSig0]
            have h0Eq : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
            rw [h0Eq, hInit]
            by_cases hAllF : σ = fun _ => false
            · subst hAllF
              have hSet : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n p.R0)) A (fun _ => false) = A := by
                ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
                exact ⟨fun h => h.1.2, fun hu => ⟨⟨Finset.mem_univ u, hu⟩, funext fun d => by
                  unfold siteStateSig initFullState; rfl⟩⟩
              simp [hSet]
            · have hEmp : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n p.R0)) A σ = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu
                have hSig := (Finset.mem_filter.mp hu).2
                apply hAllF; rw [← hSig]; funext d
                unfold siteStateSig initFullState; rfl
              simp [hEmp, hAllF]
          have hM0 : ∀ σ, M_m 0 σ = 0 := fun σ => by
            unfold M_m normStateDoobMartingale; simp
          have hBiasNN : 0 ≤ bias := by dsimp only [bias, p_bad]; have := egloScaleB_pos n m; positivity
          have hMMaxNN : 0 ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias) := by positivity
          have hMetz := metzler_2D_doob_l1_bound rC e M_m
            (fun j σ => |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|)
            (M_max := (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) hMMaxNN he0 hM0 k
            (fun j _ d => by
              dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
              have h1 := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
              have h2 := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
                (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
              positivity)
            (fun j hj => sum_band1BlockTargetRate_le_one_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hnDir
              (lt_of_lt_of_le hj hkN).le c)
            (fun _ _ _ => le_rfl)
            (fun j hj => by
              calc (∑ σ : Band1StateSig p.R0, |M_m j σ|)
                  ≤ ∑ _σ : Band1StateSig p.R0, (lam + bias) :=
                    Finset.sum_le_sum fun σ _ => hMart () σ j (le_trans hj hkN) (le_trans hj hkIB)
                _ = (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
          have hRateTot : (∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx p.R0, rC j d) ≤ R_tot := by
            have hSub := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j => ∑ d : PaperBand1DirIdx p.R0, rC j d) (Finset.range_mono hkN) (fun j _ _ =>
              Finset.sum_nonneg fun d _ => by
                dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
                have h1 := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
                have h2 := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
                  (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
                positivity)
            exact le_trans hSub (sum_range_band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize c)
          have hDriftTot :
              (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig p.R0,
                |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|) ≤
              (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
            have hEach : ∀ j ∈ Finset.range k,
                (∑ σ : Band1StateSig p.R0,
                  |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|) ≤
                (c_drift * c_Q * egloScaleB n m) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
              intro j hj
              have hjk : j < k := Finset.mem_range.mp hj
              have hS := hStepDrift B j (lt_of_lt_of_le hjk hkN) (le_trans hjk.le hkEx) ω (lt_of_lt_of_le hjk hkI) hPos
              linarith only [hS]
            have hInt := egloEClock_rpow_sum_le p (by omega : 1 < n) (by norm_num : (0 : ℝ) < (6 : ℝ) / 5) k
            have hCoeff : c_drift / (((6 : ℝ) / 5) * p.c0) ≤ 1 / 2 := by
              rw [div_le_iff₀ (mul_pos (by norm_num) p.c0_pos)]; linarith
            have hEClockNN : 0 ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
              Real.rpow_nonneg (egloEClock_pos p n k).le _
            calc (∑ j ∈ Finset.range k, _)
                ≤ ∑ j ∈ Finset.range k, (c_drift * c_Q * egloScaleB n m) *
                    ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := Finset.sum_le_sum hEach
              _ = (c_drift * c_Q * egloScaleB n m) *
                    ∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
                    (Finset.mul_sum _ _ _).symm
              _ ≤ (c_drift * c_Q * egloScaleB n m) *
                    ((egloEClock p n k) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) :=
                    mul_le_mul_of_nonneg_left hInt (by have := egloScaleB_pos n m; positivity)
              _ = (c_drift / (((6 : ℝ) / 5) * p.c0)) * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by ring
              _ ≤ (1 / 2 : ℝ) * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
                    mul_le_mul_of_nonneg_right hCoeff (by have := egloScaleB_pos n m; positivity)
              _ = (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by ring
          have hE0LeEk : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p (by omega) (Nat.zero_le k)) (by norm_num)
          have hMPart : (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx p.R0, rC j d) *
                ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) ≤
              (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
            have hMNN : 0 ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias) := by
              have : 0 ≤ bias := by dsimp only [bias, p_bad]; have := egloScaleB_pos n m; positivity
              positivity
            calc _ ≤ (1 + 2 * R_tot) * ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) :=
                    mul_le_mul_of_nonneg_right (by linarith) hMNN
              _ ≤ (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m := hMartAbsorb
              _ ≤ (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
                    have hSc := egloScaleB_pos n m
                    have h1 := mul_le_mul_of_nonneg_left hE0LeEk (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * c_Q)
                    exact mul_le_mul_of_nonneg_right h1 hSc.le
          have hNormLe : (∑ σ : Band1StateSig p.R0, |e k σ|) ≤
              c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by linarith
          -- Multiply through by `qSl > 0` to contradict `hGt`!
          let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c
          have hqSlPos : 0 < qSl := Real.exp_pos _
          have hMulQ : (∑ σ : Band1StateSig p.R0,
                |egloQOpen hn p.R0 M_dir hm (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ -
                  ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)|) =
              qSl * ∑ σ : Band1StateSig p.R0, |e k σ| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hEq : egloQOpen hn p.R0 M_dir hm (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ -
                ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl) = qSl * e k σ := by
              dsimp only [e, normStateOpenCount, egloQOpen, A]
              simp only [hkN, ↓reduceDIte]
              change ((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩)
                    (microSubCellPts hn p.R0 M_dir hm B.1) σ).card : ℝ) -
                  ((microSubCellPts hn p.R0 M_dir hm B.1).card : ℝ) * band1SigProbStep M_dir n k c σ * qSl =
                qSl * (((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩)
                    (microSubCellPts hn p.R0 M_dir hm B.1) σ).card : ℝ) / qSl -
                  ((microSubCellPts hn p.R0 M_dir hm B.1).card : ℝ) * band1SigProbStep M_dir n k c σ)
              field_simp [hqSlPos.ne']
            rw [hEq, abs_mul, abs_of_pos hqSlPos]
          have hCont := mul_le_mul_of_nonneg_left hNormLe hqSlPos.le
          rw [← hMulQ] at hCont
          exact not_lt_of_ge hCont hGt
        · exact μ.prob_nonneg ω
        · exact le_rfl
      · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω)
        simp [h0]
    have hSimpTail : 2 * (Fintype.card Unit : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
        (Fintype.card Unit : ℝ) * (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) =
        2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
        (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by simp
    exact (le_trans hInc hDoobTail).trans_eq hSimpTail
  calc μ.probOf _
      ≤ μ.probOf (fun ω => ∃ B : LiveMicroCellIdx p.R0 M_dir m, EvB B ω) := hSubUnion
    _ ≤ ∑ B : LiveMicroCellIdx p.R0 M_dir m, μ.probOf (EvB B) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _B : LiveMicroCellIdx p.R0 M_dir m,
          (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
           (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun B _ => hPerB B
    _ = (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
          (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
           (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by ring

/-! ### 4b. Signed `D₀`-Character Weighted Metzler–Doob Tail (`ruleGloEgloQHat`) -/

/-- Weighted state-labeled open count `∑_{u ∈ V_k^{(σ)}(A)} w u`. -/
noncomputable def weightedStateOpenCount {n R0 : ℕ}
    (w : (Fin n × Fin n) → ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) : ℝ :=
  ∑ u ∈ stateLabeledOpenSet st A σ, w u

/-- `qSl`-normalized weighted state-labeled open count along path `ω`. -/
noncomputable def normWeightedStateOpenCount {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (w : (Fin n × Fin n) → ℝ)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  if hk : k ≤ N then
    weightedStateOpenCount w (ω ⟨k, Nat.lt_succ_of_le hk⟩) A σ /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  else 0

/-- Raw one-step weighted state-labeled difference on path `ω`. -/
noncomputable def rawWeightedStateOpenDiff {n N R0 : ℕ}
    (w : (Fin n × Fin n) → ℝ)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  if hj : j < N then
    weightedStateOpenCount w (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
    weightedStateOpenCount w (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ
  else 0

/-- Doob martingale of `normWeightedStateOpenCount`. -/
noncomputable def normWeightedStateDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (w : (Fin n × Fin n) → ℝ)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) *
    (rawWeightedStateOpenDiff w A σ j ω - μ.condExp ℱ j (rawWeightedStateOpenDiff w A σ j) ω)

/-- Observable bad-jump predicate for `rawWeightedStateOpenDiff`. -/
def observableWeightedBadJump {n N R0 : ℕ}
    (w : (Fin n × Fin n) → ℝ) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (B_raw : ℝ) (j : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
  B_raw < |rawWeightedStateOpenDiff w A σ j ω|

/-- Centered truncated Doob martingale for `normWeightedStateOpenCount`. -/
noncomputable def truncWeightedStateDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (w : (Fin n × Fin n) → ℝ)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (B_raw : ℝ) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) *
    centeredTruncation μ ℱ j (observableWeightedBadJump w A σ B_raw j) (rawWeightedStateOpenDiff w A σ j) ω

/-- Pointwise symmetric-difference bound for `|∑_{u ∈ T} w u - ∑_{u ∈ S} w u|` when `|w u| ≤ 1`. -/
lemma abs_sum_sub_sum_le_symmDiff {α : Type*} [DecidableEq α] (S T : Finset α)
    (w : α → ℝ) (hw : ∀ u, |w u| ≤ 1) :
    |(∑ u ∈ T, w u) - (∑ u ∈ S, w u)| ≤ (((T \ S) ∪ (S \ T)).card : ℝ) := by
  have hTS : T = (T ∩ S) ∪ (T \ S) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ S <;> simp [h]
  have hST : S = (S ∩ T) ∪ (S \ T) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ T <;> simp [h]
  have hT : ∑ u ∈ T, w u = (∑ u ∈ T ∩ S, w u) + ∑ u ∈ T \ S, w u := by
    conv_lhs => rw [hTS]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  have hS : ∑ u ∈ S, w u = (∑ u ∈ S ∩ T, w u) + ∑ u ∈ S \ T, w u := by
    conv_lhs => rw [hST]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  rw [hT, hS, Finset.inter_comm S T]
  have hSubEq : ((∑ u ∈ T ∩ S, w u) + ∑ u ∈ T \ S, w u) - ((∑ u ∈ T ∩ S, w u) + ∑ u ∈ S \ T, w u) =
      (∑ u ∈ T \ S, w u) - (∑ u ∈ S \ T, w u) := by ring
  rw [hSubEq]
  have hDisj : Disjoint (T \ S) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hCardU : (((T \ S) ∪ (S \ T)).card : ℝ) = ((T \ S).card : ℝ) + ((S \ T).card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hDisj
  rw [hCardU]
  have h1 : |∑ u ∈ T \ S, w u| ≤ ((T \ S).card : ℝ) := by
    calc |∑ u ∈ T \ S, w u| ≤ ∑ u ∈ T \ S, |w u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun u _ => hw u
      _ = ((T \ S).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : |∑ u ∈ S \ T, w u| ≤ ((S \ T).card : ℝ) := by
    calc |∑ u ∈ S \ T, w u| ≤ ∑ u ∈ S \ T, |w u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ S \ T, (1 : ℝ) := Finset.sum_le_sum fun u _ => hw u
      _ = ((S \ T).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact le_trans (abs_sub _ _) (add_le_add h1 h2)

/-- Exact 4-way one-step jump bound on `stepFromCoins` for any `|w u| ≤ 1` weighted count. -/
theorem stepFromCoins_weightedStateOpen_diff_le {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (w_pt : Fin n × Fin n)
    (virtCoins : PaperBand1LineIdx n R0 → Bool)
    (thinCoins : (Fin n × Fin n) → Bool)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ u, |wt u| ≤ 1) :
    let linePts := fun l : PaperBand1LineIdx n R0 => latticeLinePts l.dir l.toLatticeIntercept
    let next := stepFromCoins linePts st w_pt virtCoins thinCoins
    |weightedStateOpenCount wt next A σ - weightedStateOpenCount wt st A σ| ≤
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w_pt).card : ℝ) +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins +
      bernHitCount (st.openSet ∩ A) thinCoins := by
  intro linePts next
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ A) ∩ geometricBlocked st.placed w_pt
  let E_realB1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d => linePts (band1LineOfPtDir d w_pt) ∩ A
  let E_virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).biUnion fun l => linePts l ∩ A
  let E_thin : Finset (Fin n × Fin n) := (st.openSet ∩ A).filter (fun v => thinCoins v = true)
  have hSub :
      (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) ⊆
      E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    have hvOpenA : v ∈ st.openSet ∩ A := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · have hMem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        rcases Finset.mem_inter.mp hMem with ⟨hvNextOpen, hvA⟩
        have hvStOpen : v ∈ st.openSet := by
          change v ∈ (stepFromCoins linePts st w_pt virtCoins thinCoins).openSet at hvNextOpen
          unfold stepFromCoins at hvNextOpen
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvNextOpen).1).1
        exact Finset.mem_inter.mpr ⟨hvStOpen, hvA⟩
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvOpenA).2
    by_contra hNotIn
    have hNotGeom : v ∉ geometricBlocked st.placed w_pt := fun hG =>
      hNotIn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hvOpenA, hG⟩))))
    have hNotReal : ∀ l : PaperBand1LineIdx n R0, ¬ (w_pt ∈ linePts l ∧ v ∈ linePts l) := by
      intro l ⟨hwl, hvl⟩
      apply hNotIn; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlEq : l = band1LineOfPtDir l.dirIdx w_pt := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w_pt).mp hwl
      refine Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, ?_⟩
      rw [← hlEq]; exact Finset.mem_inter.mpr ⟨hvl, hvA⟩
    have hNotVirt : ∀ l : PaperBand1LineIdx n R0, v ∈ linePts l → virtCoins l = false := by
      intro l hvl; cases hV : virtCoins l
      · rfl
      · exfalso; apply hNotIn; apply Finset.mem_union_left; apply Finset.mem_union_right
        have hlMeet : l ∈ band1LinesMeeting (R0 := R0) A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, Finset.mem_inter.mpr ⟨hvl, hvA⟩⟩⟩
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hV⟩, Finset.mem_inter.mpr ⟨hvl, hvA⟩⟩
    have hNotThin : thinCoins v = false := by
      cases hT : thinCoins v
      · rfl
      · exfalso; apply hNotIn; apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hvOpenA, hT⟩
    have hvNextOpen : v ∈ next.openSet := by
      change v ∈ (stepFromCoins linePts st w_pt virtCoins thinCoins).openSet
      unfold stepFromCoins; dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvOpenA).1, ?_⟩, hNotThin⟩
      intro hDel
      rcases Finset.mem_union.mp hDel with hGR | hV
      · rcases Finset.mem_union.mp hGR with hG | hR
        · exact hNotGeom hG
        · rcases Finset.mem_biUnion.mp hR with ⟨l, _, hMem⟩
          by_cases hCond : w_pt ∈ linePts l ∧ st.lineState l = 1
          · rw [ite_eq_left_iff.mpr fun h => absurd hCond h] at hMem
            exact hNotReal l ⟨hCond.1, hMem⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h hCond] at hMem
            exact Finset.notMem_empty v hMem
      · rcases Finset.mem_biUnion.mp hV with ⟨l, _, hMem⟩
        by_cases hCond : ((st.lineState l).1 < 2 ∧ w_pt ∉ linePts l ∧ virtCoins l = true) ∧
            (if (st.lineState l).1 < 2 ∧ w_pt ∉ linePts l ∧ virtCoins l = true then
              bumpLineState (if w_pt ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
             else if w_pt ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hCond h] at hMem
          have hF := hNotVirt l hMem
          rw [hF] at hCond; cases hCond.1.2.2
        · rw [ite_eq_right_iff.mpr fun h => absurd h hCond] at hMem
          exact Finset.notMem_empty v hMem
    have hSigEq : siteStateSig next v = siteStateSig st v := by
      funext d
      unfold siteStateSig
      set l := band1LineOfPtDir d v
      have hvl : v ∈ linePts l := mem_latticeLinePts_band1LineOfPtDir d v
      have hwl : w_pt ∉ linePts l := fun h => hNotReal l ⟨h, hvl⟩
      have hvc : virtCoins l = false := hNotVirt l hvl
      have hLineEq : next.lineState l = st.lineState l := by
        change (stepFromCoins linePts st w_pt virtCoins thinCoins).lineState l = st.lineState l
        unfold stepFromCoins; dsimp only
        have hNotVF : ¬ ((st.lineState l).1 < 2 ∧ w_pt ∉ linePts l ∧ virtCoins l = true) := by
          intro h; rw [hvc] at h; cases h.2.2
        rw [ite_eq_right_iff.mpr fun h => absurd h hNotVF, ite_eq_right_iff.mpr fun h => absurd h hwl]
      rw [hLineEq]
    have hIff : v ∈ stateLabeledOpenSet next A σ ↔ v ∈ stateLabeledOpenSet st A σ := by
      unfold stateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter]
      rw [hSigEq]
      exact ⟨fun ⟨⟨_, hA⟩, hS⟩ => ⟨⟨(Finset.mem_inter.mp hvOpenA).1, hA⟩, hS⟩,
             fun ⟨⟨_, hA⟩, hS⟩ => ⟨⟨hvNextOpen, hA⟩, hS⟩⟩
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (hIff.mp (Finset.mem_sdiff.mp h1).1)
    · exact (Finset.mem_sdiff.mp h2).2 (hIff.mpr (Finset.mem_sdiff.mp h2).1)
  have hCardReal : (E_realB1.card : ℝ) ≤
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ) := by
    have hNat : E_realB1.card ≤ Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by
      calc E_realB1.card
          ≤ ∑ d : PaperBand1DirIdx R0, (linePts (band1LineOfPtDir d w_pt) ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _d : PaperBand1DirIdx R0, maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun d _ => Finset.le_sup (f := fun l : PaperBand1LineIdx n R0 =>
              (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card) (Finset.mem_univ (band1LineOfPtDir d w_pt))
        _ = Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hNat
  have hCardVirt : (E_virt.card : ℝ) ≤
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins := by
    have hNat : E_virt.card ≤
        ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card *
          maxBand1LineInterCard (R0 := R0) A := by
      calc E_virt.card
          ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true), (linePts l ∩ A).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true),
              maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun l _ => Finset.le_sup (f := fun l : PaperBand1LineIdx n R0 =>
              (latticeLinePts l.dir l.toLatticeIntercept ∩ A).card) (Finset.mem_univ l)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hCast : (E_virt.card : ℝ) ≤
        (((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card : ℝ) *
          (maxBand1LineInterCard (R0 := R0) A : ℝ) := by exact_mod_cast hNat
    have hHitEq : bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins =
        (((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card : ℝ) :=
      bernHitCount_eq_card_filter (band1LinesMeeting (R0 := R0) A) virtCoins
    rw [hHitEq, mul_comm]; exact hCast
  have hCardThin : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ A) thinCoins :=
    (bernHitCount_eq_card_filter (st.openSet ∩ A) thinCoins).symm
  have hUnionNat :
      ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
       (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card ≤
      E_geom.card + E_realB1.card + E_virt.card + E_thin.card := by
    have h1 := Finset.card_le_card hSub
    have h2 := Finset.card_union_le (E_geom ∪ E_realB1 ∪ E_virt) E_thin
    have h3 := Finset.card_union_le (E_geom ∪ E_realB1) E_virt
    have h4 := Finset.card_union_le E_geom E_realB1
    omega
  have hUnionR : (((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card : ℝ) ≤
      (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by
    exact_mod_cast hUnionNat
  have hBase := abs_sum_sub_sum_le_symmDiff (stateLabeledOpenSet st A σ) (stateLabeledOpenSet next A σ) wt hwt
  unfold weightedStateOpenCount
  linarith

/-- One-step conditional bad-jump probability bound for any `|wt u| ≤ 1` weighted count. -/
theorem fullThreeBandKernel_oneStep_weightedBadJump_prob_le {n N R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLinePts : spec.linePts = fun l => latticeLinePts l.dir l.toLatticeIntercept)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ u, |wt u| ≤ 1)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    {B_geom a_virt a_thin θ_v θ_t : ℝ}
    (hθv : 0 < θ_v) (hθt : 0 < θ_t)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur j, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hGeom : ∀ c ∈ spec.A_cur j, ∀ w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c,
      (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A ∩ geometricBlocked (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed w).card : ℝ) ≤ B_geom) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let B_raw : ℝ := B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt + a_thin
    μ.condExp ℱ j (badIndicator (observableWeightedBadJump wt A σ B_raw j)) ω ≤
      Real.exp ((Real.exp θ_v - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) * (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - θ_t * a_thin) := by
  intro μ ℱ st B_raw
  have hDet : ∀ c ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c,
      ∀ virtCoins thinCoins,
        B_raw < |weightedStateOpenCount wt (stepFromCoins spec.linePts st w virtCoins thinCoins) A σ -
          weightedStateOpenCount wt st A σ| →
        a_virt < bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins ∨
        a_thin < bernHitCount (st.openSet ∩ A) thinCoins := by
    intro c hc w hw virtCoins thinCoins hBad
    have hJump := stepFromCoins_weightedStateOpen_diff_le st w virtCoins thinCoins A σ wt hwt
    rw [← hLinePts] at hJump
    have hG := hGeom c hc w hw
    by_contra hNot; push Not at hNot
    have hMulV : (maxBand1LineInterCard (R0 := R0) A : ℝ) *
        bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins ≤
        (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt :=
      mul_le_mul_of_nonneg_left hNot.1 (Nat.cast_nonneg _)
    dsimp only [B_raw] at hBad; linarith
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]; positivity
  have hMarkov := fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAb hNonempty
    (fun next => B_raw < |weightedStateOpenCount wt next A σ - weightedStateOpenCount wt st A σ|)
    (band1LinesMeeting (R0 := R0) A) (st.openSet ∩ A) hθv.le hθt.le a_virt a_thin
    (fun c hc w hw vc tc hB => (hDet c hc w hw vc tc hB).imp le_of_lt le_of_lt)
  have hEq : μ.condExp ℱ j (badIndicator (observableWeightedBadJump wt A σ B_raw j)) ω =
      μ.condExp ℱ j (fun ω' => if B_raw < |weightedStateOpenCount wt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ -
        weightedStateOpenCount wt st A σ| then (1 : ℝ) else 0) ω := by
    unfold FinProbSpace.condExp
    simp only [hFib, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
    · simp only [hH, ↓reduceIte]
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      unfold badIndicator observableWeightedBadJump rawWeightedStateOpenDiff
      simp only [hj, ↓reduceDIte, hAtJ]
    · simp only [hH, ↓reduceIte]
  rw [hEq]
  exact hMarkov

/-- Pointwise variance bound `goodPart(rawWeightedDiff)² ≤ B_raw * |rawWeightedDiff|` and exact
    `|rawWeightedDiff| ≤ enter + leave` conditional expectation bound! -/
theorem fullThreeBandKernel_oneStep_goodPart_weighted_sq_le {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) {j : ℕ} (hj : j < N)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ u, |wt u| ≤ 1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hSub : A ⊆ paperRefinedCellPts hn R0 M_dir c) (σ : Band1StateSig R0)
    {B_raw : ℝ} (hB0 : 0 ≤ B_raw)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlack : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    μ.condExp ℱ j (fun ω' =>
      (goodPart (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω') ^ 2) ω ≤
      B_raw * ∑ v ∈ st.openSet ∩ A,
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v) := by
  intro spec μ ℱ st rC
  have hPtSq : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      (goodPart (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω') ^ 2 ≤
      B_raw * |rawWeightedStateOpenDiff wt A σ j ω'| := fun ω' => by
    unfold goodPart observableWeightedBadJump
    split_ifs with hBad
    · simp only [sq, zero_mul]; exact mul_nonneg hB0 (abs_nonneg _)
    · have hLe : |rawWeightedStateOpenDiff wt A σ j ω'| ≤ B_raw := not_lt.mp hBad
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hLe (abs_nonneg _)
  have hStep1 := le_trans (μ.condExp_mono ℱ j hPtSq ω) (by rw [μ.condExp_const_mul ℱ j])
  -- Bound `μ.condExp ℱ j |rawWeightedDiff| ω` by `enter + leave`, identical to unweighted!
  refine le_trans hStep1 (mul_le_mul_of_nonneg_left ?_ hB0)
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · have h0 : μ.condExp ℱ j (fun ω' => |rawWeightedStateOpenDiff wt A σ j ω'|) ω = 0 := by
      unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
    rw [h0]
    refine Finset.sum_nonneg fun v hv => ?_
    have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have hT := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
      have hB := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
      positivity
    have h2 : 0 ≤ spec.hLowMax j :=
      le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1 (hB2Le v hv)
    have h3 : 0 ≤ band3DelProb spec j st v :=
      (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
    have h4 : 0 ≤ spec.pSub j v := concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v
    linarith
  · -- On every positive-prob fiber path `ω'`, `|rawWeightedStateOpenDiff| ≤ |enter| + |leave| = enter + leave`!
    -- Compare directly against the exact enter/leave bound of `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le`?
    -- Note `|∑_{S'} wt - ∑_S wt| ≤ ((S' \ S) ∪ (S \ S')).card = (S' \ S).card + (S \ S').card`,
    -- which on `S' ⊆ st.openSet ∩ A` is literally `(∑ v ∈ (open ∩ A).filter (≠ σ), enter v) + (∑ v ∈ S, leave v)`!
    let enter : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun v ω' => if v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ then (1 : ℝ) else 0
    let leave : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun v ω' => if v ∉ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ then (1 : ℝ) else 0
    have hAbsPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        |rawWeightedStateOpenDiff wt A σ j ω'| ≤
          (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') := by
      intro ω' hH hPos
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      have hStepPos : 0 < fullThreeBandTrans spec j st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
        rw [← hAtJ]
        have hProdPos : 0 < (if ω' 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) *
            ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
        by_contra hLe
        have h0 : fullThreeBandTrans spec j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
            (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 :=
          le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg j _ _)
        have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
        rw [hProd0, mul_zero] at hProdPos; exact lt_irrefl 0 hProdPos
      have hSubOpen : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ⊆ st.openSet :=
        fullThreeBandTrans_openSet_subset spec j st _ hStepPos
      unfold rawWeightedStateOpenDiff
      simp only [hj, ↓reduceDIte, hAtJ]
      set next := ω' ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hBase := abs_sum_sub_sum_le_symmDiff (stateLabeledOpenSet st A σ) (stateLabeledOpenSet next A σ) wt hwt
      have hDisj : Disjoint (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ)
          (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hUCard : (((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
          (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card : ℝ) =
          ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card : ℝ) +
          ((stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card : ℝ) := by
        exact_mod_cast Finset.card_union_of_disjoint hDisj
      have hE1 : ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card : ℝ) =
          ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω' := by
        dsimp only [enter]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext v
        simp only [Finset.mem_sdiff, stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨⟨⟨hvO, hvA⟩, hvS⟩, hNot⟩ => ⟨⟨⟨hSubOpen hvO, hvA⟩, fun hEq => hNot ⟨⟨hSubOpen hvO, hvA⟩, hEq⟩⟩, ⟨⟨hvO, hvA⟩, hvS⟩⟩,
               fun ⟨⟨_, hNe⟩, hNext⟩ => ⟨hNext, fun hSt => hNe hSt.2⟩⟩
      have hE2 : ((stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card : ℝ) =
          ∑ v ∈ stateLabeledOpenSet st A σ, leave v ω' := by
        dsimp only [leave]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext v
        dsimp only [next]; simp only [Finset.mem_sdiff, Finset.mem_filter]
      unfold weightedStateOpenCount
      rw [hUCard, hE1, hE2] at hBase
      exact hBase
    -- Note that the RHS `enter + leave` is bounded by `∑ v ∈ st.openSet ∩ A, (∑_d rC d + hLowMax + band3DelProb + pSub)`
    -- using the EXACT same per-site bound as `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le`!
    -- Even better: for `wt = fun _ => 1` on positive-prob paths, `enter` and `leave` are bounded individually by
    -- `band1Hit` (for `v ∉ stateLabeledOpenSet st A σ`) and `band1Hit + siteDel` (for `v ∈ stateLabeledOpenSet st A σ`).
    -- Let's apply `hCondFiberLe` + `condExp_add` + `sum` directly!
    have hCondFiberLe : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
        (∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' → f ω' ≤ g ω') →
        μ.condExp ℱ j f ω ≤ μ.condExp ℱ j g ω := by
      intro f g hPt
      unfold FinProbSpace.condExp
      simp only [hFib, ↓reduceIte]
      have hFibPos : 0 < μ.fiberProb ℱ j ω :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Ne.symm hFib)
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
      split_ifs with hH
      · by_cases hPos : 0 < μ.prob ω'
        · exact mul_le_mul_of_nonneg_left (hPt ω' hH hPos) hPos.le
        · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω'); simp [h0]
      · exact le_rfl
    -- Notice: for EVERY `v ∈ st.openSet ∩ A`, `enter v` (when `sig ≠ σ`) equals `|rawStateOpenDiff {v} σ j|` (since `{v}` starts empty at `σ`)
    -- AND `leave v` (when `sig = σ`) equals `|rawStateOpenDiff {v} σ j|` (since `{v}` starts with 1 element at `σ`)!!
    -- SO CALLING `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le` ON `{v}` DISCHARGES BOTH IN 10 LINES!!
    have hCondSum : ∀ (S : Finset (Fin n × Fin n))
        (F : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
        μ.condExp ℱ j (fun ω' => ∑ v ∈ S, F v ω') ω = ∑ v ∈ S, μ.condExp ℱ j (F v) ω := by
      intro S F
      induction S using Finset.induction_on with
      | empty => unfold FinProbSpace.condExp; simp
      | insert a s ha ih =>
        have hEq : (fun ω' => ∑ v ∈ insert a s, F v ω') = fun ω' => F a ω' + ∑ v ∈ s, F v ω' := by
          funext ω'; exact Finset.sum_insert ha
        rw [hEq, μ.condExp_add ℱ j, ih, Finset.sum_insert ha]
    have hStepCE := hCondFiberLe _ _ hAbsPt
    rw [μ.condExp_add ℱ j, hCondSum, hCondSum] at hStepCE
    have hEnterOne : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        μ.condExp ℱ j (enter v) ω ≤
          (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v := by
      intro v hv
      have hvOA : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
      have hvNe : siteStateSig st v ≠ σ := (Finset.mem_filter.mp hv).2
      have hSubV : ({v} : Finset (Fin n × Fin n)) ⊆ paperRefinedCellPts hn R0 M_dir c :=
        Finset.singleton_subset_iff.mpr (hSub (Finset.mem_inter.mp hvOA).2)
      have hInterV : st.openSet ∩ {v} = {v} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_inter.mp hvOA).1, h⟩⟩
      have hEnterEq : μ.condExp ℱ j (enter v) ω ≤ μ.condExp ℱ j (fun ω' => |rawStateOpenDiff {v} σ j ω'|) ω := by
        refine hCondFiberLe _ _ fun ω' hH _ => ?_
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        unfold rawStateOpenDiff enter; simp only [hj, ↓reduceDIte, hAtJ]
        have hSt0 : (stateLabeledOpenSet st {v} σ).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; have h1 := Finset.mem_filter.mp hu
          have huv : u = v := Finset.mem_singleton.mp (Finset.mem_inter.mp h1.1).2
          exact hvNe (huv ▸ h1.2)
        rw [hSt0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        split_ifs with hIn
        · have h1 : v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) {v} σ := by
            have hM := Finset.mem_filter.mp hIn
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hM.1).1, Finset.mem_singleton_self v⟩, hM.2⟩
          exact_mod_cast Finset.one_le_card.mpr ⟨v, h1⟩
        · exact Nat.cast_nonneg _
      have hSing := fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
        hj c {v} hSubV σ ω hNotAb hNonempty
        (fun u hu => hALive u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        (fun u hu => hB2Le u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        (fun u hu => hThinLe1 u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        hSlack
      dsimp only at hSing
      rw [hInterV, Finset.sum_singleton] at hSing
      exact le_trans hEnterEq hSing
    have hLeaveOne : ∀ v ∈ stateLabeledOpenSet st A σ,
        μ.condExp ℱ j (leave v) ω ≤
          (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v := by
      intro v hv
      have hvOA : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
      have hvSig : siteStateSig st v = σ := (Finset.mem_filter.mp hv).2
      have hSubV : ({v} : Finset (Fin n × Fin n)) ⊆ paperRefinedCellPts hn R0 M_dir c :=
        Finset.singleton_subset_iff.mpr (hSub (Finset.mem_inter.mp hvOA).2)
      have hInterV : st.openSet ∩ {v} = {v} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_inter.mp hvOA).1, h⟩⟩
      have hLeaveEq : μ.condExp ℱ j (leave v) ω ≤ μ.condExp ℱ j (fun ω' => |rawStateOpenDiff {v} σ j ω'|) ω := by
        refine hCondFiberLe _ _ fun ω' hH _ => ?_
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        unfold rawStateOpenDiff leave; simp only [hj, ↓reduceDIte, hAtJ]
        have hSt1 : stateLabeledOpenSet st {v} σ = {v} := by
          ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ (Finset.mem_inter.mp hvOA).1, h⟩, h ▸ hvSig⟩⟩
        rw [hSt1, Finset.card_singleton, Nat.cast_one]
        by_cases hIn : v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ
        · rw [ite_eq_right_iff.mpr fun h => absurd hIn h]; exact abs_nonneg _
        · rw [ite_eq_left_iff.mpr fun h => absurd hIn h]
          have hNext0 : (stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) {v} σ).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro u hu; have hM := Finset.mem_filter.mp hu
            have huv : u = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hM.1).2
            subst huv
            exact hIn (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hM.1).1, (Finset.mem_inter.mp hvOA).2⟩, hM.2⟩)
          rw [hNext0, Nat.cast_zero]; norm_num
      have hSing := fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
        hj c {v} hSubV σ ω hNotAb hNonempty
        (fun u hu => hALive u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        (fun u hu => hB2Le u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        (fun u hu => hThinLe1 u (by rw [hInterV] at hu; rwa [Finset.mem_singleton.mp hu]))
        hSlack
      dsimp only at hSing
      rw [hInterV, Finset.sum_singleton] at hSing
      exact le_trans hLeaveEq hSing
    have hSplitSum := Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A) (fun v => siteStateSig st v = σ)
      (fun v => (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)
    have hSum1 := Finset.sum_le_sum hEnterOne
    have hSum2 := Finset.sum_le_sum hLeaveOne
    change (∑ v ∈ stateLabeledOpenSet st A σ,
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) +
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) =
        (∑ v ∈ st.openSet ∩ A,
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) at hSplitSum
    linarith [hStepCE, hSum1, hSum2, hSplitSum]

set_option maxHeartbeats 800000 in
/-- **EXACT FIRST-FAILURE TAIL FOR `ruleGloEgloQHat` (`D₀`-CHARACTER MODES, GROWING `e(t_k)^{1.2}` BARRIER)**:
    Combines:
    - `ConcreteMicroSubcell.microSubCell_char_re_im_le` for the `k = 0` initial discrepancy `|Q̂_0|`,
    - `stepFromCoins_weightedStateOpen_diff_le` + `fullThreeBandKernel_oneStep_weightedBadJump_prob_le`
      + `fullThreeBandKernel_oneStep_goodPart_weighted_sq_le` + `stopped_freedman_firstFailure_bound`
      for the truncated weighted Doob martingale,
    - `metzler_2D_doob_l1_bound_init` + `egloEClock_rpow_sum_le` for the growing `e_k^{1.2}` barrier! -/
theorem concretePaperSpecFull_egloQHat_firstFailure_tail
    (p : ScheduleBase) {n M_dir RB2 D₀ : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hD₀ : 0 < D₀) (hC0 : 0 ≤ p.C0) (huMax : 0 ≤ p.uMax) (heta1 : 0 ≤ p.eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_Q c_drift B_geom M_v M_t L_ch B_raw qSl_min B3_rate U_open V_max lam R_F : ℝ}
    (hcQPos : 0 < c_Q) (hcDrift0 : 0 ≤ c_drift) (hcDrift : c_drift ≤ (6 / 10 : ℝ) * p.c0)
    (hLch0 : 0 ≤ L_ch)
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe :
      let m := egloMicroGridM p n
      B_geom + ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * ((n / m + 1 : ℕ) : ℝ)) +
        ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hMv :
      ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) *
        (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hQSlLo : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n)),
      ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
        qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    -- Initial `D₀`-character cancellation + martingale absorb into `(1/2) c_Q e_0^{1.2} egloScaleB`:
    (hInitAndMart :
      let m := egloMicroGridM p n
      let N := Nat.floor (certMass * (n : ℝ))
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst
      let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
      ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
          ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) +
        (1 + 2 * R_tot) * ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) ≤
        (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m)
    (hGoodState : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
      (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
      ∀ ω, j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := microSubCellPts hn p.R0 M_dir hm B.1
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (((st.openSet ∩ A).card : ℝ) *
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (((st.openSet ∩ A).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) B.1.cell) ∧
      (∀ v ∈ st.openSet ∩ A,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    (hStepDriftHat : ∀ (B : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
      (a : NonTrivCharIdx D₀) (isIm : Bool)
      (j : ℕ), j < Nat.floor (certMass * (n : ℝ)) →
      j ≤ paperRefinedCellExitTick n p.R0 B.1.cell →
      ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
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
        c_drift * c_Q * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let m := egloMicroGridM p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let K_hat : ℝ := (Fintype.card (LiveMicroCellIdx p.R0 M_dir m) : ℝ) *
      (Fintype.card (NonTrivCharIdx D₀) : ℝ) * 2
    μ.probOf (fun ω =>
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ N ∧
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ prefixStop rStop ω) ≤
      2 * K_hat * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
      K_hat * (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N m spec μ p_bad K_hat
  let hm : 0 < m := egloMicroGridM_pos p n
  let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * certBand1RateConst
  let bias : ℝ := (N : ℝ) * (egloScaleB n m / qSl_min) * p_bad
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let IdxHat := LiveMicroCellIdx p.R0 M_dir m × NonTrivCharIdx D₀ × Bool
  let EvH : IdxHat → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun q ω =>
    let B := q.1; let a := q.2.1; let isIm := q.2.2
    ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ paperRefinedCellExitTick n p.R0 B.1.cell ∧ k ≤ prefixStop rStop ω ∧
      let c := B.1.cell
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c
      qSl * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ a isIm|
  have hSubUnion : μ.probOf (fun ω =>
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ N ∧
        prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ q : IdxHat, EvH q ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω
    have hF : ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q ⟨k0, Nat.lt_succ_of_le hLeN⟩
        (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q j (pathPrefix ω j))
        ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    have hPt : pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ (Fin.last k0) = ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ := by
      unfold pathPrefix; congr 1
    unfold ruleGloEgloQHat at hF; rw [hPt] at hF
    rcases hF with ⟨B, a, isIm, hkEx, hGt⟩
    exact ⟨(B, a, isIm), k0, hLeN, hkEx, hLeStop, hGt⟩
  have hPerQ : ∀ q : IdxHat, μ.probOf (EvH q) ≤
      2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
    rintro ⟨B, a, isIm⟩
    let c := B.1.cell
    let A := microSubCellPts hn p.R0 M_dir hm B.1
    let wt := egloCharWeight (n := n) D₀ a isIm
    have hwt : ∀ u, |wt u| ≤ 1 := egloCharWeight_abs_le_one D₀ a isIm
    let T_B := paperRefinedCellExitTick n p.R0 c
    let rStopB := ruleOrCut rStop T_B
    let I_B := prefixStop rStopB
    have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_B ω)) := fun j hj ω₁ ω₂ hEq => by
      have hIff : I_B ω₁ ≤ j ↔ I_B ω₂ ≤ j := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rStopB ω₁ ω₂ hEq)
      exact decide_eq_decide.mpr (by omega)
    have hMaxInter : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.sup_le fun l _ => by
        rw [Finset.inter_comm]
        exact microSubCellPts_band1Line_inter_le hn p.R0 M_dir hm B.1 l :
          maxBand1LineInterCard (R0 := p.R0) A ≤ n / m + 1)
    have hMv0 : 0 ≤ M_v :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))) hMv
    have hBrawB : B_geom +
        ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ)) +
        (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw := by
      have h1 : (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤
          (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * ((n / m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hMaxInter (Nat.cast_nonneg _)
      have h2 : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) ≤
          ((n / m + 1 : ℕ) : ℝ) * (2 * M_v + L_ch) :=
        mul_le_mul_of_nonneg_right hMaxInter (by linarith)
      linarith [hBrawGe]
    have hMvB : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v := by
      have hSubM : band1LinesMeeting (R0 := p.R0) A ⊆
          band1LinesMeeting (R0 := p.R0) (paperRefinedCellPts hn p.R0 M_dir c) := by
        intro l hl; rcases Finset.mem_filter.mp hl with ⟨hU, v, hv⟩
        exact Finset.mem_filter.mpr ⟨hU, v, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2⟩⟩
      have hCardLe : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) ≤
          ((Fintype.card (PaperBand1DirIdx p.R0) * (n / M_dir + 2) : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubM) (card_band1LinesMeeting_cell_le hn hM c)
      exact le_trans (mul_le_mul_of_nonneg_right hCardLe (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))) hMv
    -- Step 1: Conditional bad-jump probability `≤ p_bad` for every `σ` and `j < N` on `{j < I_B}`!
    have hCondBad : ∀ (σ : Band1StateSig p.R0), ∀ j < N, ∀ ω, j < I_B ω →
        μ.condExp ℱ j (badIndicator (observableWeightedBadJump wt A σ B_raw j)) ω ≤ p_bad := by
      intro σ j hj ω hjIB
      have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hj.le).mp hjIB
      rcases hGoodState B j hj hBoth.2.le ω hBoth.1 with ⟨hNA, hNE, hG, hMtG, _, _, _⟩
      have hBase := fullThreeBandKernel_oneStep_weightedBadJump_prob_le spec rfl wt hwt A σ j hj ω
        (B_geom := B_geom) (a_virt := 2 * M_v + L_ch) (a_thin := 2 * M_t + L_ch)
        (θ_v := 1) (θ_t := 1) zero_lt_one zero_lt_one hNA hNE hG
      have hCh := concretePaperSpecFull_chernoff_le_of_dirCap (RB2 := RB2) (L := L_ch)
        hn3 hM hDiv80k hC0 huMax heta1
        hDirCap hMSize hnSize hj.le _ A hMvB hMtG
      have hMono : ∀ ω', badIndicator (observableWeightedBadJump (N := N) wt A σ B_raw j) ω' ≤
          badIndicator (observableWeightedBadJump (N := N) wt A σ
            (B_geom + ((Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ)) +
              (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch)) j) ω' := fun ω' => by
        unfold badIndicator observableWeightedBadJump
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_le_of_lt hBrawB h1) h2
        · norm_num
        · exact le_rfl
      exact le_trans (μ.condExp_mono ℱ j hMono ω) (le_trans hBase hCh)
    -- Step 2: Two-sided Freedman tail for `truncWeightedStateDoob`!
    let Mt : Band1StateSig p.R0 → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
      fun σ k ω => truncWeightedStateDoob (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 wt c A σ B_raw k ω
    let MtNeg : Band1StateSig p.R0 → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
      fun σ k ω => -Mt σ k ω
    have hMtStep : ∀ σ j ω, Mt σ (j + 1) ω - Mt σ j ω =
        (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c) *
        centeredTruncation μ ℱ j (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω := by
      intro σ j ω; unfold Mt truncWeightedStateDoob; rw [Finset.sum_range_succ]; ring
    have hMtMeas : ∀ σ k, k ≤ N → IsMeasurable ℱ k (Mt σ k) := by
      intro σ k hk ω₁ ω₂ hEq
      unfold Mt truncWeightedStateDoob
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjLt hk
      have hRawEq : rawWeightedStateOpenDiff wt A σ j ω₁ = rawWeightedStateOpenDiff wt A σ j ω₂ := by
        unfold rawWeightedStateOpenDiff; simp only [hjN, ↓reduceDIte]
        have h1 := agree_of_pathFiltration_eq hk hEq ⟨j + 1, Nat.lt_succ_of_le hjN⟩ hjLt
        have h2 := agree_of_pathFiltration_eq hk hEq ⟨j, Nat.lt_succ_of_le hjN.le⟩ hjLt.le
        rw [h1, h2]
      have hGoodEq : goodPart (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω₁ =
          goodPart (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω₂ := by
        unfold goodPart observableWeightedBadJump; rw [hRawEq]
      have hCEEq := isMeasurable_mono hjLt.le
        (μ.condExp_isMeasurable ℱ j (goodPart (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j)))
        ω₁ ω₂ hEq
      unfold centeredTruncation; rw [hGoodEq, hCEEq]
    have hMtMart : ∀ σ j, j < N → ∀ ω, μ.condExp ℱ j (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') ω = 0 := by
      intro σ j _ ω
      have hFun : (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') = fun ω' =>
          (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c) *
          centeredTruncation μ ℱ j (observableWeightedBadJump wt A σ B_raw j) (rawWeightedStateOpenDiff wt A σ j) ω' :=
        funext fun ω' => hMtStep σ j ω'
      rw [hFun, μ.condExp_const_mul ℱ j, centeredTruncation_condExp_zero, mul_zero]
    have hStepCap : ∀ σ j, j < N → ∀ ω, j < I_B ω → |Mt σ (j + 1) ω - Mt σ j ω| ≤ 2 * B_raw / qSl_min := by
      intro σ j hj ω hjIB
      rw [hMtStep]
      have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hj.le).mp hjIB
      set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
      have hq1Pos : 0 < q1 := Real.exp_pos _
      have hq1Ge : qSl_min ≤ q1 := hQSlLo B j hj (Nat.succ_le_of_lt hBoth.2)
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos)]
      have hC := centeredTruncation_cap μ ℱ j (observableWeightedBadJump wt A σ B_raw j)
        (rawWeightedStateOpenDiff wt A σ j) ω hBrawPos.le (fun x hx => not_lt.mp hx)
      calc (1 / q1) * |centeredTruncation μ ℱ j (observableWeightedBadJump wt A σ B_raw j)
              (rawWeightedStateOpenDiff wt A σ j) ω|
          ≤ (1 / q1) * (2 * B_raw) := mul_le_mul_of_nonneg_left hC (one_div_pos.mpr hq1Pos).le
        _ = 2 * B_raw / q1 := by ring
        _ ≤ 2 * B_raw / qSl_min := div_le_div_of_nonneg_left (by positivity) hqSlPos hq1Ge
    have hQuadMt : ∀ σ k, k ≤ N → ∀ ω, k ≤ I_B ω →
        (∑ j ∈ Finset.range k, if j < I_B ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤ V_max := by
      intro σ k hkN ω hkIB
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      have hStepRateNN : 0 ≤ stepRate := by
        dsimp only [stepRate]
        have h1 : 0 ≤ (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))
        have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have h2 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
          unfold certAlphaDiscDerivMax; positivity
        linarith
      have hPerStep : ∀ j ∈ Finset.range k,
          (if j < I_B ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤
          B_raw * U_open * stepRate / qSl_min := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hjN : j < N := lt_of_lt_of_le hjk hkN
        have hjIB : j < I_B ω := lt_of_lt_of_le hjk hkIB
        simp only [hjIB, ↓reduceIte]
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hjN.le).mp hjIB
        rcases hGoodState B j hjN hBoth.2.le ω hBoth.1 with ⟨hNA, hNE, _, _, hOpenU, hSiteG, hSlackG⟩
        set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
        have hq1Pos : 0 < q1 := Real.exp_pos _
        have hq1Ge : qSl_min ≤ q1 := hQSlLo B j hjN (Nat.succ_le_of_lt hBoth.2)
        have hSqFn : (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) = fun ω' =>
            (1 / q1) ^ 2 * (centeredTruncation μ ℱ j (observableWeightedBadJump wt A σ B_raw j)
              (rawWeightedStateOpenDiff wt A σ j) ω') ^ 2 := by
          funext ω'; rw [hMtStep]; ring
        rw [hSqFn, μ.condExp_const_mul ℱ j]
        have hVar1 := mul_le_mul_of_nonneg_left
          (centeredTruncation_variance_le μ ℱ j (observableWeightedBadJump wt A σ B_raw j)
            (rawWeightedStateOpenDiff wt A σ j) ω) (sq_nonneg (1 / q1))
        have hVarJ := fullThreeBandKernel_oneStep_goodPart_weighted_sq_le hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          hjN wt hwt c A (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1) σ hBrawPos.le ω hNA hNE
          (fun v hv => mem_concreteLivePts_of_le_exitTick hn p.R0 M_dir B.isLive hBoth.2.le
            (microSubCellPts_subset_cell hn p.R0 M_dir hm B.1 (Finset.mem_inter.mp hv).2))
          (fun v hv => (hSiteG v hv).1) (fun v hv => (hSiteG v hv).2.1) hSlackG
        have hSiteSum :
            (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
              ((∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) +
                spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) v + spec.pSub j v)) ≤
            (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate := by
          calc _ ≤ ∑ _v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A, stepRate := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hSumD : (∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤
                    (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                  calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, certBand1RateConst / (n : ℝ) :=
                        Finset.sum_le_sum fun d _ =>
                          band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d _
                    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hPSubV : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                  concretePSub_le_const hn3 p.R0 M_dir RB2 hjN.le v
                have hB3V : band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) v ≤ B3_rate :=
                  (hSiteG v hv).2.2
                have hLowEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                    (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                  change concreteHLowMax p.C0 p.uMax p.eta1 n j + _ = _; unfold concreteHLowMax; ring
                dsimp only [stepRate]; linarith
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ (1 / q1) ^ 2 * (B_raw * ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate)) :=
              le_trans hVar1 (mul_le_mul_of_nonneg_left (le_trans hVarJ (mul_le_mul_of_nonneg_left hSiteSum hBrawPos.le)) (sq_nonneg _))
          _ ≤ (1 / q1) ^ 2 * (B_raw * ((U_open * q1) * stepRate)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOpenU hStepRateNN) hBrawPos.le) (sq_nonneg _)
          _ = B_raw * U_open * stepRate / q1 := by field_simp [hq1Pos.ne']
          _ ≤ B_raw * U_open * stepRate / qSl_min := div_le_div_of_nonneg_left (by positivity) hqSlPos hq1Ge
      calc (∑ j ∈ Finset.range k, _)
          ≤ ∑ _j ∈ Finset.range k, (B_raw * U_open * stepRate / qSl_min) := Finset.sum_le_sum hPerStep
        _ = (k : ℝ) * (B_raw * U_open * stepRate / qSl_min) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
        _ ≤ V_max := hVarBudget
    have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I_B hIAdapt Mt
      (fun σ ω => by unfold Mt truncWeightedStateDoob; simp) hMtMeas
      (M_step := 2 * B_raw / qSl_min) (V_max := V_max) (lam := lam) (R_F := R_F)
      (by positivity) hVpos hLamPos hRatio
      (fun σ j hj ω _ => le_of_eq (hMtMart σ j hj ω))
      (fun σ j hj ω hjI => le_trans (le_abs_self _) (hStepCap σ j hj ω hjI)) hQuadMt
    have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I_B hIAdapt MtNeg
      (fun σ ω => by unfold MtNeg Mt truncWeightedStateDoob; simp)
      (fun σ k hk ω₁ ω₂ hEq => by dsimp only [MtNeg]; rw [hMtMeas σ k hk ω₁ ω₂ hEq])
      (M_step := 2 * B_raw / qSl_min) (V_max := V_max) (lam := lam) (R_F := R_F)
      (by positivity) hVpos hLamPos hRatio
      (fun σ j hj ω _ => by
        have hFn : (fun ω' => MtNeg σ (j + 1) ω' - MtNeg σ j ω') = fun ω' => -(1 : ℝ) * (Mt σ (j + 1) ω' - Mt σ j ω') := by
          funext ω'; dsimp only [MtNeg]; ring
        rw [hFn, μ.condExp_const_mul ℱ j, hMtMart σ j hj ω, mul_zero])
      (fun σ j hj ω hjI => by
        have hEq : MtNeg σ (j + 1) ω - MtNeg σ j ω = -(Mt σ (j + 1) ω - Mt σ j ω) := by dsimp only [MtNeg]; ring
        rw [hEq]; exact le_trans (neg_le_abs _) (hStepCap σ j hj ω hjI))
      (fun σ k hk ω hkI => by
        have hEq : ∀ j ∈ Finset.range k,
            (if j < I_B ω then μ.condExp ℱ j (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) ω else 0) =
            (if j < I_B ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) := fun j _ => by
          have hSq : (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) = fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2 := by
            funext ω'; dsimp only [MtNeg]; ring
          rw [hSq]
        rw [Finset.sum_congr rfl hEq]; exact hQuadMt σ k hk ω hkI)
    have hBadTail : μ.probOf (fun ω => ∃ σ : Band1StateSig p.R0, ∃ j < N, j < I_B ω ∧
        observableWeightedBadJump wt A σ B_raw j ω) ≤
        (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
      have hEachS : ∀ σ : Band1StateSig p.R0,
          μ.probOf (fun ω => ∃ j < N, j < I_B ω ∧ observableWeightedBadJump wt A σ B_raw j ω) ≤ (N : ℝ) * p_bad :=
        fun σ => probOf_exists_stopped_bad_le μ ℱ N I_B hIAdapt
          (fun j => observableWeightedBadJump wt A σ B_raw j) (by dsimp only [p_bad]; positivity) (hCondBad σ)
      calc _ ≤ ∑ σ : Band1StateSig p.R0,
              μ.probOf (fun ω => ∃ j < N, j < I_B ω ∧ observableWeightedBadJump wt A σ B_raw j ω) :=
            μ.probOf_exists_univ_le _
        _ ≤ ∑ _σ : Band1StateSig p.R0, ((N : ℝ) * p_bad) := Finset.sum_le_sum fun σ _ => hEachS σ
        _ = (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- Step 3: Deterministic `metzler_2D_doob_l1_bound_init` + `microSubCell_char_re_im_le` + `egloEClock_rpow_sum_le`!
    have hCombine : μ.probOf (EvH (B, a, isIm)) ≤
        μ.probOf (fun ω =>
          (∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ I_B ω ∧ lam ≤ Mt σ k ω) ∨
          (∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ I_B ω ∧ lam ≤ MtNeg σ k ω) ∨
          (∃ σ : Band1StateSig p.R0, ∃ j < N, j < I_B ω ∧ observableWeightedBadJump wt A σ B_raw j ω)) := by
      unfold FinProbSpace.probOf
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hPos : 0 < μ.prob ω
      · split_ifs with hE hG
        · exact le_rfl
        · exfalso; push Not at hG
          rcases hG with ⟨hPosB, hNegB, hNoBad⟩
          rcases hE with ⟨k, hkN, hkEx, hkI, hGt⟩
          have hkIB : k ≤ I_B ω := le_prefixStop_ruleOrCut_of_le rStop T_B ω hkN hkEx hkI
          let rC : ℕ → PaperBand1DirIdx p.R0 → ℝ := fun j d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
          let e : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
            normWeightedStateOpenCount (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 wt c A τ t ω
          let M_m : ℕ → Band1StateSig p.R0 → ℝ := fun t τ =>
            normWeightedStateDoob (N := N) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 wt c A τ t ω
          -- Bound `|M_m j σ| ≤ lam + bias` for all `j ≤ k` using `|M_m - Mt| ≤ bias`!
          have hM_le : ∀ j ≤ k, ∀ σ : Band1StateSig p.R0, |M_m j σ| ≤ lam + bias := by
            intro j hjk σ
            have hMtAbs : |Mt σ j ω| ≤ lam := abs_le.mpr
              ⟨by have := (hNegB σ j (le_trans hjk hkN) (le_trans hjk hkIB)).le; dsimp only [MtNeg] at this; linarith,
               (hPosB σ j (le_trans hjk hkN) (le_trans hjk hkIB)).le⟩
            have hDiffBias : |M_m j σ - Mt σ j ω| ≤ bias := by
              unfold M_m normWeightedStateDoob Mt truncWeightedStateDoob
              rw [← Finset.sum_sub_distrib]
              calc |∑ i ∈ Finset.range j, _|
                  ≤ ∑ i ∈ Finset.range j, |(1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (i + 1) c) *
                      (rawWeightedStateOpenDiff wt A σ i ω - μ.condExp ℱ i (rawWeightedStateOpenDiff wt A σ i) ω) -
                      (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (i + 1) c) *
                      centeredTruncation μ ℱ i (observableWeightedBadJump wt A σ B_raw i) (rawWeightedStateOpenDiff wt A σ i) ω| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i ∈ Finset.range j, ((egloScaleB n m / qSl_min) * p_bad) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hij : i < j := Finset.mem_range.mp hi
                    have hiN : i < N := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkN
                    have hiIB : i < I_B ω := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkIB
                    have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_B ω hiN.le).mp hiIB
                    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (i + 1) c
                    have hq1Pos : 0 < q1 := Real.exp_pos _
                    have hq1Ge : qSl_min ≤ q1 := hQSlLo B i hiN (Nat.succ_le_of_lt hBoth.2)
                    have hFact : (1 / q1) * (rawWeightedStateOpenDiff wt A σ i ω - μ.condExp ℱ i (rawWeightedStateOpenDiff wt A σ i) ω) -
                        (1 / q1) * centeredTruncation μ ℱ i (observableWeightedBadJump wt A σ B_raw i) (rawWeightedStateOpenDiff wt A σ i) ω =
                        (1 / q1) * ((rawWeightedStateOpenDiff wt A σ i ω - μ.condExp ℱ i (rawWeightedStateOpenDiff wt A σ i) ω) -
                          centeredTruncation μ ℱ i (observableWeightedBadJump wt A σ B_raw i) (rawWeightedStateOpenDiff wt A σ i) ω) := by ring
                    rw [hFact, abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos)]
                    have hNotBadI : ¬ observableWeightedBadJump wt A σ B_raw i ω := hNoBad σ i hiN hiIB
                    have hRawCap : ∀ (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
                        |rawWeightedStateOpenDiff (N := N) wt A σ i ω'| ≤ egloScaleB n m := fun ω' => by
                      unfold rawWeightedStateOpenDiff; simp only [hiN, ↓reduceDIte]
                      have h1 := abs_sum_sub_sum_le_symmDiff
                        (stateLabeledOpenSet (ω' ⟨i, Nat.lt_succ_of_le hiN.le⟩) A σ)
                        (stateLabeledOpenSet (ω' ⟨i + 1, Nat.succ_lt_succ hiN⟩) A σ) wt hwt
                      have hSubA : (stateLabeledOpenSet (ω' ⟨i + 1, Nat.succ_lt_succ hiN⟩) A σ \
                          stateLabeledOpenSet (ω' ⟨i, Nat.lt_succ_of_le hiN.le⟩) A σ) ∪
                          (stateLabeledOpenSet (ω' ⟨i, Nat.lt_succ_of_le hiN.le⟩) A σ \
                          stateLabeledOpenSet (ω' ⟨i + 1, Nat.succ_lt_succ hiN⟩) A σ) ⊆ A := by
                        intro u hu; rcases Finset.mem_union.mp hu with h1 | h2
                        · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1).2
                        · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2
                      exact le_trans h1 (le_trans (by exact_mod_cast Finset.card_le_card hSubA)
                        (microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm B.1))
                    have hBias1 := centeredTruncation_raw_bias_le μ ℱ i
                      (observableWeightedBadJump wt A σ B_raw i) (rawWeightedStateOpenDiff wt A σ i) ω
                      hNotBadI (M := egloScaleB n m) (fun x _ => hRawCap x)
                    rw [abs_sub_comm] at hBias1
                    have hBias2 := le_trans hBias1 (mul_le_mul_of_nonneg_left (hCondBad σ i hiN ω hiIB) (egloScaleB_pos n m).le)
                    calc (1 / q1) * _ ≤ (1 / q1) * (egloScaleB n m * p_bad) :=
                          mul_le_mul_of_nonneg_left hBias2 (one_div_pos.mpr hq1Pos).le
                      _ = (egloScaleB n m / q1) * p_bad := by ring
                      _ ≤ (egloScaleB n m / qSl_min) * p_bad :=
                          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (egloScaleB_pos n m).le hqSlPos hq1Ge)
                            (by dsimp only [p_bad]; positivity)
                _ = (j : ℝ) * ((egloScaleB n m / qSl_min) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (N : ℝ) * ((egloScaleB n m / qSl_min) * p_bad) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans hjk hkN))
                      (by have := egloScaleB_pos n m; dsimp only [p_bad]; positivity)
                _ = bias := by dsimp only [bias]; ring
            have hTri : |M_m j σ| ≤ |Mt σ j ω| + |M_m j σ - Mt σ j ω| := by
              have hEq : M_m j σ = Mt σ j ω + (M_m j σ - Mt σ j ω) := by ring
              conv_lhs => rw [hEq]
              exact abs_add_le _ _
            linarith
          -- Bound initial `D₀`-character discrepancy `∑ σ, |e 0 σ|` via `microSubCell_char_re_im_le`!
          have hInit : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
            by_contra hNe
            have h0 : μ.prob ω = 0 := by
              change pathWeight (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N ω = 0
              unfold pathWeight; rw [ite_eq_right_iff.mpr fun h => absurd h hNe, zero_mul]
            linarith
          have hInitBound : (∑ σ : Band1StateSig p.R0, |e 0 σ|) ≤
              ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) *
                ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := by
            let allF : Band1StateSig p.R0 := fun _ => false
            have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 c = 1 := by
              unfold concreteQSlHatGen concreteAlphaTotGen; simp
            have hZeroOther : ∀ σ : Band1StateSig p.R0, σ ≠ allF → |e 0 σ| = 0 := fun σ hNe => by
              have hEmp : stateLabeledOpenSet (ω ⟨0, Nat.zero_lt_succ N⟩) A σ = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu
                have hSig := (Finset.mem_filter.mp hu).2
                apply hNe; rw [← hSig]; funext d
                have h0Eq : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
                rw [h0Eq, hInit]; unfold siteStateSig initFullState; rfl
              dsimp only [e, normWeightedStateOpenCount]
              simp only [Nat.zero_le, ↓reduceDIte]
              unfold weightedStateOpenCount; rw [hEmp, Finset.sum_empty, zero_div, abs_zero]
            have hSumSingle : (∑ σ : Band1StateSig p.R0, |e 0 σ|) = |e 0 allF| :=
              Finset.sum_eq_single allF (fun σ _ hNe => hZeroOther σ hNe) (fun h => absurd (Finset.mem_univ _) h)
            rw [hSumSingle]
            have hAllFSet : stateLabeledOpenSet (ω ⟨0, Nat.zero_lt_succ N⟩) A allF = A := by
              ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
              have h0Eq : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
              rw [h0Eq, hInit]
              constructor
              · exact fun h => h.1.2
              · intro hu; refine ⟨⟨Finset.mem_univ u, hu⟩, funext fun d => ?_⟩
                unfold siteStateSig initFullState; rfl
            dsimp only [e, normWeightedStateOpenCount]
            simp only [Nat.zero_le, ↓reduceDIte]
            rw [hQSl0, div_one]
            unfold weightedStateOpenCount; rw [hAllFSet]
            have hChar := microSubCell_char_re_im_le hn p.R0 hM hm B.1 hD₀
              ((a.1.1 : ℤ), (a.1.2 : ℤ)) (nonTrivCharIdx_not_dvd a)
            dsimp only [wt, egloCharWeight, A]
            cases isIm
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hChar.1
            · simp only [↓reduceIte]; exact hChar.2
          have hMetz := metzler_2D_doob_l1_bound_init rC e M_m
            (fun j σ => |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|)
            (M_max := (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias))
            (fun σ => by unfold M_m normWeightedStateDoob; simp) k
            (fun j _ d => by
              dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
              have hT := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
              have hB := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
                (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
              positivity)
            (fun j hj => sum_band1BlockTargetRate_le_one_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hnDir
              (lt_of_lt_of_le hj hkN).le c)
            (fun _ _ _ => le_rfl)
            (fun j hj => by
              calc (∑ σ : Band1StateSig p.R0, |M_m j σ|)
                  ≤ ∑ _σ : Band1StateSig p.R0, (lam + bias) := Finset.sum_le_sum fun σ _ => hM_le j hj σ
                _ = (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
          have hRateTot : (∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx p.R0, rC j d) ≤ R_tot := by
            have hSub := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j => ∑ d : PaperBand1DirIdx p.R0, rC j d) (Finset.range_mono hkN) (fun j _ _ =>
              Finset.sum_nonneg fun d _ => by
                dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
                have hT := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  M_dir (certStageOfStep n j) d.1 (c.band1Band d)).le
                have hB := (betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid)
                  (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))).le
                positivity)
            exact le_trans hSub (sum_range_band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize c)
          have hDriftTot :
              (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig p.R0,
                |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|) ≤
              (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
            have hEach : ∀ j ∈ Finset.range k,
                (∑ σ : Band1StateSig p.R0,
                  |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rC j) (e j) σ - e j σ)|) ≤
                (c_drift * c_Q * egloScaleB n m) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
              intro j hj
              have hjk : j < k := Finset.mem_range.mp hj
              have hS := hStepDriftHat B a isIm j (lt_of_lt_of_le hjk hkN) (le_trans hjk.le hkEx) ω (lt_of_lt_of_le hjk hkI) hPos
              linarith only [hS]
            have hInt := egloEClock_rpow_sum_le p (by omega : 1 < n) (by norm_num : (0 : ℝ) < (6 : ℝ) / 5) k
            have hCoeff : c_drift / (((6 : ℝ) / 5) * p.c0) ≤ 1 / 2 := by
              rw [div_le_iff₀ (mul_pos (by norm_num) p.c0_pos)]; linarith
            have hEClockNN : 0 ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
              Real.rpow_nonneg (egloEClock_pos p n k).le _
            calc (∑ j ∈ Finset.range k, _)
                ≤ ∑ j ∈ Finset.range k, (c_drift * c_Q * egloScaleB n m) *
                    ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := Finset.sum_le_sum hEach
              _ = (c_drift * c_Q * egloScaleB n m) *
                    ∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
                    (Finset.mul_sum _ _ _).symm
              _ ≤ (c_drift * c_Q * egloScaleB n m) *
                    ((egloEClock p n k) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) :=
                    mul_le_mul_of_nonneg_left hInt (by have := egloScaleB_pos n m; positivity)
              _ = (c_drift / (((6 : ℝ) / 5) * p.c0)) * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by ring
              _ ≤ (1 / 2 : ℝ) * (c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m) :=
                    mul_le_mul_of_nonneg_right hCoeff (by have := egloScaleB_pos n m; positivity)
              _ = (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by ring
          have hE0LeEk : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p (by omega) (Nat.zero_le k)) (by norm_num)
          have hMNN : 0 ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias) := by
            have : 0 ≤ bias := by dsimp only [bias, p_bad]; have := egloScaleB_pos n m; positivity
            positivity
          have hInitMartPart : (∑ σ : Band1StateSig p.R0, |e 0 σ|) +
              (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx p.R0, rC j d) *
                ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) ≤
              (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
            have h1 : (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx p.R0, rC j d) *
                ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) ≤
                (1 + 2 * R_tot) * ((Fintype.card (Band1StateSig p.R0) : ℝ) * (lam + bias)) :=
              mul_le_mul_of_nonneg_right (by linarith) hMNN
            have h2 : (1 / 2 : ℝ) * c_Q * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * egloScaleB n m ≤
                (1 / 2 : ℝ) * c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
              have hSc := egloScaleB_pos n m
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0LeEk (by positivity)) hSc.le
            linarith [hInitBound, h1, hInitAndMart, h2]
          have hNormLe : (∑ σ : Band1StateSig p.R0, |e k σ|) ≤
              c_Q * (egloEClock p n k) ^ ((6 : ℝ) / 5) * egloScaleB n m := by linarith
          let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c
          have hqSlPos : 0 < qSl := Real.exp_pos _
          have hMulQ : (∑ σ : Band1StateSig p.R0,
                |egloQHat hn p.R0 M_dir hm D₀ (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ a isIm|) =
              qSl * ∑ σ : Band1StateSig p.R0, |e k σ| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hEq : egloQHat hn p.R0 M_dir hm D₀ (ω ⟨k, Nat.lt_succ_of_le hkN⟩) B.1 σ a isIm = qSl * e k σ := by
              dsimp only [e, normWeightedStateOpenCount, egloQHat, weightedStateOpenCount, wt, A]
              simp only [hkN, ↓reduceDIte]
              change weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω ⟨k, Nat.lt_succ_of_le hkN⟩)
                  (microSubCellPts hn p.R0 M_dir hm B.1) σ =
                qSl * (weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω ⟨k, Nat.lt_succ_of_le hkN⟩)
                  (microSubCellPts hn p.R0 M_dir hm B.1) σ / qSl)
              field_simp [hqSlPos.ne']
            rw [hEq, abs_mul, abs_of_pos hqSlPos]
          have hCont := mul_le_mul_of_nonneg_left hNormLe hqSlPos.le
          rw [← hMulQ] at hCont
          exact not_lt_of_ge hCont hGt
        · exact μ.prob_nonneg ω
        · exact le_rfl
      · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
    have hU1 := μ.probOf_or_le
      (fun ω => ∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ I_B ω ∧ lam ≤ Mt σ k ω)
      (fun ω => (∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ I_B ω ∧ lam ≤ MtNeg σ k ω) ∨
        (∃ σ : Band1StateSig p.R0, ∃ j < N, j < I_B ω ∧ observableWeightedBadJump wt A σ B_raw j ω))
    have hU2 := μ.probOf_or_le
      (fun ω => ∃ σ : Band1StateSig p.R0, ∃ k ≤ N, k ≤ I_B ω ∧ lam ≤ MtNeg σ k ω)
      (fun ω => ∃ σ : Band1StateSig p.R0, ∃ j < N, j < I_B ω ∧ observableWeightedBadJump wt A σ B_raw j ω)
    linarith only [hCombine, hU1, hU2, hPosTail, hNegTail, hBadTail]
  calc μ.probOf _
      ≤ μ.probOf (fun ω => ∃ q : IdxHat, EvH q ω) := hSubUnion
    _ ≤ ∑ q : IdxHat, μ.probOf (EvH q) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _q : IdxHat,
          (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
           (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun q _ => hPerQ q
    _ = (Fintype.card IdxHat : ℝ) *
          (2 * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
           (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * K_hat * (Fintype.card (Band1StateSig p.R0) : ℝ) * Real.exp (-R_F) +
        K_hat * (Fintype.card (Band1StateSig p.R0) : ℝ) * ((N : ℝ) * p_bad) := by
          dsimp only [IdxHat, K_hat]
          simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
          ring

/-! ### 5. Unified Complete `I_glo` First-Failure Tail (`concretePaperSpecFull_gloActual_firstFailure_tail`) -/

/-- **UNIFIED COMPLETE `I_glo` FIRST-FAILURE TAIL ON `concretePaperSpecFull`**:
    Combines ALL FIVE components of `ruleGloActual` via `probOf_prefixStop_or_firstFailure_le`:
    1. `ruleGloBand1ODE` (`concretePaperSpecFull_band1ODE_firstFailure_tail`),
    2. `ruleGloBand1LineOpenTrack` (`concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail`),
    3. `ruleGloEgloQ` (`concretePaperSpecFull_egloQ_firstFailure_tail`),
    4. `ruleGloEgloQHat` (`concretePaperSpecFull_egloQHat_firstFailure_tail`),
    5. `rEgloRS` (macro-macro-micro Band-3 triple residuals `R_k, S_k, R̂_k, Ŝ_k` via
       `concretePaperSpecFull_conPost_tail_of_certParams` with `PV = 1.2`)! -/
theorem concretePaperSpecFull_gloActual_firstFailure_tail
    (p : ScheduleBase) {n M_dir RB2 D₀ : ℕ} (hn3 : 3 ≤ n)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {a_ode c_Q : ℝ}
    (rEgloRS : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {p_ode p_line p_Q p_QHat p_RS : ℝ}
    (hTailODE :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      μ.probOf (fun ω => prefixStop (ruleGloBand1ODE n p.R0 M_dir a_ode) ω ≤ N ∧
          prefixStop (ruleGloBand1ODE n p.R0 M_dir a_ode) ω ≤ prefixStop rStop ω) ≤ p_ode)
    (hTailLine :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      μ.probOf (fun ω => prefixStop (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1) ω ≤ N ∧
          prefixStop (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1) ω ≤ prefixStop rStop ω) ≤ p_line)
    (hTailQ :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      μ.probOf (fun ω => prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ N ∧
          prefixStop (ruleGloEgloQ p hn M_dir RB2 c_Q) ω ≤ prefixStop rStop ω) ≤ p_Q)
    (hTailQHat :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      μ.probOf (fun ω => prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ N ∧
          prefixStop (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) ω ≤ prefixStop rStop ω) ≤ p_QHat)
    (hTailRS :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      μ.probOf (fun ω => prefixStop rEgloRS ω ≤ N ∧ prefixStop rEgloRS ω ≤ prefixStop rStop ω) ≤ p_RS) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    μ.probOf (fun ω =>
        prefixStop (ruleGloActual p hn M_dir RB2 D₀ a_ode c_Q rEgloRS) ω ≤ N ∧
        prefixStop (ruleGloActual p hn M_dir RB2 D₀ a_ode c_Q rEgloRS) ω ≤ prefixStop rStop ω) ≤
      p_ode + p_line + p_Q + p_QHat + p_RS := by
  intro hn N spec μ
  have h1 := probOf_prefixStop_or_firstFailure_le μ
    (ruleGloBand1ODE n p.R0 M_dir a_ode)
    (orFailureRule (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1)
      (orFailureRule (ruleGloEgloQ p hn M_dir RB2 c_Q)
        (orFailureRule (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) rEgloRS))) rStop
  have h2 := probOf_prefixStop_or_firstFailure_le μ
    (ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1)
    (orFailureRule (ruleGloEgloQ p hn M_dir RB2 c_Q)
      (orFailureRule (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) rEgloRS)) rStop
  have h3 := probOf_prefixStop_or_firstFailure_le μ
    (ruleGloEgloQ p hn M_dir RB2 c_Q)
    (orFailureRule (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) rEgloRS) rStop
  have h4 := probOf_prefixStop_or_firstFailure_le μ
    (ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q) rEgloRS rStop
  unfold ruleGloActual
  linarith only [h1, h2, h3, h4, hTailODE, hTailLine, hTailQ, hTailQHat, hTailRS]

end NoThreeInLine.Closure


