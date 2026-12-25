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
import NoThreeInLine.Closure.ConcreteStkCharEnergyLinear
import NoThreeInLine.Closure.ConcreteMissingHelpers
import NoThreeInLine.Closure.ConcreteMissingHelpers3
import NoThreeInLine.Closure.ConcreteCriticalFreedman

/-!
# Complete Actual `I_stk` Stage-Wise `L²` Character-Energy First-Failure Tail Closure (`ConcreteStkCharEnergyDischarge`)

Discharges the **ENTIRE** stage-wise `2^D`-state `L²` character-energy rule `ruleStkCharIntFrozen`
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` at
`certScheduleBaseActual` (`uMax = 165000`, `RB2 = ⌊n^{eta1}⌋`) with **ZERO `sorry`, ZERO
`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Frozen Character-Energy Excess & Exact `EgloQHatCharEnergyBound` Export**:
   - `charEnergyIntFrozenExcess` & `ruleStkCharIntFrozen`: freezes `E_{χ, s'}(k) - Φ_{s'}(k)²`
     at stage retirement `s' < certStageOfStep n k` and triggers iff `pref 0 ≠ initFullState`
     or `Φ_{s'}(0)² ≤ excess`;
   - `charEnergyIntFrozenExcess_eq_of_le_stage` & `charEnergyIntFrozenExcess_step_eq`;
   - **`egloQHatCharEnergyBound_of_not_ruleStkCharIntFrozen`**: directly produces
     `EgloQHatCharEnergyBound hn3 M_dir RB2 D₀ q charEnergyCM (charEnergyCfl M_dir) (charEnergyCrho M_dir) rStop`
     required by `ConcreteGloFinalDischarge.concretePaperSpecFull_gloFull_tail_discharged`!
2. **Concrete `n`-Independent Constants (`charEnergyCM`, `charEnergyCfl`, `charEnergyCrho`) &
   Vanishing Tail (`charEnergyTailBound`, `tendsto_charEnergyTailBound_zero`)**.
3. **Boundary-Sliver Cauchy–Schwarz Helper (`charEnergy_bdySq_err_le`) &
   One-Step Critical-Window Supermartingale Drift (`charEnergy_superCrit_step_nonpos`)**:
   - Combines `charEnergyStageInt_oneStep_condExp_le`, `charYVec_oneStep_condExp_signed`,
     `egloBand3_char_drift_decomp_signed`, `ds_hat_abs_err_le_of_not_egloSHat`,
     `egloWhRhoHat_sum_err_le`, `charEnergy_bdySq_err_le`, `charEnergyStageInt_self_stage_bp_le` (`s = s'`),
     `charEnergyStageInt_kernel_schur_le` (`s < s'` and `γ - 1`), `charEnergyStepL2_le_raw_add_det`,
     `charEnergyStepL2Raw_condExp_le`, `phiStage_sq_step_lower`, and `DEM.char_energy_drift_nonpos`!
4. **Master Discharge Theorem (`concretePaperSpecFull_charEnergyInt_tail_discharged`)**:
   - Instantiates `ConcreteCriticalFreedman.stopped_criticalWindow_failureRule_tail` +
     `probOf_exists_prefixStop_bad_le` + `charEnergyStepBad_condProb_le` with `R_F = (ln n)²`,
     `W_crit idx = Φ(0, s')²`, `B idx = W_crit / (16 (ln n)²)`, `ν idx = W_crit² / (16 (ln n)²)`,
     discharging `ruleStkCharIntFrozen` with explicit vanishing tail `charEnergyTailBound`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Frozen Character-Energy Excess, Failure Rule & `EgloQHatCharEnergyBound` Export -/

/-- Exact stage-retired frozen character-energy excess anchored at `initFullState`:
    whenever `pref 0 = initFullState` and `(certStageOfStep n k).1 ≤ idx.2.2.1`, equals
    `charEnergyStageInt k (pref (Fin.last k)) idx - PhiSq_ref idx k`, and stays frozen after retirement! -/
noncomputable def charEnergyIntFrozenExcess {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (idx : CharEnergyIdx D₀)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
      (initFullState n (PaperBand1LineIdx n R0)) idx - PhiSq_ref idx 0) +
  charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref

/-- Pure excess threshold rule (agrees with `ruleStkCharIntFrozen` on all positive-probability paths). -/
def ruleStkCharIntPure {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref => ∃ idx : CharEnergyIdx D₀,
    PhiSq_ref idx 0 ≤ charEnergyIntFrozenExcess hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref

/-- Complete prefix-adapted sliver-free character-energy failure rule:
    fires iff `pref 0 ≠ initFullState` (measure-zero) or `ruleStkCharIntPure` triggers! -/
def ruleStkCharIntFrozen {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref =>
    pref 0 ≠ initFullState n (PaperBand1LineIdx n R0) ∨
    ruleStkCharIntPure hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref k pref

lemma charEnergyIntFrozenExcess_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (idx : CharEnergyIdx D₀)
    (pref : Fin 1 → FullProcessState n (PaperBand1LineIdx n R0)) :
    charEnergyIntFrozenExcess hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx ⟨0, Nat.zero_lt_succ N⟩ pref =
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0
        (initFullState n (PaperBand1LineIdx n R0)) idx - PhiSq_ref idx 0 := by
  unfold charEnergyIntFrozenExcess charEnergyIntBarrierProc retiredFrozenPrefProc; simp

lemma charEnergyIntFrozenExcess_eq_of_le_stage {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (idx : CharEnergyIdx D₀)
    (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hInit : pref 0 = initFullState n (PaperBand1LineIdx n R0))
    (hsLe : (certStageOfStep n k.1).1 ≤ idx.2.2.1) :
    charEnergyIntFrozenExcess hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref =
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx -
      PhiSq_ref idx k.1 := by
  let g : ℕ → ℝ := fun t =>
    if ht : t ≤ k.1 then
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 t (pref ⟨t, Nat.lt_succ_of_le ht⟩) idx - PhiSq_ref idx t
    else 0
  have hTele : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx k pref = g k.1 - g 0 := by
    unfold charEnergyIntBarrierProc retiredFrozenPrefProc
    have hEach : ∀ i : Fin k.1,
        (if 0 ≤ i.1 ∧ ¬ ∃ m' : Fin (i.1 + 2),
            charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
              ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
              (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) then
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (i.1 + 1)
              (restrictPref pref (m := i.1 + 1) i.2 (Fin.last (i.1 + 1))) idx - PhiSq_ref idx (i.1 + 1)) -
          (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 i.1
              (restrictPref pref (m := i.1) i.2.le (Fin.last i.1)) idx - PhiSq_ref idx i.1)
        else 0) = g (i.1 + 1) - g i.1 := by
      intro i
      have hNotRet : ¬ ∃ m' : Fin (i.1 + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := m'.1) (by have := m'.2; have := i.2; omega)) := by
        rintro ⟨m', hm'⟩; unfold charEnergyRetireRule at hm'; dsimp only at hm'
        have hMono := certStageOfStep_mono n (show m'.1 ≤ k.1 by have := m'.2; have := i.2; omega)
        omega
      rw [if_pos ⟨Nat.zero_le _, hNotRet⟩]; dsimp only [g]; rw [dif_pos (Nat.succ_le_of_lt i.2), dif_pos i.2.le]; rfl
    rw [Finset.sum_congr rfl fun i _ => hEach i, Fin.sum_univ_eq_sum_range (fun t => g (t + 1) - g t) k.1]
    exact Finset.sum_range_sub g k.1
  unfold charEnergyIntFrozenExcess; rw [hTele]
  have hgK : g k.1 = charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx - PhiSq_ref idx k.1 := by
    dsimp only [g]; rw [dif_pos le_rfl]; rfl
  have hg0 : g 0 = charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 (initFullState n (PaperBand1LineIdx n R0)) idx - PhiSq_ref idx 0 := by
    dsimp only [g]; rw [dif_pos (Nat.zero_le _)]; exact congrArg (fun st => charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st idx - PhiSq_ref idx 0) hInit
  rw [hgK, hg0]; ring

lemma charEnergyIntFrozenExcess_step_eq {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (idx : CharEnergyIdx D₀)
    {j : ℕ} (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx (j + 1) ω -
    liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx j ω =
      if (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 then
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
          PhiSq_ref idx (j + 1)) -
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx -
          PhiSq_ref idx j)
      else 0 := by
  unfold liftPrefixProc
  rw [dif_pos (Nat.succ_le_of_lt hj), dif_pos hj.le]
  unfold charEnergyIntFrozenExcess
  have hDiff : charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx
        ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
      charEnergyIntBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref idx
        ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) =
      if (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 then
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
          PhiSq_ref idx (j + 1)) -
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx -
          PhiSq_ref idx j)
      else 0 := by
    unfold charEnergyIntBarrierProc retiredFrozenPrefProc
    rw [Fin.sum_univ_castSucc, add_sub_right_comm]
    trans (0 +
      (if 0 ≤ j ∧ ¬ ∃ m' : Fin (j + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; omega⟩
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m'.1) (show m'.1 ≤ j + 1 by have := m'.2; omega)) then
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1)
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := j + 1) le_rfl (Fin.last (j + 1))) idx -
          PhiSq_ref idx (j + 1)) -
        (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := j) (Nat.le_succ j) (Fin.last j)) idx -
          PhiSq_ref idx j)
      else 0))
    · congr 1; exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => rfl)
    · rw [zero_add]
      have hLastIff : (0 ≤ j ∧ ¬ ∃ m' : Fin (j + 2),
          charEnergyRetireRule (n := n) (N := N) (R0 := R0) idx
            ⟨m'.1, by have := m'.2; omega⟩
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m'.1) (show m'.1 ≤ j + 1 by have := m'.2; omega))) ↔
          (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 := by
        constructor
        · intro ⟨_, hNot⟩; by_contra hGt; push Not at hGt
          exact hNot ⟨Fin.last (j + 1), by unfold charEnergyRetireRule; exact hGt⟩
        · intro hLe; refine ⟨Nat.zero_le _, ?_⟩
          rintro ⟨m', hm'⟩; unfold charEnergyRetireRule at hm'; dsimp only at hm'
          have hMono := certStageOfStep_mono n (Nat.le_of_lt_succ m'.2); omega
      by_cases hC : (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1
      · refine (if_pos (hLastIff.mpr hC)).trans (by rw [if_pos hC]; rfl)
      · refine (if_neg (fun h => hC (hLastIff.mp h))).trans (if_neg hC).symm
  linarith only [hDiff]

/-! ### 2. Concrete `n`-Independent Constants, `PhiStage` Barrier & Vanishing Tail -/

/-- Concrete `n`-independent Schur-ratio constant `C_M` (`1 ≤ 4 * C_M / p.c0`). -/
noncomputable def charEnergyCM : ℝ :=
  max (certScheduleBaseActual.c0 / 4) (3 * 48 * (160000 : ℝ) * (320000 : ℝ))

lemma charEnergyCM_pos : 0 < charEnergyCM :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * 48 * (160000 : ℝ) * (320000 : ℝ)) (le_max_right _ _)

lemma charEnergyCM_ratio : 1 ≤ 4 * charEnergyCM / certScheduleBaseActual.c0 := by
  have hc0 : 0 < certScheduleBaseActual.c0 := certScheduleBaseActual.c0_pos
  rw [one_le_div hc0]
  have h := le_max_left (certScheduleBaseActual.c0 / 4) (3 * 48 * (160000 : ℝ) * (320000 : ℝ))
  dsimp only [charEnergyCM]; linarith only [h]

/-- Concrete `n`-independent `D Ŝ` forcing constant `C_fl` (depends only on `M_dir`, `R0`). -/
noncomputable def charEnergyCfl (M_dir : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let C_force : ℝ := 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
  C_force * (6 * K_ref ^ 2 * (640000 : ℝ) / c_beta) + 1

lemma charEnergyCfl_pos (M_dir : ℕ) : 0 < charEnergyCfl M_dir := by
  unfold charEnergyCfl
  have hcBeta : 0 < (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) :=
    pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  positivity

/-- Concrete `n`-independent `ρ̂` forcing constant `C_rho` (depends only on `M_dir`, `R0`). -/
noncomputable def charEnergyCrho (M_dir : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let C_force : ℝ := 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
  C_force * ((6 * (48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / (6 / 5 : ℝ) + p.c0) + p.c0

lemma charEnergyCrho_pos (M_dir : ℕ) : 0 < charEnergyCrho M_dir := by
  unfold charEnergyCrho
  have hcBeta : 0 < (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) :=
    pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  have hc0 : 0 < certScheduleBaseActual.c0 := certScheduleBaseActual.c0_pos
  positivity

/-- Concrete stage-wise character-energy barrier `Φ_{s'}(j)` at `certScheduleBaseActual`. -/
noncomputable def charEnergyPhi (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams)
    (n j s' : ℕ) : ℝ :=
  PhiStage certScheduleBaseActual.c0 charEnergyCM (charEnergyCfl M_dir) (charEnergyCrho M_dir)
    (egloCS certScheduleBaseActual q n) (egloCQ certScheduleBaseActual q n) (egloL n)
    ((egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5)) s'

/-- Squared barrier `PhiSq_ref idx j = (charEnergyPhi M_dir q n j idx.2.2.1)²`. -/
noncomputable def charEnergyPhiSq (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams)
    (n : ℕ) (idx : CharEnergyIdx D₀) (j : ℕ) : ℝ :=
  (charEnergyPhi M_dir q n j idx.2.2.1) ^ 2

lemma charEnergyPhi_pos (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) {n : ℕ} (hn2 : 2 ≤ n)
    (j s' : ℕ) : 0 < charEnergyPhi M_dir q n j s' :=
  PhiStage_pos certScheduleBaseActual.c0_pos charEnergyCM_pos (charEnergyCfl_pos M_dir)
    (charEnergyCrho_pos M_dir) (egloCS_pos certScheduleBaseActual q (n := n) hn2)
    (egloCQ_pos certScheduleBaseActual q (n := n) hn2) (egloL_pos hn2)
    (Real.rpow_pos_of_pos (egloEClock_pos certScheduleBaseActual n j) _) s'

lemma charEnergyPhi_mono_j (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn2 : 2 ≤ n) {j₁ j₂ : ℕ} (hjk : j₁ ≤ j₂) (s' : ℕ) :
    charEnergyPhi M_dir q n j₁ s' ≤ charEnergyPhi M_dir q n j₂ s' := by
  unfold charEnergyPhi PhiStage
  have hBaseNN : 0 ≤ (4 * charEnergyCM / certScheduleBaseActual.c0) ^ s' *
      (4 * charEnergyCfl M_dir / certScheduleBaseActual.c0 * egloCS certScheduleBaseActual q n +
       4 * charEnergyCrho M_dir / (certScheduleBaseActual.c0 ^ 2 * egloL n ^ 2) * egloCQ certScheduleBaseActual q n) := by
    have := certScheduleBaseActual.c0_pos; have := charEnergyCM_pos; have := charEnergyCfl_pos M_dir
    have := charEnergyCrho_pos M_dir; have := egloCS_pos certScheduleBaseActual q (n := n) hn2
    have := egloCQ_pos certScheduleBaseActual q (n := n) hn2; have := egloL_pos hn2; positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (egloEClock_pos _ n j₁).le (egloEClock_mono _ (by omega) hjk) (by norm_num)) hBaseNN

lemma charEnergyPhi_mono_s (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn2 : 2 ≤ n) (j : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    charEnergyPhi M_dir q n j s₁ ≤ charEnergyPhi M_dir q n j s₂ := by
  unfold charEnergyPhi PhiStage
  have hBaseNN : 0 ≤ (4 * charEnergyCfl M_dir / certScheduleBaseActual.c0 * egloCS certScheduleBaseActual q n +
       4 * charEnergyCrho M_dir / (certScheduleBaseActual.c0 ^ 2 * egloL n ^ 2) * egloCQ certScheduleBaseActual q n) := by
    have := certScheduleBaseActual.c0_pos; have := charEnergyCfl_pos M_dir; have := charEnergyCrho_pos M_dir
    have := egloCS_pos certScheduleBaseActual q (n := n) hn2; have := egloCQ_pos certScheduleBaseActual q (n := n) hn2
    have := egloL_pos hn2; positivity
  have hPow : (4 * charEnergyCM / certScheduleBaseActual.c0) ^ s₁ ≤
      (4 * charEnergyCM / certScheduleBaseActual.c0) ^ s₂ :=
    pow_le_pow_right₀ charEnergyCM_ratio hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hBaseNN)
    (Real.rpow_nonneg (egloEClock_pos _ n j).le _)

/-- Concrete lower bound `4 * charEnergyCrho M_dir / p.c0² * n^{-0.3 η₁} ≤ charEnergyPhi M_dir q n j s'`
    (and upper growth `charEnergyPhi M_dir q n j s' ≤ n^{0.15 η₁} * charEnergyPhi M_dir q n 0 s'`)! -/
lemma charEnergyPhi_bounds (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams)
    {n j : ℕ} (hn3 : 3 ≤ n) (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ))) (s' : ℕ) :
    let p := certScheduleBaseActual
    (4 * charEnergyCrho M_dir / p.c0 ^ 2) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤
      charEnergyPhi M_dir q n j s' ∧
    charEnergyPhi M_dir q n j s' ≤
      (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) * charEnergyPhi M_dir q n 0 s' := by
  intro p
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEB := egloEClock_bounds p (by omega : 1 < n) le_rfl hjN
  have hE0 : egloEClock p n 0 = (n : ℝ) ^ (-(p.eta1 / 4)) := by
    unfold egloEClock eClock egloPsiStep
    rw [Nat.cast_zero, zero_div, mul_zero, add_zero, Real.rpow_def_of_pos hnPos]; ring_nf
  have hEPowLo : (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤ (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnPos.le _) hEB.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [← Real.rpow_mul hnPos.le] at h1
    have hExp : -(p.eta1 / 4) * ((6 : ℝ) / 5) = -(3 / 10 : ℝ) * p.eta1 := by ring
    rwa [hExp] at h1
  have hEPowHi : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
      (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) * (egloEClock p n 0) ^ ((6 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (egloEClock_pos p n j).le hEB.2.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [← Real.rpow_mul hnPos.le] at h1
    rw [hE0, ← Real.rpow_mul hnPos.le, ← Real.rpow_add hnPos]
    have hExp : (3 / 20 : ℝ) * p.eta1 + -(p.eta1 / 4) * ((6 : ℝ) / 5) = -(p.eta1 / 8) * ((6 : ℝ) / 5) := by ring
    rwa [hExp]
  constructor
  · have hLGe1 : (1 : ℝ) ≤ egloL n := by
      unfold egloL; rw [Real.le_sqrt (by norm_num) (by linarith only [hLogGe2])]; linarith only [hLogGe2]
    have hCQDivGe1 : (1 : ℝ) ≤ egloCQ p q n / (egloL n) ^ 2 := by
      unfold egloCQ egloCS egloCR
      have hCeilPos : (1 : ℝ) ≤ (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) := by
        have hPos : 0 < 4 * q.Cstate / p.c0 := by have := q.Cstate_pos; have := p.c0_pos; positivity
        exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr hPos)
      have hLPow : (1 : ℝ) ≤ (egloL n) ^ 48 := one_le_pow₀ hLGe1
      have hEq : (egloL n) ^ 10 * ((Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 40) / (egloL n) ^ 2 =
          (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (egloL n) ^ 48 := by
        have hLNe : egloL n ≠ 0 := (egloL_pos (by omega)).ne'
        field_simp [hLNe] <;> ring
      rw [hEq]; nlinarith only [hCeilPos, hLPow]
    have hBaseGe : 4 * charEnergyCrho M_dir / p.c0 ^ 2 ≤
        4 * charEnergyCfl M_dir / p.c0 * egloCS p q n +
        4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n := by
      have hSNN : 0 ≤ 4 * charEnergyCfl M_dir / p.c0 * egloCS p q n := by
        have := p.c0_pos; have := charEnergyCfl_pos M_dir; have := egloCS_pos p q (n := n) (by omega); positivity
      have hEq : 4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n =
          (4 * charEnergyCrho M_dir / p.c0 ^ 2) * (egloCQ p q n / (egloL n) ^ 2) := by ring
      rw [hEq]
      have hM := mul_le_mul_of_nonneg_left hCQDivGe1 (show 0 ≤ 4 * charEnergyCrho M_dir / p.c0 ^ 2 by
        have := p.c0_pos; have := charEnergyCrho_pos M_dir; positivity)
      linarith only [hSNN, hM]
    have hPow1 : (1 : ℝ) ≤ (4 * charEnergyCM / p.c0) ^ s' := one_le_pow₀ charEnergyCM_ratio
    unfold charEnergyPhi PhiStage
    calc (4 * charEnergyCrho M_dir / p.c0 ^ 2) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)
        = 1 * (4 * charEnergyCrho M_dir / p.c0 ^ 2) * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by ring
      _ ≤ (4 * charEnergyCM / p.c0) ^ s' *
            (4 * charEnergyCfl M_dir / p.c0 * egloCS p q n +
             4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n) *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_le_mul (mul_le_mul hPow1 hBaseGe (by have := p.c0_pos; have := charEnergyCrho_pos M_dir; positivity)
            (le_trans zero_le_one hPow1)) hEPowLo (Real.rpow_nonneg hnPos.le _)
            (by
              have := p.c0_pos; have := charEnergyCM_pos; have := charEnergyCfl_pos M_dir; have := charEnergyCrho_pos M_dir
              have := egloCS_pos p q (n := n) (by omega); have := egloCQ_pos p q (n := n) (by omega); positivity)
  · unfold charEnergyPhi PhiStage
    have hBaseNN : 0 ≤ (4 * charEnergyCM / p.c0) ^ s' *
        (4 * charEnergyCfl M_dir / p.c0 * egloCS p q n +
         4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n) := by
      have := p.c0_pos; have := charEnergyCM_pos; have := charEnergyCfl_pos M_dir; have := charEnergyCrho_pos M_dir
      have := egloCS_pos p q (n := n) (by omega); have := egloCQ_pos p q (n := n) (by omega); have := egloL_pos (n := n) (by omega); positivity
    have hM := mul_le_mul_of_nonneg_left hEPowHi hBaseNN
    linarith only [hM, show ((4 * charEnergyCM / p.c0) ^ s' *
        (4 * charEnergyCfl M_dir / p.c0 * egloCS p q n +
         4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n)) *
        ((n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) * (egloEClock p n 0) ^ ((6 : ℝ) / 5)) =
      (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) *
        ((4 * charEnergyCM / p.c0) ^ s' *
          (4 * charEnergyCfl M_dir / p.c0 * egloCS p q n +
           4 * charEnergyCrho M_dir / (p.c0 ^ 2 * (egloL n) ^ 2) * egloCQ p q n) *
          (egloEClock p n 0) ^ ((6 : ℝ) / 5)) by ring]

/-- **EXACT `EgloQHatCharEnergyBound` EXPORT**:
    Whenever `rStop` covers `ruleStkCharIntFrozen`, EVERY path before `prefixStop rStop` obeys
    `charEnergyStageInt ... j (ω j) (a, isIm, certStageOfStep n j) ≤ 2 * Φ ^ 2` verbatim! -/
theorem egloQHatCharEnergyBound_of_not_ruleStkCharIntFrozen
    {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    (q : certScheduleBaseActual.DEMParams)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))))
    (hCovChar : ∀ k pref, ¬ rStop k pref →
      ¬ ruleStkCharIntFrozen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 D₀
          (egloMicroGridM_pos certScheduleBaseActual n)
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
          (charEnergyPhiSq M_dir D₀ q n) k pref) :
    EgloQHatCharEnergyBound hn3 M_dir RB2 D₀ q
      charEnergyCM (charEnergyCfl M_dir) (charEnergyCrho M_dir) rStop := by
  refine ⟨fun j hj ω hjStop a isIm => ?_⟩
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let jF : Fin (Nat.floor (certMass * (n : ℝ)) + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStop ω ≤ j :=
      (firstFailure_le_iff (fun t => rStop t (pathPrefix ω t)) jF).mpr ⟨jF, le_rfl, hF⟩
    omega
  have hNotChar := hCovChar jF (pathPrefix ω jF) hNotStop
  have hInit : pathPrefix ω jF 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
    by_contra hNe; exact hNotChar (Or.inl hNe)
  let idx : CharEnergyIdx D₀ := (a, isIm, certStageOfStep n j)
  have hLt : charEnergyIntFrozenExcess hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1
      (charEnergyPhiSq M_dir D₀ q n) idx jF (pathPrefix ω jF) < charEnergyPhiSq M_dir D₀ q n idx 0 := by
    by_contra hGe; push Not at hGe; exact hNotChar (Or.inr ⟨idx, hGe⟩)
  rw [charEnergyIntFrozenExcess_eq_of_le_stage hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 _ idx jF _ hInit le_rfl] at hLt
  have hPt : pathPrefix ω jF (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
  rw [hPt] at hLt
  have hPhiMono : charEnergyPhiSq M_dir D₀ q n idx 0 ≤ charEnergyPhiSq M_dir D₀ q n idx j := by
    unfold charEnergyPhiSq
    exact pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) 0 _).le
      (charEnergyPhi_mono_j M_dir q (by omega) (Nat.zero_le j) _) 2
  change charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
    (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx ≤ 2 * charEnergyPhiSq M_dir D₀ q n idx j
  linarith only [hLt, hPhiMono]

/-- Explicit vanishing tail bound for `ruleStkCharIntFrozen` (`Tendsto ... atTop (nhds 0)`). -/
noncomputable def charEnergyTailBound (M_dir D₀ n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let m : ℝ := (egloMicroGridM p n : ℝ)
  (2 * (n : ℝ)) * (10594 : ℝ) * K_ref * twoPowD * (m ^ 2 + 1) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) +
  (Fintype.card (CharEnergyIdx D₀) : ℝ) * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

theorem tendsto_charEnergyTailBound_zero (M_dir D₀ : ℕ) :
    Tendsto (charEnergyTailBound M_dir D₀) atTop (nhds 0) := by
  let p := certScheduleBaseActual
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  let C_tot : ℝ := 2 * (10594 : ℝ) * K_ref * twoPowD * 2 * 5 +
    (Fintype.card (CharEnergyIdx D₀) : ℝ) * 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN03, hN0⟩ := exists_N_poly_mul_exp_neg_sqLog_lt (C := max C_tot 1) (p := 2) (c := 1)
    (by positivity) (by norm_num) zero_lt_one hε
  refine ⟨N0, fun n hnGe => ?_⟩
  have hn3 : 3 ≤ n := le_trans hN03 hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hExpPos : 0 < Real.exp (-((Real.log (n : ℝ)) ^ 2)) := Real.exp_pos _
  have hmLeN : (egloMicroGridM p n : ℝ) ^ 2 + 1 ≤ 5 * (n : ℝ) := by
    have hExpLt : p.eta1 / 3 ≤ 1 / 2 := by linarith [p.eta1_lt_one_div_seven]
    have hPowLe : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hExpLt
    have hCeil : (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hnPos.le _)).le
    have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by have := p.eta1_pos; positivity)
    have hmLe : (egloMicroGridM p n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 / 2 : ℝ)) := by
      unfold egloMicroGridM
      have hMax : ((max 1 (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))) : ℕ) : ℝ) =
          max 1 (Nat.ceil ((n : ℝ) ^ (p.eta1 / 3)) : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
      rw [hMax]; refine max_le (by linarith [Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]) ?_
      linarith only [hCeil, hPowLe, hGe1]
    have hSq : (egloMicroGridM p n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmLe 2
      have h2 : (2 * (n : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 2 : ℝ))) 2, ← Real.rpow_mul hnPos.le]; norm_num
      linarith only [h1, h2]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith only [hSq, hn1]
  have hNN : 0 ≤ charEnergyTailBound M_dir D₀ n := by unfold charEnergyTailBound; positivity
  have hLe : charEnergyTailBound M_dir D₀ n ≤ max C_tot 1 * (n : ℝ) ^ 2 * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    rw [one_mul]; unfold charEnergyTailBound
    have h1 : (2 * (n : ℝ)) * (10594 : ℝ) * K_ref * twoPowD * ((egloMicroGridM p n : ℝ) ^ 2 + 1) *
          (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) ≤
        (2 * (10594 : ℝ) * K_ref * twoPowD * 2 * 5) * ((n : ℝ) ^ 2) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have hM := mul_le_mul_of_nonneg_left hmLeN (show 0 ≤ (2 * (n : ℝ)) * (10594 : ℝ) * K_ref * twoPowD by positivity)
      have hM2 := mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by positivity)
      linarith only [hM2, show (2 * (n : ℝ)) * (10594 : ℝ) * K_ref * twoPowD * (5 * (n : ℝ)) *
          (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) =
        (2 * (10594 : ℝ) * K_ref * twoPowD * 2 * 5) * ((n : ℝ) ^ 2) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have h2 : (Fintype.card (CharEnergyIdx D₀) : ℝ) * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤
        ((Fintype.card (CharEnergyIdx D₀) : ℝ) * 2) * ((n : ℝ) ^ 2) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
      have hNLeSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnPos, (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))]
      have hM := mul_le_mul_of_nonneg_left hNLeSq (show 0 ≤ (Fintype.card (CharEnergyIdx D₀) : ℝ) * 2 by positivity)
      have hM2 := mul_le_mul_of_nonneg_right hM hExpPos.le
      linarith only [hM2, show (Fintype.card (CharEnergyIdx D₀) : ℝ) * 2 * (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) =
        (Fintype.card (CharEnergyIdx D₀) : ℝ) * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by ring]
    have hCM := mul_le_mul_of_nonneg_right (le_max_left C_tot 1) (show 0 ≤ ((n : ℝ) ^ 2) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by positivity)
    dsimp only [C_tot] at hCM; linarith only [h1, h2, hCM]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNN]
  have hN0' := hN0 n hnGe
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN0'
  exact lt_of_le_of_lt hLe hN0'

/-! ### 3. Boundary-Sliver Cauchy–Schwarz Helper & Active-Stage Cell Helper -/

/-- Boundary-sliver `egloT2Hat` bound (Term 4 of `egloBand3_char_drift_decomp_signed`), matching
    `ConcreteGloFinalDischarge.lean`'s `hBdyPart` identically! -/
theorem charEnergy_bdySq_err_le (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hMLeN : egloMicroGridM p n ≤ n)
    (hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / egloMicroGridM p n + 1 : ℕ) : ℝ))
    (j : ℕ) (hjLt : j < Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n p.R0))
    {ε_area c_beta c_Q q3 : ℝ} (hεHalf : ε_area ≤ 1 / 2) (hcBeta : 0 < c_beta)
    (hcQ0 : 0 ≤ c_Q) (hq3NN : 0 ≤ q3)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, c_beta ≤ charBetaTot M_dir n j c)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
      ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hQHatCur : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      ∀ ij : Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n),
        (∑ σ₂ : Band1StateSig p.R0,
          |egloQHat (by omega : 0 < n) p.R0 M_dir (egloMicroGridM_pos p n) D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm|) ≤
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ *
          (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n (egloMicroGridM p n))) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
    (∑ c₂ ∈ spec.A_cur j,
      let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
        ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
      (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij ∈ bdySq,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3)) ≤
      (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
        ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (n : ℝ)) *
        c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 := by
  intro hn m hm spec K_ref K_bdy
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hOnePlusLog : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
  have hSqrtLog : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [Real.sqrt_le_left hLogPos.le]; nlinarith only [hLogGe2]
  have hSqrtMPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmPos
  have hNM1 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
    have hDivPos : 1 ≤ n / m := Nat.div_pos hMLeN hm
    have hNat : (n / m + 1) * m ≤ 2 * n := by
      have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
      have h2 : m ≤ (n / m) * m := Nat.le_mul_of_pos_left m hDivPos
      linarith only [h1, h2]
    have hR : ((n / m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNat
    rw [← mul_div_assoc, le_div_iff₀ hmPos]; exact hR
  have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
      let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
        ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
      (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij ∈ bdySq,
              egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
                (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3) ≤
      (K_ref * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
        ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (n : ℝ)) *
        c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 := by
    intro c₂ hc₂ bdySq
    have hc2Fin := (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hjLt hc₂).1
    have hLo2 := (hOpenLo c₂ hc₂).1
    have hNe2 := (hOpenLo c₂ hc₂).2
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    set qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
    have hqSl2Pos : 0 < qSl2 := Real.exp_pos _
    have hPrefLe : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 ≤
        (640000 / c_beta) / ((n : ℝ) ^ 2) := by
      have hP2 : spec.pCell j c₂ ≤ (160000 : ℝ) * polyArea p.R0 M_dir c₂ := by
        change unifiedStagePCellGen (gridTreeGet certValGrid) certStageMass p.R0 M_dir (certStageOfStep n j) c₂ ≤ _
        rw [unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hc₂]
        exact mul_le_mul_of_nonneg_right (stage_cell_velocity_le _ c₂) (hAreaAcc c₂ hc2Fin hC2Ne).1.le
      have hAreaUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) ≤ 2 * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        have hUp := (abs_le.mp (hAreaAcc c₂ hc2Fin hC2Ne).2).2
        have h1 : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
          linarith only [hUp, hεHalf]
        exact (div_le_iff₀ hN2Pos).mp h1
      have hβ2 : c_beta ≤ charBetaTot M_dir n j c₂ := hBetaLo c₂ hc2Fin
      have hOpenBeta : ((1 / 2 : ℝ) * c_beta) * (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2) ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        have hqHat : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ =
            charBetaTot M_dir n j c₂ * qSl2 := rfl
        rw [hqHat] at hLo2
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) hqSl2Pos.le
        linarith only [hLo2, hM]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hQ2Pos (sq_pos_of_pos hnPos)]
      have h1 : spec.pCell j c₂ * qSl2 * ((n : ℝ) ^ 2) ≤ (320000 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2) := by
        have hA := mul_le_mul_of_nonneg_right hP2 (mul_pos hqSl2Pos (sq_pos_of_pos hnPos)).le
        have hB := mul_le_mul_of_nonneg_left hAreaUp (show 0 ≤ (160000 : ℝ) * qSl2 by positivity)
        linarith only [hA, hB]
      have h2 := mul_le_mul_of_nonneg_left hOpenBeta (show 0 ≤ 640000 / c_beta by positivity)
      have hSimp : (640000 / c_beta) * (((1 / 2 : ℝ) * c_beta) * (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2)) =
          (320000 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * qSl2) := by field_simp [hcBeta.ne'] <;> ring
      linarith only [h1, h2, hSimp]
    -- Boundary-square Cauchy–Schwarz bound identically to `ConcreteGloFinalDischarge.lean:1321`:
    have hInvBdySum : (∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ≤
        Real.sqrt (26 * (K_bdy : ℝ)) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      have hBdyCard : (bdySq.card : ℝ) ≤ (K_bdy : ℝ) * (m : ℝ) := by
        have hNat := card_bdySq_in_cell_le hn p.R0 hM hm c₂
        exact_mod_cast hNat
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq bdySq (fun _ => (1 : ℝ)) (fun ij => (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ))
      have hSumSq : (∑ ij ∈ bdySq, ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2) ≤ 26 * Real.log (n : ℝ) := by
        calc _ ≤ ∑ ij : Fin m × Fin m, (1 : ℝ) / (((max 1 (microGridDist ij B₃) : ℕ) : ℝ) ^ 2) := by
                refine le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [one_div_pow]))
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
          _ ≤ 13 * (1 + Real.log (n : ℝ)) := sum_inv_sq_max_one_microGridDist_le (by omega) hm hMLeN B₃
          _ ≤ 26 * Real.log (n : ℝ) := by linarith only [hOnePlusLog]
      have hProd : (∑ ij ∈ bdySq, (1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) ^ 2 ≤
          (Real.sqrt (26 * (K_bdy : ℝ)) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
        have hEqR : (Real.sqrt (26 * (K_bdy : ℝ)) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 =
            ((K_bdy : ℝ) * (m : ℝ)) * (26 * Real.log (n : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmPos.le, Real.sq_sqrt hLogPos.le]; ring
        rw [hEqR]
        exact le_trans hCS (mul_le_mul hBdyCard hSumSq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hRt := Real.sqrt_le_sqrt hProd
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity), Real.sqrt_sq (by positivity)] at hRt
    have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          |∑ ij ∈ bdySq,
            egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| * q3 ≤
        (320000 / (n : ℝ)) *
          (qSl2 * (192 * Real.sqrt (26 * (K_bdy : ℝ))) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3 := by
      intro c₁ _
      let Bq : ℝ := qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)
      have hBqNN : 0 ≤ Bq := by dsimp only [Bq]; have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity
      have hBdySum : |∑ ij ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
          qSl2 * (192 * Real.sqrt (26 * (K_bdy : ℝ))) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m := by
        have hEach : ∀ ij ∈ bdySq, |egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
            (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
              ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) := fun ij _ => by
          rw [abs_mul]
          have h1 := le_trans (abs_egloT2Hat_le_egloT2 (M_dir := M_dir) hn hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)
            (egloT2_le_div_microGridDist (M_dir := M_dir) (by omega) hRB2 hm hMLeN hRB2Ratio c₁ c₂ ij B₃)
          have h2 := le_trans (Finset.abs_sum_le_sum_abs _ _) (hQHatCur c₂ hc₂ ij)
          have hM := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          linarith only [hM, show (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) /
              ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) * Bq =
            (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
              ((1 : ℝ) / ((max 1 (microGridDist ij B₃) : ℕ) : ℝ)) by ring]
        have hS1 : |∑ ij ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij.1, ij.2⟩ σ₂ a isIm)| ≤
            (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) * Bq) *
            (Real.sqrt (26 * (K_bdy : ℝ)) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum hEach)
            (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hInvBdySum (by positivity)))
        have hNM : ((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
          calc _ ≤ (2 * ((n : ℝ) / (m : ℝ))) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hNM1 hSqrtMPos.le
            _ = 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
                have hSqM := Real.mul_self_sqrt hmPos.le; field_simp [hmPos.ne', hSqrtMPos.ne'] <;> nlinarith only [hSqM]
        have hLog2 : (1 + Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
          have h1 := mul_le_mul hOnePlusLog hSqrtLog (Real.sqrt_nonneg _) (by positivity)
          linarith only [h1, show 2 * Real.log (n : ℝ) * Real.log (n : ℝ) = 2 * (Real.log (n : ℝ)) ^ 2 by ring]
        have hComb := mul_le_mul hNM hLog2 (by positivity) (by positivity)
        have hM := mul_le_mul_of_nonneg_left hComb (show 0 ≤ 48 * (n : ℝ) * Real.sqrt (26 * (K_bdy : ℝ)) * Bq by positivity)
        dsimp only [Bq] at hS1 hM ⊢
        linarith only [hS1, hM,
          show (48 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) *
              (qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
              (Real.sqrt (26 * (K_bdy : ℝ)) * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))) =
            (48 * (n : ℝ) * Real.sqrt (26 * (K_bdy : ℝ)) * (qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
              (((n / m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * ((1 + Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) by ring,
          show (48 * (n : ℝ) * Real.sqrt (26 * (K_bdy : ℝ)) * (qSl2 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m))) *
              ((2 * ((n : ℝ) / Real.sqrt (m : ℝ))) * (2 * (Real.log (n : ℝ)) ^ 2)) =
            qSl2 * (192 * Real.sqrt (26 * (K_bdy : ℝ))) * ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m by ring]
      have hρ := div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hjLt.le c₁) hnPos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul hρ hBdySum (abs_nonneg _) (by positivity)) hq3NN
    have hpDivNN : 0 ≤ spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      div_nonneg (spec.hp0 j c₂ hc₂) hQ2Pos.le
    calc _ ≤ (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (K_ref * ((320000 / (n : ℝ)) * (qSl2 * (192 * Real.sqrt (26 * (K_bdy : ℝ))) *
                ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2 * c_Q *
                (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m) * q3)) := by
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum hPerC1) ?_) hpDivNN
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (320000 / (n : ℝ)) * (192 * Real.sqrt (26 * (K_bdy : ℝ))) *
              ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2 * c_Q *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3) := by ring
      _ ≤ ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (320000 / (n : ℝ)) * (192 * Real.sqrt (26 * (K_bdy : ℝ))) *
              ((n : ℝ) ^ 2 / Real.sqrt (m : ℝ)) * (Real.log (n : ℝ)) ^ 2 * c_Q *
              (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3) :=
            mul_le_mul_of_nonneg_right hPrefLe (by have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
      _ = _ := by field_simp [hnPos.ne', hSqrtMPos.ne'] <;> ring
  have hActSub : spec.A_cur j ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hjLt hc).1
  calc _ ≤ ((spec.A_cur j).card : ℝ) *
            ((K_ref * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
              ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (n : ℝ)) *
              c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3) := by
          refine le_trans (Finset.sum_le_sum hPerC2) ?_; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hActSub))
          (by have := (egloEClock_pos p n j).le; have := (egloScaleB_pos n m).le; positivity)
    _ = _ := by ring

/-- If a refined cell `c` has `0 < unifiedStageCellVelGen ... s c` and contains a full micro-square
    (with `(n/m)² > C_area * n`), then `0 < polyArea c` and `c ∈ spec.A_cur j`! -/
lemma mem_A_cur_of_fullMicroSquares_nonempty_and_vel_pos
    {n : ℕ} (hn : 0 < n) {R0 M_dir m : ℕ} (hM : 0 < M_dir) (hm : 0 < m)
    (RB2 : ℕ) (C0 uMax eta1 : ℝ) (j : ℕ) {c : PaperRefinedCell R0}
    (hc : c ∈ paperRefinedCellFinset R0 M_dir)
    (huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n j) c)
    (hFullNE : (fullMicroSquares hn R0 M_dir hm c).Nonempty)
    (hSqGtArea : 10 * (3 + (Fintype.card (PaperBand1DirIdx R0) : ℝ)) * (n : ℝ) < (((n / m) ^ 2 : ℕ) : ℝ)) :
    c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j := by
  rcases hFullNE with ⟨ij, hij⟩
  have hCardGe : (((n / m) ^ 2 : ℕ) : ℝ) ≤ ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have hNat : (n / m) ^ 2 ≤ (paperRefinedCellPts hn R0 M_dir c).card :=
      le_trans (microSquarePts_card_bounds hn hm ij.1 ij.2).1
        (Finset.card_le_card (Finset.mem_filter.mp hij).2)
    exact_mod_cast hNat
  have hAreaPos : 0 < polyArea R0 M_dir c := by
    have hDiff := paperRefinedCellPts_card_sub_polyArea_mul_sq_le hn hM c
    have hUp := (abs_le.mp hDiff).2
    have hProdPos : 0 < polyArea R0 M_dir c * ((n : ℝ) ^ 2) := by linarith only [hUp, hCardGe, hSqGtArea]
    by_contra hLe; push Not at hLe
    have : polyArea R0 M_dir c * ((n : ℝ) ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hLe (sq_nonneg _)
    linarith only [hProdPos, this]
  change c ∈ unifiedStageActiveCellsGen (gridTreeGet certStageGrid) R0 M_dir (certStageOfStep n j)
  unfold unifiedStageActiveCellsGen
  unfold unifiedStageCellVelGen at huPos
  by_cases h1 : (certStageOfStep n j).1 < 10000
  · simp only [h1, ↓reduceDIte] at huPos ⊢
    by_cases hSl : c.phase1Slice = some ⟨(certStageOfStep n j).1, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hSl⟩, hAreaPos⟩
    · rw [if_neg hSl] at huPos; exact absurd huPos (lt_irrefl 0)
  · simp only [h1, ↓reduceDIte] at huPos ⊢
    by_cases hC : 150 ≤ c.coarseCell.2.1 ∧
        gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 = (certStageOfStep n j).1 - 10000 + 1
    · exact Finset.mem_filter.mpr ⟨hc, hAreaPos, hC.1, hC.2⟩
    · rw [if_neg hC] at huPos; exact absurd huPos (lt_irrefl 0)

/-! ### 4. Master Discharged First-Failure Tail for `ruleStkCharIntFrozen` -/


/-! ### 3. Modular Opaque Constants, Run Context & Split Sub-Theorems -/

/-- Opaque `n`-independent scalar constants and `C_m_big` bounds for `concretePaperSpecFull_charEnergyInt_tail_discharged`.
    Keeping these as structure fields prevents Lean's `positivity`/`whnf` from unfolding the 14-deep `max`
    and 30-constant algebraic DAG inside downstream tactic blocks! -/
private structure CharEnergyConsts
    (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) (C_stk : ℝ) (A_stk : ℕ) (c_cell C_area : ℝ) where
  c_beta : ℝ
  K_ref : ℝ
  K_bdy : ℕ
  D_r : ℝ
  twoPowD : ℝ
  C_force : ℝ
  C_y : ℝ
  C_area1 : ℝ
  C_st_ceil : ℝ
  Φ_lo_c : ℝ
  Φ_lo_min : ℝ
  c0_min : ℝ
  K_ch : ℝ
  C_bdy_tot : ℝ
  C_osc_tot : ℝ
  C_v1 : ℝ
  C_β1 : ℝ
  C_step_rate : ℝ
  C_ov_rate : ℝ
  C_dqc_tot : ℝ
  C_err_1 : ℝ
  C_mig_rem_1 : ℝ
  C_mic_1 : ℝ
  C_mac_1 : ℝ
  C_ito_1 : ℝ
  C_s2_cap : ℝ
  C_det_1 : ℝ
  C_m_big : ℝ
  δ_min : ℝ
  C_exp_big : ℝ
  hcBetaPos : 0 < c_beta
  hcBetaLe1 : c_beta ≤ 1
  hKrefPos : 0 < K_ref
  hKbdyPos : (0 : ℝ) < (K_bdy : ℝ)
  hDrNN : 0 ≤ D_r
  h2DPos : 0 < twoPowD
  h2D1 : (1 : ℝ) ≤ twoPowD
  hCforcePos : 0 < C_force
  hCyPos : 0 < C_y
  h2CyGe1 : (1 : ℝ) ≤ 2 * C_y
  hcCellPos : 0 < c_cell
  hCarea0 : 0 ≤ C_area
  hCarea1Ge : C_area ≤ C_area1
  hCarea1Pos : 0 < C_area1
  hCstCeilGe : (Nat.ceil (4 * q.Cstate / certScheduleBaseActual.c0) : ℝ) ≤ C_st_ceil
  hCstCeilPos : 0 < C_st_ceil
  hEtaSmall : certScheduleBaseActual.eta1 ≤ 1 / (10 ^ 14 : ℝ)
  hPhiLoCPos : 0 < Φ_lo_c
  hPhiLoMinPos : 0 < Φ_lo_min
  hPhiLoMinLe1 : Φ_lo_min ≤ 1
  hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2
  hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4
  hc0MinPos : 0 < c0_min
  hc0MinLe1 : c0_min ≤ 1
  hc0MinLeC0 : c0_min ≤ 0.04 * certScheduleBaseActual.c0
  hKchPos : 0 < K_ch
  hCbdyTotNN : 0 ≤ C_bdy_tot
  hCoscTotNN : 0 ≤ C_osc_tot
  hCv1NN : 0 ≤ C_v1
  hCβ1NN : 0 ≤ C_β1
  hStepRateNN : 0 ≤ C_step_rate
  hCovNN : 0 ≤ C_ov_rate
  hCdqcTotNN : 0 ≤ C_dqc_tot
  hCmic1NN : 0 ≤ C_mic_1
  hCmac1NN : 0 ≤ C_mac_1
  hCito1NN : 0 ≤ C_ito_1
  hS2CapNN : 0 ≤ C_s2_cap
  hCdet1NN : 0 ≤ C_det_1
  hCmBigPos : 0 < C_m_big
  hδMinPos : 0 < δ_min
  hδMinLe1 : δ_min ≤ certScheduleBaseActual.eta1 / 30
  hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * certScheduleBaseActual.eta1
  hCexpBigPos : 0 < C_exp_big
  hcBetaEq : c_beta = (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
  hKrefEq : K_ref = ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ)
  hKbdyEq : K_bdy = 35 + 2 * Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (4 * max 1 certScheduleBaseActual.R0 + 1)
  hDrEq : D_r = (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ)
  h2DEq : twoPowD = (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)
  hCforceEq : C_force = 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
  hCyEq : C_y = 4 + 10 * twoPowD / c_beta ^ 2
  hPhiLoCEq : Φ_lo_c = 4 * charEnergyCrho M_dir / certScheduleBaseActual.c0 ^ 2
  hKchEq : K_ch = ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (4 * max 1 certScheduleBaseActual.R0 + 1)) * 3) : ℕ) : ℝ)
  hCbdyTotEq : C_bdy_tot = 6 * K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))
  hCoscTotEq : C_osc_tot = ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) * (96 * 4 + 32 * 4 + 32)
  hCv1Eq : C_v1 = 2 * D_r * certBand1RateConst +
      D_r * (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) +
      (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2
  hCβ1Eq : C_β1 = twoPowD * C_v1
  hCstepRateEq : C_step_rate = D_r * certBand1RateConst +
      20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
      2 * certAlphaDiscDerivMax + 1
  hCovRateEq : C_ov_rate = detSiteDriftErrBudget D_r (640000 / c_cell) certBand1RateConst
      (20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1)
      (2 * certAlphaDiscDerivMax + 1) certAlphaDiscDerivMax twoPowD
  hCdqcTotEq : C_dqc_tot = K_ref * (640000 / c_beta) * (320000 : ℝ) * 24 * 6 * 3 * C_st_ceil
  hCerr1Eq : C_err_1 = 4 * twoPowD * (1 + 1 / c_beta) * (6 * D_r * certBand1RateConst + 1) +
      4 * twoPowD * (C_β1 / c_beta + C_v1)
  hCmigRem1Eq : C_mig_rem_1 = (2 * C_step_rate + 3 * C_β1 / c_beta +
      3 * twoPowD * (C_v1 + C_β1 / c_beta)) * 3 * (48 * (160000 : ℝ) * (320000 : ℝ))
  hCmic1Eq : C_mic_1 = 4 + D_r + 2 * D_r * (4 * (certScheduleBaseActual.R0 : ℝ) + 1) * certBand1RateConst + 8 * C_step_rate + 10
  hCmac1Eq : C_mac_1 = 1 + 12 + 320000 * 24 + K_ref * twoPowD * (C_stk + 1) + D_r +
      2 * D_r * (4 * (certScheduleBaseActual.R0 : ℝ) + 1) * certBand1RateConst + 8 * C_step_rate + 10
  hCito1Eq : C_ito_1 = (2 * C_y) * ((320000 : ℝ) * twoPowD * 3 * (16 * C_mic_1) * C_step_rate)
  hCs2CapEq : C_s2_cap = (2 * C_y) * (160000 : ℝ) * K_ref * twoPowD * 16 * C_mic_1 * C_mac_1
  hCdet1Eq : C_det_1 = 4 * C_y * (4 * C_step_rate ^ 2) + 10 * (C_β1 / c_beta) ^ 2 + 4 * twoPowD * C_v1 ^ 2
  hCexpBigEq : C_exp_big = 16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 /
      (c0_min * Φ_lo_min) + 1
  hCm1 : 160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 ≤ C_m_big
  hCm2 : C_bdy_tot + 256 ≤ C_m_big
  hCm3 : 2 * C_force * (12 * C_osc_tot) / (0.04 * certScheduleBaseActual.c0 * Φ_lo_c) ≤ C_m_big
  hCm4 : 10 * C_step_rate + 1 ≤ C_m_big
  hCm5 : 2 * C_err_1 / (0.04 * certScheduleBaseActual.c0) ≤ C_m_big
  hCm6 : 16 * (320000 : ℝ) * (160000 : ℝ) / (0.04 * certScheduleBaseActual.c0) ≤ C_m_big
  hCm7 : 2 * C_force * (12 * C_ov_rate + 12 * (640000 / c_cell) + 3 * certAlphaDiscStepLip + 1) /
      (0.04 * certScheduleBaseActual.c0 * Φ_lo_c) ≤ C_m_big
  hCm8 : 2 * (4 * twoPowD * (1 + 1 / c_beta) * (C_dqc_tot + 3 * C_area1 * certAlphaDiscDerivMax +
      3 * C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * certScheduleBaseActual.c0) ≤ C_m_big
  hCm9 : 48 * (160000 : ℝ) * (320000 : ℝ) * 32 * (C_area1 + C_st_ceil / c_beta + 1) / (0.04 * certScheduleBaseActual.c0) ≤ C_m_big
  hCm10 : 2 * C_mig_rem_1 / (0.04 * certScheduleBaseActual.c0) ≤ C_m_big
  hCm11 : 2 * C_ito_1 / (0.04 * certScheduleBaseActual.c0 * Φ_lo_c ^ 2) ≤ C_m_big
  hCm12 : 4096 * (C_s2_cap + C_det_1 + (5 * certScheduleBaseActual.c0) ^ 2 + 1) / Φ_lo_min ≤ C_m_big
  hCm13 : 4096 * (C_ito_1 + C_det_1 + (5 * certScheduleBaseActual.c0) ^ 2 + 1) / (c0_min * Φ_lo_min) ≤ C_m_big

set_option maxHeartbeats 1200000 in
private noncomputable def mkCharEnergyConsts
    {M_dir D₀ : ℕ} (hD₀ : 0 < D₀)
    (q : certScheduleBaseActual.DEMParams)
    (C_stk : ℝ) (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    (c_cell C_area : ℝ) (hcCellPos : 0 < c_cell) (hCarea0 : 0 ≤ C_area) :
    CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area := by
  let p := certScheduleBaseActual
  let c_beta : ℝ := (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0)
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  have hcBetaLe1 : c_beta ≤ 1 := pow_le_one₀ (by unfold certEpsDir; positivity) (by unfold certEpsDir; norm_num)
  let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
  have hKrefPos : 0 < K_ref := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨_, paperRefinedCellOfReal_mem_finset p.R0 M_dir (p := (0, 0)) le_rfl zero_lt_one le_rfl zero_lt_one⟩)
  let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := Nat.cast_pos.mpr (by dsimp only [K_bdy]; omega)
  let D_r : ℝ := (Fintype.card (PaperBand1DirIdx p.R0) : ℝ)
  have hDrNN : 0 ≤ D_r := Nat.cast_nonneg _
  let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
  have h2DPos : 0 < twoPowD := Nat.cast_pos.mpr Fintype.card_pos
  have h2D1 : (1 : ℝ) ≤ twoPowD := Nat.one_le_cast.mpr Fintype.card_pos
  let C_force : ℝ := 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
  have hCforcePos : 0 < C_force := by dsimp only [C_force]; positivity
  let C_y : ℝ := 4 + 10 * twoPowD / c_beta ^ 2
  have hCyPos : 0 < C_y := by dsimp only [C_y]; positivity
  have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := by
    dsimp only [C_y]; have : 0 ≤ 10 * twoPowD / c_beta ^ 2 := by positivity
    linarith only [this]
  let C_area1 : ℝ := max C_area 1
  have hCarea1Ge : C_area ≤ C_area1 := le_max_left _ _
  have hCarea1Pos : 0 < C_area1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_st_ceil : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) + 1
  have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := by dsimp only [C_st_ceil]; linarith only []
  have hCstCeilPos : 0 < C_st_ceil := by dsimp only [C_st_ceil]; positivity
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := by
    have hC3 : (10 ^ 13 : ℝ) ≤ p.C3 := by
      have h := p.C3_ge_prod; rw [certScheduleBaseActual_uMax] at h
      have hC0Ge : 17 * (165000 : ℝ) ≤ p.C0 := certScheduleBaseActual_uMaxC0
      have hM1 : (3 / 2 : ℝ) ≤ p.T := by rw [certScheduleBaseActual_T]; unfold certMass; norm_num
      nlinarith only [h, hC0Ge, hM1]
    have hV : (86 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast p.Vmax_ge_86
    have hMul := p.C3_mul_Vmax_sq_mul_eta1_le
    have hEps1 : p.eps0 ≤ 1 := p.heps0_lt1.le
    have hCV : (10 ^ 14 : ℝ) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith only [hC3, hV]
    nlinarith only [hCV, hMul, hEps1, hEtaPos]
  have hGap1 : (0 : ℝ) < (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := by unfold certEps0; linarith only [hEtaSmall]
  have hGap2 : (0 : ℝ) < p.eta1 / 30 := by positivity
  let Φ_lo_c : ℝ := 4 * charEnergyCrho M_dir / p.c0 ^ 2
  have hPhiLoCPos : 0 < Φ_lo_c := by have := charEnergyCrho_pos M_dir; dsimp only [Φ_lo_c]; positivity
  let Φ_lo_min : ℝ := min 1 (min (Φ_lo_c ^ 2) (Φ_lo_c ^ 4))
  have hPhiLoMinPos : 0 < Φ_lo_min := lt_min zero_lt_one (lt_min (sq_pos_of_pos hPhiLoCPos) (pow_pos hPhiLoCPos 4))
  let c0_min : ℝ := min 1 (0.04 * p.c0)
  have hc0MinPos : 0 < c0_min := lt_min zero_lt_one (by positivity)
  let K_ch : ℝ := ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)) * 3) : ℕ) : ℝ)
  have hKchPos : 0 < K_ch := Nat.cast_pos.mpr (mul_pos (pow_pos hD₀ 2) (by omega))
  let C_bdy_tot : ℝ := 6 * K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))
  have hCbdyTotNN : 0 ≤ C_bdy_tot := by dsimp only [C_bdy_tot]; positivity
  let C_osc_tot : ℝ := ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) * (96 * 4 + 32 * 4 + 32)
  have hCoscTotNN : 0 ≤ C_osc_tot := by dsimp only [C_osc_tot]; positivity
  let C_v1 : ℝ := 2 * D_r * certBand1RateConst +
      D_r * (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) +
      (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2
  have hCv1NN : 0 ≤ C_v1 := by
    dsimp only [C_v1]; unfold certEpsDir; have := certBand1RateConst_pos.le; have := certMaxStageRate_pos.le; positivity
  let C_β1 : ℝ := twoPowD * C_v1
  have hCβ1NN : 0 ≤ C_β1 := mul_nonneg h2DPos.le hCv1NN
  let C_step_rate : ℝ := D_r * certBand1RateConst + 20 * p.C0 * p.uMax * p.eta1 + 2 * certAlphaDiscDerivMax + 1
  have hStepRateNN : 0 ≤ C_step_rate := by
    dsimp only [C_step_rate]; unfold certAlphaDiscDerivMax; have := certBand1RateConst_pos.le; positivity
  let C_ov_rate : ℝ := detSiteDriftErrBudget D_r (640000 / c_cell) certBand1RateConst (20 * p.C0 * p.uMax * p.eta1)
      (2 * certAlphaDiscDerivMax + 1) certAlphaDiscDerivMax twoPowD
  have hCovNN : 0 ≤ C_ov_rate := by
    dsimp only [C_ov_rate]; unfold detSiteDriftErrBudget certAlphaDiscDerivMax
    have := certBand1RateConst_pos.le; positivity
  let C_dqc_tot : ℝ := K_ref * (640000 / c_beta) * (320000 : ℝ) * 24 * 6 * 3 * C_st_ceil
  have hCdqcTotNN : 0 ≤ C_dqc_tot := by dsimp only [C_dqc_tot]; positivity
  let C_err_1 : ℝ := 4 * twoPowD * (1 + 1 / c_beta) * (6 * D_r * certBand1RateConst + 1) +
      4 * twoPowD * (C_β1 / c_beta + C_v1)
  let C_mig_rem_1 : ℝ := (2 * C_step_rate + 3 * C_β1 / c_beta +
      3 * twoPowD * (C_v1 + C_β1 / c_beta)) * 3 * (48 * (160000 : ℝ) * (320000 : ℝ))
  let C_mic_1 : ℝ := 4 + D_r + 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 8 * C_step_rate + 10
  have hCmic1NN : 0 ≤ C_mic_1 := by dsimp only [C_mic_1]; have := certBand1RateConst_pos.le; positivity
  let C_mac_1 : ℝ := 1 + 12 + 320000 * 24 + K_ref * twoPowD * (C_stk + 1) + D_r +
      2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 8 * C_step_rate + 10
  have hCmac1NN : 0 ≤ C_mac_1 := by dsimp only [C_mac_1]; have := certBand1RateConst_pos.le; positivity
  let C_ito_1 : ℝ := (2 * C_y) * ((320000 : ℝ) * twoPowD * 3 * (16 * C_mic_1) * C_step_rate)
  have hCito1NN : 0 ≤ C_ito_1 := by dsimp only [C_ito_1]; positivity
  let C_s2_cap : ℝ := (2 * C_y) * (160000 : ℝ) * K_ref * twoPowD * 16 * C_mic_1 * C_mac_1
  have hS2CapNN : 0 ≤ C_s2_cap := by dsimp only [C_s2_cap]; positivity
  let C_det_1 : ℝ := 4 * C_y * (4 * C_step_rate ^ 2) + 10 * (C_β1 / c_beta) ^ 2 + 4 * twoPowD * C_v1 ^ 2
  have hCdet1NN : 0 ≤ C_det_1 := by dsimp only [C_det_1]; positivity
  let C_m_big : ℝ := max (160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 + 1)
    (max (C_bdy_tot + 256)
    (max (2 * C_force * (12 * C_osc_tot) / (0.04 * p.c0 * Φ_lo_c) + 1)
    (max (10 * C_step_rate + 1)
    (max (2 * C_err_1 / (0.04 * p.c0) + 1)
    (max (16 * (320000 : ℝ) * (160000 : ℝ) / (0.04 * p.c0) + 1)
    (max (2 * C_force * (12 * C_ov_rate + 12 * (640000 / c_cell) + 3 * certAlphaDiscStepLip + 1) / (0.04 * p.c0 * Φ_lo_c) + 1)
    (max (2 * (4 * twoPowD * (1 + 1 / c_beta) * (C_dqc_tot + 3 * C_area1 * certAlphaDiscDerivMax + 3 * C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * p.c0) + 1)
    (max (48 * (160000 : ℝ) * (320000 : ℝ) * 32 * (C_area1 + C_st_ceil / c_beta + 1) / (0.04 * p.c0) + 1)
    (max (2 * C_mig_rem_1 / (0.04 * p.c0) + 1)
    (max (2 * C_ito_1 / (0.04 * p.c0 * Φ_lo_c ^ 2) + 1)
    (max (4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) / Φ_lo_min + 1)
    (max (4096 * (C_ito_1 + C_det_1 + (5 * p.c0) ^ 2 + 1) / (c0_min * Φ_lo_min) + 1)
    (max (40 * (3 + D_r) + 1) (2 * (K_bdy : ℝ) * 16 + 256))))))))))))))
  have hCm1 : 160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 ≤ C_m_big := by
    have hM : 160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 + 1 ≤ C_m_big := le_max_left _ _
    linarith only [hM]
  have hCmBigPos : 0 < C_m_big := by
    have hM : 160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 + 1 ≤ C_m_big := le_max_left _ _
    have hNN : 0 ≤ 160000 * (8 * K_ch) ^ 2 / Φ_lo_c ^ 2 := by positivity
    linarith only [hM, hNN]
  have hCm2 : C_bdy_tot + 256 ≤ C_m_big := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCm3 : 2 * C_force * (12 * C_osc_tot) / (0.04 * p.c0 * Φ_lo_c) ≤ C_m_big := by
    have hM : 2 * C_force * (12 * C_osc_tot) / (0.04 * p.c0 * Φ_lo_c) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith only [hM]
  have hCm4 : 10 * C_step_rate + 1 ≤ C_m_big :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCm5 : 2 * C_err_1 / (0.04 * p.c0) ≤ C_m_big := by
    have hM : 2 * C_err_1 / (0.04 * p.c0) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    linarith only [hM]
  have hCm6 : 16 * (320000 : ℝ) * (160000 : ℝ) / (0.04 * p.c0) ≤ C_m_big := by
    have hM : 16 * (320000 : ℝ) * (160000 : ℝ) / (0.04 * p.c0) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    linarith only [hM]
  have hCm7 : 2 * C_force * (12 * C_ov_rate + 12 * (640000 / c_cell) + 3 * certAlphaDiscStepLip + 1) / (0.04 * p.c0 * Φ_lo_c) ≤ C_m_big := by
    have hM : 2 * C_force * (12 * C_ov_rate + 12 * (640000 / c_cell) + 3 * certAlphaDiscStepLip + 1) / (0.04 * p.c0 * Φ_lo_c) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    linarith only [hM]
  have hCm8 : 2 * (4 * twoPowD * (1 + 1 / c_beta) * (C_dqc_tot + 3 * C_area1 * certAlphaDiscDerivMax +
      3 * C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * p.c0) ≤ C_m_big := by
    have hM : 2 * (4 * twoPowD * (1 + 1 / c_beta) * (C_dqc_tot + 3 * C_area1 * certAlphaDiscDerivMax +
        3 * C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * p.c0) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    linarith only [hM]
  have hCm9 : 48 * (160000 : ℝ) * (320000 : ℝ) * 32 * (C_area1 + C_st_ceil / c_beta + 1) / (0.04 * p.c0) ≤ C_m_big := by
    have hM : 48 * (160000 : ℝ) * (320000 : ℝ) * 32 * (C_area1 + C_st_ceil / c_beta + 1) / (0.04 * p.c0) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
    linarith only [hM]
  have hCm10 : 2 * C_mig_rem_1 / (0.04 * p.c0) ≤ C_m_big := by
    have hM : 2 * C_mig_rem_1 / (0.04 * p.c0) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _)))))))))
    linarith only [hM]
  have hCm11 : 2 * C_ito_1 / (0.04 * p.c0 * Φ_lo_c ^ 2) ≤ C_m_big := by
    have hM : 2 * C_ito_1 / (0.04 * p.c0 * Φ_lo_c ^ 2) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))))))))
    linarith only [hM]
  have hCm12 : 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) / Φ_lo_min ≤ C_m_big := by
    have hM : 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) / Φ_lo_min + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))))))
    linarith only [hM]
  have hCm13 : 4096 * (C_ito_1 + C_det_1 + (5 * p.c0) ^ 2 + 1) / (c0_min * Φ_lo_min) ≤ C_m_big := by
    have hM : 4096 * (C_ito_1 + C_det_1 + (5 * p.c0) ^ 2 + 1) / (c0_min * Φ_lo_min) + 1 ≤ C_m_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))))))))))))
    linarith only [hM]
  let δ_min : ℝ := min (p.eta1 / 30) ((94 / 100 : ℝ) * certEps0 - 2 * p.eta1)
  have hδMinPos : 0 < δ_min := lt_min hGap2 hGap1
  let C_exp_big : ℝ := 16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 /
      (c0_min * Φ_lo_min) + 1
  have hCexpBigPos : 0 < C_exp_big := by dsimp only [C_exp_big]; positivity
  exact {
    c_beta := c_beta, K_ref := K_ref, K_bdy := K_bdy, D_r := D_r, twoPowD := twoPowD,
    C_force := C_force, C_y := C_y, C_area1 := C_area1,
    C_st_ceil := C_st_ceil, Φ_lo_c := Φ_lo_c, Φ_lo_min := Φ_lo_min, c0_min := c0_min, K_ch := K_ch,
    C_bdy_tot := C_bdy_tot, C_osc_tot := C_osc_tot, C_v1 := C_v1, C_β1 := C_β1,
    C_step_rate := C_step_rate, C_ov_rate := C_ov_rate, C_dqc_tot := C_dqc_tot,
    C_err_1 := C_err_1, C_mig_rem_1 := C_mig_rem_1, C_mic_1 := C_mic_1, C_mac_1 := C_mac_1,
    C_ito_1 := C_ito_1, C_s2_cap := C_s2_cap, C_det_1 := C_det_1, C_m_big := C_m_big,
    δ_min := δ_min, C_exp_big := C_exp_big,
    hcBetaPos := hcBetaPos, hcBetaLe1 := hcBetaLe1, hKrefPos := hKrefPos, hKbdyPos := hKbdyPos,
    hDrNN := hDrNN, h2DPos := h2DPos, h2D1 := h2D1, hCforcePos := hCforcePos,
    hCyPos := hCyPos, h2CyGe1 := h2CyGe1, hcCellPos := hcCellPos, hCarea0 := hCarea0,
    hCarea1Ge := hCarea1Ge, hCarea1Pos := hCarea1Pos, hCstCeilGe := hCstCeilGe,
    hCstCeilPos := hCstCeilPos, hEtaSmall := hEtaSmall, hPhiLoCPos := hPhiLoCPos,
    hPhiLoMinPos := hPhiLoMinPos, hPhiLoMinLe1 := min_le_left _ _,
    hPhiLoMinLe2 := le_trans (min_le_right _ _) (min_le_left _ _),
    hPhiLoMinLe4 := le_trans (min_le_right _ _) (min_le_right _ _),
    hc0MinPos := hc0MinPos, hc0MinLe1 := min_le_left _ _, hc0MinLeC0 := min_le_right _ _,
    hKchPos := hKchPos, hCbdyTotNN := hCbdyTotNN, hCoscTotNN := hCoscTotNN,
    hCv1NN := hCv1NN, hCβ1NN := hCβ1NN, hStepRateNN := hStepRateNN, hCovNN := hCovNN,
    hCdqcTotNN := hCdqcTotNN, hCmic1NN := hCmic1NN, hCmac1NN := hCmac1NN,
    hCito1NN := hCito1NN, hS2CapNN := hS2CapNN, hCdet1NN := hCdet1NN,
    hCmBigPos := hCmBigPos, hδMinPos := hδMinPos,
    hδMinLe1 := min_le_left _ _, hδMinLe2 := min_le_right _ _,
    hCexpBigPos := hCexpBigPos,
    hcBetaEq := rfl, hKrefEq := rfl, hKbdyEq := rfl, hDrEq := rfl, h2DEq := rfl,
    hCforceEq := rfl, hCyEq := rfl, hPhiLoCEq := rfl, hKchEq := rfl, hCbdyTotEq := rfl,
    hCoscTotEq := rfl, hCv1Eq := rfl, hCβ1Eq := rfl, hCstepRateEq := rfl, hCovRateEq := rfl,
    hCdqcTotEq := rfl, hCerr1Eq := rfl, hCmigRem1Eq := rfl, hCmic1Eq := rfl, hCmac1Eq := rfl,
    hCito1Eq := rfl, hCs2CapEq := rfl, hCdet1Eq := rfl, hCexpBigEq := rfl,
    hCm1 := hCm1, hCm2 := hCm2, hCm3 := hCm3, hCm4 := hCm4, hCm5 := hCm5, hCm6 := hCm6,
    hCm7 := hCm7, hCm8 := hCm8, hCm9 := hCm9, hCm10 := hCm10, hCm11 := hCm11,
    hCm12 := hCm12, hCm13 := hCm13
  }

/-! ### 3a. Lightweight Top-Level `n`-Dependent Definitions (Parameterized by Opaque `K`) -/

private noncomputable def charRF (n : ℕ) : ℝ := (Real.log (n : ℝ)) ^ 2

private noncomputable def charQSlMin (n : ℕ) : ℝ :=
  Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ)))

private noncomputable def charNBLo (n : ℕ) : ℝ :=
  (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ)

private noncomputable def charR1Tot {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  K.D_r * certBand1RateConst / (n : ℝ)

private noncomputable def charEpsV {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  K.C_v1 / (n : ℝ)

private noncomputable def charEpsBeta {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  K.C_β1 / (n : ℝ)

private noncomputable def charDeltaMax {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  K.C_step_rate * (Real.log (n : ℝ) / (n : ℝ))

private noncomputable def charEpsStkN (C_stk : ℝ) (A_stk n : ℕ) : ℝ :=
  C_stk * (Real.log (n : ℝ)) ^ A_stk * ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8)))

private noncomputable def charBmicro {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) +
  K.D_r * ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ) +
  ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ) *
    (2 * K.D_r * (4 * (certScheduleBaseActual.R0 : ℝ) + 1) * certBand1RateConst + 2 * charRF n) +
  (2 * (2 * egloScaleB n (egloMicroGridM certScheduleBaseActual n) * K.C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * charRF n)

private noncomputable def charBmacro {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (1 + 12 * (n : ℝ) * (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) +
    (320000 * 24 + K.K_ref * K.twoPowD * charEpsStkN C_stk A_stk n) * ((n : ℝ) * Real.log (n : ℝ))) +
  K.D_r * (n : ℝ) +
  (n : ℝ) * (2 * K.D_r * (4 * (certScheduleBaseActual.R0 : ℝ) + 1) * certBand1RateConst + 2 * charRF n) +
  (2 * (2 * ((n : ℝ) ^ 2) * K.C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * charRF n)

private def charBadEv {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (hn3 : 3 ≤ n)
    (j : ℕ) (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  if hj : j < Nat.floor (certMass * (n : ℝ)) then
    ∃ s' : Fin 10594, (certStageOfStep n (j + 1)).1 ≤ s'.1 ∧
      charEnergyStepBad (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (egloMicroGridM_pos certScheduleBaseActual n) s'
        (charBmicro K n) (charBmacro K n)
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
  else False

private noncomputable def charPBadStep {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (10594 : ℝ) * K.K_ref * K.twoPowD * (((egloMicroGridM certScheduleBaseActual n : ℝ) ^ 2) + 1) *
    (2 * Real.exp (-(charRF n)))

private noncomputable def charCDet {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  4 * K.C_y * (2 * charDeltaMax K n) ^ 2 + 10 * (charEpsBeta K n / K.c_beta) ^ 2 + 4 * K.twoPowD * (charEpsV K n) ^ 2

private noncomputable def charS2RawCap {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (160000 : ℝ) * K.K_ref * K.twoPowD * (charBmicro K n * charBmacro K n) /
    (((n : ℝ) ^ 2) * charNBLo n * (charQSlMin n) ^ 2)

private noncomputable def charMRawAbs {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (160000 : ℝ) * K.twoPowD / (charQSlMin n) ^ 2

private noncomputable def charZPref (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn3 : 3 ≤ n)
    (idx : CharEnergyIdx D₀) (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  charEnergyIntFrozenExcess (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
    (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
    certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    (charEnergyPhiSq M_dir D₀ q n) idx k pref - charEnergyPhiSq M_dir D₀ q n idx 0

private noncomputable def charQMin {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (_K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (1 - certGloCoreRelTol) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))

private noncomputable def charFRemE {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  (3 * (charDeltaMax K n) ^ 2 + 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))) +
  K.C_dqc_tot * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
  3 * K.C_area1 * certAlphaDiscDerivMax * (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))

private noncomputable def charFRemSMain {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n j : ℕ) : ℝ :=
  (6 * K.K_ref ^ 2 * (640000 / K.c_beta)) * egloCS certScheduleBaseActual q n *
    (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5)

private noncomputable def charFRemSRem {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n : ℕ) : ℝ :=
  12 / charQMin K n +
  12 * K.C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) +
  12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))

private noncomputable def charFRemS {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n j : ℕ) : ℝ :=
  charFRemSMain K n j + charFRemSRem K n

private noncomputable def charFRemRho {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk : ℕ} {c_cell C_area : ℝ}
    (K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area) (n j : ℕ) : ℝ :=
  ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) /
      ((6 / 5 : ℝ) * certScheduleBaseActual.c0) + 1) * egloCQ certScheduleBaseActual q n *
    (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ))

/-- Raw `n`-dependent assumptions for a single fixed `n ≥ N_ch`. -/
private structure CharEnergyRaw
    (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams)
    (C_stk : ℝ) (A_stk n : ℕ) (hn3 : 3 ≤ n) (c_cell C_area : ℝ)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))) where
  K : CharEnergyConsts M_dir D₀ q C_stk A_stk c_cell C_area
  hM : 0 < M_dir
  hDiv80k : 80000 ∣ M_dir
  hD₀ : 0 < D₀
  hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ)
  hCstk : 0 ≤ C_stk
  hCovCore : ∀ k pref, ¬ rStop k pref →
    ¬ ruleGloCore (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref
  hCovExt : ∀ k pref, ¬ rStop k pref →
    ¬ ruleExtActual (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        certScheduleBaseActual.C0 certScheduleBaseActual.eta1 rExtExtra k pref
  hCovQ : ∀ k pref, ¬ rStop k pref →
    ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        (egloCQ certScheduleBaseActual q n) k pref
  hCovQHat : ∀ k pref, ¬ rStop k pref →
    ¬ ruleGloEgloQHat certScheduleBaseActual (by omega : 0 < n) M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        D₀ (egloCQ certScheduleBaseActual q n) k pref
  hCovSHat : ∀ k pref, ¬ rStop k pref →
    ¬ ruleGloEgloSHat certScheduleBaseActual (by omega : 0 < n) M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
        D₀ (egloCS certScheduleBaseActual q n) k pref
  hCovChar : ∀ k pref, ¬ rStop k pref →
    ¬ ruleStkCharIntFrozen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
        (charEnergyPhiSq M_dir D₀ q n) k pref
  hStk : EgloRSDepth1StkBound hn3 M_dir (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ C_stk A_stk rStop
  hRB2Pos : 1 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
  hR0RB2 : certScheduleBaseActual.R0 ≤ Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
  hRB2LeN : Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) ≤ n
  hRB2Lo : (n : ℝ) ^ certScheduleBaseActual.eta1 / 2 ≤ (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ)
  hRB2Hi : (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) ≤ (n : ℝ) ^ certScheduleBaseActual.eta1
  hLogGe2 : (2 : ℝ) ≤ Real.log (n : ℝ)
  hmGe1 : 1 ≤ egloMicroGridM certScheduleBaseActual n
  hmLeN : egloMicroGridM certScheduleBaseActual n ≤ n
  hmLo : (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3) ≤ (egloMicroGridM certScheduleBaseActual n : ℝ)
  hmHi : (egloMicroGridM certScheduleBaseActual n : ℝ) ≤ 2 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3)
  hScaleLe4 : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤ 4 * ((n : ℝ) ^ 2)
  hScaleRatio : egloScaleB n (egloMicroGridM certScheduleBaseActual n) ≤
      2 * (((n / egloMicroGridM certScheduleBaseActual n) ^ 2 : ℕ) : ℝ)
  hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ)
  hStepLip : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2
  hQSlN : ∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
        charQSlMin n ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c
  hActN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
          ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) ∧
        c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
            (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
            certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c ∧
        2 ≤ concreteQRef (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k c
  hTgtLt1 : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate k l < 1
  hLineSum : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      let st := certStageOfStep n k
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir st,
        unifiedStagePCell certScheduleBaseActual.R0 M_dir st c *
          (((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c ∩
            latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
           ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))) ≤
        (band1BarLambda M_dir st l.dir b + (2 / 1000 : ℝ) * certEpsDir) / (n : ℝ)
  hGeomN : ∀ k < Nat.floor (certMass * (n : ℝ)), ∀ {d : ℤ × ℤ}, IsPrimitiveVec d → d ≠ (0, 0) → ∀ v : Fin n × Fin n,
      let lamC : PaperRefinedCell certScheduleBaseActual.R0 → ℝ := fun c =>
        (165000 : ℝ) * lambdaLine (Set.indicator (paperRefinedPoly certScheduleBaseActual.R0 M_dir c) (fun _ => (1 : ℝ)))
          d ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), 0 ≤ lamC c) ∧
      (∑ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k), lamC c ≤ (165000 : ℝ) / (rInfVec d : ℝ)) ∧
      (∀ c ∈ unifiedStageActiveCells certScheduleBaseActual.R0 M_dir (certStageOfStep n k),
        isBand2SubstCell (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (lineThroughPt d v) c →
        unifiedStagePCell certScheduleBaseActual.R0 M_dir (certStageOfStep n k) c *
          (((lineThroughPt d v ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))
  hAreaN : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤
        C_area / (n : ℝ) ∧ C_area / (n : ℝ) ≤ 1 / 2
  hNonEmptyScale : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ)
  hTolCalN : ∀ k < Nat.floor (certMass * (n : ℝ)),
      3 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n k) ^ ((6 : ℝ) / 5) ≤
        certGloCoreRelTol * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
  hGrazN : (48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ)) *
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40)
  hδYLeLog : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) *
      ((n : ℝ) ^ (-(certScheduleBaseActual.eta1 / 8))) ≤ Real.log (n : ℝ) / (n : ℝ)
  hPthinLe1 : egloRSPthinMax certScheduleBaseActual.C0 certScheduleBaseActual.eta1 n ≤ 1
  hLogBig : K.C_m_big ≤ Real.log (n : ℝ)
  hPowMaster : K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ K.δ_min
  hExpMaster : K.C_exp_big * ((n : ℝ) ^ 10) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) < 1 / 100
  hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir
  hBetaLoLe : ∀ k ≤ Nat.floor (certMass * (n : ℝ)), ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      K.c_beta ≤ charBetaTot M_dir n k c
  hNLe2n : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ)
  hCovEmpty : ∀ k pref, ¬ rStop k pref →
      ¬ ruleGloOpenLower (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1) concreteEmptyThresh k pref
  hStopEffLe : ∀ ω, prefixStop (orFailureRule rStop ruleStateAborted) ω ≤ prefixStop rStop ω


set_option maxHeartbeats 1600000 in
private theorem charEnergy_goodAtJ
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let hm : 0 < egloMicroGridM p n := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let PhiSq := charEnergyPhiSq M_dir D₀ q n
    let rStopEff := orFailureRule rStop ruleStateAborted
    ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStopEff ω →
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      let st := ω jF
      ω 0 = initFullState n (PaperBand1LineIdx n p.R0) ∧
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ idx : CharEnergyIdx D₀, (certStageOfStep n j).1 ≤ idx.2.2.1 →
        charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx ≤ 2 * PhiSq idx j) ∧
      (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, ∀ s' : Fin 10594, (certStageOfStep n (j + 1)).1 ≤ s'.1 →
        0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
        ((paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
          paperRefinedCellIsLive p.R0 c ∧ j + 1 ≤ paperRefinedCellExitTick n p.R0 c) ∧
        charQSlMin n ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c ∧
        ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
          2 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) := by
  intro p hn N RB2 hm spec PhiSq rStopEff
  let m := egloMicroGridM p n
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := R.hM; have hDiv80k := R.hDiv80k; have hD₀ := R.hD₀
  have hMSize := R.hMSize; have hCstk := R.hCstk
  have hCovCore := R.hCovCore; have hCovExt := R.hCovExt; have hCovQ := R.hCovQ
  have hCovQHat := R.hCovQHat; have hCovSHat := R.hCovSHat; have hCovChar := R.hCovChar
  have hStk := R.hStk; have hCovEmpty := R.hCovEmpty; have hStopEffLe := R.hStopEffLe
  have hRB2Pos := R.hRB2Pos; have hR0RB2 := R.hR0RB2; have hRB2LeN := R.hRB2LeN
  have hRB2Lo := R.hRB2Lo; have hRB2Hi := R.hRB2Hi; have hLogGe2 := R.hLogGe2
  have hmGe1 := R.hmGe1; have hmLeN := R.hmLeN; have hmLo := R.hmLo; have hmHi := R.hmHi
  have hScaleLe4 := R.hScaleLe4; have hScaleRatio := R.hScaleRatio
  have hnSize := R.hnSize; have hStepLip := R.hStepLip
  have hQSlN := R.hQSlN; have hActN := R.hActN; have hTgtLt1 := R.hTgtLt1
  have hLineSum := R.hLineSum; have hGeomN := R.hGeomN; have hAreaN := R.hAreaN
  have hNonEmptyScale := R.hNonEmptyScale; have hTolCalN := R.hTolCalN
  have hGrazN := R.hGrazN; have hδYLeLog := R.hδYLeLog; have hPthinLe1 := R.hPthinLe1
  have hLogBig := R.hLogBig; have hPowMaster := R.hPowMaster; have hExpMaster := R.hExpMaster
  have hDirCap := R.hDirCap; have hBetaLoLe := R.hBetaLoLe; have hNLe2n := R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  intro j hj ω hjStop jF st
  have hNotStopEff : ¬ rStopEff jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStopEff ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩
    dsimp only [rStopEff] at hLe hjStop; omega
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotStopEff (Or.inl h)
  have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
  have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
  have hNotQ := hCovQ jF (pathPrefix ω jF) hNotStop
  have hNotChar := hCovChar jF (pathPrefix ω jF) hNotStop
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
    by_contra hNe; exact hNotChar (Or.inl hNe)
  have hNotEmpty := hCovEmpty jF (pathPrefix ω jF) hNotStop
  have hNotSlack := not_ruleGloBand1Slack_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    (fun k hk c hc => (hActN k hk c hc).2.2) (fun k hk l => hTgtLt1 k hk l) (fun k hk l => hLineSum k hk l)
    jF (pathPrefix ω jF) hNotCore
  have hNotAb : st.aborted = false := by
    cases hab : st.aborted
    · rfl
    · exfalso; exact hNotStopEff (Or.inr (by unfold ruleStateAborted; rw [hPtJ]; exact hab))
  have hNonempty : ∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0 := by
    intro c' hc' h0; apply hNotEmpty; unfold ruleGloOpenLower; rw [hPtJ]
    refine ⟨hj, c', hc', ?_⟩; rw [h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
  have hSlackAll : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 := by
    intro l hl; have hTlt := hTgtLt1 j hj l
    have hLe : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l := by
      by_contra hGt; push Not at hGt; apply hNotSlack; unfold ruleGloBand1Slack; rw [hPtJ]; exact ⟨hj, l, hl, Or.inl hGt⟩
    exact ⟨hLe, hTlt.le, lt_of_le_of_lt hLe hTlt⟩
  have hCharAll : ∀ idx : CharEnergyIdx D₀, (certStageOfStep n j).1 ≤ idx.2.2.1 →
      charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx ≤ 2 * PhiSq idx j := by
    intro idx hsLe
    have hLt : charEnergyIntFrozenExcess hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx jF (pathPrefix ω jF) < PhiSq idx 0 := by
      by_contra hGe; push Not at hGe; exact hNotChar (Or.inr ⟨idx, hGe⟩)
    rw [charEnergyIntFrozenExcess_eq_of_le_stage hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 _ idx jF _ hInit0 hsLe, hPtJ] at hLt
    have hPhiM : PhiSq idx 0 ≤ PhiSq idx j := pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) 0 _).le
      (charEnergyPhi_mono_j M_dir q (by omega) (Nat.zero_le j) _) 2
    linarith only [hLt, hPhiM]
  have hLiveCell : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, ∀ s' : Fin 10594, (certStageOfStep n (j + 1)).1 ≤ s'.1 →
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      ((paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
        paperRefinedCellIsLive p.R0 c ∧ j + 1 ≤ paperRefinedCellExitTick n p.R0 c) ∧
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c ∧
      ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
        2 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
    intro c hc s' hs' huPos
    have hsJ' : (certStageOfStep n j).1 ≤ s'.1 := le_trans (certStageOfStep_mono n (Nat.le_succ j)) hs'
    have hLiveImp : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
        paperRefinedCellIsLive p.R0 c ∧ j + 1 ≤ paperRefinedCellExitTick n p.R0 c := fun hC0 =>
      live_and_succ_le_exitTick_of_vel_pos hj hsJ' (hAreaN c hc hC0).1 huPos
    by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c).card = 0
    · have hEmp : paperRefinedCellPts hn p.R0 M_dir c = ∅ := Finset.card_eq_zero.mp hC0
      have hQ1 : qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c := by
        unfold concreteQSlHatGen concreteAlphaTotGen
        have hSum0 : (∑ t ∈ Finset.range (j + 1),
            ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
              concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 t c x) = 0 :=
          Finset.sum_eq_zero fun t _ => by
            simp only [concreteAlphaDiscDerivBarStepGen, hEmp, finsetMaxReal,
              Finset.not_nonempty_empty, ↓reduceDIte, intervalIntegral.integral_zero]
        rw [hSum0, zero_add]
        unfold qSl_min charQSlMin
        refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hLogPos.le))
        have hj1LeM : ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤ certMass := by
          rw [div_le_iff₀ hnPos]
          exact le_trans (by exact_mod_cast Nat.succ_le_of_lt hj : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ))
            (Nat.floor_le (by unfold certMass; positivity))
        have hBud := certScheduleBaseActual_band2_budget
        have hStep : 20 * p.C0 * p.uMax * p.eta1 * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ certEps0 / 100 :=
          le_trans (mul_le_mul_of_nonneg_left hj1LeM (by positivity)) hBud
        have hEpsLe : certEps0 / 100 ≤ 1 - (96 / 100 : ℝ) * certEps0 := by unfold certEps0; norm_num
        linarith only [hStep, hEpsLe]
      exact ⟨hLiveImp, hQ1, by rw [hEmp]; simp⟩
    · have ⟨hLive, hEx1⟩ := hLiveImp hC0
      have hQ1 := hQSlN c hLive (j + 1) (Nat.succ_le_of_lt hj) hEx1
      have hExJ : j ≤ paperRefinedCellExitTick n p.R0 c := le_trans (Nat.le_succ j) hEx1
      have hAreaPos := (hAreaN c hc hC0).1
      have hDiffMacro := not_ruleGloEgloQ_implies_macro_open_diff p hn M_dir RB2 (egloCQ p q n)
        jF (pathPrefix ω jF) hNotQ c hc hLive hExJ
      rw [hPtJ] at hDiffMacro
      have hUp := (abs_le.mp hDiffMacro).2
      have hScaleSum := hNonEmptyScale c hc hAreaPos
      have hRefLe : concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        unfold concreteQRef concreteQRefGen concreteQHatGen
        have hBetaLe1 : (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStepGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d)) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
        have hqPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := Real.exp_pos _
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBetaLe1
          (Nat.cast_nonneg (α := ℝ) (paperRefinedCellPts hn p.R0 M_dir c).card)) hqPos.le
        linarith only [hM]
      have hTolSmall : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * 3 ≤ 1 := by
        have h1 : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ certGloCoreRelTol * c_beta := by
          have h := hTolCalN j hj; rwa [← K.hcBetaEq] at h
        have hTolLe : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
        have hTol0 : 0 ≤ certGloCoreRelTol := by
          unfold certGloCoreRelTol certEpsDir; have := certMaxStageRate_pos; positivity
        nlinarith only [h1, hcBetaLe1, hTolLe, hTol0]
      have hErrLe : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
          ((((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
              (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty).card : ℝ) * egloScaleB n m) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        have h1 := mul_le_mul_of_nonneg_left hScaleSum (mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5)))
        have h2 := mul_le_mul_of_nonneg_right hTolSmall (Nat.cast_nonneg (α := ℝ) (paperRefinedCellPts hn p.R0 M_dir c).card)
        have h3 : egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
            ((((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
              (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty).card : ℝ) * egloScaleB n m) ≤
            ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      exact ⟨hLiveImp, hQ1, by linarith only [hUp, hRefLe, hErrLe]⟩
  exact ⟨hInit0, hNotAb, hNonempty, hSlackAll, hCharAll, hLiveCell⟩


set_option maxHeartbeats 1200000 in
private theorem charEnergy_qStepAll
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hΔLe1 : charDeltaMax R.K n ≤ 1) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    ∀ j < N, ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
      q0 / q1 ≤ 3 ∧ |q0 / q1 - 1| ≤ 2 * charDeltaMax R.K n ∧
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) *
      Real.log (n : ℝ) ≤ charDeltaMax R.K n := by
  intro p hn N RB2
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := R.hM; have hDiv80k := R.hDiv80k; have hD₀ := R.hD₀
  have hMSize := R.hMSize; have hCstk := R.hCstk
  have hCovCore := R.hCovCore; have hCovExt := R.hCovExt; have hCovQ := R.hCovQ
  have hCovQHat := R.hCovQHat; have hCovSHat := R.hCovSHat; have hCovChar := R.hCovChar
  have hStk := R.hStk; have hCovEmpty := R.hCovEmpty; have hStopEffLe := R.hStopEffLe
  have hRB2Pos := R.hRB2Pos; have hR0RB2 := R.hR0RB2; have hRB2LeN := R.hRB2LeN
  have hRB2Lo := R.hRB2Lo; have hRB2Hi := R.hRB2Hi; have hLogGe2 := R.hLogGe2
  have hmGe1 := R.hmGe1; have hmLeN := R.hmLeN; have hmLo := R.hmLo; have hmHi := R.hmHi
  have hScaleLe4 := R.hScaleLe4; have hScaleRatio := R.hScaleRatio
  have hnSize := R.hnSize; have hStepLip := R.hStepLip
  have hQSlN := R.hQSlN; have hActN := R.hActN; have hTgtLt1 := R.hTgtLt1
  have hLineSum := R.hLineSum; have hGeomN := R.hGeomN; have hAreaN := R.hAreaN
  have hNonEmptyScale := R.hNonEmptyScale; have hTolCalN := R.hTolCalN
  have hGrazN := R.hGrazN; have hδYLeLog := R.hδYLeLog; have hPthinLe1 := R.hPthinLe1
  have hLogBig := R.hLogBig; have hPowMaster := R.hPowMaster; have hExpMaster := R.hExpMaster
  have hDirCap := R.hDirCap; have hBetaLoLe := R.hBetaLoLe; have hNLe2n := R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  intro j hj c _
  have hΔNN := concreteAlphaTotGen_step_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn3 p.R0 M_dir RB2 p.C0_pos.le huMaxPos.le p.eta1_pos.le j c
  have hQuad := concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2
    (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) j c
  have hAlphaLe : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c ≤ certAlphaDiscDerivMax :=
    concreteCellAlphaBarGen_le_const hn3 p.R0 M_dir RB2 hj.le c
  have hΔLe : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) *
      Real.log (n : ℝ) ≤ Δ_max := by
    have hUp := hQuad.2
    have hStep1 : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hLip := hStepLip
      have hDiv : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) ≤
          certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (n : ℝ)) := by
        have hLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        have hEq : (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) =
            (1 / 2 : ℝ) * (certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (n : ℝ))) := by ring
        have hP := mul_nonneg (mul_nonneg hLip0 (div_nonneg hLogPos.le hnPos.le)) (div_nonneg zero_le_one hnPos.le)
        linarith only [hEq, hP]
      have hN1 : (1 / (n : ℝ)) ≤ (Real.log (n : ℝ) / (n : ℝ)) := div_le_div_of_nonneg_right (by linarith only [hLogGe2]) hnPos.le
      have hHalf : (1 / 2 : ℝ) * (1 / (n : ℝ)) ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        nlinarith only [hN1, div_nonneg zero_le_one hnPos.le]
      linarith only [hDiv, mul_le_mul_of_nonneg_right hLip (div_nonneg zero_le_one hnPos.le), hHalf]
    have hHLow : concreteHLowMax p.C0 p.uMax p.eta1 n j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold concreteHLowMax; ring
    have hBarM := mul_le_mul_of_nonneg_right hAlphaLe (div_nonneg hLogPos.le hnPos.le)
    unfold Δ_max charDeltaMax; rw [K.hCstepRateEq]
    have hD0 : 0 ≤ D_r * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
    have hA0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
    nlinarith only [hUp, hStep1, hHLow, hBarM, hD0, hA0, div_nonneg hLogPos.le hnPos.le]
  set Δ_ex := (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
    concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) *
    Real.log (n : ℝ)
  have hEqQ : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c /
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c = Real.exp Δ_ex := by
    unfold concreteQSlHatGen; rw [← Real.exp_sub]; congr 1; ring
  have hΔLe1' : Δ_ex ≤ 1 := le_trans hΔLe hΔLe1
  have hExpLe3 : Real.exp Δ_ex ≤ 3 := le_trans (Real.exp_le_exp.mpr hΔLe1') (by linarith only [Real.exp_one_lt_d9])
  have hExpSub : |Real.exp Δ_ex - 1| ≤ 2 * Δ_max := by
    have h0 : 0 ≤ Real.exp Δ_ex - 1 := by linarith only [Real.add_one_le_exp Δ_ex, hΔNN]
    have hT := Real.exp_bound (x := Δ_ex) (by rw [abs_of_nonneg hΔNN]; exact hΔLe1') (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.factorial_one] at hT
    have hUp := (abs_le.mp hT).2; rw [abs_of_nonneg hΔNN] at hUp
    rw [abs_of_nonneg h0]; nlinarith only [hUp, hΔNN, hΔLe1', hΔLe]
  dsimp only; rw [hEqQ]; exact ⟨hExpLe3, hExpSub, hΔLe⟩


set_option maxHeartbeats 1200000 in
private theorem charEnergy_band1Step
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let p := certScheduleBaseActual
    let N := Nat.floor (certMass * (n : ℝ))
    ∀ j < N, ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (R.K.c_beta ≤ charBetaTot M_dir n j c ∧ R.K.c_beta ≤ charBetaTot M_dir n (j + 1) c) ∧
      (∀ σ : Band1StateSig p.R0, |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ charEpsV R.K n) ∧
      |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ charEpsBeta R.K n ∧
      ((∀ d : PaperBand1DirIdx p.R0, 0 ≤ band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ∧
       (∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ charR1Tot R.K n) := by
  intro p N
  let hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := R.hM; have hDiv80k := R.hDiv80k; have hD₀ := R.hD₀
  have hMSize := R.hMSize; have hCstk := R.hCstk
  have hCovCore := R.hCovCore; have hCovExt := R.hCovExt; have hCovQ := R.hCovQ
  have hCovQHat := R.hCovQHat; have hCovSHat := R.hCovSHat; have hCovChar := R.hCovChar
  have hStk := R.hStk; have hCovEmpty := R.hCovEmpty; have hStopEffLe := R.hStopEffLe
  have hRB2Pos := R.hRB2Pos; have hR0RB2 := R.hR0RB2; have hRB2LeN := R.hRB2LeN
  have hRB2Lo := R.hRB2Lo; have hRB2Hi := R.hRB2Hi; have hLogGe2 := R.hLogGe2
  have hmGe1 := R.hmGe1; have hmLeN := R.hmLeN; have hmLo := R.hmLo; have hmHi := R.hmHi
  have hScaleLe4 := R.hScaleLe4; have hScaleRatio := R.hScaleRatio
  have hnSize := R.hnSize; have hStepLip := R.hStepLip
  have hQSlN := R.hQSlN; have hActN := R.hActN; have hTgtLt1 := R.hTgtLt1
  have hLineSum := R.hLineSum; have hGeomN := R.hGeomN; have hAreaN := R.hAreaN
  have hNonEmptyScale := R.hNonEmptyScale; have hTolCalN := R.hTolCalN
  have hGrazN := R.hGrazN; have hδYLeLog := R.hδYLeLog; have hPthinLe1 := R.hPthinLe1
  have hLogBig := R.hLogBig; have hPowMaster := R.hPowMaster; have hExpMaster := R.hExpMaster
  have hDirCap := R.hDirCap; have hBetaLoLe := R.hBetaLoLe; have hNLe2n := R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  intro j hj c hc
  have hR0 : ∀ d : PaperBand1DirIdx p.R0, 0 ≤ band1BlockTargetRate M_dir n j d.1 (c.band1Band d) := fun d => by
    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
    have := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n j) d.1 (c.band1Band d)
    have := betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
    positivity
  have hRLe : ∀ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d) ≤ certBand1RateConst / (n : ℝ) := fun d =>
    band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le d (c.band1Band d)
  have hRSum : (∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ R1_tot := by
    calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, (certBand1RateConst / (n : ℝ)) := Finset.sum_le_sum fun d _ => hRLe d
      _ = R1_tot := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold R1_tot charR1Tot; rw [K.hDrEq]; ring
  have hB0 : c_beta ≤ charBetaTot M_dir n j c := hBetaLoLe j hj.le c
  have hB1 : c_beta ≤ charBetaTot M_dir n (j + 1) c := hBetaLoLe (j + 1) (Nat.succ_le_of_lt hj) c
  have hCapPos : (0 : ℝ) < 0.45 * certEpsDir := by unfold certEpsDir; norm_num
  have hCapNext : ∀ d : PaperBand1DirIdx p.R0, band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir := fun d => by
    have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)
    have hMono : band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c.band1Band d) := by
      unfold band1CumLoadStep band1CumLoadStepGen
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
          fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
    rw [show (45 / 100 : ℝ) = (0.45 : ℝ) by norm_num] at hEnd
    exact le_trans hMono hEnd
  have hStepBound :
      let e1 : ℝ := 4 * (certMaxStageRate / (n : ℝ)) ^ 2 / (0.45 * certEpsDir)
      let stepB : ℝ := 2 * certMaxStageRate / (0.45 * certEpsDir * (n : ℝ)) + e1
      2 * D_r * (certBand1RateConst / (n : ℝ)) + D_r * e1 + (D_r * stepB) ^ 2 ≤ ε_v := by
    intro e1 stepB
    have hInvLe1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnPos]; exact hn1
    have hInvSqLe : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by nlinarith only [hInvLe1, div_nonneg zero_le_one hnPos.le]
    have he1Le : e1 ≤ (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) / (n : ℝ) := by
      have hEq1 : e1 = (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) * (1 / (n : ℝ)) ^ 2 := by dsimp only [e1]; ring
      have hM := mul_le_mul_of_nonneg_left hInvSqLe (show 0 ≤ 4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir) by positivity)
      linarith only [hEq1, hM, show (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) * (1 / (n : ℝ)) =
        (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) / (n : ℝ) by ring]
    have hStLe : stepB ≤ ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir)) * (1 / (n : ℝ)) := by
      dsimp only [stepB]
      linarith only [he1Le, show 2 * certMaxStageRate / (0.45 * certEpsDir * (n : ℝ)) + (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) / (n : ℝ) =
        ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir)) * (1 / (n : ℝ)) by ring]
    have hStSq : (D_r * stepB) ^ 2 ≤ (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2 / (n : ℝ) := by
      have hStNN : 0 ≤ stepB := by dsimp only [stepB, e1]; have := certMaxStageRate_pos.le; positivity
      have hSq := pow_le_pow_left₀ (mul_nonneg hDrNN hStNN) (mul_le_mul_of_nonneg_left hStLe hDrNN) 2
      have hM := mul_le_mul_of_nonneg_left hInvSqLe (sq_nonneg (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))))
      linarith only [hSq, hM,
        show (D_r * (((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir)) * (1 / (n : ℝ)))) ^ 2 =
          (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2 * (1 / (n : ℝ)) ^ 2 by ring,
        show (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2 * (1 / (n : ℝ)) =
          (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2 / (n : ℝ) by ring]
    have hDe1 := mul_le_mul_of_nonneg_left he1Le hDrNN
    unfold ε_v charEpsV; rw [K.hCv1Eq]
    linarith only [hDe1, hStSq,
      show (2 * D_r * certBand1RateConst + D_r * (4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) +
          (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2) / (n : ℝ) =
        2 * D_r * (certBand1RateConst / (n : ℝ)) + D_r * ((4 * certMaxStageRate ^ 2 / (0.45 * certEpsDir)) / (n : ℝ)) +
        (D_r * ((2 * certMaxStageRate + 4 * certMaxStageRate ^ 2) / (0.45 * certEpsDir))) ^ 2 / (n : ℝ) by ring]
  have hV : ∀ σ, |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ ε_v := fun σ => by
    have hS := abs_band1SigProbStep_sub_le hn c σ hCapPos certMaxStageRate_pos
      (div_nonneg certBand1RateConst_pos.le hnPos.le) hCapNext
      (fun d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d)) hRLe
    rw [← K.hDrEq] at hS; exact le_trans hS hStepBound
  have hB : |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ ε_β := by
    have hS := abs_charBetaTot_sub_le hn c hCapPos certMaxStageRate_pos
      (div_nonneg certBand1RateConst_pos.le hnPos.le) hCapNext
      (fun d => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 (c.band1Band d)) hRLe
    have hM := mul_le_mul_of_nonneg_left hStepBound h2DPos.le
    unfold ε_v charEpsV at hM; unfold ε_β charEpsBeta; rw [K.hCβ1Eq]
    rw [← K.h2DEq, ← K.hDrEq] at hS; dsimp only [twoPowD, D_r] at hM
    linarith only [hS, hM, show K.twoPowD * (K.C_v1 / (n : ℝ)) = K.twoPowD * K.C_v1 / (n : ℝ) by ring]
  exact ⟨⟨hB0, hB1⟩, hV, hB, ⟨hR0, hRSum⟩⟩


set_option maxHeartbeats 1200000 in
private theorem charEnergy_delAtJ
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let rStopEff := orFailureRule rStop ruleStateAborted
    ∀ (j : ℕ) (hj : j < N), ∀ ω, j < prefixStop rStopEff ω →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ v ∈ st.openSet,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
  intro p hn N RB2 spec rStopEff
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := R.hM; have hDiv80k := R.hDiv80k; have hD₀ := R.hD₀
  have hMSize := R.hMSize; have hCstk := R.hCstk
  have hCovCore := R.hCovCore; have hCovExt := R.hCovExt; have hCovQ := R.hCovQ
  have hCovQHat := R.hCovQHat; have hCovSHat := R.hCovSHat; have hCovChar := R.hCovChar
  have hStk := R.hStk; have hCovEmpty := R.hCovEmpty; have hStopEffLe := R.hStopEffLe
  have hRB2Pos := R.hRB2Pos; have hR0RB2 := R.hR0RB2; have hRB2LeN := R.hRB2LeN
  have hRB2Lo := R.hRB2Lo; have hRB2Hi := R.hRB2Hi; have hLogGe2 := R.hLogGe2
  have hmGe1 := R.hmGe1; have hmLeN := R.hmLeN; have hmLo := R.hmLo; have hmHi := R.hmHi
  have hScaleLe4 := R.hScaleLe4; have hScaleRatio := R.hScaleRatio
  have hnSize := R.hnSize; have hStepLip := R.hStepLip
  have hQSlN := R.hQSlN; have hActN := R.hActN; have hTgtLt1 := R.hTgtLt1
  have hLineSum := R.hLineSum; have hGeomN := R.hGeomN; have hAreaN := R.hAreaN
  have hNonEmptyScale := R.hNonEmptyScale; have hTolCalN := R.hTolCalN
  have hGrazN := R.hGrazN; have hδYLeLog := R.hδYLeLog; have hPthinLe1 := R.hPthinLe1
  have hLogBig := R.hLogBig; have hPowMaster := R.hPowMaster; have hExpMaster := R.hExpMaster
  have hDirCap := R.hDirCap; have hBetaLoLe := R.hBetaLoLe; have hNLe2n := R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  intro j hj ω hjStop st v hvO
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have hNotStopEff : ¬ rStopEff jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStopEff ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩
    dsimp only [rStopEff] at hLe hjStop; omega
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotStopEff (Or.inl h)
  have hNotCore := hCovCore jF (pathPrefix ω jF) hNotStop
  have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
  have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotCore (Or.inl h)
  have hNotHaz : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inl h)))
  have hNotGrz : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hNotSub : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
    fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hNotB2Line : ¬ ruleExtBand2LineBound spec p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
    not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 p.R0_pos hcCellPos hcCellPos
      hGrazN hGeomN
      (fun k hk c' hc' =>
        ⟨by
          unfold concreteQRef concreteQRefGen concreteQHatGen
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hActN k hk c' hc').1 (Real.exp_pos _).le,
         (hActN k hk c' hc').2.1⟩)
      hNotMacro hNotGrz hNotSub
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega : 1 < n) p.R0 M_dir RB2
    p.C0_pos huMaxPos p.eta1_pos jF hj (pathPrefix ω jF) hNotB2Line hNotHaz v
  dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
  have hB2NN : 0 ≤ band2DelProb spec j st v :=
    (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
  have hPSubLe : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
    concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
  have hLowEq : spec.hLowMax j = 20 * p.C0 * 165000 * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
    change concreteHLowMax p.C0 p.uMax p.eta1 n j = _; unfold concreteHLowMax; rw [certScheduleBaseActual_uMax]; ring
  have hLowPlusSub : spec.hLowMax j + spec.pSub j v ≤ egloRSPthinMax p.C0 p.eta1 n := by
    unfold egloRSPthinMax; rw [hLowEq]; linarith only [hPSubLe]
  have hB3Pt := hStk.hB3Pt j hj ω (lt_of_lt_of_le hjStop (hStopEffLe ω)) v hvO
  have hDerivLe := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v
  have hEClockLe : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
    (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
  have hB3ErrLe : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤
      Real.log (n : ℝ) / (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hEClockLe (by positivity)) hδYLeLog
  have hB3Le : band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have h1 := (abs_le.mp hB3Pt).2
    have h2 := mul_le_mul_of_nonneg_right hDerivLe (div_nonneg hLogPos.le hnPos.le)
    linarith only [h1, h2, hB3ErrLe]
  exact ⟨hB2Lt.le, by linarith only [hLowPlusSub, hPthinLe1, hB2NN], hB3Le⟩


set_option maxHeartbeats 1600000 in
private theorem charEnergy_scaleBounds
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let K := R.K
    (charQSlMin n = (n : ℝ) ^ (-((1 : ℝ) - (96 / 100 : ℝ) * certEps0))) ∧
    (((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ≤ charNBLo n) ∧
    (((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1 / 3)) ∧
    (charDeltaMax K n ≤ 1) ∧
    (0 ≤ charBmicro K n) ∧
    (0 ≤ charBmacro K n) ∧
    (charBmicro K n ≤ 2 * K.C_mic_1 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * charRF n) ∧
    (charBmacro K n ≤ K.C_mac_1 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2)) ∧
    (charCDet K n ≤ K.C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) ∧
    ((2 * K.C_y) * charS2RawCap K n ≤
      2 * K.C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4)) ∧
    (charMRawAbs K n ≤ ((160000 : ℝ) * K.twoPowD) * (n : ℝ) ^ 2) ∧
    (charPBadStep K n ≤ ((10594 : ℝ) * K.K_ref * K.twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) ∧
    (charRF n ≤ (n : ℝ) ^ 2) ∧
    ((n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ)) ∧
    (C_area / (n : ℝ) ≤ 1 / 2) ∧
    (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ C_area / (n : ℝ)) := by
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let N := Nat.floor (certMass * (n : ℝ))
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := R.hM; have hDiv80k := R.hDiv80k; have hD₀ := R.hD₀
  have hMSize := R.hMSize; have hCstk := R.hCstk
  have hCovCore := R.hCovCore; have hCovExt := R.hCovExt; have hCovQ := R.hCovQ
  have hCovQHat := R.hCovQHat; have hCovSHat := R.hCovSHat; have hCovChar := R.hCovChar
  have hStk := R.hStk; have hCovEmpty := R.hCovEmpty; have hStopEffLe := R.hStopEffLe
  have hRB2Pos := R.hRB2Pos; have hR0RB2 := R.hR0RB2; have hRB2LeN := R.hRB2LeN
  have hRB2Lo := R.hRB2Lo; have hRB2Hi := R.hRB2Hi; have hLogGe2 := R.hLogGe2
  have hmGe1 := R.hmGe1; have hmLeN := R.hmLeN; have hmLo := R.hmLo; have hmHi := R.hmHi
  have hScaleLe4 := R.hScaleLe4; have hScaleRatio := R.hScaleRatio
  have hnSize := R.hnSize; have hStepLip := R.hStepLip
  have hQSlN := R.hQSlN; have hActN := R.hActN; have hTgtLt1 := R.hTgtLt1
  have hLineSum := R.hLineSum; have hGeomN := R.hGeomN; have hAreaN := R.hAreaN
  have hNonEmptyScale := R.hNonEmptyScale; have hTolCalN := R.hTolCalN
  have hGrazN := R.hGrazN; have hδYLeLog := R.hδYLeLog; have hPthinLe1 := R.hPthinLe1
  have hLogBig := R.hLogBig; have hPowMaster := R.hPowMaster; have hExpMaster := R.hExpMaster
  have hDirCap := R.hDirCap; have hBetaLoLe := R.hBetaLoLe; have hNLe2n := R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq : qSl_min = (n : ℝ) ^ (-((1 : ℝ) - (96 / 100 : ℝ) * certEps0)) := by
    unfold qSl_min charQSlMin; rw [Real.rpow_def_of_pos hnPos]; ring_nf
  have hNBLoGe : ((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ≤ N_B_lo := by
    have hDivPos : 1 ≤ n / m := Nat.div_pos hmLeN hm
    have hNat : n ≤ 2 * (m * (n / m)) := by
      have := Nat.div_add_mod n m; have := Nat.mod_lt n hm; have := Nat.le_mul_of_pos_right m hDivPos; omega
    have hR : (n : ℝ) ≤ 2 * ((m : ℝ) * ((n / m : ℕ) : ℝ)) := by exact_mod_cast hNat
    have hM2 : (m : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := hmHi
    have h1 : (n : ℝ) / (4 * (n : ℝ) ^ (p.eta1 / 3)) ≤ ((n / m : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hR, hM2, Nat.cast_nonneg (α := ℝ) (n / m)]
    have hSq := pow_le_pow_left₀ (by positivity) h1 2
    have hPow2 : ((n : ℝ) ^ (p.eta1 / 3)) ^ 2 = (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
    have hLHS : ((n : ℝ) / (4 * (n : ℝ) ^ (p.eta1 / 3))) ^ 2 = ((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) := by
      rw [div_pow, mul_pow, hPow2]; norm_num
    unfold N_B_lo charNBLo; push_cast; linarith only [hSq, hLHS]
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1 / 3) := by
    have hDivPos : 1 ≤ n / m := Nat.div_pos hmLeN hm
    have hNat : (n / m + 1) * m ≤ 2 * n := by
      have h1 := Nat.div_mul_le_self n m; have h2 := Nat.le_mul_of_pos_left m hDivPos; linarith only [h1, h2]
    have hR : ((n / m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNat
    have h1 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hm)]; exact hR
    have h2 : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3) := div_le_div_of_nonneg_left hnPos.le (Real.rpow_pos_of_pos hnPos _) hmLo
    have h3 : (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3) = (n : ℝ) ^ (1 - p.eta1 / 3) := by
      rw [Real.rpow_sub hnPos, Real.rpow_one]
    linarith only [h1, h2, h3]
  have hΔLe1 : Δ_max ≤ 1 := by
    have h1 : 10 * C_step_rate * (Real.log (n : ℝ)) ≤ (n : ℝ) ^ δ_min :=
      le_trans (mul_le_mul (by linarith only [hCm4] : 10 * C_step_rate ≤ C_m_big)
        (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)) hPowMaster
    have h2 : (n : ℝ) ^ δ_min ≤ (n : ℝ) := by
      have hδLt1 : δ_min ≤ 1 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hδLt1
    unfold Δ_max charDeltaMax; rw [← mul_div_assoc, div_le_one hnPos]; linarith only [h1, h2, hLogPos, hStepRateNN]
  let B_gMic : ℝ := ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
  let a_vMic : ℝ := 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2 * R_F
  let a_tMic : ℝ := 2 * (2 * egloScaleB n m * C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * R_F
  let B_gMac : ℝ := 1 + 12 * (n : ℝ) * (RB2 : ℝ) +
    (320000 * 24 + K_ref * twoPowD * ε_stk_n) * ((n : ℝ) * Real.log (n : ℝ))
  let a_vMac : ℝ := 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2 * R_F
  let a_tMac : ℝ := 2 * (2 * ((n : ℝ) ^ 2) * C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * R_F
  have hBmicroNN : 0 ≤ B_micro := by
    unfold B_micro charBmicro charRF; have := certBand1RateConst_pos.le; have := (egloScaleB_pos n m).le; positivity
  have hBmacroNN : 0 ≤ B_macro := by
    unfold B_macro charBmacro charEpsStkN charRF; have := certBand1RateConst_pos.le; positivity
  have hBmicroLe : B_micro ≤ 2 * C_mic_1 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
    have hPow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) :=
      Real.one_le_rpow hn1 (by unfold certEps0; positivity)
    have hRF1 : (1 : ℝ) ≤ R_F := by linarith only [hRFGe4]
    have hLogLeRF : Real.log (n : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
    have hScaleM : egloScaleB n m ≤ 4 * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) := by
      unfold egloScaleB; rw [Nat.cast_pow]
      have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM1Le 2
      have hPow : ((n : ℝ) ^ (1 - p.eta1 / 3)) ^ 2 = (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, hPow] at hSq; linarith only [hSq]
    have hScaleDiv : egloScaleB n m * (Real.log (n : ℝ) / (n : ℝ)) ≤
        4 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
      have hExp : (2 - (2 / 3 : ℝ) * p.eta1) - 1 ≤ 1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0 := by
        unfold certEps0; linarith only [hEtaPos]
      have h1 : egloScaleB n m / (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) := by
        calc egloScaleB n m / (n : ℝ) ≤ 4 * (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1) / (n : ℝ) :=
              div_le_div_of_nonneg_right hScaleM hnPos.le
          _ = 4 * (n : ℝ) ^ ((2 - (2 / 3 : ℝ) * p.eta1) - 1) := by
              rw [mul_div_assoc, Real.rpow_sub hnPos ((2 : ℝ) - (2 / 3 : ℝ) * p.eta1) 1, Real.rpow_one]
          _ ≤ 4 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (by norm_num)
      have h2 := mul_le_mul h1 hLogLeRF hLogPos.le (by positivity)
      linarith only [h2, show egloScaleB n m / (n : ℝ) * Real.log (n : ℝ) = egloScaleB n m * (Real.log (n : ℝ) / (n : ℝ)) by ring]
    have hBaseGe1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) :=
      Real.one_le_rpow hn1 (by unfold certEps0; linarith only [hEtaSmall])
    have hNM1' : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) :=
      le_trans hNM1Le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; linarith only [])) (by norm_num))
    have hBgLe : B_gMic ≤ 6 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
      have h1 : B_gMic ≤ (2 * (n : ℝ) ^ (1 - p.eta1 / 3)) * (3 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) :=
        mul_le_mul hNM1Le (by linarith only [hPow1]) (by positivity) (by positivity)
      have hP : (n : ℝ) ^ (1 - p.eta1 / 3) * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) =
          (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) := (Real.rpow_add hnPos _ _).symm
      have hEq : (2 * (n : ℝ) ^ (1 - p.eta1 / 3)) * (3 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) =
          6 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) := by rw [← hP]; ring
      nlinarith only [h1, hEq, hRF1, Real.rpow_nonneg hnPos.le (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0)]
    have hAvLe : ((n / m + 1 : ℕ) : ℝ) * a_vMic ≤
        2 * (2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2) *
          (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
      have hA : a_vMic ≤ (2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2) * R_F := by
        have hTerm0 : 0 ≤ 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
        dsimp only [a_vMic]; nlinarith only [hRF1, hTerm0]
      have hM := mul_le_mul hNM1' hA (by dsimp only [a_vMic]; have := certBand1RateConst_pos.le; positivity) (by positivity)
      linarith only [hM]
    have hAtLe : a_tMic ≤ (16 * C_step_rate + 2) * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
      dsimp only [a_tMic]
      have h1 := mul_le_mul_of_nonneg_left hScaleDiv (show 0 ≤ 4 * C_step_rate by positivity)
      have h2 : 2 * R_F ≤ 2 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by nlinarith only [hBaseGe1, hRFPos]
      linarith only [h1, h2]
    have hDrLe : D_r * ((n / m + 1 : ℕ) : ℝ) ≤ 2 * D_r * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F := by
      have h1 := mul_le_mul_of_nonneg_left hNM1' hDrNN
      have h2 := mul_le_mul_of_nonneg_left hRF1 (show 0 ≤ 2 * D_r * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) by positivity)
      linarith only [h1, h2]
    change B_gMic + D_r * ((n / m + 1 : ℕ) : ℝ) + ((n / m + 1 : ℕ) : ℝ) * a_vMic + a_tMic ≤
      2 * C_mic_1 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F
    dsimp only [C_mic_1]; rw [K.hCmic1Eq]; linarith only [hBgLe, hDrLe, hAvLe, hAtLe,
      show 0 ≤ (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F by positivity]
  have hBmacroLe : B_macro ≤ C_mac_1 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hLogPow1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 2) := one_le_pow₀ hLogGe1
    have hLogPow2 : R_F ≤ (Real.log (n : ℝ)) ^ (A_stk + 2) := by unfold R_F charRF; exact pow_le_pow_right₀ hLogGe1 (by omega)
    have hLogPow1' : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hLogGe1 (show 1 ≤ A_stk + 2 by omega)
    have hLogPowA : (Real.log (n : ℝ)) ^ A_stk * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hLogGe1 (by omega)
    have hNPow : (n : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ (1 + p.eta1) := by
      calc (n : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ p.eta1 := mul_le_mul_of_nonneg_left hRB2Hi hnPos.le
        _ = (n : ℝ) ^ (1 + p.eta1) := by rw [Real.rpow_add hnPos, Real.rpow_one]
    have hNLePow : (n : ℝ) ≤ (n : ℝ) ^ (1 + p.eta1) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + p.eta1 by linarith only [hEtaPos])
    have h1LePow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + p.eta1) := Real.one_le_rpow hn1 (by linarith only [hEtaPos])
    have hNegLe1 : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn1 (show -(p.eta1 / 8) ≤ 0 by linarith only [hEtaPos])
    have hEstkLe : ε_stk_n * ((n : ℝ) * Real.log (n : ℝ)) ≤ C_stk * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      unfold ε_stk_n charEpsStkN
      have h1 : C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ C_stk * (Real.log (n : ℝ)) ^ A_stk := by
        have := mul_le_mul_of_nonneg_left hNegLe1 (show 0 ≤ C_stk * (Real.log (n : ℝ)) ^ A_stk by positivity); linarith only [this]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hnPos.le hLogPos.le)
      have h3 := mul_le_mul hNLePow hLogPowA (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 hCstk
      linarith only [h2, h4]
    have hPowNN : 0 ≤ (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by positivity
    have hBgLe : B_gMac ≤ (1 + 12 + 320000 * 24 + K_ref * twoPowD * C_stk) * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      dsimp only [B_gMac]
      have hA : (1 : ℝ) ≤ 1 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by nlinarith only [h1LePow, hLogPow1]
      have hB : 12 * (n : ℝ) * (RB2 : ℝ) ≤ 12 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
        have := mul_le_mul hNPow hLogPow1 zero_le_one (by positivity); linarith only [this]
      have hC : (320000 * 24 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ (320000 * 24 : ℝ) * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
        have := mul_le_mul hNLePow hLogPow1' hLogPos.le (by positivity); nlinarith only [this]
      have hD := mul_le_mul_of_nonneg_left hEstkLe (show 0 ≤ K_ref * twoPowD by positivity)
      linarith only [hA, hB, hC, hD]
    have hAtLe : a_tMac ≤ (4 * C_step_rate + 2) * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      dsimp only [a_tMac]
      have hSimp : 2 * (2 * ((n : ℝ) ^ 2) * C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) = 4 * C_step_rate * ((n : ℝ) * Real.log (n : ℝ)) := by
        field_simp [hnPos.ne'] <;> ring
      rw [hSimp]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hNLePow hLogPow1' hLogPos.le (by positivity)) (show 0 ≤ 4 * C_step_rate by positivity)
      have h2 := mul_le_mul h1LePow hLogPow2 (by positivity) (by positivity)
      linarith only [h1, h2]
    have hAvLe : (n : ℝ) * a_vMac ≤ (2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2) * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      have hA : a_vMac ≤ (2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
        have hTerm0 : 0 ≤ 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
        dsimp only [a_vMac]; nlinarith only [hLogPow1, hLogPow2, hTerm0]
      have hM := mul_le_mul hNLePow hA (by dsimp only [a_vMac]; have := certBand1RateConst_pos.le; positivity) (by positivity)
      linarith only [hM]
    have hDrLe : D_r * (n : ℝ) ≤ D_r * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2) := by
      have hM := mul_le_mul hNLePow hLogPow1 zero_le_one (by positivity)
      have := mul_le_mul_of_nonneg_left hM hDrNN
      linarith only [this]
    change B_gMac + D_r * (n : ℝ) + (n : ℝ) * a_vMac + a_tMac ≤
      C_mac_1 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2)
    dsimp only [C_mac_1]; rw [K.hCmac1Eq]
    nlinarith only [hBgLe, hDrLe, hAvLe, hAtLe, hPowNN, hStepRateNN, (show 0 ≤ K_ref * twoPowD by positivity)]
  have hCdetLe : C_det ≤ C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
    have h1LeLog : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe2]
    have hInvLe : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right h1LeLog hnPos.le
    have hInvSq : (1 / (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hInvLe 2
    unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; dsimp only [C_det_1]; rw [K.hCdet1Eq]
    have hA : 4 * C_y * (2 * (C_step_rate * (Real.log (n : ℝ) / (n : ℝ)))) ^ 2 =
        (4 * C_y * (4 * C_step_rate ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
    have hB : 10 * (C_β1 / (n : ℝ) / c_beta) ^ 2 ≤
        (10 * (C_β1 / c_beta) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      have hEq : 10 * (C_β1 / (n : ℝ) / c_beta) ^ 2 =
          (10 * (C_β1 / c_beta) ^ 2) * (1 / (n : ℝ)) ^ 2 := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hInvSq (by positivity)
    have hC : 4 * twoPowD * (C_v1 / (n : ℝ)) ^ 2 ≤
        (4 * twoPowD * C_v1 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
      have hEq : 4 * twoPowD * (C_v1 / (n : ℝ)) ^ 2 =
          (4 * twoPowD * C_v1 ^ 2) * (1 / (n : ℝ)) ^ 2 := by ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hInvSq (by positivity)
    linarith only [hA, hB, hC]
  have hS2RawCapLe : (2 * C_y) * S2_raw_cap ≤
      2 * C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4) := by
    have hDenGe : ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0)) / 16 ≤
        ((n : ℝ) ^ 2) * N_B_lo * qSl_min ^ 2 := by
      have hQ2 : qSl_min ^ 2 = (n : ℝ) ^ (-2 + (192 / 100 : ℝ) * certEps0) := by
        rw [hqSlMinEq, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      have h1 : ((n : ℝ) ^ 2) * (((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1))) * qSl_min ^ 2 ≤
          ((n : ℝ) ^ 2) * N_B_lo * qSl_min ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNBLoGe (sq_nonneg _)) (sq_nonneg _)
      have hEq : ((n : ℝ) ^ 2) * (((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1))) * qSl_min ^ 2 =
          ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0)) / 16 := by
        have hN4 : ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2) = (n : ℝ) ^ (4 : ℝ) := by
          rw [← pow_add, show (2 + 2 : ℕ) = 4 by rfl, ← Real.rpow_natCast (n : ℝ) 4]; norm_num
        have hP : (n : ℝ) ^ (4 : ℝ) / (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (-2 + (192 / 100 : ℝ) * certEps0) =
            (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0) := by
          rw [← Real.rpow_sub hnPos, ← Real.rpow_add hnPos]; congr 1; ring
        have hNe16 : (16 : ℝ) ≠ 0 := by norm_num
        have hNeP : (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) ≠ 0 := (Real.rpow_pos_of_pos hnPos _).ne'
        rw [hQ2, ← hP, ← hN4]; field_simp [hNe16, hNeP] <;> ring
      linarith only [h1, hEq]
    have hProdBM : B_micro * B_macro ≤
        (2 * C_mic_1 * C_mac_1) * (n : ℝ) ^ (2 + (2 / 3 : ℝ) * p.eta1 + (14 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4) := by
      have hM := mul_le_mul hBmicroLe hBmacroLe hBmacroNN (by positivity)
      have hPow : (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ (1 + p.eta1) =
          (n : ℝ) ^ (2 + (2 / 3 : ℝ) * p.eta1 + (14 / 1000 : ℝ) * certEps0) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      have hLog : R_F * (Real.log (n : ℝ)) ^ (A_stk + 2) = (Real.log (n : ℝ)) ^ (A_stk + 4) := by
        unfold R_F charRF; rw [← pow_add]; congr 1; omega
      have hEq : (2 * C_mic_1 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F) *
          (C_mac_1 * (n : ℝ) ^ (1 + p.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2)) =
          (2 * C_mic_1 * C_mac_1) * ((n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ (1 + p.eta1)) *
          (R_F * (Real.log (n : ℝ)) ^ (A_stk + 2)) := by ring
      rw [hPow, hLog] at hEq
      linarith only [hM, hEq]
    have hDiv := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hProdBM (show 0 ≤ (2 * C_y) * (160000 : ℝ) * K_ref * twoPowD by positivity))
      (by positivity : 0 < ((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0)) / 16) hDenGe
    have hEqL : (2 * C_y) * S2_raw_cap =
        ((2 * C_y) * (160000 : ℝ) * K_ref * twoPowD * (B_micro * B_macro)) / (((n : ℝ) ^ 2) * N_B_lo * qSl_min ^ 2) := by
      unfold S2_raw_cap charS2RawCap; ring
    have hEqR : ((2 * C_y) * (160000 : ℝ) * K_ref * twoPowD *
          ((2 * C_mic_1 * C_mac_1) * (n : ℝ) ^ (2 + (2 / 3 : ℝ) * p.eta1 + (14 / 1000 : ℝ) * certEps0) *
            (Real.log (n : ℝ)) ^ (A_stk + 4))) /
        (((n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0)) / 16) =
        2 * C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4) := by
      have hSub : (n : ℝ) ^ (2 + (2 / 3 : ℝ) * p.eta1 + (14 / 1000 : ℝ) * certEps0) /
          (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0) =
          (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) := by
        rw [← Real.rpow_sub hnPos]; congr 1; ring
      have hNeDen : (n : ℝ) ^ (2 - (2 / 3 : ℝ) * p.eta1 + (192 / 100 : ℝ) * certEps0) ≠ 0 :=
        (Real.rpow_pos_of_pos hnPos _).ne'
      dsimp only [C_s2_cap]; rw [← hSub, K.hCs2CapEq]; field_simp [hNeDen] <;> ring
    rw [hEqL]; linarith only [hDiv, hEqR]
  have hMrawPoly : M_raw_abs ≤ ((160000 : ℝ) * twoPowD) * (n : ℝ) ^ 2 := by
    have hQGe : 1 / (n : ℝ) ≤ qSl_min := by
      rw [hqSlMinEq, one_div, ← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    have hQ2Ge : 1 / (n : ℝ) ^ 2 ≤ qSl_min ^ 2 := by
      have hSq := pow_le_pow_left₀ (by positivity) hQGe 2; rwa [one_div_pow] at hSq
    unfold M_raw_abs charMRawAbs
    have hDiv := div_le_div_of_nonneg_left (show 0 ≤ (160000 : ℝ) * twoPowD by positivity) (by positivity) hQ2Ge
    rwa [div_div_eq_mul_div, div_one] at hDiv
  have hPbadPoly : p_bad_step ≤ ((10594 : ℝ) * K_ref * twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
    have hm2 : (m : ℝ) ^ 2 + 1 ≤ 10 * (n : ℝ) := by
      have h1 : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall])
      have hSq := pow_le_pow_left₀ (Nat.cast_nonneg m) (le_trans hmHi (mul_le_mul_of_nonneg_left h1 (by norm_num))) 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by push_cast; norm_num, Real.rpow_one] at hSq
      linarith only [hSq, hn1]
    unfold p_bad_step charPBadStep charRF; rw [one_mul]
    have hM := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ (10594 : ℝ) * K_ref * twoPowD by positivity)
    have hM2 := mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) by positivity)
    linarith only [hM2]
  have hLogLeN : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hnPos]
  have hRFLeN2 : R_F ≤ (n : ℝ) ^ 2 := by unfold R_F charRF; exact pow_le_pow_left₀ hLogPos.le hLogLeN 2
  have hRB2Ratio : (n : ℝ) / (RB2 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
    have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
    have h1 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1) := by
      have hEq : 2 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) / ((n : ℝ) ^ p.eta1 / 2) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hnPos _).ne']
      rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Lo
    have h2 : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
      have hNat : n ≤ (n / m + 1) * m := by have h1 := Nat.div_add_mod n m; have h2 := Nat.mod_lt n hm; nlinarith only [h1, h2]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]; exact_mod_cast hNat
    have h3 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3) ≤ (n : ℝ) / (m : ℝ) := by
      have hEq : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3) = (n : ℝ) / (2 * (n : ℝ) ^ (p.eta1 / 3)) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hnPos _).ne']
      rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (Nat.cast_pos.mpr hm) hmHi
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have hExp : δ_min ≤ (2 / 3 : ℝ) * p.eta1 := le_trans hδMinLe1 (by linarith only [hEtaPos])
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := one_le_pow₀ (by linarith only [hLogGe2])
      have h4C : (4 : ℝ) ≤ C_m_big := by linarith only [hCm2, hCbdyTotNN]
      calc (4 : ℝ) ≤ C_m_big * 1 := by linarith only [h4C]
        _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hStep : 2 * (n : ℝ) ^ (1 - p.eta1) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1 / 3) := by
      have hM := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1) by positivity)
      have hPow : (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) ^ (1 - p.eta1 / 3) := by
        rw [← Real.rpow_add hnPos]; congr 1; ring
      linarith only [hM, hPow, show (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - p.eta1)) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (1 - p.eta1)) by ring]
    exact le_trans h1 (le_trans hStep (le_trans h3 h2))
  have hCareaDivHalf : C_area / (n : ℝ) ≤ 1 / 2 := by
    let pt0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    have hc0 := paperRefinedCellOfPt_mem_finset hn p.R0 M_dir pt0
    have hMem0 : pt0 ∈ paperRefinedCellPts hn p.R0 M_dir (paperRefinedCellOfPt hn p.R0 M_dir pt0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ pt0, rfl⟩
    exact (hAreaN _ hc0 (Finset.card_pos.mpr ⟨pt0, hMem0⟩).ne').2.2
  have hAreaHalf : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ C_area / (n : ℝ) :=
    fun c hc hNe => ⟨(hAreaN c hc hNe).1, (hAreaN c hc hNe).2.1⟩
  exact ⟨hqSlMinEq, hNBLoGe, hNM1Le, hΔLe1, hBmicroNN, hBmacroNN, hBmicroLe, hBmacroLe,
    hCdetLe, hS2RawCapLe, hMrawPoly, hPbadPoly, hRFLeN2, hRB2Ratio, hCareaDivHalf, hAreaHalf⟩


/-- Full unpacked run context for a single fixed `n ≥ N_ch`, bundling `CharEnergyRaw` with all
    deterministic prelim and polynomial scale bounds. -/
private structure CharEnergyRun
    (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams)
    (C_stk : ℝ) (A_stk n : ℕ) (hn3 : 3 ≤ n) (c_cell C_area : ℝ)
    (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))) where
  R : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop
  hqSlMinEq : charQSlMin n = (n : ℝ) ^ (-((1 : ℝ) - (96 / 100 : ℝ) * certEps0))
  hNBLoGe : ((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * certScheduleBaseActual.eta1)) ≤ charNBLo n
  hNM1Le : ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3)
  hΔLe1 : charDeltaMax R.K n ≤ 1
  hBmicroNN : 0 ≤ charBmicro R.K n
  hBmacroNN : 0 ≤ charBmacro R.K n
  hBmicroLe : charBmicro R.K n ≤
      2 * R.K.C_mic_1 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * charRF n
  hBmacroLe : charBmacro R.K n ≤
      R.K.C_mac_1 * (n : ℝ) ^ (1 + certScheduleBaseActual.eta1) * (Real.log (n : ℝ)) ^ (A_stk + 2)
  hCdetLe : charCDet R.K n ≤ R.K.C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2
  hS2RawCapLe : (2 * R.K.C_y) * charS2RawCap R.K n ≤
      2 * R.K.C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * certScheduleBaseActual.eta1 - (1906 / 1000 : ℝ) * certEps0) *
        (Real.log (n : ℝ)) ^ (A_stk + 4)
  hMrawPoly : charMRawAbs R.K n ≤ ((160000 : ℝ) * R.K.twoPowD) * (n : ℝ) ^ 2
  hPbadPoly : charPBadStep R.K n ≤
      ((10594 : ℝ) * R.K.K_ref * R.K.twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))
  hRFLeN2 : charRF n ≤ (n : ℝ) ^ 2
  hRB2Ratio : (n : ℝ) / (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1) : ℝ) ≤
      ((n / egloMicroGridM certScheduleBaseActual n + 1 : ℕ) : ℝ)
  hCareaDivHalf : C_area / (n : ℝ) ≤ 1 / 2
  hAreaHalf : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ C_area / (n : ℝ)
  hGoodAtJ : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let hm : 0 < egloMicroGridM p n := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      let st := ω jF
      ω 0 = initFullState n (PaperBand1LineIdx n p.R0) ∧
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ idx : CharEnergyIdx D₀, (certStageOfStep n j).1 ≤ idx.2.2.1 →
        charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st idx ≤ 2 * charEnergyPhiSq M_dir D₀ q n idx j) ∧
      (∀ c ∈ paperRefinedCellFinset p.R0 M_dir, ∀ s' : Fin 10594, (certStageOfStep n (j + 1)).1 ≤ s'.1 →
        0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
        ((paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
          paperRefinedCellIsLive p.R0 c ∧ j + 1 ≤ paperRefinedCellExitTick n p.R0 c) ∧
        charQSlMin n ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c ∧
        ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
          2 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c)
  hQStepAll : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
      q0 / q1 ≤ 3 ∧ |q0 / q1 - 1| ≤ 2 * charDeltaMax R.K n ∧
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c -
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c) *
      Real.log (n : ℝ) ≤ charDeltaMax R.K n
  hBand1Step : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      let p := certScheduleBaseActual
      (R.K.c_beta ≤ charBetaTot M_dir n j c ∧ R.K.c_beta ≤ charBetaTot M_dir n (j + 1) c) ∧
      (∀ σ : Band1StateSig p.R0, |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ charEpsV R.K n) ∧
      |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ charEpsBeta R.K n ∧
      ((∀ d : PaperBand1DirIdx p.R0, 0 ≤ band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ∧
       (∑ d : PaperBand1DirIdx p.R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ charR1Tot R.K n)
  hDelAtJ : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ v ∈ st.openSet,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))


set_option maxHeartbeats 1600000 in
private theorem charEnergy_condBad_le
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    ∀ j < N, ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
        (fun ω' => if charBadEv E.R.K hn3 j ω' then (1 : ℝ) else 0) ω ≤ charPBadStep E.R.K n := by
  intro p hn N RB2 spec μ
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  let B_gMic : ℝ := ((n / m + 1 : ℕ) : ℝ) * (2 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
  let a_vMic : ℝ := 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2 * R_F
  let a_tMic : ℝ := 2 * (2 * egloScaleB n m * C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * R_F
  let B_gMac : ℝ := 1 + 12 * (n : ℝ) * (RB2 : ℝ) +
    (320000 * 24 + K_ref * twoPowD * ε_stk_n) * ((n : ℝ) * Real.log (n : ℝ))
  let a_vMac : ℝ := 2 * D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst + 2 * R_F
  let a_tMac : ℝ := 2 * (2 * ((n : ℝ) ^ 2) * C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) + 2 * R_F
  intro j hj ω hjStop
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]; exact hPbadNN
  have ⟨_, hNotAb, hNonempty, _, _, hLiveCell⟩ := hGoodAtJ j hj ω hjStop
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hExPos : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
    by_contra hNo; push Not at hNo; apply hFib; unfold FinProbSpace.fiberProb
    refine Finset.sum_eq_zero fun ω₀ _ => ?_
    split_ifs with hH
    · exact le_antisymm (hNo ω₀ hH) (μ.prob_nonneg ω₀)
    · rfl
  rcases hExPos with ⟨ω₀, hH0, hP0⟩
  have hEqJ0 : ω₀ jF = ω jF := agree_of_pathFiltration_eq hj.le hH0 jF le_rfl
  have hInvSt : StateInvariant j (ω jF).toProcessState :=
    hEqJ0 ▸ (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω₀ hP0).2.2 j hj.le
  have hDisj : Disjoint (ω jF).openSet (ω jF).placed := hInvSt.2.1
  have hNotStopEff : ¬ rStopEff jF (pathPrefix ω jF) := fun hF => by
    have hLe : prefixStop rStopEff ω ≤ j := (firstFailure_le_iff _ jF).mpr ⟨jF, le_rfl, hF⟩
    dsimp only [rStopEff] at hLe hjStop; omega
  have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotStopEff (Or.inl h)
  have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
  have hNotJump : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) := fun hJ =>
    hNotExt (Or.inr (Or.inr (Or.inr (Or.inl hJ))))
  have hPtJ : pathPrefix ω jF (Fin.last j) = ω jF := by unfold pathPrefix; congr 1
  -- Union bound over `s' : Fin 10594` with `(certStageOfStep n (j + 1)).1 ≤ s'.1`!
  have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      (if badEv j ω' then (1 : ℝ) else 0) ≤
      ∑ s' : Fin 10594, if (certStageOfStep n (j + 1)).1 ≤ s'.1 then
        if charEnergyStepBad hn p.R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0
      else 0 := by
    intro ω' _ _
    let fS : Fin 10594 → ℝ := fun s' =>
      if (certStageOfStep n (j + 1)).1 ≤ s'.1 then
        if charEnergyStepBad hn p.R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0
      else 0
    change (if badEv j ω' then (1 : ℝ) else 0) ≤ ∑ s' : Fin 10594, fS s'
    by_cases hB : badEv j ω'
    · rw [if_pos hB]; unfold badEv charBadEv at hB; rw [dif_pos hj] at hB
      rcases hB with ⟨s₀, hs0, hBad0⟩
      have hEq1 : fS s₀ = 1 := by dsimp only [fS]; rw [if_pos hs0, if_pos hBad0]
      have hLe : fS s₀ ≤ ∑ s' : Fin 10594, fS s' :=
        Finset.single_le_sum (fun _ _ => by dsimp only [fS]; split_ifs <;> norm_num) (Finset.mem_univ s₀)
      linarith only [hEq1, hLe]
    · rw [if_neg hB]; exact Finset.sum_nonneg fun _ _ => by dsimp only [fS]; split_ifs <;> norm_num
  have hCE1 : μ.condExp ℱ j (fun ω' => if badEv j ω' then (1 : ℝ) else 0) ω ≤
      ∑ s' : Fin 10594, if (certStageOfStep n (j + 1)).1 ≤ s'.1 then
        μ.condExp ℱ j (fun ω' => if charEnergyStepBad hn p.R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω
      else 0 := by
    have hM : μ.condExp ℱ j (fun ω' => if badEv j ω' then (1 : ℝ) else 0) ω ≤
        μ.condExp ℱ j (fun ω' => ∑ s' : Fin 10594, if (certStageOfStep n (j + 1)).1 ≤ s'.1 then
          if charEnergyStepBad hn p.R0 M_dir hm s' B_micro B_macro
            (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0
        else 0) ω := by
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · unfold FinProbSpace.condExp; rw [if_pos hFib, if_pos hFib]
      · unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_)
          (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
        split_ifs with hH
        · by_cases hP : 0 < μ.prob ω'
          · exact mul_le_mul_of_nonneg_left (hPt ω' hH hP) hP.le
          · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω'); simp [h0]
        · exact le_rfl
    have hSumCE : ∀ (S : Finset (Fin 10594)) (F : Fin 10594 → _ → ℝ),
        μ.condExp ℱ j (fun ω' => ∑ s' ∈ S, F s' ω') ω = ∑ s' ∈ S, μ.condExp ℱ j (F s') ω := by
      intro S F; induction S using Finset.induction_on with
      | empty => unfold FinProbSpace.condExp; simp
      | insert a s ha ih =>
        have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') = fun ω' => F a ω' + ∑ b ∈ s, F b ω' := funext fun _ => Finset.sum_insert ha
        rw [hEq, μ.condExp_add ℱ j, ih, Finset.sum_insert ha]
    rw [hSumCE] at hM
    refine le_trans hM (le_of_eq (Finset.sum_congr rfl fun s' _ => ?_))
    by_cases hs' : (certStageOfStep n (j + 1)).1 ≤ s'.1
    · simp only [hs', ↓reduceIte]
    · simp only [hs', ↓reduceIte]; unfold FinProbSpace.condExp; split_ifs <;> simp
  have hPerS' : ∀ s' : Fin 10594, (certStageOfStep n (j + 1)).1 ≤ s'.1 →
      μ.condExp ℱ j (fun ω' => if charEnergyStepBad hn p.R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω ≤
      K_ref * twoPowD * (((m : ℝ) ^ 2 + 1) * (2 * Real.exp (-R_F))) := by
    intro s' hs'
    have hCh := charEnergyStepBad_condProb_le hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 hj s' ω
      (B_micro := B_micro) (B_macro := B_macro) (B_gMic := B_gMic) (B_gMac := B_gMac)
      (a_vMic := a_vMic) (a_tMic := a_tMic) (a_vMac := a_vMac) (a_tMac := a_tMac)
      (θ_vMic := Real.log 2) (θ_tMic := Real.log 2) (θ_vMac := Real.log 2) (θ_tMac := Real.log 2)
      (p_mic := 2 * Real.exp (-R_F)) (p_mac := 2 * Real.exp (-R_F))
      (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
      (by positivity) (by positivity) hNotAb hNonempty
      (fun c hc huPos ij _ => by
        let A := microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩
        refine ⟨fun c' _ w hw => ?_, ?_, ?_⟩
        · have hG := card_microCell_geomBlocked_le_of_not_coneJump (M_dir := M_dir) hn hm hNotJump ⟨c, ij.1, ij.2⟩ (by rw [hPtJ]; exact (Finset.mem_inter.mp hw).1)
          rwa [hPtJ] at hG
        · have hMaxL : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
            have hNat : maxBand1LineInterCard (R0 := p.R0) A ≤ n / m + 1 :=
              maxBand1LineInterCard_microSubCell_le hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩
            exact_mod_cast hNat
          have h1 := mul_le_mul_of_nonneg_left hMaxL hDrNN
          have h2 := mul_le_mul_of_nonneg_right hMaxL (show 0 ≤ a_vMic by dsimp only [a_vMic]; have := certBand1RateConst_pos.le; positivity)
          change B_gMic + (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ) +
            (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * a_vMic + a_tMic ≤
            B_gMic + D_r * ((n / m + 1 : ℕ) : ℝ) + ((n / m + 1 : ℕ) : ℝ) * a_vMic + a_tMic
          rw [← K.hDrEq]; linarith only [h1, h2]
        · -- Chernoff at `θ = ln 2`: `exp θ - 1 = 1`, `μ_v ≤ D_r * certBand1RateConst`, `μ_t ≤ 2 * egloScaleB * C_step_rate * (ln n / n)`!
          have hLog2GeHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
          have hExp2 : Real.exp (Real.log 2) - 1 = 1 := by rw [Real.exp_log (by norm_num)]; ring
          have hVirtSum : (∑ l ∈ band1LinesMeeting (R0 := p.R0) A, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l) ≤
              D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by
            have h1 : ∀ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l ≤ certBand1RateConst / (n : ℝ) := fun l =>
              le_trans (pVirtOfState_le_targetRate spec j _ l (band1BlockTargetRate_nonneg M_dir n j l.dir _))
                (concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l)
            have hCard : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) ≤ D_r * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ)) := by
              have hSub := le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ (band1LinesMeeting (R0 := p.R0) A)))) (card_paperBand1LineIdx_le n p.R0)
              have hLin : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ (4 * (p.R0 : ℝ) + 1) * (n : ℝ) := by linarith only [hn1]
              dsimp only [D_r]; rw [K.hDrEq]; exact le_trans hSub (mul_le_mul_of_nonneg_left hLin (Nat.cast_nonneg _))
            calc _ ≤ ∑ _l ∈ band1LinesMeeting (R0 := p.R0) A, (certBand1RateConst / (n : ℝ)) := Finset.sum_le_sum fun l _ => h1 l
              _ = ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (D_r * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ))) * (certBand1RateConst / (n : ℝ)) := mul_le_mul_of_nonneg_right hCard (by have := certBand1RateConst_pos.le; positivity)
              _ = D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by field_simp [hnPos.ne']
          have hThinSum : (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A, pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) ≤
              2 * egloScaleB n m * C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hEachT : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
                pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤ C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := fun v _ => by
              have h1 := pThinOfState_le_hLow_add_pSub spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v
                (by change 0 ≤ (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ); positivity)
                (concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j v)
              have h2 : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
              have hHLow : spec.hLowMax j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
                change (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) = _; ring
              dsimp only [C_step_rate]; rw [K.hCstepRateEq]
              have hD0 : 0 ≤ D_r * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
              have hA0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
              nlinarith only [h1, h2, hHLow, hD0, hA0, div_nonneg hLogPos.le hnPos.le]
            have hCardA : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) ≤ 2 * egloScaleB n m := by
              have h1 : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) ≤ (A.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
              linarith only [h1, microSubCellPts_card_le_egloScaleB hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩, egloScaleB_pos n m]
            calc _ ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) * (C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) := by
                    refine le_trans (Finset.sum_le_sum hEachT) ?_; rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * egloScaleB n m) * (C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) :=
                    mul_le_mul_of_nonneg_right hCardA (by positivity)
              _ = _ := by ring
          rw [hExp2, one_mul, one_mul]
          have hE1 : Real.exp ((∑ l ∈ band1LinesMeeting (R0 := p.R0) A, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l) - Real.log 2 * a_vMic) ≤
              Real.exp (-R_F) := Real.exp_le_exp.mpr (by dsimp only [a_vMic]; nlinarith only [hVirtSum, hLog2GeHalf, hRFPos, (show 0 ≤ D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst by have := certBand1RateConst_pos.le; positivity)])
          have hE2 : Real.exp ((∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A, pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) - Real.log 2 * a_tMic) ≤
              Real.exp (-R_F) := Real.exp_le_exp.mpr (by
            dsimp only [a_tMic]; have hT0 : 0 ≤ 2 * egloScaleB n m * C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := by
              have := (egloScaleB_pos n m).le; positivity
            nlinarith only [hThinSum, hLog2GeHalf, hRFPos, hT0])
          linarith only [hE1, hE2])
      (fun c hc huPos => by
        let A := paperRefinedCellPts hn p.R0 M_dir c
        refine ⟨fun c' _ w hw => ?_, ?_, ?_⟩
        · by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c).card = 0
          · have hEmp : paperRefinedCellPts hn p.R0 M_dir c = ∅ := Finset.card_eq_zero.mp hC0
            rw [hEmp]; simp only [Finset.inter_empty, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
            dsimp only [B_gMac]; unfold ε_stk_n charEpsStkN; positivity
          · have ⟨hLive, hEx1⟩ := (hLiveCell c hc s' hs' huPos).1 hC0
            have hG := card_macroCell_geomBlocked_le_of_stkS3 hn3 hRB2Pos hStk
              (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir)
              hj ω (lt_of_lt_of_le hjStop (hStopEffLe ω)) hDisj hc hLive
              (le_trans (Nat.le_succ j) hEx1) (Finset.mem_inter.mp hw).1
            have hqLe1 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤ 1 := by
              unfold concreteQSlHatGen; exact Real.exp_le_one_iff.mpr (by
                have hA0 := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0_pos.le
                  huMaxPos.le p.eta1_pos.le j c
                nlinarith only [hA0, hLogPos])
            have hEClockLe : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
              (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
            have hEpsLe : C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j ≤ ε_stk_n := by
              unfold ε_stk_n charEpsStkN; exact mul_le_mul_of_nonneg_left hEClockLe (by positivity)
            have hM1 : (320000 * 24 + K_ref * twoPowD * (C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j)) *
                ((n : ℝ) * Real.log (n : ℝ)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
                (320000 * 24 + K_ref * twoPowD * ε_stk_n) * ((n : ℝ) * Real.log (n : ℝ)) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (add_le_add (le_refl (320000 * 24 : ℝ)) (mul_le_mul_of_nonneg_left hEpsLe (show 0 ≤ K_ref * twoPowD by positivity)))
                  (mul_nonneg hnPos.le hLogPos.le))
                (Real.exp_pos _).le
            have hM2 := mul_le_mul_of_nonneg_left hqLe1 (show 0 ≤ (320000 * 24 + K_ref * twoPowD * ε_stk_n) * ((n : ℝ) * Real.log (n : ℝ)) by
              unfold ε_stk_n charEpsStkN; positivity)
            dsimp only [B_gMac]
            dsimp only at hG; rw [← K.hKrefEq, ← K.h2DEq] at hG
            linarith only [hG, hM1, hM2]
        · have hMaxL : (maxBand1LineInterCard (R0 := p.R0) A : ℝ) ≤ (n : ℝ) := by
            have hNat : maxBand1LineInterCard (R0 := p.R0) A ≤ n :=
              Finset.sup_le fun l _ => le_trans (Finset.card_le_card Finset.inter_subset_left) (card_latticeLinePts_le_n l.dir_ne_zero l.toLatticeIntercept)
            exact_mod_cast hNat
          have h1 := mul_le_mul_of_nonneg_left hMaxL hDrNN
          have h2 := mul_le_mul_of_nonneg_right hMaxL (show 0 ≤ a_vMac by dsimp only [a_vMac]; have := certBand1RateConst_pos.le; positivity)
          change B_gMac + (Fintype.card (PaperBand1DirIdx p.R0) : ℝ) * (maxBand1LineInterCard (R0 := p.R0) A : ℝ) +
            (maxBand1LineInterCard (R0 := p.R0) A : ℝ) * a_vMac + a_tMac ≤
            B_gMac + D_r * (n : ℝ) + (n : ℝ) * a_vMac + a_tMac
          rw [← K.hDrEq]; linarith only [h1, h2]
        · have hLog2GeHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
          have hExp2 : Real.exp (Real.log 2) - 1 = 1 := by rw [Real.exp_log (by norm_num)]; ring
          have hVirtSum : (∑ l ∈ band1LinesMeeting (R0 := p.R0) A, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l) ≤
              D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by
            have h1 : ∀ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l ≤ certBand1RateConst / (n : ℝ) := fun l =>
              le_trans (pVirtOfState_le_targetRate spec j _ l (band1BlockTargetRate_nonneg M_dir n j l.dir _))
                (concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l)
            have hCard : ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) ≤ D_r * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ)) := by
              have hSub := le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ (band1LinesMeeting (R0 := p.R0) A)))) (card_paperBand1LineIdx_le n p.R0)
              have hLin : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ (4 * (p.R0 : ℝ) + 1) * (n : ℝ) := by linarith only [hn1]
              dsimp only [D_r]; rw [K.hDrEq]; exact le_trans hSub (mul_le_mul_of_nonneg_left hLin (Nat.cast_nonneg _))
            calc _ ≤ ∑ _l ∈ band1LinesMeeting (R0 := p.R0) A, (certBand1RateConst / (n : ℝ)) := Finset.sum_le_sum fun l _ => h1 l
              _ = ((band1LinesMeeting (R0 := p.R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (D_r * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ))) * (certBand1RateConst / (n : ℝ)) := mul_le_mul_of_nonneg_right hCard (by have := certBand1RateConst_pos.le; positivity)
              _ = D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst := by field_simp [hnPos.ne']
          have hThinSum : (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A, pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) ≤
              2 * ((n : ℝ) ^ 2) * C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hEachT : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
                pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤ C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := fun v _ => by
              have h1 := pThinOfState_le_hLow_add_pSub spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v
                (by change 0 ≤ (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ); positivity)
                (concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j v)
              have h2 : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
              have hHLow : spec.hLowMax j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
                change (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) = _; ring
              dsimp only [C_step_rate]; rw [K.hCstepRateEq]
              have hD0 : 0 ≤ D_r * certBand1RateConst := by have := certBand1RateConst_pos.le; positivity
              have hA0 : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
              nlinarith only [h1, h2, hHLow, hD0, hA0, div_nonneg hLogPos.le hnPos.le]
            have hCardA : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) ≤ 2 * ((n : ℝ) ^ 2) := by
              have hNat : ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card ≤ n ^ 2 := by
                calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
                  _ = n ^ 2 := by simp [sq]
              have hR : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hNat
              nlinarith only [hR, sq_nonneg (n : ℝ)]
            calc _ ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) * (C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) := by
                    refine le_trans (Finset.sum_le_sum hEachT) ?_; rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * ((n : ℝ) ^ 2)) * (C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) :=
                    mul_le_mul_of_nonneg_right hCardA (by positivity)
              _ = _ := by ring
          rw [hExp2, one_mul, one_mul]
          have hE1 : Real.exp ((∑ l ∈ band1LinesMeeting (R0 := p.R0) A, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l) - Real.log 2 * a_vMac) ≤
              Real.exp (-R_F) := Real.exp_le_exp.mpr (by dsimp only [a_vMac]; nlinarith only [hVirtSum, hLog2GeHalf, hRFPos, (show 0 ≤ D_r * (4 * (p.R0 : ℝ) + 1) * certBand1RateConst by have := certBand1RateConst_pos.le; positivity)])
          have hE2 : Real.exp ((∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A, pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) - Real.log 2 * a_tMac) ≤
              Real.exp (-R_F) := Real.exp_le_exp.mpr (by
            dsimp only [a_tMac]; have hT0 : 0 ≤ 2 * ((n : ℝ) ^ 2) * C_step_rate * (Real.log (n : ℝ) / (n : ℝ)) := by
              positivity
            nlinarith only [hThinSum, hLog2GeHalf, hRFPos, hT0])
          linarith only [hE1, hE2])
    rw [← K.hKrefEq, ← K.h2DEq] at hCh
    linarith only [hCh, show K_ref * twoPowD * (((m : ℝ) ^ 2) * (2 * Real.exp (-R_F)) + 2 * Real.exp (-R_F)) =
      K_ref * twoPowD * (((m : ℝ) ^ 2 + 1) * (2 * Real.exp (-R_F))) by ring]
  calc _ ≤ ∑ s' : Fin 10594, K_ref * twoPowD * (((m : ℝ) ^ 2 + 1) * (2 * Real.exp (-R_F))) :=
        le_trans hCE1 (Finset.sum_le_sum fun s' _ => by
          split_ifs with hs'
          · exact hPerS' s' hs'
          · exact mul_nonneg (mul_nonneg hKrefPos.le h2DPos.le)
              (mul_nonneg (add_nonneg (sq_nonneg _) zero_le_one) (mul_nonneg (by norm_num) (Real.exp_pos _).le)))
    _ = p_bad_step := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold p_bad_step charPBadStep; ring


set_option maxHeartbeats 1600000 in
private theorem charEnergy_s2TotCap
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop) :
    let N := Nat.floor (certMass * (n : ℝ))
    let PhiSq := charEnergyPhiSq M_dir D₀ q n
    let R_F := charRF n
    ∀ idx : CharEnergyIdx D₀, ∀ j < N,
      let W0 := PhiSq idx 0
      (2 * E.R.K.C_y) * charS2RawCap E.R.K n + charCDet E.R.K n * (2 * PhiSq idx j) ≤ (W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j) ∧
      (W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j) ≤ W0 / (32 * R_F) := by
  intro N PhiSq R_F
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  intro idx j hj W0
  have hW0Pos : 0 < W0 := hPhiSq0Pos idx
  have hPhijPos : 0 < PhiSq idx j := sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) j _)
  have hW0LeJ : W0 ≤ PhiSq idx j := pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) 0 _).le
    (charEnergyPhi_mono_j M_dir q (by omega) (Nat.zero_le j) _) 2
  have hPhiB := charEnergyPhi_bounds M_dir q hn3 hLogGe2 hj.le idx.2.2.1
  have hPhi0Lo : Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤ charEnergyPhi M_dir q n 0 idx.2.2.1 := by
    dsimp only [Φ_lo_c]; rw [K.hPhiLoCEq]; exact (charEnergyPhi_bounds M_dir q hn3 hLogGe2 (Nat.zero_le N) idx.2.2.1).1
  have hPhiSqGrowth : PhiSq idx j ≤ (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) * W0 := by
    have hSq := pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) j _).le hPhiB.2 2
    have hPow : ((n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
    rw [mul_pow, hPow] at hSq; exact hSq
  have hPhi0SqLo : Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) ≤ W0 := by
    have hSq := pow_le_pow_left₀ (by positivity) hPhi0Lo 2
    have hPow : ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
    rw [mul_pow, hPow] at hSq; exact hSq
  have hPart1 : (2 * C_y) * S2_raw_cap ≤ (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) := by
    have hRhsLo : (Φ_lo_c ^ 2 / 16384) * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) / R_F ^ 2 ≤
        (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) := by
      have h1 : W0 / (16384 * R_F ^ 2 * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) ≤
          (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) := by
        have hEqL : (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) = W0 ^ 2 / (16384 * R_F ^ 2 * PhiSq idx j) := by ring
        rw [hEqL, div_le_div_iff₀ (by positivity) (by positivity)]
        have hM := mul_le_mul_of_nonneg_left hPhiSqGrowth (show 0 ≤ W0 * (16384 * R_F ^ 2) by positivity)
        linarith only [hM, show W0 * (16384 * R_F ^ 2 * PhiSq idx j) = W0 * (16384 * R_F ^ 2) * PhiSq idx j by ring,
          show W0 ^ 2 * (16384 * R_F ^ 2 * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) = W0 * (16384 * R_F ^ 2) * ((n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) * W0) by ring]
      have h2 : (Φ_lo_c ^ 2 / 16384) * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) / R_F ^ 2 ≤
          W0 / (16384 * R_F ^ 2 * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hRFPos) (by positivity)]
        have hPow : (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) =
            (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        have hM := mul_le_mul_of_nonneg_right hPhi0SqLo (sq_nonneg R_F)
        have hEq : (Φ_lo_c ^ 2 / 16384) * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (16384 * R_F ^ 2 * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) =
            Φ_lo_c ^ 2 * ((n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1)) * R_F ^ 2 := by ring
        rw [hPow] at hEq
        linarith only [hM, hEq]
      exact le_trans h2 h1
    have hCoef : 32768 * C_s2_cap / Φ_lo_c ^ 2 ≤ C_m_big * (Real.log (n : ℝ)) ^ 3 := by
      have h1 : 4096 * C_s2_cap / Φ_lo_c ^ 2 ≤ C_m_big := by
        have hNum : 4096 * C_s2_cap ≤ 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) := by nlinarith only [hCdet1NN, sq_nonneg (5 * p.c0)]
        exact le_trans (div_le_div₀ (by positivity) hNum hPhiLoMinPos hPhiLoMinLe2) hCm12
      have h8 : (8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
        le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3) (pow_le_pow_left₀ (by norm_num) hLogGe2 3)
      have hM := mul_le_mul h1 h8 (by norm_num) (by positivity)
      linarith only [hM, show 4096 * C_s2_cap / Φ_lo_c ^ 2 * 8 = 32768 * C_s2_cap / Φ_lo_c ^ 2 by ring]
    have hPowGap : (32768 * C_s2_cap / Φ_lo_c ^ 2) * (Real.log (n : ℝ)) ^ (A_stk + 8) ≤
        (n : ℝ) ^ ((1906 / 1000 : ℝ) * certEps0 - (67 / 30 : ℝ) * p.eta1) := by
      have hExp : δ_min ≤ (1906 / 1000 : ℝ) * certEps0 - (67 / 30 : ℝ) * p.eta1 :=
        le_trans hδMinLe2 (by have hc0 : certEps0 = 3999 / 4000000 := rfl; rw [hc0]; linarith only [hEtaSmall, hEtaPos])
      calc _ ≤ (C_m_big * (Real.log (n : ℝ)) ^ 3) * (Real.log (n : ℝ)) ^ (A_stk + 8) :=
            mul_le_mul_of_nonneg_right hCoef (by positivity)
        _ = C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 11) := by rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left (hLogPowGe (A_stk + 11) (by omega)) (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hStep1 : 2 * C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4) ≤
        (Φ_lo_c ^ 2 / 16384) * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) / R_F ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hRFPos)]
      have hLogEq : (Real.log (n : ℝ)) ^ (A_stk + 4) * R_F ^ 2 = (Real.log (n : ℝ)) ^ (A_stk + 8) := by
        unfold R_F charRF; rw [← pow_mul, ← pow_add]
      have hM := mul_le_mul_of_nonneg_right hPowGap (Real.rpow_nonneg hnPos.le ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0))
      rw [← Real.rpow_add hnPos] at hM
      have hExpEq : (1906 / 1000 : ℝ) * certEps0 - (67 / 30 : ℝ) * p.eta1 + ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) =
          -(9 / 10 : ℝ) * p.eta1 := by ring
      rw [hExpEq] at hM
      have hM2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ Φ_lo_c ^ 2 / 16384 by positivity)
      have hEqL : (Φ_lo_c ^ 2 / 16384) * ((32768 * C_s2_cap / Φ_lo_c ^ 2) * (Real.log (n : ℝ)) ^ (A_stk + 8) *
          (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0)) =
          2 * C_s2_cap * (n : ℝ) ^ ((4 / 3 : ℝ) * p.eta1 - (1906 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ (A_stk + 4) * R_F ^ 2 := by
        rw [mul_assoc _ ((Real.log (n : ℝ)) ^ (A_stk + 4)), hLogEq]; field_simp [hPhiLoCPos.ne'] <;> ring
      linarith only [hM2, hEqL]
    exact le_trans hS2RawCapLe (le_trans hStep1 hRhsLo)
  have hPart2 : C_det * (2 * PhiSq idx j) ≤ (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) := by
    have hRhsLo : ((n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) / (16384 * R_F ^ 2)) * PhiSq idx j ≤
        (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) := by
      have hEqR : (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) = W0 ^ 2 / (16384 * R_F ^ 2 * PhiSq idx j) := by ring
      rw [hEqR, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hSq := pow_le_pow_left₀ hPhijPos.le hPhiSqGrowth 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le] at hSq
      have hMul := mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hnPos.le (-(6 / 10 : ℝ) * p.eta1))
      rw [← mul_assoc, ← Real.rpow_add hnPos] at hMul
      have hZ : -(6 / 10 : ℝ) * p.eta1 + (3 / 10 : ℝ) * p.eta1 * (2 : ℕ) = 0 := by push_cast; ring
      rw [hZ, Real.rpow_zero, one_mul] at hMul
      have hM2 := mul_le_mul_of_nonneg_left hMul (show 0 ≤ 16384 * R_F ^ 2 by positivity)
      linarith only [hM2,
        show (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * PhiSq idx j * (16384 * R_F ^ 2 * PhiSq idx j) =
          (16384 * R_F ^ 2) * ((n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * (PhiSq idx j) ^ 2) by ring,
        show W0 ^ 2 * (16384 * R_F ^ 2) = (16384 * R_F ^ 2) * W0 ^ 2 by ring]
    have hDetPow : 2 * C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) / (16384 * R_F ^ 2) := by
      have hCoef : 32768 * C_det_1 ≤ C_m_big * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : 4096 * C_det_1 ≤ C_m_big := by
          have hNum : 4096 * C_det_1 ≤ 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) := by nlinarith only [hS2CapNN, sq_nonneg (5 * p.c0)]
          have hDiv := div_le_div₀ (by positivity) hNum hPhiLoMinPos hPhiLoMinLe1
          rw [div_one] at hDiv; exact le_trans hDiv hCm12
        have h8 : (8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
          le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3) (pow_le_pow_left₀ (by norm_num) hLogGe2 3)
        have hM := mul_le_mul h1 h8 (by norm_num) (by positivity)
        linarith only [hM]
      have hExp : δ_min ≤ 2 - (6 / 10 : ℝ) * p.eta1 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
      have hBound : (32768 * C_det_1) * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (2 - (6 / 10 : ℝ) * p.eta1) := by
        calc _ ≤ (C_m_big * (Real.log (n : ℝ)) ^ 3) * (Real.log (n : ℝ)) ^ 6 := mul_le_mul_of_nonneg_right hCoef (by positivity)
          _ = C_m_big * (Real.log (n : ℝ)) ^ 9 := by rw [mul_assoc, ← pow_add]
          _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left (hLogPowGe 9 (by omega)) (by positivity)
          _ ≤ _ := hPowSub _ hExp
      rw [le_div_iff₀ (by positivity)]
      have hEqL : 2 * C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 * (16384 * R_F ^ 2) =
          (32768 * C_det_1) * (Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 2) := by unfold R_F charRF; field_simp [hnPos.ne'] <;> ring
      rw [hEqL, div_le_iff₀ (sq_pos_of_pos hnPos)]
      have hEqR : (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 - (6 / 10 : ℝ) * p.eta1) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnPos]; congr 1; push_cast; ring
      rwa [hEqR]
    exact le_trans (by
      have h1 := mul_le_mul_of_nonneg_right hCdetLe (show 0 ≤ 2 * PhiSq idx j by positivity)
      have h2 := mul_le_mul_of_nonneg_right hDetPow hPhijPos.le
      linarith only [h1, h2]) hRhsLo
  refine ⟨by linarith only [hPart1, hPart2,
      show (W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j) =
        (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) + (W0 / (32 * R_F)) ^ 2 / (16 * PhiSq idx j) by ring], ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hEqL : (W0 / (32 * R_F)) ^ 2 = (W0 / (32 * R_F)) * (W0 / (32 * R_F)) := sq _
  rw [hEqL]
  have hRat : W0 / (32 * R_F) ≤ 8 * PhiSq idx j := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hW0LeJ, hRFGe4, hPhijPos]
  exact mul_le_mul_of_nonneg_left hRat (by positivity)


set_option maxHeartbeats 1600000 in
private theorem charEnergy_jumpGood
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hS2TotCap : ∀ idx : CharEnergyIdx D₀, ∀ j < Nat.floor (certMass * (n : ℝ)),
      let W0 := charEnergyPhiSq M_dir D₀ q n idx 0
      (2 * E.R.K.C_y) * charS2RawCap E.R.K n + charCDet E.R.K n * (2 * charEnergyPhiSq M_dir D₀ q n idx j) ≤
        (W0 / (32 * charRF n)) ^ 2 / (8 * charEnergyPhiSq M_dir D₀ q n idx j) ∧
      (W0 / (32 * charRF n)) ^ 2 / (8 * charEnergyPhiSq M_dir D₀ q n idx j) ≤ W0 / (32 * charRF n)) :
    let N := Nat.floor (certMass * (n : ℝ))
    let Z_pref := charZPref M_dir D₀ q hn3
    ∀ idx : CharEnergyIdx D₀, ∀ k' ∈ Finset.Ico 0 N, ∀ j < N, k' ≤ j → ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω → ¬ charBadEv E.R.K hn3 j ω →
      liftPrefixProc Z_pref idx (j + 1) ω - liftPrefixProc Z_pref idx j ω ≤ charEnergyPhiSq M_dir D₀ q n idx 0 / (16 * charRF n) := by
  intro N Z_pref
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  intro idx k' _ j hj _ ω hjStop hNotBad
  have hDiffEq : liftPrefixProc Z_pref idx (j + 1) ω - liftPrefixProc Z_pref idx j ω =
      liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx (j + 1) ω -
      liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx j ω := by
    unfold liftPrefixProc; dsimp only [N, Z_pref, charZPref, p, RB2, PhiSq]
    split_ifs <;> first | omega | ring
  rw [hDiffEq, charEnergyIntFrozenExcess_step_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx hj ω]
  by_cases hs' : (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1
  · rw [if_pos hs']
    have hsJ : (certStageOfStep n j).1 ≤ idx.2.2.1 := le_trans (certStageOfStep_mono n (Nat.le_succ j)) hs'
    have ⟨_, _, _, _, hCharAll, hLiveCell⟩ := hGoodAtJ j hj ω hjStop
    have hEjLe : charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx ≤ 2 * PhiSq idx j := hCharAll idx hsJ
    have hNotBadS' : ¬ charEnergyStepBad hn p.R0 M_dir hm idx.2.2 B_micro B_macro
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) := fun hB => by
      apply hNotBad; unfold charBadEv; rw [dif_pos hj]; exact ⟨idx.2.2, hs', hB⟩
    have hL2Raw := charEnergyStepL2Raw_le_of_not_bad hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2
      hBmicroNN hBmacroNN hNBLoPos hqSlMinPos hNotBadS'
      (fun c _ _ ij hij => by
        rw [microSubCellPts_eq_square_of_mem_full hn p.R0 M_dir hm hij]
        unfold N_B_lo charNBLo; exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1)
      (fun c hc huPos => (hLiveCell c hc idx.2.2 hs' huPos).2.1)
    have hL2 := charEnergyStepL2_le_raw_add_det hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx hcBetaPos
      (mul_nonneg (by norm_num) hΔNN) hEpsVNN hEpsBNN
      (fun c hc => (hBand1Step j hj c hc).1) (fun c hc => (hQStepAll j hj c hc).2.1)
      (fun c hc => (hBand1Step j hj c hc).2.1) (fun c hc => (hBand1Step j hj c hc).2.2.1)
    have hL2Raw' : charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 ≤ S2_raw_cap := by
      unfold S2_raw_cap charS2RawCap; rw [K.hKrefEq, K.h2DEq]; exact hL2Raw
    have hL2' : charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx ≤
        (2 * C_y) * charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 +
        C_det * charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx := by
      unfold C_det charCDet; dsimp only [C_y, twoPowD]; rw [K.hCyEq, K.h2DEq]; exact hL2
    have hS2Le : charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx ≤
        (2 * C_y) * S2_raw_cap + C_det * (2 * PhiSq idx j) :=
      le_trans hL2' (add_le_add (mul_le_mul_of_nonneg_left hL2Raw' (by positivity))
        (mul_le_mul_of_nonneg_left hEjLe hCdetNN))
    have hPhiMono : PhiSq idx j ≤ PhiSq idx (j + 1) :=
      pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) j _).le
        (charEnergyPhi_mono_j M_dir q (by omega) (Nat.le_succ j) _) 2
    have hAbsDiff := (abs_le.mp (charEnergyStageInt_abs_diff_le_of_l2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx)).2
    set W0 := PhiSq idx 0
    have hW0Pos : 0 < W0 := hPhiSq0Pos idx
    have hPhijPos : 0 < PhiSq idx j := sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) j _)
    have ⟨hCap1, hCap2⟩ := hS2TotCap idx j hj
    have hS2B1 : charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx ≤
        (W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j) := le_trans hS2Le hCap1
    have hS2B2 : charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx ≤
        W0 / (32 * R_F) := le_trans hS2B1 hCap2
    have hCross : 2 * Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) *
        Real.sqrt (charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ≤ W0 / (32 * R_F) := by
      have hProd : 2 * (Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
            (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) *
          Real.sqrt (charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
            (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) idx)) ≤
          2 * Real.sqrt ((2 * PhiSq idx j) * ((W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j))) := by
        rw [← Real.sqrt_mul (charEnergyStageInt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hEjLe hS2B1
          (charEnergyStepL2_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) (by positivity))) (by norm_num)
      have hSimp : (2 * PhiSq idx j) * ((W0 / (32 * R_F)) ^ 2 / (8 * PhiSq idx j)) = (W0 / (64 * R_F)) ^ 2 := by
        field_simp [hPhijPos.ne', hRFPos.ne'] <;> ring
      rw [hSimp, Real.sqrt_sq (by positivity), ← mul_assoc] at hProd
      linarith only [hProd, show 2 * (W0 / (64 * R_F)) = W0 / (32 * R_F) by ring]
    dsimp only [W0] at hCross hS2B2
    linarith only [hAbsDiff, hCross, hS2B2, hPhiMono,
      show PhiSq idx 0 / (32 * R_F) + PhiSq idx 0 / (32 * R_F) = charEnergyPhiSq M_dir D₀ q n idx 0 / (16 * charRF n) by
        dsimp only [PhiSq, R_F]; ring]
  · rw [if_neg hs']; exact div_nonneg (hPhiSq0Pos idx).le (by positivity)


set_option maxHeartbeats 1600000 in
private theorem charEnergy_itoRaw_le
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hCondBad : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
          (Nat.floor (certMass * (n : ℝ)))) j
        (fun ω' => if charBadEv E.R.K hn3 j ω' then (1 : ℝ) else 0) ω ≤ charPBadStep E.R.K n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let hm : 0 < egloMicroGridM p n := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    ∀ idx : CharEnergyIdx D₀, ∀ (j : ℕ) (hj : j < N), (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 →
      ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (2 * E.R.K.C_y) * μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
        charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) ω ≤
        2 * E.R.K.C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) +
        (2 * E.R.K.C_y) * charMRawAbs E.R.K n * charPBadStep E.R.K n := by
  intro p hn N RB2 hm spec μ
  let m := egloMicroGridM p n
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  intro idx j hj hs' ω hjStop
  have ⟨_, hNotAb, hNonempty, hSlackAll, _, hLiveCell⟩ := hGoodAtJ j hj ω hjStop
  have hDelJ := hDelAtJ j hj ω hjStop
  have hRawCE := charEnergyStepL2Raw_condExp_le hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 hj idx.2.2 ω
    (B_macro := B_macro) (stepRate_max := Δ_max)
    hBmicroNN hNBLoPos hqSlMinPos (by norm_num : (0 : ℝ) ≤ 3)
    hΔNN
    hNotAb hNonempty hSlackAll
    (fun c _ _ ij hij => by
      rw [microSubCellPts_eq_square_of_mem_full hn p.R0 M_dir hm hij]
      unfold N_B_lo charNBLo; exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1)
    (fun c hc huPos => (hLiveCell c hc idx.2.2 hs' huPos).2.1)
    (fun c hc huPos => by
      have ⟨hLiveImp, _, hOpenUp⟩ := hLiveCell c hc idx.2.2 hs' huPos
      have hQ3 := (hQStepAll j hj c hc).1
      have hq1Pos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c := Real.exp_pos _
      refine ⟨fun v hv => ?_, hOpenUp, (div_le_iff₀ hq1Pos).mp hQ3⟩
      have hvO := (Finset.mem_inter.mp hv).1
      have hvC := (Finset.mem_inter.mp hv).2
      have ⟨hLive, hEx1⟩ := hLiveImp (Finset.card_pos.mpr ⟨v, hvC⟩).ne'
      have hExJ : j ≤ paperRefinedCellExitTick n p.R0 c := le_trans (Nat.le_succ j) hEx1
      have hLiveV := mem_livePts_of_live_le_exitTick (RB2 := RB2) hn p.C0 p.uMax p.eta1 hLive hExJ hvC
      have ⟨hB2, hThin, hB3⟩ := hDelJ v hvO
      have hPSub : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
        concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v
      have hR1 := (hBand1Step j hj c hc).2.2.2.2
      have hR1Log : charR1Tot K n ≤ K.D_r * certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold charR1Tot; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by have h0 : 0 ≤ K.D_r * certBand1RateConst := mul_nonneg K.hDrNN certBand1RateConst_pos.le; nlinarith only [hLogGe2, h0]) hnPos.le
      have hHLow : spec.hLowMax j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        change (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) = _; ring
      refine ⟨hLiveV, hB2, hThin, ?_⟩
      unfold Δ_max charDeltaMax; rw [K.hCstepRateEq]
      dsimp only [p] at hHLow ⊢
      linarith only [hR1, hR1Log, hHLow, hB3, hPSub,
        show (K.D_r * certBand1RateConst + 20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
            2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) =
          K.D_r * certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) +
          20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 * (Real.log (n : ℝ) / (n : ℝ)) +
          (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) +
          certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) by ring])
  have hBadS'Le : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
      if charEnergyStepBad hn p.R0 M_dir hm idx.2.2 B_micro B_macro
        (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω ≤ p_bad_step := by
    refine le_trans (μ.condExp_mono _ j (fun ω' => ?_) ω) (hCondBad j hj ω hjStop)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; unfold charBadEv; rw [dif_pos hj]; exact ⟨idx.2.2, hs', h1⟩
    · exact zero_le_one
    · exact le_rfl
  have hTerm1 : (2 * C_y) * (((320000 : ℝ) * twoPowD * 3 * B_micro / (N_B_lo * qSl_min)) * Δ_max) ≤
      2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
    have hDenGe : (n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) / 16 ≤ N_B_lo * qSl_min := by
      have h1 := mul_le_mul_of_nonneg_right hNBLoGe hqSlMinPos.le
      have hEq : ((n : ℝ) ^ 2) / (16 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) * qSl_min =
          (n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) / 16 := by
        dsimp only [qSl_min]; rw [hqSlMinEq]
        have hP : ((n : ℝ) ^ 2) / (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) * (n : ℝ) ^ (-((1 : ℝ) - (96 / 100 : ℝ) * certEps0)) =
            (n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnPos, ← Real.rpow_add hnPos]; congr 1; push_cast; ring
        have hNe : (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) ≠ 0 := (Real.rpow_pos_of_pos hnPos _).ne'
        rw [← hP]; field_simp [hNe] <;> ring
      linarith only [h1, hEq]
    have hDivB : B_micro / (N_B_lo * qSl_min) ≤
        (32 * C_mic_1) * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * R_F := by
      have h1 := div_le_div₀ (by positivity)
        hBmicroLe (by positivity) hDenGe
      have hSub : (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) /
          (n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) =
          (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) := by
        rw [← Real.rpow_sub hnPos]; congr 1; ring
      have hEqR : (2 * C_mic_1 * (n : ℝ) ^ (1 - p.eta1 / 3 + (14 / 1000 : ℝ) * certEps0) * R_F) /
          ((n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) / 16) =
          (32 * C_mic_1) * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * R_F := by
        have hBNe : (n : ℝ) ^ (1 - (2 / 3 : ℝ) * p.eta1 + (96 / 100 : ℝ) * certEps0) ≠ 0 :=
          (Real.rpow_pos_of_pos hnPos _).ne'
        rw [← hSub]; field_simp [hBNe] <;> ring
      linarith only [h1, hEqR]
    have hM := mul_le_mul_of_nonneg_left hDivB (show 0 ≤ (2 * C_y) * (320000 : ℝ) * twoPowD * 3 * Δ_max by positivity)
    have hEqL : (2 * C_y) * (320000 : ℝ) * twoPowD * 3 * Δ_max * (B_micro / (N_B_lo * qSl_min)) =
        (2 * C_y) * (((320000 : ℝ) * twoPowD * 3 * B_micro / (N_B_lo * qSl_min)) * Δ_max) := by ring
    have hEqR : (2 * C_y) * (320000 : ℝ) * twoPowD * 3 * Δ_max *
        ((32 * C_mic_1) * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * R_F) =
        2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
      dsimp only [C_ito_1]; rw [K.hCito1Eq]; unfold Δ_max charDeltaMax R_F charRF; ring
    linarith only [hM, hEqL, hEqR]
  dsimp only at hRawCE; rw [← K.h2DEq] at hRawCE
  have hM1 := mul_le_mul_of_nonneg_left hRawCE (show 0 ≤ 2 * C_y by positivity)
  have hM2 := mul_le_mul_of_nonneg_left hBadS'Le (show 0 ≤ (2 * C_y) * M_raw_abs by positivity)
  have hRawEq : (2 * C_y) * (((320000 : ℝ) * K.twoPowD * 3 * B_micro / (N_B_lo * qSl_min)) * Δ_max +
      (160000 : ℝ) * K.twoPowD / qSl_min ^ 2 *
        μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
          if charEnergyStepBad hn p.R0 M_dir hm idx.2.2 B_micro B_macro
            (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω) =
      (2 * C_y) * (((320000 : ℝ) * K.twoPowD * 3 * B_micro / (N_B_lo * qSl_min)) * Δ_max) +
      (2 * C_y) * M_raw_abs *
        μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
          if charEnergyStepBad hn p.R0 M_dir hm idx.2.2 B_micro B_macro
            (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
    unfold M_raw_abs charMRawAbs; dsimp only [qSl_min]; ring
  rw [hRawEq] at hM1
  dsimp only [K, C_y, C_ito_1, twoPowD, M_raw_abs, p_bad_step, p] at hM1 hM2 hTerm1 ⊢
  linarith only [hM1, hM2, hTerm1]


set_option maxHeartbeats 1600000 in
private theorem charEnergy_itoStep_le
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hItoRawLe : ∀ idx : CharEnergyIdx D₀, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 →
      ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (2 * E.R.K.C_y) * (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
          (Nat.floor (certMass * (n : ℝ)))) j (fun ω' =>
        charEnergyStepL2Raw (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloMicroGridM_pos certScheduleBaseActual n)
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) ω ≤
        2 * E.R.K.C_ito_1 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) +
        (2 * E.R.K.C_y) * charMRawAbs E.R.K n * charPBadStep E.R.K n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let hm : 0 < egloMicroGridM p n := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    ∀ idx : CharEnergyIdx D₀, ∀ (j : ℕ) (hj : j < N), (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 →
      ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
        charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * charEnergyPhiSq M_dir D₀ q n idx j := by
  intro p hn N RB2 hm spec μ
  let m := egloMicroGridM p n
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  intro idx j hj hs' ω hjStop
  have hsJ : (certStageOfStep n j).1 ≤ idx.2.2.1 := le_trans (certStageOfStep_mono n (Nat.le_succ j)) hs'
  have hPhijPos : 0 < PhiSq idx j := sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) j _)
  have hPhiSqLo : Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) ≤ PhiSq idx j := by
    have hPh := (charEnergyPhi_bounds M_dir q hn3 hLogGe2 hj.le idx.2.2.1).1; rw [← K.hPhiLoCEq] at hPh
    have hSq := pow_le_pow_left₀ (by positivity) hPh 2
    have hPow : ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
    rw [mul_pow, hPow] at hSq; exact hSq
  have hEjLe := (hGoodAtJ j hj ω hjStop).2.2.2.2.1 idx hsJ
  -- Pointwise domination on the `ℱ_j` fiber by `(2 * C_y) * S2_raw + C_det * (2 * PhiSq j)`:
  have hPtL2 : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
        charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤
      (2 * C_y) * μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j (fun ω' =>
        charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) ω +
      C_det * (2 * PhiSq idx j) := by
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    by_cases hFib : μ.fiberProb ℱ j ω = 0
    · unfold FinProbSpace.condExp; rw [if_pos hFib, if_pos hFib, mul_zero, zero_add]; exact mul_nonneg hCdetNN (by positivity)
    · have hMon : μ.condExp ℱ j (fun ω' => charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤
        μ.condExp ℱ j (fun ω' => (2 * C_y) * charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 + C_det * (2 * PhiSq idx j)) ω := by
        unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_)
          (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
        split_ifs with hH
        · refine mul_le_mul_of_nonneg_left ?_ (μ.prob_nonneg ω')
          have hEqJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
            agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
          have hL2 := charEnergyStepL2_le_raw_add_det hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
            (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx hcBetaPos
            (mul_nonneg (by norm_num) hΔNN) hEpsVNN hEpsBNN
            (fun c hc => (hBand1Step j hj c hc).1) (fun c hc => (hQStepAll j hj c hc).2.1)
            (fun c hc => (hBand1Step j hj c hc).2.1) (fun c hc => (hBand1Step j hj c hc).2.2.1)
          dsimp only; rw [hEqJ] at hL2 ⊢
          have hL2' : charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
                (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx ≤
              (2 * C_y) * charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 +
              C_det * charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
                (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx := by
            unfold C_det charCDet; dsimp only [C_y, twoPowD]; rw [K.hCyEq, K.h2DEq]; exact hL2
          exact le_trans hL2' (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEjLe hCdetNN))
        · exact le_rfl
      rwa [μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, μ.condExp_const ℱ j _ ω hFib] at hMon
  have hA1 : 2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤
      0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * PhiSq idx j := by
    have hCoef : 200 * C_ito_1 / (p.c0 * Φ_lo_c ^ 2) ≤ C_m_big * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : 2 * C_ito_1 / (0.04 * p.c0 * Φ_lo_c ^ 2) ≤ C_m_big := hCm11
      have h4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
      have hM := mul_le_mul h1 h4 (by norm_num) (by positivity)
      linarith only [hM, show 2 * C_ito_1 / (0.04 * p.c0 * Φ_lo_c ^ 2) * 4 = 200 * C_ito_1 / (p.c0 * Φ_lo_c ^ 2) by ring]
    have hExp : δ_min ≤ (946 / 1000 : ℝ) * certEps0 - (14 / 15 : ℝ) * p.eta1 :=
      le_trans hδMinLe2 (by unfold certEps0; linarith only [hEtaPos])
    have hB : (200 * C_ito_1 / (p.c0 * Φ_lo_c ^ 2)) * (Real.log (n : ℝ)) ^ 2 ≤
        (n : ℝ) ^ ((946 / 1000 : ℝ) * certEps0 - (14 / 15 : ℝ) * p.eta1) := by
      calc _ ≤ (C_m_big * (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCoef (by positivity)
        _ = C_m_big * (Real.log (n : ℝ)) ^ 4 := by rw [mul_assoc, ← pow_add]
        _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left (hLogPowGe 4 (by omega)) (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hM := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnPos.le (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0))
    rw [← Real.rpow_add hnPos] at hM
    have hExpEq : (946 / 1000 : ℝ) * certEps0 - (14 / 15 : ℝ) * p.eta1 + (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) =
        -(6 / 10 : ℝ) * p.eta1 := by ring
    rw [hExpEq] at hM
    have hM2 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hM (sq_nonneg Φ_lo_c)) hPhiSqLo)
      (show 0 ≤ 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
    have hEqL : 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
        (Φ_lo_c ^ 2 * ((200 * C_ito_1 / (p.c0 * Φ_lo_c ^ 2)) * (Real.log (n : ℝ)) ^ 2 *
          (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0))) =
        2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
      field_simp [hc0Pos.ne', hPhiLoCPos.ne', hnPos.ne'] <;> ring
    linarith only [hM2, hEqL]
  have hA2 : (2 * C_y) * M_raw_abs * p_bad_step ≤ 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * PhiSq idx j := by
    have hProd : (2 * C_y) * M_raw_abs * p_bad_step ≤
        ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
          ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
      have h1 := mul_le_mul hMrawPoly hPbadPoly hPbadNN (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_y by positivity)
      linarith only [h2,
        show (2 * C_y) * (((160000 : ℝ) * twoPowD * (n : ℝ) ^ 2) * (((10594 : ℝ) * K_ref * twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)))) =
          ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) * ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) by ring]
    have h1LeSq : (2 * C_y) * ((160000 : ℝ) * twoPowD) ≤ (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 := by
      have hGe1 : (1 : ℝ) ≤ (2 * C_y) * ((160000 : ℝ) * twoPowD) := by
        have hCy1 : (1 : ℝ) ≤ 2 * C_y := h2CyGe1
        nlinarith only [h2D1, hCy1]
      nlinarith only [hGe1]
    have hCL : ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / (0.04 * p.c0 * Φ_lo_c ^ 2) ≤ C_exp_big := by
      have hNum := mul_le_mul_of_nonneg_right h1LeSq (show 0 ≤ (10594 : ℝ) * K_ref * twoPowD * 20 by positivity)
      have hNum' : (2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20) ≤
          16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 := by
        have hP : 0 ≤ (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20) := by positivity
        linarith only [hNum, hP, show 16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 =
          16384 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) by ring]
      have hDen : c0_min * Φ_lo_min ≤ 0.04 * p.c0 * Φ_lo_c ^ 2 := mul_le_mul hc0MinLeC0 hPhiLoMinLe2 hPhiLoMinPos.le (by positivity)
      have hD := div_le_div₀ (by positivity) hNum' (mul_pos hc0MinPos hPhiLoMinPos) hDen
      dsimp only [C_exp_big]; rw [K.hCexpBigEq]; linarith only [hD]
    have hPowN : (n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 10 := by
      have h1 : (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ (6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall])
      have h6 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ 6 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 6
      rw [h6] at h1
      have hM := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) ^ 3 * (n : ℝ) by positivity)
      linarith only [hM, show (n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ 6 = (n : ℝ) ^ 10 by ring]
    have hSmall : (((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / (0.04 * p.c0 * Φ_lo_c ^ 2)) *
        ((n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) ≤ 1 / 100 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hCL hPowN (by positivity) (by positivity)) (Real.exp_pos _).le) hExpMaster.le
    have hInvPhi : 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * PhiSq idx j ≥
        0.01 * p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) := by
      have h1 : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hLogGe2]) hnPos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hPhiSqLo (by positivity) (by positivity)
    have hStep := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ 0.04 * p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) by positivity)
    have hEqL : 0.04 * p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) *
        ((((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / (0.04 * p.c0 * Φ_lo_c ^ 2)) *
          ((n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) =
        ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
          ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
      have hP0 : (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) = 1 := by
        rw [← Real.rpow_add hnPos, show -(6 / 10 : ℝ) * p.eta1 + (6 / 10 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero]
      have hNe1 : (0.04 : ℝ) * p.c0 ≠ 0 := by positivity
      have hCancel : (0.04 * p.c0 * (1 / (n : ℝ)) * Φ_lo_c ^ 2) / (0.04 * p.c0 * Φ_lo_c ^ 2) * (n : ℝ) = 1 := by
        field_simp [hNe1, hPhiLoCPos.ne', hnPos.ne']
      calc _ = ((0.04 * p.c0 * (1 / (n : ℝ)) * Φ_lo_c ^ 2) / (0.04 * p.c0 * Φ_lo_c ^ 2) * (n : ℝ)) *
            ((n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1)) *
            (((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
              ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) := by ring
        _ = _ := by rw [hCancel, hP0, one_mul, one_mul]
    rw [hEqL] at hStep
    have hBoundR : 0.04 * p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) * (1 / 100) ≤
        0.01 * p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) := by
      have : 0 ≤ p.c0 * (1 / (n : ℝ)) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1)) := by positivity
      nlinarith only [this]
    linarith only [hProd, hStep, hBoundR, hInvPhi]
  have hA3 : C_det * (2 * PhiSq idx j) ≤ 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * PhiSq idx j := by
    have hCoef : 2 * C_det_1 / (0.01 * p.c0) ≤ C_m_big := by
      have h1 : 8 * C_det_1 / (0.04 * p.c0) ≤ 4096 * (C_ito_1 + C_det_1 + (5 * p.c0) ^ 2 + 1) / (c0_min * Φ_lo_min) := by
        have hDen : c0_min * Φ_lo_min ≤ 0.04 * p.c0 := by nlinarith only [hc0MinLeC0, hPhiLoMinLe1, hc0MinPos]
        exact div_le_div₀ (by positivity) (by nlinarith only [hCito1NN, hCdet1NN, sq_nonneg (5 * p.c0)]) (mul_pos hc0MinPos hPhiLoMinPos) hDen
      exact le_trans (by linarith only [h1, show 2 * C_det_1 / (0.01 * p.c0) = 8 * C_det_1 / (0.04 * p.c0) by ring]) hCm13
    have hStep : (2 * C_det_1 / (0.01 * p.c0)) * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hδ1 : δ_min ≤ 1 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
      calc _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) :=
            mul_le_mul hCoef (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)
        _ ≤ (n : ℝ) ^ (1 : ℝ) := hPowSub 1 hδ1
        _ = (n : ℝ) := Real.rpow_one _
    have h1 : 2 * C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hM := mul_le_mul_of_nonneg_left hStep (show 0 ≤ 0.01 * p.c0 * Real.log (n : ℝ) / ((n : ℝ) ^ 2) by positivity)
      have hEqL : 0.01 * p.c0 * Real.log (n : ℝ) / ((n : ℝ) ^ 2) * ((2 * C_det_1 / (0.01 * p.c0)) * Real.log (n : ℝ)) =
          2 * C_det_1 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by field_simp [hc0Pos.ne', hnPos.ne'] <;> ring
      have hEqR : 0.01 * p.c0 * Real.log (n : ℝ) / ((n : ℝ) ^ 2) * (n : ℝ) = 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
        field_simp [hnPos.ne']
      linarith only [hM, hEqL, hEqR]
    have h2 := mul_le_mul_of_nonneg_right hCdetLe (show 0 ≤ 2 * PhiSq idx j by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hPhijPos.le
    linarith only [h2, h3]
  have hRaw := hItoRawLe idx j hj hs' ω hjStop
  linarith only [hPtL2, hRaw, hA1, hA2, hA3, show 0 ≤ 0.01 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * PhiSq idx j by positivity]


set_option maxHeartbeats 2400000 in
private theorem charEnergy_quadVar_le
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hCondBad : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
          (Nat.floor (certMass * (n : ℝ)))) j
        (fun ω' => if charBadEv E.R.K hn3 j ω' then (1 : ℝ) else 0) ω ≤ charPBadStep E.R.K n)
    (hS2TotCap : ∀ idx : CharEnergyIdx D₀, ∀ j < Nat.floor (certMass * (n : ℝ)),
      let W0 := charEnergyPhiSq M_dir D₀ q n idx 0
      (2 * E.R.K.C_y) * charS2RawCap E.R.K n + charCDet E.R.K n * (2 * charEnergyPhiSq M_dir D₀ q n idx j) ≤
        (W0 / (32 * charRF n)) ^ 2 / (8 * charEnergyPhiSq M_dir D₀ q n idx j) ∧
      (W0 / (32 * charRF n)) ^ 2 / (8 * charEnergyPhiSq M_dir D₀ q n idx j) ≤ W0 / (32 * charRF n))
    (hItoRawLe : ∀ idx : CharEnergyIdx D₀, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 →
      ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (2 * E.R.K.C_y) * (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
          (Nat.floor (certMass * (n : ℝ)))) j (fun ω' =>
        charEnergyStepL2Raw (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloMicroGridM_pos certScheduleBaseActual n)
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) ω ≤
        2 * E.R.K.C_ito_1 * (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) +
        (2 * E.R.K.C_y) * charMRawAbs E.R.K n * charPBadStep E.R.K n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let Z_pref := charZPref M_dir D₀ q hn3
    let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => charEnergyPhiSq M_dir D₀ q n idx 0
    let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (charEnergyPhiSq M_dir D₀ q n idx 0) ^ 2 / (16 * charRF n)
    ∀ idx : CharEnergyIdx D₀, ∀ k' ∈ Finset.Ico 0 N, ∀ k ≤ N, ∀ ω,
      (∑ j ∈ Finset.range k,
        if k' + 1 ≤ j ∧ j < prefixStop (orFailureRule rStop ruleStateAborted) ω ∧
            (∀ m ∈ Finset.Icc (k' + 1) j,
              -W_crit idx m < liftPrefixProc Z_pref idx m ω ∧ liftPrefixProc Z_pref idx m ω < 0) then
          μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) ω
        else 0) ≤ ν_quad idx k' := by
  intro p hn N RB2 spec μ Z_pref W_crit ν_quad
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  intro idx k' _ k hkN ω
  set W0 := PhiSq idx 0
  have hW0Pos : 0 < W0 := hPhiSq0Pos idx
  have hEachJ : ∀ j ∈ Finset.range k,
      (if k' + 1 ≤ j ∧ j < prefixStop rStopEff ω ∧
          (∀ m ∈ Finset.Icc (k' + 1) j,
            -W_crit idx m < liftPrefixProc Z_pref idx m ω ∧ liftPrefixProc Z_pref idx m ω < 0) then
        μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
          (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) ω
      else 0) ≤ W0 ^ 2 / (32 * (n : ℝ) * R_F) := by
    intro j hjRange
    have hj : j < N := lt_of_lt_of_le (Finset.mem_range.mp hjRange) hkN
    split_ifs with hAct
    · rcases hAct with ⟨_, hjStop, _⟩
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
      · by_cases hs' : (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1
        · have hsJ : (certStageOfStep n j).1 ≤ idx.2.2.1 := le_trans (certStageOfStep_mono n (Nat.le_succ j)) hs'
          have hPhijPos : 0 < PhiSq idx j := sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) j _)
          have hW0LeJ : W0 ≤ PhiSq idx j := pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) 0 _).le
            (charEnergyPhi_mono_j M_dir q (by omega) (Nat.zero_le j) _) 2
          have hPhiB := charEnergyPhi_bounds M_dir q hn3 hLogGe2 hj.le idx.2.2.1
          have hPhi0Lo : Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤ charEnergyPhi M_dir q n 0 idx.2.2.1 := by
            dsimp only [Φ_lo_c]; rw [K.hPhiLoCEq]; exact (charEnergyPhi_bounds M_dir q hn3 hLogGe2 (Nat.zero_le N) idx.2.2.1).1
          have hPhiSqGrowth : PhiSq idx j ≤ (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) * W0 := by
            have hSq := pow_le_pow_left₀ (charEnergyPhi_pos M_dir q (by omega) j _).le hPhiB.2 2
            have hPow : ((n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
            rw [mul_pow, hPow] at hSq; exact hSq
          have hPhi0SqLo : Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) ≤ W0 := by
            have hSq := pow_le_pow_left₀ (by positivity) hPhi0Lo 2
            have hPow : ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
            rw [mul_pow, hPow] at hSq; exact hSq
          have ⟨_, _, _, _, hCharAll, hLiveCell⟩ := hGoodAtJ j hj ω hjStop
          have hEjLe : charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
              (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) idx ≤ 2 * PhiSq idx j := hCharAll idx hsJ
          -- Barrier step upper bound `PhiSq (j + 1) - PhiSq j ≤ (5 * p.c0 * ln n / n) * PhiSq j`:
          have hBarStep : 0 ≤ PhiSq idx (j + 1) - PhiSq idx j ∧
              PhiSq idx (j + 1) - PhiSq idx j ≤ (5 * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * PhiSq idx j := by
            have hPhiEq : PhiSq idx (j + 1) = PhiSq idx j * Real.exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
              have hStep : egloEClock p n (j + 1) = egloEClock p n j * Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
                unfold egloEClock eClock egloPsiStep; rw [← Real.exp_add]; congr 1; push_cast; field_simp [hnPos.ne'] <;> ring
              have hPow : ((egloEClock p n (j + 1)) ^ ((6 : ℝ) / 5)) ^ 2 =
                  ((egloEClock p n j) ^ ((6 : ℝ) / 5)) ^ 2 * Real.exp ((2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
                rw [hStep, Real.mul_rpow (egloEClock_pos p n j).le (Real.exp_pos _).le, mul_pow, ← Real.exp_mul, ← Real.exp_nat_mul]
                congr 2; norm_num; ring
              dsimp only [PhiSq]; unfold charEnergyPhiSq charEnergyPhi PhiStage; rw [mul_pow, mul_pow, mul_pow, mul_pow, hPow]; ring
            set x := (2.4 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))
            have hx0 : 0 ≤ x := by dsimp only [x]; positivity
            have hx1 : x ≤ 1 := by
              have h5 : 5 * p.c0 ≤ C_m_big := by
                have hNum : (5 * p.c0) ≤ 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1) := by
                  nlinarith only [hS2CapNN, hCdet1NN, sq_nonneg (5 * p.c0 - 1)]
                have hD := div_le_div₀ (by positivity) hNum hPhiLoMinPos hPhiLoMinLe1
                rw [div_one] at hD; exact le_trans hD hCm12
              have hδ1 : δ_min ≤ 1 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
              have h1 : (5 * p.c0) * Real.log (n : ℝ) ≤ (n : ℝ) := by
                calc _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) :=
                      mul_le_mul h5 (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)
                  _ ≤ (n : ℝ) ^ (1 : ℝ) := hPowSub 1 hδ1
                  _ = (n : ℝ) := Real.rpow_one _
              dsimp only [x]; rw [← mul_div_assoc, div_le_one hnPos]; nlinarith only [h1, hLogPos, hc0Pos]
            have hExpLe : Real.exp x - 1 ≤ 2 * x := by
              have hT := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 2) (by norm_num)
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
                div_one, zero_add, pow_one, Nat.factorial_one] at hT
              have hUp := (abs_le.mp hT).2; rw [abs_of_nonneg hx0] at hUp; nlinarith only [hUp, hx0, hx1]
            have hExpGe : 0 ≤ Real.exp x - 1 := by linarith only [Real.add_one_le_exp x, hx0]
            rw [hPhiEq]; constructor
            · nlinarith only [hExpGe, hPhijPos]
            · have hM := mul_le_mul_of_nonneg_right hExpLe hPhijPos.le
              dsimp only [x] at hM ⊢; nlinarith only [hM, hPhijPos, show 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by positivity]
          have ⟨hCap1, hCap2⟩ := hS2TotCap idx j hj
          have hCapLePhi : (2 * C_y) * S2_raw_cap + C_det * (2 * PhiSq idx j) ≤ PhiSq idx j := by
            have h1 := le_trans hCap1 hCap2
            have h2 : W0 / (32 * R_F) ≤ PhiSq idx j := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hW0LeJ, hRFGe4, hPhijPos]
            exact le_trans h1 h2
          -- Pointwise domination on the `ℱ_j` fiber:
          have hPtSq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
              (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2 ≤
              36 * PhiSq idx j * ((2 * C_y) * charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                  (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) +
              (72 * C_det + 32 * C_det ^ 2 + 2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) * (PhiSq idx j) ^ 2 +
              8 * ((2 * C_y) * M_raw_abs) ^ 2 * (if badEv j ω' then (1 : ℝ) else 0) := by
            intro ω' hH _
            have hEqJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            have hDiffEq : liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
                (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
                 charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) -
                (PhiSq idx (j + 1) - PhiSq idx j) := by
              have h1 : liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
                  liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx (j + 1) ω' -
                  liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx j ω' := by
                unfold liftPrefixProc; dsimp only [N, Z_pref, charZPref, p, RB2, PhiSq]; split_ifs <;> first | omega | ring
              rw [h1, charEnergyIntFrozenExcess_step_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx hj ω', if_pos hs']; ring
            set dE := charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
              charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx
            set S2 := charEnergyStepL2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
              (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx
            set S2r := charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
              (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2
            have hS2NN : 0 ≤ S2 := charEnergyStepL2_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
            have hS2rNN : 0 ≤ S2r := charEnergyStepL2Raw_nonneg hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j _ _ idx.2.2
            have hBarSq : 2 * (PhiSq idx (j + 1) - PhiSq idx j) ^ 2 ≤
                2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 * (PhiSq idx j) ^ 2 := by
              have hSq := pow_le_pow_left₀ hBarStep.1 hBarStep.2 2
              rw [mul_pow, mul_pow] at hSq; linarith only [hSq]
            have hL2 := charEnergyStepL2_le_raw_add_det hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
              (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx hcBetaPos
              (mul_nonneg (by norm_num) hΔNN) hEpsVNN hEpsBNN
              (fun c hc => (hBand1Step j hj c hc).1) (fun c hc => (hQStepAll j hj c hc).2.1)
              (fun c hc => (hBand1Step j hj c hc).2.1) (fun c hc => (hBand1Step j hj c hc).2.2.1)
            have hS2Bound : S2 ≤ (2 * C_y) * S2r + C_det * (2 * PhiSq idx j) := by
              have hE' : charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx ≤ 2 * PhiSq idx j := by
                rw [hEqJ]; exact hEjLe
              have hL2' : S2 ≤ (2 * C_y) * S2r + C_det * charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx := by
                unfold C_det charCDet; dsimp only [C_y, twoPowD]; rw [K.hCyEq, K.h2DEq]; exact hL2
              exact le_trans hL2' (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE' hCdetNN))
            have hdESq : 2 * dE ^ 2 ≤ 32 * PhiSq idx j * S2 + 4 * S2 ^ 2 := by
              have hAbs := charEnergyStageInt_abs_diff_le_of_l2 hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j
                (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx
              have hSq := pow_le_pow_left₀ (abs_nonneg dE) hAbs 2
              rw [sq_abs] at hSq
              have h2AB : (2 * Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) *
                  Real.sqrt S2 + S2) ^ 2 ≤
                  8 * charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx * S2 + 2 * S2 ^ 2 := by
                have h1 : (2 * Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) *
                    Real.sqrt S2 + S2) ^ 2 ≤
                    2 * (2 * Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) *
                      Real.sqrt S2) ^ 2 + 2 * S2 ^ 2 := by
                  nlinarith only [sq_nonneg (2 * Real.sqrt (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) * Real.sqrt S2 - S2)]
                rw [mul_pow, mul_pow, Real.sq_sqrt (charEnergyStageInt_nonneg _ _ _ _ _ _ _ _ _ _ _ _), Real.sq_sqrt hS2NN] at h1
                linarith only [h1]
              have hE' : charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx ≤ 2 * PhiSq idx j := by
                rw [hEqJ]; exact hEjLe
              have hM := mul_le_mul_of_nonneg_right hE' (show 0 ≤ 16 * S2 by positivity)
              linarith only [hSq, h2AB, hM]
            have hSqSplit : (dE - (PhiSq idx (j + 1) - PhiSq idx j)) ^ 2 ≤ 2 * dE ^ 2 + 2 * (PhiSq idx (j + 1) - PhiSq idx j) ^ 2 := by
              nlinarith only [sq_nonneg (dE + (PhiSq idx (j + 1) - PhiSq idx j))]
            rw [hDiffEq]
            by_cases hB : badEv j ω'
            · rw [if_pos hB, mul_one]
              have hRawAbs : S2r ≤ M_raw_abs := by
                unfold M_raw_abs charMRawAbs; rw [K.h2DEq]
                exact charEnergyStepL2Raw_abs_le hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                  (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 hqSlMinPos
                  (fun c hc huPos => (hLiveCell c hc idx.2.2 hs' huPos).2.1)
              have hS2Sq : 4 * S2 ^ 2 ≤ 8 * ((2 * C_y) * M_raw_abs) ^ 2 + 32 * C_det ^ 2 * (PhiSq idx j) ^ 2 := by
                have h1 : S2 ≤ (2 * C_y) * M_raw_abs + C_det * (2 * PhiSq idx j) :=
                  le_trans hS2Bound (add_le_add (mul_le_mul_of_nonneg_left hRawAbs (by positivity)) le_rfl)
                have h2 := pow_le_pow_left₀ hS2NN h1 2
                have h3 : ((2 * C_y) * M_raw_abs + C_det * (2 * PhiSq idx j)) ^ 2 ≤
                    2 * ((2 * C_y) * M_raw_abs) ^ 2 + 2 * (C_det * (2 * PhiSq idx j)) ^ 2 := by
                  nlinarith only [sq_nonneg ((2 * C_y) * M_raw_abs - C_det * (2 * PhiSq idx j))]
                linarith only [h2, h3, show 4 * (2 * ((2 * C_y) * M_raw_abs) ^ 2 + 2 * (C_det * (2 * PhiSq idx j)) ^ 2) =
                  8 * ((2 * C_y) * M_raw_abs) ^ 2 + 32 * C_det ^ 2 * (PhiSq idx j) ^ 2 by ring]
              have h32 : 32 * PhiSq idx j * S2 ≤ 36 * PhiSq idx j * ((2 * C_y) * S2r) + 72 * C_det * (PhiSq idx j) ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_left hS2Bound (show 0 ≤ 32 * PhiSq idx j by positivity)
                have h2 : 0 ≤ 4 * PhiSq idx j * ((2 * C_y) * S2r) + 8 * C_det * (PhiSq idx j) ^ 2 := by positivity
                linarith only [h1, h2]
              linarith only [hSqSplit, hdESq, hBarSq, hS2Sq, h32]
            · rw [if_neg hB, mul_zero, add_zero]
              have hNotBadS' : ¬ charEnergyStepBad hn p.R0 M_dir hm idx.2.2 B_micro B_macro
                  (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := fun hBad => by
                apply hB; unfold badEv charBadEv; rw [dif_pos hj]; exact ⟨idx.2.2, hs', hBad⟩
              have hRawCap : S2r ≤ S2_raw_cap := by
                unfold S2_raw_cap charS2RawCap; rw [K.hKrefEq, K.h2DEq]
                exact charEnergyStepL2Raw_le_of_not_bad hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                  (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2
                  hBmicroNN hBmacroNN hNBLoPos hqSlMinPos hNotBadS'
                  (fun c _ _ ij hij => by
                    rw [microSubCellPts_eq_square_of_mem_full hn p.R0 M_dir hm hij]
                    unfold charNBLo; exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1)
                  (fun c hc huPos => (hLiveCell c hc idx.2.2 hs' huPos).2.1)
              have hS2LePhi : S2 ≤ PhiSq idx j :=
                le_trans hS2Bound (le_trans (add_le_add (mul_le_mul_of_nonneg_left hRawCap (by positivity)) le_rfl) hCapLePhi)
              have hS2Sq : 4 * S2 ^ 2 ≤ 4 * PhiSq idx j * S2 := by nlinarith only [hS2LePhi, hS2NN]
              have h36 : 36 * PhiSq idx j * S2 ≤ 36 * PhiSq idx j * ((2 * C_y) * S2r) + 72 * C_det * (PhiSq idx j) ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_left hS2Bound (show 0 ≤ 36 * PhiSq idx j by positivity)
                linarith only [h1]
              have hCdet2NN : 0 ≤ 32 * C_det ^ 2 * (PhiSq idx j) ^ 2 := by positivity
              linarith only [hSqSplit, hdESq, hBarSq, hS2Sq, h36, hCdet2NN]
          -- Take conditional expectation of `hPtSq`:
          have hCE : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) ω ≤
              36 * PhiSq idx j * ((2 * C_y) * μ.condExp ℱ j (fun ω' =>
                charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                  (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2) ω) +
              (72 * C_det + 32 * C_det ^ 2 + 2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) * (PhiSq idx j) ^ 2 +
              8 * ((2 * C_y) * M_raw_abs) ^ 2 * p_bad_step := by
            have hM : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) ω ≤
                μ.condExp ℱ j (fun ω' =>
                  (36 * PhiSq idx j * (2 * C_y)) * charEnergyStepL2Raw hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j
                      (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx.2.2 +
                  (72 * C_det + 32 * C_det ^ 2 + 2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) * (PhiSq idx j) ^ 2 +
                  (8 * ((2 * C_y) * M_raw_abs) ^ 2) * (if badEv j ω' then (1 : ℝ) else 0)) ω := by
              unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_)
                (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
              split_ifs with hH
              · by_cases hP : 0 < μ.prob ω'
                · refine mul_le_mul_of_nonneg_left ?_ hP.le
                  have := hPtSq ω' hH hP; linarith only [this]
                · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω'); simp [h0]
              · exact le_rfl
            rw [μ.condExp_add ℱ j, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, μ.condExp_const ℱ j _ ω hFib,
                μ.condExp_const_mul ℱ j] at hM
            have hB := mul_le_mul_of_nonneg_left (hCondBad j hj ω hjStop) (show 0 ≤ 8 * ((2 * C_y) * M_raw_abs) ^ 2 by positivity)
            linarith only [hM, hB]
          have hRaw := hItoRawLe idx j hj hs' ω hjStop
          -- Bound the 4 resulting terms each by `W0 ^ 2 / (128 * (n : ℝ) * R_F)`:
          have hW0SqOverPhij : Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) ≤ W0 ^ 2 / PhiSq idx j := by
            rw [le_div_iff₀ hPhijPos]
            have hM := mul_le_mul hPhi0SqLo hPhiSqGrowth hPhijPos.le (by positivity)
            have hP : (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) =
                (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by rw [← Real.rpow_add hnPos]; congr 1; ring
            have hM2 := mul_le_mul_of_nonneg_left hPhiSqGrowth (show 0 ≤ Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) by positivity)
            have hP2 : (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) =
                (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by rw [← Real.rpow_add hnPos]; congr 1; ring
            have hM3 := mul_le_mul_of_nonneg_right hPhi0SqLo hW0Pos.le
            rw [← sq, ← hP2] at hM3
            linarith only [hM2, hM3,
              show Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * ((n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1) * W0) =
                (Φ_lo_c ^ 2 * ((n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 10 : ℝ) * p.eta1))) * W0 by ring]
          have hQ1 : 36 * PhiSq idx j * (2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ≤
              W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
            have hCoef : 9216 * C_ito_1 / Φ_lo_c ^ 2 ≤ C_m_big * (Real.log (n : ℝ)) ^ 2 := by
              have h1 : 4096 * C_ito_1 / Φ_lo_c ^ 2 ≤ C_m_big := by
                have hDen : c0_min * Φ_lo_min ≤ Φ_lo_c ^ 2 := by nlinarith only [hc0MinLe1, hPhiLoMinLe2, hPhiLoMinPos]
                exact le_trans (div_le_div₀ (by positivity) (by nlinarith only [hCito1NN, hCdet1NN, sq_nonneg (5 * p.c0)])
                  (mul_pos hc0MinPos hPhiLoMinPos) hDen) hCm13
              have h4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
              have hM := mul_le_mul h1 h4 (by norm_num) (by positivity)
              linarith only [hM, show 9216 * C_ito_1 / Φ_lo_c ^ 2 ≤ 4096 * C_ito_1 / Φ_lo_c ^ 2 * 4 by
                have h0 : 0 ≤ C_ito_1 / Φ_lo_c ^ 2 := by positivity
                linarith only [h0,
                  show 9216 * C_ito_1 / Φ_lo_c ^ 2 = 9216 * (C_ito_1 / Φ_lo_c ^ 2) by ring,
                  show 4096 * C_ito_1 / Φ_lo_c ^ 2 * 4 = 16384 * (C_ito_1 / Φ_lo_c ^ 2) by ring]]
            have hExp : δ_min ≤ (946 / 1000 : ℝ) * certEps0 - (37 / 30 : ℝ) * p.eta1 :=
              le_trans hδMinLe2 (by have hc0 : certEps0 = 3999 / 4000000 := rfl; rw [hc0]; linarith only [hEtaSmall, hEtaPos])
            have hB : (9216 * C_ito_1 / Φ_lo_c ^ 2) * (Real.log (n : ℝ)) ^ 5 ≤
                (n : ℝ) ^ ((946 / 1000 : ℝ) * certEps0 - (37 / 30 : ℝ) * p.eta1) := by
              calc _ ≤ (C_m_big * (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 5 := mul_le_mul_of_nonneg_right hCoef (by positivity)
                _ = C_m_big * (Real.log (n : ℝ)) ^ 7 := by rw [mul_assoc, ← pow_add]
                _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left (hLogPowGe 7 (by omega)) (by positivity)
                _ ≤ _ := hPowSub _ hExp
            have hM := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnPos.le (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0))
            rw [← Real.rpow_add hnPos] at hM
            have hExpEq : (946 / 1000 : ℝ) * certEps0 - (37 / 30 : ℝ) * p.eta1 + (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) =
                -(9 / 10 : ℝ) * p.eta1 := by ring
            rw [hExpEq] at hM
            have hM2 := le_trans (mul_le_mul_of_nonneg_left hM (sq_nonneg Φ_lo_c)) hW0SqOverPhij
            have hM3 := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ PhiSq idx j / (128 * (n : ℝ) * R_F) by positivity)
            have hEqL : PhiSq idx j / (128 * (n : ℝ) * R_F) * (Φ_lo_c ^ 2 * ((9216 * C_ito_1 / Φ_lo_c ^ 2) * (Real.log (n : ℝ)) ^ 5 *
                (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0))) =
                36 * PhiSq idx j * (2 * C_ito_1 * (n : ℝ) ^ (p.eta1 / 3 - (946 / 1000 : ℝ) * certEps0) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by
              unfold R_F charRF; field_simp [hPhiLoCPos.ne', hnPos.ne', hLogPos.ne'] <;> ring
            have hEqR : PhiSq idx j / (128 * (n : ℝ) * R_F) * (W0 ^ 2 / PhiSq idx j) = W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
              field_simp [hPhijPos.ne', hnPos.ne', hRFPos.ne']
            linarith only [hM3, hEqL, hEqR]
          have hQ2 : (72 * C_det + 32 * C_det ^ 2 + 2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) * (PhiSq idx j) ^ 2 ≤
              W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
            have hCdetLe1 : C_det ≤ 1 := by
              have h1 : C_det_1 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
                have h1' : C_det_1 ≤ C_m_big := by
                  have hD := div_le_div₀ (by positivity) (by nlinarith only [hS2CapNN, hCdet1NN, sq_nonneg (5 * p.c0)] :
                    C_det_1 ≤ 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1)) hPhiLoMinPos hPhiLoMinLe1
                  rw [div_one] at hD; exact le_trans hD hCm12
                have hδ2 : δ_min ≤ 2 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
                calc _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul h1' (hLogPowGe 2 (by omega)) (by positivity) (by positivity)
                  _ ≤ (n : ℝ) ^ (2 : ℝ) := hPowSub 2 hδ2
                  _ = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
              refine le_trans hCdetLe ?_; rw [div_pow, mul_div_assoc', div_le_one (sq_pos_of_pos hnPos)]; exact h1
            have hBr : 72 * C_det + 32 * C_det ^ 2 + 2 * (5 * p.c0) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤
                (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
              have hC0 : 0 ≤ C_det := hCdetNN
              have hSq : C_det ^ 2 ≤ C_det := by nlinarith only [hC0, hCdetLe1]
              linarith only [hSq, hCdetLe]
            have hPhi2Sq : (PhiSq idx j) ^ 2 ≤ (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * W0 ^ 2 := by
              have hSq := pow_le_pow_left₀ hPhijPos.le hPhiSqGrowth 2
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le] at hSq
              have hE : (3 / 10 : ℝ) * p.eta1 * (2 : ℕ) = (6 / 10 : ℝ) * p.eta1 := by push_cast; ring
              rwa [hE] at hSq
            have hCoef : 128 * (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) ≤ C_m_big * (Real.log (n : ℝ)) ^ 2 := by
              have h1 : 4096 * (C_det_1 + (5 * p.c0) ^ 2) ≤ C_m_big := by
                have hD := div_le_div₀ (by positivity) (by nlinarith only [hS2CapNN, hCdet1NN, sq_nonneg (5 * p.c0)] :
                  4096 * (C_det_1 + (5 * p.c0) ^ 2) ≤ 4096 * (C_s2_cap + C_det_1 + (5 * p.c0) ^ 2 + 1)) hPhiLoMinPos hPhiLoMinLe1
                rw [div_one] at hD; exact le_trans hD hCm12
              have h4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
              have hM := mul_le_mul h1 h4 (by norm_num) (by positivity)
              linarith only [hM, show 128 * (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) ≤ 4096 * (C_det_1 + (5 * p.c0) ^ 2) * 4 by
                nlinarith only [hCdet1NN, sq_nonneg (5 * p.c0)]]
            have hExp : δ_min ≤ 1 - (6 / 10 : ℝ) * p.eta1 := le_trans hδMinLe1 (by linarith only [hEtaSmall])
            have hB : 128 * (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (1 - (6 / 10 : ℝ) * p.eta1) := by
              calc _ ≤ (C_m_big * (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 4 := mul_le_mul_of_nonneg_right hCoef (by positivity)
                _ = C_m_big * (Real.log (n : ℝ)) ^ 6 := by rw [mul_assoc, ← pow_add]
                _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left (hLogPowGe 6 (by omega)) (by positivity)
                _ ≤ _ := hPowSub _ hExp
            have hM := mul_le_mul_of_nonneg_left hB (show 0 ≤ (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * W0 ^ 2 / (128 * ((n : ℝ) ^ 2) * R_F) by positivity)
            have hEqL : (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * W0 ^ 2 / (128 * ((n : ℝ) ^ 2) * R_F) *
                (128 * (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) * (Real.log (n : ℝ)) ^ 4) =
                (104 * C_det_1 + 2 * (5 * p.c0) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * W0 ^ 2) := by
              unfold R_F charRF; field_simp [hnPos.ne', hLogPos.ne'] <;> ring
            have hEqR : (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * W0 ^ 2 / (128 * ((n : ℝ) ^ 2) * R_F) * (n : ℝ) ^ (1 - (6 / 10 : ℝ) * p.eta1) =
                W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
              have hP1 : (n : ℝ) ^ ((6 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ (1 - (6 / 10 : ℝ) * p.eta1) = (n : ℝ) := by
                rw [← Real.rpow_add hnPos, show (6 / 10 : ℝ) * p.eta1 + (1 - (6 / 10 : ℝ) * p.eta1) = 1 by ring, Real.rpow_one]
              rw [div_mul_eq_mul_div, mul_right_comm _ (W0 ^ 2), hP1]
              field_simp [hnPos.ne', hRFPos.ne'] <;> ring
            have hComb := mul_le_mul hBr hPhi2Sq (sq_nonneg _) (by positivity)
            linarith only [hComb, hM, hEqL, hEqR]
          have hQ34 : 36 * PhiSq idx j * ((2 * C_y) * M_raw_abs * p_bad_step) +
              8 * ((2 * C_y) * M_raw_abs) ^ 2 * p_bad_step ≤ W0 ^ 2 / (64 * (n : ℝ) * R_F) := by
            have hGe1 : (1 : ℝ) ≤ (2 * C_y) * ((160000 : ℝ) * twoPowD) := by
              have hCy1 : (1 : ℝ) ≤ 2 * C_y := h2CyGe1
              nlinarith only [h2D1, hCy1]
            have hPow10_a : (n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 10 := by
              have h1 : (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ (4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall])
              have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 4
              rw [h4] at h1
              have hM := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 by positivity)
              linarith only [hM, show (n : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 10 by ring]
            have hPow10_b : (n : ℝ) ^ 5 * (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 10 := by
              have h1 : (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaSmall])
              have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
              rw [h2] at h1
              have hM := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) ^ 5 * (n : ℝ) * (n : ℝ) ^ 2 by positivity)
              linarith only [hM, show (n : ℝ) ^ 5 * (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 10 by ring]
            have hQ3 : 36 * PhiSq idx j * ((2 * C_y) * M_raw_abs * p_bad_step) ≤ W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
              have hCL : 4608 * ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 2 ≤ C_exp_big := by
                have h1 : (2 * C_y) * ((160000 : ℝ) * twoPowD) ≤ (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 := by nlinarith only [hGe1]
                have hDen : c0_min * Φ_lo_min ≤ Φ_lo_c ^ 2 := by nlinarith only [hc0MinLe1, hPhiLoMinLe2, hPhiLoMinPos]
                have hNum : 4608 * ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) ≤
                    16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 := by
                  have hM := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (10594 : ℝ) * K_ref * twoPowD * 20 by positivity)
                  nlinarith only [hM, show 0 ≤ (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20) by positivity]
                have hD := div_le_div₀ (by positivity) hNum (mul_pos hc0MinPos hPhiLoMinPos) hDen
                dsimp only [C_exp_big]; rw [K.hCexpBigEq]; linarith only [hD]
              have hP : (2 * C_y) * M_raw_abs * p_bad_step ≤
                  ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
                have h1 := mul_le_mul hMrawPoly hPbadPoly hPbadNN (by positivity)
                have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_y by positivity)
                linarith only [h2, show (2 * C_y) * (((160000 : ℝ) * twoPowD * (n : ℝ) ^ 2) *
                    (((10594 : ℝ) * K_ref * twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)))) =
                  ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) by ring]
              have hSm : (4608 * ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 2) *
                  ((n : ℝ) ^ 3 * (n : ℝ) * R_F * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) ≤ 1 := by
                have hR : (n : ℝ) ^ 3 * (n : ℝ) * R_F * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 10 :=
                  le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRFLeN2 (by positivity)) (by positivity)) hPow10_a
                exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hCL hR (by positivity) (by positivity)) (Real.exp_pos _).le)
                  (le_trans hExpMaster.le (by norm_num))
              have hM := mul_le_mul_of_nonneg_left hSm (show 0 ≤ PhiSq idx j / (128 * (n : ℝ) * R_F) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1)) by positivity)
              have hEqL : PhiSq idx j / (128 * (n : ℝ) * R_F) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1)) *
                  ((4608 * ((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 2) *
                    ((n : ℝ) ^ 3 * (n : ℝ) * R_F * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) =
                  36 * PhiSq idx j * (((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) := by
                have hP0 : (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1) = 1 := by
                  rw [← Real.rpow_add hnPos, show -(9 / 10 : ℝ) * p.eta1 + (9 / 10 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero]
                have hCancel : (1 / (128 * (n : ℝ) * R_F) * Φ_lo_c ^ 2) * (4608 / Φ_lo_c ^ 2) * ((n : ℝ) * R_F) = 36 := by
                  field_simp [hPhiLoCPos.ne', hnPos.ne', hRFPos.ne'] <;> ring
                calc _ = ((1 / (128 * (n : ℝ) * R_F) * Φ_lo_c ^ 2) * (4608 / Φ_lo_c ^ 2) * ((n : ℝ) * R_F)) *
                      ((n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((9 / 10 : ℝ) * p.eta1)) *
                      (PhiSq idx j * (((2 * C_y) * ((160000 : ℝ) * twoPowD) * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                        ((n : ℝ) ^ 3) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)))) := by ring
                  _ = _ := by rw [hCancel, hP0, mul_one]; ring
              have hRhs : PhiSq idx j / (128 * (n : ℝ) * R_F) * (Φ_lo_c ^ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * p.eta1)) * 1 ≤ W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
                rw [mul_one]
                have h1 := mul_le_mul_of_nonneg_left hW0SqOverPhij (show 0 ≤ PhiSq idx j / (128 * (n : ℝ) * R_F) by positivity)
                have hEq : PhiSq idx j / (128 * (n : ℝ) * R_F) * (W0 ^ 2 / PhiSq idx j) = W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
                  field_simp [hPhijPos.ne', hnPos.ne', hRFPos.ne']
                linarith only [h1, hEq]
              have hM0 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 36 * PhiSq idx j by positivity)
              linarith only [hM0, hM, hEqL, hRhs]
            have hQ4 : 8 * ((2 * C_y) * M_raw_abs) ^ 2 * p_bad_step ≤ W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
              have hW0SqLo : Φ_lo_c ^ 4 * (n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1) ≤ W0 ^ 2 := by
                have hSq := pow_le_pow_left₀ (by positivity) hPhi0SqLo 2
                rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le] at hSq
                have hE : -(6 / 10 : ℝ) * p.eta1 * (2 : ℕ) = -(12 / 10 : ℝ) * p.eta1 := by push_cast; ring
                rwa [hE] at hSq
              have hCL : 1024 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 4 ≤ C_exp_big := by
                have hDen : c0_min * Φ_lo_min ≤ Φ_lo_c ^ 4 := by nlinarith only [hc0MinLe1, hPhiLoMinLe4, hPhiLoMinPos]
                have hNum : 1024 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) ≤
                    16384 * (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * (10594 : ℝ) * K_ref * twoPowD * 20 := by
                  have : 0 ≤ (2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20) := by positivity
                  linarith only [this]
                have hD := div_le_div₀ (by positivity) hNum (mul_pos hc0MinPos hPhiLoMinPos) hDen
                dsimp only [C_exp_big]; rw [K.hCexpBigEq]; linarith only [hD]
              have hP : 8 * ((2 * C_y) * M_raw_abs) ^ 2 * p_bad_step ≤
                  8 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 5) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
                have hSq := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hMrawPoly (show 0 ≤ 2 * C_y by positivity)) 2
                have h1 := mul_le_mul hSq hPbadPoly hPbadNN (by positivity)
                have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
                linarith only [h2, show 8 * (((2 * C_y) * ((160000 : ℝ) * twoPowD * (n : ℝ) ^ 2)) ^ 2 *
                    (((10594 : ℝ) * K_ref * twoPowD * 20) * (n : ℝ) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)))) =
                  8 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 5) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) by ring]
              have hSm : (1024 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 4) *
                  ((n : ℝ) ^ 5 * (n : ℝ) * R_F * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) ≤ 1 := by
                have hR : (n : ℝ) ^ 5 * (n : ℝ) * R_F * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 10 :=
                  le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRFLeN2 (by positivity)) (by positivity)) hPow10_b
                exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hCL hR (by positivity) (by positivity)) (Real.exp_pos _).le)
                  (le_trans hExpMaster.le (by norm_num))
              have hM := mul_le_mul_of_nonneg_left hSm (show 0 ≤ (Φ_lo_c ^ 4 * (n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1)) / (128 * (n : ℝ) * R_F) by positivity)
              have hEqL : (Φ_lo_c ^ 4 * (n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1)) / (128 * (n : ℝ) * R_F) *
                  ((1024 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) / Φ_lo_c ^ 4) *
                    ((n : ℝ) ^ 5 * (n : ℝ) * R_F * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1)) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) =
                  8 * ((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                    ((n : ℝ) ^ 5) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) := by
                have hP0 : (n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1) = 1 := by
                  rw [← Real.rpow_add hnPos, show -(12 / 10 : ℝ) * p.eta1 + (12 / 10 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero]
                have hCancel : (Φ_lo_c ^ 4 / (128 * (n : ℝ) * R_F)) * (1024 / Φ_lo_c ^ 4) * ((n : ℝ) * R_F) = 8 := by
                  field_simp [hPhiLoCPos.ne', hnPos.ne', hRFPos.ne'] <;> ring
                calc _ = ((Φ_lo_c ^ 4 / (128 * (n : ℝ) * R_F)) * (1024 / Φ_lo_c ^ 4) * ((n : ℝ) * R_F)) *
                      ((n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1) * (n : ℝ) ^ ((12 / 10 : ℝ) * p.eta1)) *
                      (((2 * C_y) ^ 2 * ((160000 : ℝ) * twoPowD) ^ 2 * ((10594 : ℝ) * K_ref * twoPowD * 20)) *
                        ((n : ℝ) ^ 5) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2))) := by ring
                  _ = _ := by rw [hCancel, hP0, mul_one]; ring
              have hRhs : (Φ_lo_c ^ 4 * (n : ℝ) ^ (-(12 / 10 : ℝ) * p.eta1)) / (128 * (n : ℝ) * R_F) * 1 ≤ W0 ^ 2 / (128 * (n : ℝ) * R_F) := by
                rw [mul_one]; exact div_le_div_of_nonneg_right hW0SqLo (by positivity)
              linarith only [hP, hM, hEqL, hRhs]
            linarith only [hQ3, hQ4, show W0 ^ 2 / (64 * (n : ℝ) * R_F) = W0 ^ 2 / (128 * (n : ℝ) * R_F) + W0 ^ 2 / (128 * (n : ℝ) * R_F) by ring]
          have hMraw := mul_le_mul_of_nonneg_left hRaw (show 0 ≤ 36 * PhiSq idx j by positivity)
          linarith only [hCE, hMraw, hQ1, hQ2, hQ34,
            show W0 ^ 2 / (32 * (n : ℝ) * R_F) = W0 ^ 2 / (128 * (n : ℝ) * R_F) + W0 ^ 2 / (128 * (n : ℝ) * R_F) + W0 ^ 2 / (64 * (n : ℝ) * R_F) by ring]
        · -- Stage already retired (`¬ (certStageOfStep n (j+1)).1 ≤ idx.2.2.1`): increment is identically `0`!
          have hZeroFn : (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) = fun _ => (0 : ℝ) := by
            funext ω'
            have h1 : liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
                liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx (j + 1) ω' -
                liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx j ω' := by
              unfold liftPrefixProc; dsimp only [N, Z_pref, charZPref, p, RB2, PhiSq]; split_ifs <;> first | omega | ring
            rw [h1, charEnergyIntFrozenExcess_step_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx hj ω', if_neg hs']; ring
          rw [hZeroFn, μ.condExp_const ℱ j 0 ω hFib]; positivity
    · positivity
  change (∑ j ∈ Finset.range k,
      if k' + 1 ≤ j ∧ j < prefixStop rStopEff ω ∧
          (∀ m ∈ Finset.Icc (k' + 1) j,
            -W_crit idx m < liftPrefixProc Z_pref idx m ω ∧ liftPrefixProc Z_pref idx m ω < 0) then
        μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
          (fun ω' => (liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ^ 2) ω
      else 0) ≤ ν_quad idx k'
  calc _ ≤ ∑ _j ∈ Finset.range k, (W0 ^ 2 / (32 * (n : ℝ) * R_F)) := Finset.sum_le_sum fun j hj => by convert hEachJ j hj
    _ = (k : ℝ) * (W0 ^ 2 / (32 * (n : ℝ) * R_F)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) * (W0 ^ 2 / (32 * (n : ℝ) * R_F)) :=
          mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hkN) hNLe2n) (by positivity)
    _ = ν_quad idx k' := by dsimp only [ν_quad, W0]; change _ = (PhiSq idx 0) ^ 2 / (16 * R_F); field_simp [hnPos.ne', hRFPos.ne'] <;> ring


private lemma detSiteDriftErrBudget_mono
    {D p1 p2 r1 r2 H b1 b2 P t : ℝ}
    (hD : 0 ≤ D) (hp : p1 ≤ p2)
    (hr1 : 0 ≤ r1) (hr : r1 ≤ r2)
    (hH : 0 ≤ H) (hb1 : 0 ≤ b1) (hb : b1 ≤ b2)
    (hP : 0 ≤ P) (ht : 0 ≤ t) :
    detSiteDriftErrBudget D p1 r1 H b1 P t ≤ detSiteDriftErrBudget D p2 r2 H b2 P t := by
  unfold detSiteDriftErrBudget
  have hrSq : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ hr1 hr 2
  have h1 : D * p1 ≤ D * p2 := mul_le_mul_of_nonneg_left hp hD
  have h2 : (H + b1) * (D * r1) ≤ (H + b2) * (D * r2) :=
    mul_le_mul (add_le_add le_rfl hb) (mul_le_mul_of_nonneg_left hr hD) (mul_nonneg hD hr1) (add_nonneg hH (le_trans hb1 hb))
  have h3 : D * D * (p1 + 3 * r1 ^ 2) ≤ D * D * (p2 + 3 * r2 ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hp (mul_le_mul_of_nonneg_left hrSq (by norm_num))) (mul_nonneg hD hD)
  have h4 : (H + P) * (D * r1 + H + b1) ≤ (H + P) * (D * r2 + H + b2) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr hD) le_rfl) hb) (add_nonneg hH hP)
  have h5a : 3 * H + b1 + 3 * D * r1 + 2 * P ≤ 3 * H + b2 + 3 * D * r2 + 2 * P := by
    have := mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD); linarith only [hb, this]
  have h5b : (3 * H + b1 + 3 * D * r1 + 2 * P) * r1 ≤ (3 * H + b2 + 3 * D * r2 + 2 * P) * r2 :=
    mul_le_mul h5a hr hr1 (by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD) (le_trans hr1 hr)
      linarith only [hH, hb1, hb, hP, this])
  have h5 : t * (D * (p1 + (3 * H + b1 + 3 * D * r1 + 2 * P) * r1) + D * D * (p1 + 3 * r1 ^ 2)) ≤
      t * (D * (p2 + (3 * H + b2 + 3 * D * r2 + 2 * P) * r2) + D * D * (p2 + 3 * r2 ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp h5b) hD) h3) ht
  linarith only [h1, h2, h3, h4, h5]

private lemma div_cancel_3_half {A B C D : ℝ} (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
    3 * A * C * D / ((1 / 2 : ℝ) * B * C * D) = (6 / B) * A := by
  field_simp [hB, hC, hD] <;> ring

private lemma div_cancel_q0_q1 {x NB q0 q1 : ℝ} (hNB : NB ≠ 0) (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) :
    x / (NB * q1) = (q0 / q1) * (x / (NB * q0)) := by
  field_simp [hNB, hq0, hq1] <;> ring

private lemma div_cancel_n_NB {n NB L : ℝ} (hn : n ≠ 0) (hNB : NB ≠ 0) :
    320000 / (n * NB) * (NB * (24 * n ^ 2 * L)) = 320000 * 24 * n * L := by
  field_simp [hn, hNB] <;> ring

private lemma prod_div_cancel_gamma3 {u pA n2 N2 qH Q2 : ℝ} (hN2 : N2 ≠ 0) (hQ2 : Q2 ≠ 0) :
    (u * pA / Q2) * (n2 * qH) = u * ((pA * n2 / N2) * (N2 * qH / Q2)) := by
  field_simp [hN2, hQ2] <;> ring

private lemma prod_div_cancel_gamma {u pA n2 N2 qH Q2 : ℝ} (hu : u ≠ 0) (hN2 : N2 ≠ 0) (hQ2 : Q2 ≠ 0) :
    (u * pA / Q2) * (n2 * qH / u) = (pA * n2 / N2) * (N2 * qH / Q2) := by
  field_simp [hu, hN2, hQ2] <;> ring

private lemma sub_one_div_eq {a b : ℝ} (hb : b ≠ 0) : a / b - 1 = (a - b) / b := by
  field_simp [hb]


set_option maxHeartbeats 3200000 in
private theorem charEnergy_yDrift_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (idx : CharEnergyIdx D₀) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hs' : (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjStop : j < prefixStop (orFailureRule rStop ruleStateAborted) ω)
    (hFib : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).fiberProb
      (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))) j ω ≠ 0)
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hInvSt : StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).toProcessState)
    (hNotQJ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n)
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotSHatJ : ¬ ruleGloEgloSHat certScheduleBaseActual (by omega : 0 < n) M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloCS certScheduleBaseActual q n)
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hOpenLoAll : ∀ t : Fin (j + 1), ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur t.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 t.1 c ≤
      (((pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ t).openSet ∩
        paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) ∧
      ((pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ t).openSet ∩
        paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQHatAll : ∀ t : Fin (j + 1), ∀ c₁ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur t.1,
      ∀ ij : Fin (egloMicroGridM certScheduleBaseActual n) × Fin (egloMicroGridM certScheduleBaseActual n),
      ∀ (a₀ : NonTrivCharIdx D₀) (isIm₀ : Bool),
      (∑ σ₁ : Band1StateSig certScheduleBaseActual.R0,
        |egloQHat (by omega : 0 < n) certScheduleBaseActual.R0 M_dir (egloMicroGridM_pos certScheduleBaseActual n) D₀
          (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ t) ⟨c₁, ij.1, ij.2⟩ σ₁ a₀ isIm₀|) ≤
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1 t.1 c₁ *
        (egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n t.1) ^ ((6 : ℝ) / 5) *
          egloScaleB n (egloMicroGridM certScheduleBaseActual n)))
    (hQGe : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      charQMin E.R.K n ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c').card : ℝ))
    (hCQeClock : egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      E.R.K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1))
    (hcQ1 : egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c →
      ∀ ij ∈ fullMicroSquares hn p.R0 M_dir hm c,
      (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 →
      ∀ σ : Band1StateSig p.R0,
        let B : MicroSubCell p.R0 m := ⟨c, ij.1, ij.2⟩
        let NB := ((microSubCellPts hn p.R0 M_dir hm B).card : ℝ)
        let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
        let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (j + 1) c
        let rC : PaperBand1DirIdx p.R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let y0 : Band1StateSig p.R0 → ℝ := charYVec hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st B idx.1 idx.2.1
        |μ.condExp ℱ j (fun ω' =>
            charYVec hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ -
            charYVec hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B idx.1 idx.2.1 σ) ω +
          (q0 / q1) * (egloCharMigIntScalar hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st B idx.1 idx.2.1 / NB) *
            band1SigProbStep M_dir n j c σ| ≤
          3 * |metzlerOp rC y0 σ - y0 σ| + charFRemE E.R.K n * |y0 σ| + charFRemS E.R.K n j + charFRemRho E.R.K n j := by
  intro p hn N RB2 m hm spec μ ℱ st
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rStopEff := orFailureRule rStop ruleStateAborted
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F : ℝ := charRF n
  let qSl_min : ℝ := charQSlMin n
  let N_B_lo : ℝ := charNBLo n
  let K := E.R.K
  let c_beta := K.c_beta; let K_ref := K.K_ref; let K_bdy := K.K_bdy
  let D_r := K.D_r; let twoPowD := K.twoPowD; let C_force := K.C_force; let C_y := K.C_y
  let C_area1 := K.C_area1; let C_st_ceil := K.C_st_ceil
  let Φ_lo_c := K.Φ_lo_c; let Φ_lo_min := K.Φ_lo_min; let c0_min := K.c0_min; let K_ch := K.K_ch
  let C_bdy_tot := K.C_bdy_tot; let C_osc_tot := K.C_osc_tot
  let C_v1 := K.C_v1; let C_β1 := K.C_β1; let C_step_rate := K.C_step_rate; let C_ov_rate := K.C_ov_rate
  let C_dqc_tot := K.C_dqc_tot; let C_err_1 := K.C_err_1; let C_mig_rem_1 := K.C_mig_rem_1
  let C_mic_1 := K.C_mic_1; let C_mac_1 := K.C_mac_1; let C_ito_1 := K.C_ito_1
  let C_s2_cap := K.C_s2_cap; let C_det_1 := K.C_det_1
  let C_m_big := K.C_m_big; let δ_min := K.δ_min; let C_exp_big := K.C_exp_big
  let R1_tot := charR1Tot K n; let ε_v := charEpsV K n; let ε_β := charEpsBeta K n
  let Δ_max := charDeltaMax K n; let ε_stk_n := charEpsStkN C_stk A_stk n
  let B_micro := charBmicro K n; let B_macro := charBmacro K n
  let badEv := charBadEv K hn3; let p_bad_step := charPBadStep K n
  let C_det := charCDet K n; let S2_raw_cap := charS2RawCap K n; let M_raw_abs := charMRawAbs K n
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have huMaxPos : 0 < p.uMax := by rw [certScheduleBaseActual_uMax]; norm_num
  have hM := E.R.hM; have hDiv80k := E.R.hDiv80k; have hD₀ := E.R.hD₀
  have hMSize := E.R.hMSize; have hCstk := E.R.hCstk
  have hCovCore := E.R.hCovCore; have hCovExt := E.R.hCovExt; have hCovQ := E.R.hCovQ
  have hCovQHat := E.R.hCovQHat; have hCovSHat := E.R.hCovSHat; have hCovChar := E.R.hCovChar
  have hStk := E.R.hStk; have hCovEmpty := E.R.hCovEmpty; have hStopEffLe := E.R.hStopEffLe
  have hRB2Pos := E.R.hRB2Pos; have hR0RB2 := E.R.hR0RB2; have hRB2LeN := E.R.hRB2LeN
  have hRB2Lo := E.R.hRB2Lo; have hRB2Hi := E.R.hRB2Hi; have hLogGe2 := E.R.hLogGe2
  have hmGe1 := E.R.hmGe1; have hmLeN := E.R.hmLeN; have hmLo := E.R.hmLo; have hmHi := E.R.hmHi
  have hScaleLe4 := E.R.hScaleLe4; have hScaleRatio := E.R.hScaleRatio
  have hnSize := E.R.hnSize; have hStepLip := E.R.hStepLip
  have hQSlN := E.R.hQSlN; have hActN := E.R.hActN; have hTgtLt1 := E.R.hTgtLt1
  have hLineSum := E.R.hLineSum; have hGeomN := E.R.hGeomN; have hAreaN := E.R.hAreaN
  have hNonEmptyScale := E.R.hNonEmptyScale; have hTolCalN := E.R.hTolCalN
  have hGrazN := E.R.hGrazN; have hδYLeLog := E.R.hδYLeLog; have hPthinLe1 := E.R.hPthinLe1
  have hLogBig := E.R.hLogBig; have hPowMaster := E.R.hPowMaster; have hExpMaster := E.R.hExpMaster
  have hDirCap := E.R.hDirCap; have hBetaLoLe := E.R.hBetaLoLe; have hNLe2n := E.R.hNLe2n
  have hcBetaPos : 0 < c_beta := K.hcBetaPos; have hcBetaLe1 : c_beta ≤ 1 := K.hcBetaLe1; have hKrefPos : 0 < K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K_bdy : ℝ) := K.hKbdyPos; have hDrNN : 0 ≤ D_r := K.hDrNN; have h2DPos : 0 < twoPowD := K.h2DPos; have h2D1 : (1 : ℝ) ≤ twoPowD := K.h2D1
  have hCforcePos : 0 < C_force := K.hCforcePos; have hCyPos : 0 < C_y := K.hCyPos; have h2CyGe1 : (1 : ℝ) ≤ 2 * C_y := K.h2CyGe1
  have hcCellPos : 0 < c_cell := K.hcCellPos; have hCarea0 : 0 ≤ C_area := K.hCarea0; have hCarea1Ge : C_area ≤ C_area1 := K.hCarea1Ge
  have hCarea1Pos : 0 < C_area1 := K.hCarea1Pos; have hCstCeilGe : (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) ≤ C_st_ceil := K.hCstCeilGe; have hCstCeilPos : 0 < C_st_ceil := K.hCstCeilPos
  have hEtaSmall : p.eta1 ≤ 1 / (10 ^ 14 : ℝ) := K.hEtaSmall; have hPhiLoCPos : 0 < Φ_lo_c := K.hPhiLoCPos; have hPhiLoMinPos : 0 < Φ_lo_min := K.hPhiLoMinPos
  have hPhiLoMinLe1 : Φ_lo_min ≤ 1 := K.hPhiLoMinLe1; have hPhiLoMinLe2 : Φ_lo_min ≤ Φ_lo_c ^ 2 := K.hPhiLoMinLe2; have hPhiLoMinLe4 : Φ_lo_min ≤ Φ_lo_c ^ 4 := K.hPhiLoMinLe4
  have hc0MinPos : 0 < c0_min := K.hc0MinPos; have hc0MinLe1 : c0_min ≤ 1 := K.hc0MinLe1; have hc0MinLeC0 : c0_min ≤ 0.04 * p.c0 := K.hc0MinLeC0
  have hKchPos : 0 < K_ch := K.hKchPos; have hCbdyTotNN : 0 ≤ C_bdy_tot := K.hCbdyTotNN; have hCoscTotNN : 0 ≤ C_osc_tot := K.hCoscTotNN
  have hCv1NN : 0 ≤ C_v1 := K.hCv1NN; have hCβ1NN : 0 ≤ C_β1 := K.hCβ1NN; have hStepRateNN : 0 ≤ C_step_rate := K.hStepRateNN
  have hCovNN : 0 ≤ C_ov_rate := K.hCovNN; have hCdqcTotNN : 0 ≤ C_dqc_tot := K.hCdqcTotNN; have hCmic1NN : 0 ≤ C_mic_1 := K.hCmic1NN
  have hCmac1NN : 0 ≤ C_mac_1 := K.hCmac1NN; have hCito1NN : 0 ≤ C_ito_1 := K.hCito1NN; have hS2CapNN : 0 ≤ C_s2_cap := K.hS2CapNN
  have hCdet1NN : 0 ≤ C_det_1 := K.hCdet1NN; have hCmBigPos : 0 < C_m_big := K.hCmBigPos; have hδMinPos : 0 < δ_min := K.hδMinPos
  have hδMinLe1 : δ_min ≤ p.eta1 / 30 := K.hδMinLe1; have hδMinLe2 : δ_min ≤ (94 / 100 : ℝ) * certEps0 - 2 * p.eta1 := K.hδMinLe2; have hCexpBigPos : 0 < C_exp_big := K.hCexpBigPos
  have hCm1 := K.hCm1; have hCm2 := K.hCm2; have hCm3 := K.hCm3; have hCm4 := K.hCm4
  have hCm5 := K.hCm5; have hCm6 := K.hCm6; have hCm7 := K.hCm7; have hCm8 := K.hCm8
  have hCm9 := K.hCm9; have hCm10 := K.hCm10; have hCm11 := K.hCm11; have hCm12 := K.hCm12; have hCm13 := K.hCm13
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  have hqSlMinPos : 0 < qSl_min := Real.exp_pos _
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hLogGe2]) hk
  have hPowSub : ∀ δ', δ_min ≤ δ' → C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hqSlMinEq := E.hqSlMinEq; have hNBLoGe := E.hNBLoGe
  have hNBLoPos : 0 < N_B_lo := lt_of_lt_of_le (by positivity) hNBLoGe
  have hNM1Le := E.hNM1Le; have hΔLe1 := E.hΔLe1
  have hBmicroNN := E.hBmicroNN; have hBmacroNN := E.hBmacroNN
  have hBmicroLe := E.hBmicroLe; have hBmacroLe := E.hBmacroLe
  have hCdetLe := E.hCdetLe; have hS2RawCapLe := E.hS2RawCapLe
  have hMrawPoly := E.hMrawPoly; have hPbadPoly := E.hPbadPoly; have hRFLeN2 := E.hRFLeN2
  have hRB2Ratio := E.hRB2Ratio; have hCareaDivHalf := E.hCareaDivHalf; have hAreaHalf := E.hAreaHalf
  have hGoodAtJ := E.hGoodAtJ; have hQStepAll := E.hQStepAll
  have hBand1Step := E.hBand1Step; have hDelAtJ := E.hDelAtJ
  have hΔNN : 0 ≤ Δ_max := by unfold Δ_max charDeltaMax; positivity
  have hEpsVNN : 0 ≤ ε_v := by unfold ε_v charEpsV; positivity
  have hEpsBNN : 0 ≤ ε_β := by unfold ε_β charEpsBeta; positivity
  have hR1TotNN : 0 ≤ R1_tot := by unfold R1_tot charR1Tot; have := certBand1RateConst_pos.le; positivity
  have hCdetNN : 0 ≤ C_det := by unfold C_det charCDet charDeltaMax charEpsBeta charEpsV; positivity
  have hPbadNN : 0 ≤ p_bad_step := by unfold p_bad_step charPBadStep charRF; positivity
  have hMrawNN : 0 ≤ M_raw_abs := by unfold M_raw_abs charMRawAbs charQSlMin; positivity
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  let s := certStageOfStep n j
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have ⟨_, hNotAb, hNonempty, hSlackAll, _, hLiveCell⟩ := hGoodAtJ j hj ω hjStop
  have hDelJ := hDelAtJ j hj ω hjStop
  let Q_min := charQMin K n
  have hTolPos : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hQMinPos : 0 < Q_min := by unfold Q_min charQMin; positivity
  let F_rem_E := charFRemE K n
  let F_rem_S_main := charFRemSMain K n j
  let F_rem_S_rem := charFRemSRem K n
  let F_rem_S := charFRemS K n j
  let F_rem_rho := charFRemRho K n j
  intro c hc huPos ij hij hBNe σ B NB q0 q1 rC y0
  have hNBPos : 0 < NB := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBNe)
  have hq0Pos : 0 < q0 := Real.exp_pos _
  have hq1Pos : 0 < q1 := Real.exp_pos _
  have hCNe : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := by
    intro h0; apply hBNe
    exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card (microSubCellPts_subset_cell hn p.R0 M_dir hm B))
  have ⟨hLive, hEx1⟩ := (hLiveCell c hc idx.2.2 hs' huPos).1 hCNe
  have hExJ : j ≤ paperRefinedCellExitTick n p.R0 c := le_trans (Nat.le_succ j) hEx1
  let Blive : LiveMicroCellIdx p.R0 M_dir m := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(c, ij), Finset.mem_product.mpr ⟨hc, Finset.mem_univ ij⟩, rfl⟩, hLive⟩⟩
  -- `egloScaleB / NB ≤ 2`, `q0 / q1 ≤ 3`, and `|st.openSet ∩ B| / (NB * q1) ≤ 12`:
  have hScaleDivNB : egloScaleB n m / NB ≤ 2 := by
    have hNBGe : (((n / m) ^ 2 : ℕ) : ℝ) ≤ NB := by
      dsimp only [NB, B]; rw [microSubCellPts_eq_square_of_mem_full hn p.R0 M_dir hm hij]
      exact_mod_cast (microSquarePts_card_bounds hn hm ij.1 ij.2).1
    rw [div_le_iff₀ hNBPos]; linarith only [hScaleRatio, hNBGe]
  have hQRatio3 : q0 / q1 ≤ 3 := (hQStepAll j hj c hc).1
  have hOpenB : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) ≤ 2 * egloScaleB n m * q0 := by
    have hOB := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 jF (pathPrefix ω jF) hNotQJ hcQ1 Blive hExJ
    dsimp only at hOB; rwa [hPtJ] at hOB
  have hOpenDiv : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) / (NB * q1) ≤ 12 := by
    have h1 := div_le_div_of_nonneg_right hOpenB (mul_pos hNBPos hq1Pos).le
    have hEq : 2 * egloScaleB n m * q0 / (NB * q1) = 2 * (egloScaleB n m / NB) * (q0 / q1) := by ring
    rw [hEq] at h1
    have h2 := mul_le_mul hScaleDivNB hQRatio3 (div_nonneg hq0Pos.le hq1Pos.le) (by norm_num)
    linarith only [h1, h2]
  let q3 := band1SigProbStep M_dir n j c σ * q0
  have hv0B := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := j) c σ
  have hq3NN : 0 ≤ q3 := mul_nonneg hv0B.1 hq0Pos.le
  have hq3Div : q3 / q1 ≤ 3 := by
    have h1 : q3 ≤ q0 := by dsimp only [q3]; nlinarith only [hv0B.2, hq0Pos]
    exact le_trans (div_le_div_of_nonneg_right h1 hq1Pos.le) hQRatio3
  -- Bound `osc_alpha` via `concreteAlphaDiscDerivGen_microCell_osc_le`:
  let osc_bd : ℝ := C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3))
  have hOscNN : 0 ≤ osc_bd := by dsimp only [osc_bd]; positivity
  have hOscPt : ∀ v v' : Fin n × Fin n, v ∈ microSubCellPts hn p.R0 M_dir hm B → v' ∈ microSubCellPts hn p.R0 M_dir hm B →
      |concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v -
       concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v'| ≤ osc_bd := by
    intro v v' hv hv'
    have hO := concreteAlphaDiscDerivGen_microCell_osc_le (by omega) p.R0 M_dir RB2 hRB2Pos hm
      (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir) hj.le B hv hv'
    have h1m : 1 / (m : ℝ) ≤ 1 / (n : ℝ) ^ (p.eta1 / 3) :=
      div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hnPos _) hmLo
    have h1RB : 1 / (RB2 : ℝ) ≤ 2 / (n : ℝ) ^ (p.eta1 / 3) := by
      have hP : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) ^ p.eta1 :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos])
      have hRB : (n : ℝ) ^ (p.eta1 / 3) / 2 ≤ (RB2 : ℝ) := by linarith only [hRB2Lo, hP]
      have hDiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hRB
      rwa [div_div_eq_mul_div, one_mul] at hDiv
    have h1RB2 : 1 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) := by
      have hRB1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
      have hSq : (n : ℝ) ^ (p.eta1 / 3) / 2 ≤ (RB2 : ℝ) ^ 2 := by
        have hP : (n : ℝ) ^ (p.eta1 / 3) ≤ (n : ℝ) ^ p.eta1 :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos])
        nlinarith only [hRB2Lo, hP, hRB1]
      have hD := div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hSq hLogPos.le)
      have hEq : 1 / ((n : ℝ) ^ (p.eta1 / 3) / 2 * Real.log (n : ℝ)) = 2 / ((n : ℝ) ^ (p.eta1 / 3) * Real.log (n : ℝ)) := by ring
      rw [hEq] at hD
      have hL2 : 2 / ((n : ℝ) ^ (p.eta1 / 3) * Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hM := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 by nlinarith only [hLogGe2])
          (Real.rpow_nonneg hnPos.le (p.eta1 / 3))
        linarith only [hM, show Real.log (n : ℝ) * ((n : ℝ) ^ (p.eta1 / 3) * Real.log (n : ℝ)) =
          (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (p.eta1 / 3) by ring]
      exact le_trans hD hL2
    have hL1 : (1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hLogPos]; nlinarith only [hLogGe2]
    have hL2 : (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hLogPos]; nlinarith only [hLogGe2]
    have hT1 : 96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) ≤
        (96 * 4) * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) := by
      have hM := mul_le_mul h1m hL1 (by positivity) (by positivity)
      have hM2 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 96)
      linarith only [hM2, show 96 * (1 / (n : ℝ) ^ (p.eta1 / 3) * (4 * Real.log (n : ℝ))) =
        (96 * 4) * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) by ring]
    have hT2 : 32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
        (32 * 4) * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) := by
      have hM := mul_le_mul h1RB hL2 (by positivity) (by positivity)
      have hM2 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 32)
      linarith only [hM2, show 32 * (2 / (n : ℝ) ^ (p.eta1 / 3) * (2 * Real.log (n : ℝ))) =
        (32 * 4) * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) by ring]
    have hT3 : 32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 32 * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) := by
      have hM := mul_le_mul_of_nonneg_left h1RB2 (by norm_num : (0 : ℝ) ≤ 32)
      linarith only [hM, show 32 * (1 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ))) = 32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) by ring]
    refine le_trans hO ?_; dsimp only [osc_bd, C_osc_tot]; rw [K.hCoscTotEq]
    have hSum : 96 * (1 / (m : ℝ)) * ((1 + Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ)) +
        32 * (1 / (RB2 : ℝ)) * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        32 / ((RB2 : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        (96 * 4 + 32 * 4 + 32) * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) := by linarith only [hT1, hT2, hT3]
    have hM := mul_le_mul_of_nonneg_left hSum (show 0 ≤ ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (51200000000 : ℝ) by positivity)
    linarith only [hM]
  -- Apply `egloBand3_char_drift_decomp_signed` and bound all 7 terms!
  have hB3 := egloBand3_char_drift_decomp_signed hn3 p.R0 M_dir RB2 D₀ hR0RB2 hm p.C0 p.uMax p.eta1 jF hj.le
    (pathPrefix ω jF) (by rw [hPtJ]; exact hInv1) (by rw [hPtJ]; exact hInvSt)
    (by rw [hPtJ]; exact hNonempty) (paperRefinedCellOfPt_mem_finset hn p.R0 M_dir)
    (div_nonneg hCarea0 hnPos.le) hOscNN hAreaHalf B hBNe σ idx.1 idx.2.1 hOscPt
  dsimp only at hB3; rw [hPtJ] at hB3
  -- Term 1 (`DS_hat`):
  have hTerm1 : (∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ idx.1 idx.2.1 -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ idx.1 idx.2.1|)) / (NB * q1) ≤
      F_rem_S_main := by
    have hDS := ds_hat_abs_err_le_of_not_egloSHat p hn M_dir RB2 D₀ (egloCS_pos p q (n := n) (by omega)).le
      hCareaDivHalf hcBetaPos jF hj (pathPrefix ω jF) hNotSHatJ hAreaHalf
      (fun c₂ _ => hBetaLoLe j hj.le c₂)
      (fun c₂ hc₂ => by have := hOpenLoAll (Fin.last j) c₂ hc₂; exact this) Blive idx.1 idx.2.1 hExJ
    dsimp only at hDS; rw [hPtJ, ← K.hKrefEq] at hDS
    have hDS' : (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ₃ idx.1 idx.2.1 -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ₃ idx.1 idx.2.1|)) ≤
        (K_ref ^ 2 * (640000 / c_beta)) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q0 := hDS
    have hSingle : (∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ idx.1 idx.2.1 -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ idx.1 idx.2.1|)) ≤
        (K_ref ^ 2 * (640000 / c_beta)) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q0 :=
      le_trans (Finset.single_le_sum
        (f := fun σ₃ : Band1StateSig p.R0 => ∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ₃ idx.1 idx.2.1 -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ₃ idx.1 idx.2.1|))
        (fun _ _ => Finset.sum_nonneg fun c₂ hc₂ =>
          mul_nonneg (div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ σ)) hDS'
    have hDiv := div_le_div_of_nonneg_right hSingle (mul_pos hNBPos hq1Pos).le
    have hEq : (K_ref ^ 2 * (640000 / c_beta)) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q0 / (NB * q1) =
        (K_ref ^ 2 * (640000 / c_beta)) * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((egloScaleB n m / NB) * (q0 / q1)) := by ring
    rw [hEq] at hDiv
    have hProd6 : (egloScaleB n m / NB) * (q0 / q1) ≤ 6 := by
      have := mul_le_mul hScaleDivNB hQRatio3 (div_nonneg hq0Pos.le hq1Pos.le) (by norm_num); linarith only [this]
    have hM := mul_le_mul_of_nonneg_left hProd6 (show 0 ≤ (K_ref ^ 2 * (640000 / c_beta)) * egloCS p q n *
      (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) by
      have := (egloCS_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
    unfold F_rem_S_main charFRemSMain; linarith only [hDiv, hM]
  -- Term 2 (`selfSumHat`):
  have hTerm2 : (∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ ∩
            paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) / (NB * q1) ≤ 12 / Q_min := by
    have hSumLe : (∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ ∩
            paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) ≤
        (1 / Q_min) * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) := by
      calc _ ≤ ∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / Q_min) * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) := by
              refine Finset.sum_le_sum fun c₂ hc₂ => mul_le_mul
                (div_le_div_of_nonneg_left (spec.hp0 j c₂ hc₂) hQMinPos (hQGe c₂ hc₂))
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))))
                (Nat.cast_nonneg _) (div_nonneg (spec.hp0 j c₂ hc₂) hQMinPos.le)
        _ = (∑ c₂ ∈ spec.A_cur j, spec.pCell j c₂) * ((1 / Q_min) * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (1 / Q_min) * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) := by rw [spec.hpSum j, one_mul]
    have hDiv := div_le_div_of_nonneg_right hSumLe (mul_pos hNBPos hq1Pos).le
    have hM := mul_le_mul_of_nonneg_left hOpenDiv (show 0 ≤ 1 / Q_min by positivity)
    linarith only [hDiv, hM,
      show (1 / Q_min) * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) / (NB * q1) =
        (1 / Q_min) * (((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) / (NB * q1)) by ring,
      show (1 / Q_min) * 12 = 12 / Q_min by ring]
  -- Term 3 (`egloWhRhoHat`) + Term 4 (`bdySq`):
  have hTerm34 : ((∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B idx.1 idx.2.1| *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ * q3)) +
      (∑ c₂ ∈ spec.A_cur j,
        let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij' =>
          (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij'.1, ij'.2⟩).Nonempty).filter fun ij' =>
          ¬ (microSquarePts hn hm ij'.1 ij'.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          |∑ ij' ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm idx.1 idx.2.1 c₁ ⟨c₂, ij'.1, ij'.2⟩ B *
            (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij'.1, ij'.2⟩ σ₂ idx.1 idx.2.1)| * q3))) / (NB * q1) ≤
      F_rem_rho := by
    have hRho := egloWhRhoHat_sum_err_le p hn3 M_dir RB2 D₀ hM hRB2Pos jF hj (pathPrefix ω jF)
      (egloCQ_pos p q (n := n) (by omega)).le hCareaDivHalf hcBetaPos hScaleRatio hAreaHalf
      (fun t c' _ => hBetaLoLe t.1 (le_trans (Nat.le_of_lt_succ t.2) hj.le) c')
      hOpenLoAll
      (fun t c₁ hc₁ ij₁ a₀ isIm₀ => by
        have hQ := hQHatAll ⟨t.1, Nat.lt_succ_of_lt t.2⟩ c₁ hc₁ ij₁ a₀ isIm₀; linarith only [hQ])
      B idx.1 idx.2.1 hq3NN
    dsimp only at hRho; rw [hPtJ, ← K.hKrefEq, ← K.hKbdyEq] at hRho
    -- Bound inner bracket in `hRho`: `≤ (48 + 33 * K_bdy) * (1 / n) * egloScaleB n m`!
    have hBrRho : 48 * (1 / (n : ℝ)) * egloScaleB n m +
        (K_bdy : ℝ) * (m : ℝ) *
          ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
           (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m ≤
        (48 + 33 * (K_bdy : ℝ)) * (1 / (n : ℝ)) * egloScaleB n m := by
      have hMNM : (m : ℝ) * ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hDivPos : 1 ≤ n / m := Nat.div_pos hmLeN hm
        have hNat : m * (n / m + 1) ≤ 2 * n := by
          have h1 := Nat.mul_div_le n m; have h2 := Nat.le_mul_of_pos_right m hDivPos; linarith only [h1, h2]
        exact_mod_cast hNat
      have hP1 : (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) ≤
          32 * (1 / (n : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1L : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hLogGe2]
        have hA := mul_le_mul hMNM h1L (by positivity) (by positivity)
        have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ 8 * (n : ℝ) by positivity)
        have hEqR : 32 * (1 / (n : ℝ)) * (((n : ℝ) ^ 3) * Real.log (n : ℝ)) = 8 * (n : ℝ) * (2 * (n : ℝ) * (2 * Real.log (n : ℝ))) := by
          field_simp [hnPos.ne'] <;> ring
        linarith only [hB, hEqR, show (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) =
          8 * (n : ℝ) * (((m : ℝ) * ((n / m + 1 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ))) by ring]
      have hP2 : (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) ≤ 1 * (1 / (n : ℝ)) := by
        have hRB2Sq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ (2 - 2 * p.eta1) := by
          have h1 : (n : ℝ) / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - p.eta1) := by
            have hEq : 2 * (n : ℝ) ^ (1 - p.eta1) = (n : ℝ) / ((n : ℝ) ^ p.eta1 / 2) := by
              rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hnPos _).ne']
            rw [hEq]; exact div_le_div_of_nonneg_left hnPos.le (by positivity) hRB2Lo
          have hSq := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le] at hSq
          have hE : (1 - p.eta1) * (2 : ℕ) = 2 - 2 * p.eta1 := by push_cast; ring
          rw [hE] at hSq; linarith only [hSq]
        have hNum : (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) ≤ 32 * (n : ℝ) ^ (2 - (5 / 3 : ℝ) * p.eta1) := by
          have hM := mul_le_mul hmHi (mul_le_mul_of_nonneg_left hRB2Sq (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
          have hPow : (n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (2 - 2 * p.eta1) = (n : ℝ) ^ (2 - (5 / 3 : ℝ) * p.eta1) := by
            rw [← Real.rpow_add hnPos]; congr 1; ring
          linarith only [hM, hPow, show 2 * (n : ℝ) ^ (p.eta1 / 3) * (4 * (4 * (n : ℝ) ^ (2 - 2 * p.eta1))) =
            32 * ((n : ℝ) ^ (p.eta1 / 3) * (n : ℝ) ^ (2 - 2 * p.eta1)) by ring]
        have h32 : (32 : ℝ) ≤ (n : ℝ) ^ ((5 / 3 : ℝ) * p.eta1) := by
          have hExp : δ_min ≤ (5 / 3 : ℝ) * p.eta1 := le_trans hδMinLe1 (by linarith only [hEtaPos])
          have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := one_le_pow₀ (by linarith only [hLogGe2])
          have h32C : (32 : ℝ) ≤ C_m_big := by linarith only [hCm2, hCbdyTotNN]
          calc (32 : ℝ) ≤ C_m_big * 1 := by linarith only [h32C]
            _ ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left hL1 (by positivity)
            _ ≤ _ := hPowSub _ hExp
        have hNumLe : 32 * (n : ℝ) ^ (2 - (5 / 3 : ℝ) * p.eta1) ≤ (n : ℝ) ^ 2 := by
          have hM := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hnPos.le (2 - (5 / 3 : ℝ) * p.eta1))
          rw [← Real.rpow_add hnPos, show (5 / 3 : ℝ) * p.eta1 + (2 - (5 / 3 : ℝ) * p.eta1) = 2 by ring] at hM
          have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
          rwa [h2] at hM
        rw [div_le_iff₀ (by positivity)]
        have hR : 1 * (1 / (n : ℝ)) * (((n : ℝ) ^ 3) * Real.log (n : ℝ)) = ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
          field_simp [hnPos.ne'] <;> ring
        rw [hR]; nlinarith only [hNum, hNumLe, hLogGe2, sq_nonneg (n : ℝ)]
      have hComb : (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
          (((n : ℝ) ^ 3) * Real.log (n : ℝ))) ≤ 33 * (1 / (n : ℝ)) := by
        have hEq : (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
            (((n : ℝ) ^ 3) * Real.log (n : ℝ))) =
            (m : ℝ) * (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ))) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) +
            (m : ℝ) * (4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) / (((n : ℝ) ^ 3) * Real.log (n : ℝ)) := by ring
        rw [hEq]; linarith only [hP1, hP2]
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hComb (Nat.cast_nonneg K_bdy)) (egloScaleB_pos n m).le
      linarith only [hM, show (K_bdy : ℝ) * ((m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
        (((n : ℝ) ^ 3) * Real.log (n : ℝ)))) * egloScaleB n m =
        (K_bdy : ℝ) * (m : ℝ) * ((8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) /
        (((n : ℝ) ^ 3) * Real.log (n : ℝ))) * egloScaleB n m by ring,
        show (48 + 33 * (K_bdy : ℝ)) * (1 / (n : ℝ)) * egloScaleB n m =
          48 * (1 / (n : ℝ)) * egloScaleB n m + (K_bdy : ℝ) * (33 * (1 / (n : ℝ))) * egloScaleB n m by ring]
    have hT3Div : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B idx.1 idx.2.1| *
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ * q3)) / (NB * q1) ≤
        ((6 * (48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
          egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) := by
      have h1 := le_trans hRho (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBrRho (by
        have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)) hq3NN)
      have h2 := div_le_div_of_nonneg_right h1 (mul_pos hNBPos hq1Pos).le
      have hProd6 : (egloScaleB n m / NB) * (q3 / q1) ≤ 6 := by
        have := mul_le_mul hScaleDivNB hq3Div (div_nonneg hq3NN hq1Pos.le) (by norm_num); linarith only [this]
      have hEq : ((K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
          egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((48 + 33 * (K_bdy : ℝ)) * (1 / (n : ℝ)) * egloScaleB n m) * q3 / (NB * q1) =
          (((48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
          egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * ((egloScaleB n m / NB) * (q3 / q1)) := by ring
      rw [hEq] at h2
      have hM := mul_le_mul_of_nonneg_left hProd6 (show 0 ≤ (((48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
        egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) by
        have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
      linarith only [h2, hM,
        show (((48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
            egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * 6 =
          ((6 * (48 + 33 * (K_bdy : ℝ)) * K_ref ^ 2 * (640000 : ℝ) * (640000 / c_beta)) / ((6 / 5 : ℝ) * p.c0)) *
            egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) by ring]
    have hT4Div : (∑ c₂ ∈ spec.A_cur j,
          let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij' =>
            (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij'.1, ij'.2⟩).Nonempty).filter fun ij' =>
            ¬ (microSquarePts hn hm ij'.1 ij'.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
          (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            |∑ ij' ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm idx.1 idx.2.1 c₁ ⟨c₂, ij'.1, ij'.2⟩ B *
              (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij'.1, ij'.2⟩ σ₂ idx.1 idx.2.1)| * q3)) / (NB * q1) ≤
        1 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) := by
      have hBdy := charEnergy_bdySq_err_le p hn3 M_dir RB2 D₀ hM hRB2Pos hLogGe2 hmLeN hRB2Ratio j hj st
        hCareaDivHalf hcBetaPos (egloCQ_pos p q (n := n) (by omega)).le hq3NN hAreaHalf
        (fun c' _ => hBetaLoLe j hj.le c')
        (fun c' hc' => by have := hOpenLoAll (Fin.last j) c' hc'; rw [hPtJ] at this; simpa only [Fin.val_last] using this)
        B idx.1 idx.2.1 (fun c₂ hc₂ ij₂ => by have := hQHatAll (Fin.last j) c₂ hc₂ ij₂ idx.1 idx.2.1; rw [hPtJ] at this; simpa only [Fin.val_last] using this)
      dsimp only at hBdy; rw [← K.hKrefEq, ← K.hKbdyEq] at hBdy
      have h2 := div_le_div_of_nonneg_right hBdy (mul_pos hNBPos hq1Pos).le
      have hProd6 : (egloScaleB n m / NB) * (q3 / q1) ≤ 6 := by
        have := mul_le_mul hScaleDivNB hq3Div (div_nonneg hq3NN hq1Pos.le) (by norm_num); linarith only [this]
      have hSqrtM : (n : ℝ) ^ (p.eta1 / 6) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (Real.rpow_nonneg hnPos.le _) (Nat.cast_nonneg m), ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
            ← Real.rpow_mul hnPos.le, show p.eta1 / 6 * (2 : ℕ) = p.eta1 / 3 by push_cast; ring]
        exact hmLo
      have hBdySmall : C_bdy_tot * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))]
        have hExp : δ_min ≤ p.eta1 / 6 := le_trans hδMinLe1 (by linarith only [hEtaPos])
        calc C_bdy_tot * (Real.log (n : ℝ)) ^ 2
            ≤ C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul (by linarith only [hCm2]) (hLogPowGe 2 (by omega)) (by positivity) (by positivity)
          _ ≤ (n : ℝ) ^ (p.eta1 / 6) := hPowSub _ hExp
          _ ≤ Real.sqrt (m : ℝ) := hSqrtM
      have hEq : (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
          ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (n : ℝ)) *
          egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m * q3 / (NB * q1) =
          ((K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
            ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * ((egloScaleB n m / NB) * (q3 / q1))) *
          (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ))) := by ring
      rw [hEq] at h2
      have hCoeff : (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
          ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * ((egloScaleB n m / NB) * (q3 / q1)) ≤ 1 := by
        have hM := mul_le_mul_of_nonneg_left hProd6 (show 0 ≤ (K_ref ^ 2 * (640000 / c_beta) * (320000 : ℝ) * (192 * Real.sqrt (26 * (K_bdy : ℝ)))) *
          ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) by positivity)
        dsimp only [C_bdy_tot] at hBdySmall; rw [K.hCbdyTotEq] at hBdySmall; linarith only [hM, hBdySmall]
      have hM2 := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) by
        have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
      linarith only [h2, hM2]
    rw [add_div]; unfold F_rem_rho charFRemRho; linarith only [hT3Div, hT4Div]
  -- Term 5 (`|DQC2| / Q2 * ... * |QHat3|`) + Term 6 (`ε_area * αAvg * |QHat3|`):
  have hQHat3Div : |egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1| / (NB * q1) ≤ 3 * |y0 σ| := by
    have hEq : egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1 / (NB * q1) = (q0 / q1) * y0 σ := by
      have hBcell : B.cell = c := rfl
      dsimp only [y0]; unfold charYVec; rw [if_neg hBNe, hBcell]
      exact div_cancel_q0_q1 hNBPos.ne' hq0Pos.ne' hq1Pos.ne'
    rw [← abs_of_pos (mul_pos hNBPos hq1Pos), ← abs_div, hEq, abs_mul, abs_of_pos (div_pos hq0Pos hq1Pos)]
    exact mul_le_mul_of_nonneg_right hQRatio3 (abs_nonneg _)
  have hTerm5 : (∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (|∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) *
        |egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1|) / (NB * q1) ≤
      C_dqc_tot * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) * |y0 σ| := by
    have hDisjCells : ((paperRefinedCellFinset p.R0 M_dir : Finset (PaperRefinedCell p.R0)) : Set _).PairwiseDisjoint
        (fun c₁ => paperRefinedCellPts hn p.R0 M_dir c₁) := by
      intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
      exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (|∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) ≤
        ((640000 / c_beta) * (320000 : ℝ) * 24 * 6) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ)) := by
      intro c₂ hc₂
      have hActP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂
      have hLo := hOpenLoAll (Fin.last j) c₂ hc₂; rw [hPtJ] at hLo; simp only [Fin.val_last] at hLo
      have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hLo.2 (by rw [Finset.card_eq_zero.mp h0]; simp)
      have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
      have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo.2)
      have hpN2 : spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 640000 / ((n : ℝ) ^ 2) := by
        have hp2Eq : spec.pCell j c₂ = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass s c₂ * polyArea p.R0 M_dir c₂ :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir s hc₂
        have hAreaUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
          have := (abs_le.mp (hAreaHalf c₂ hActP.1 hC2Ne).2).2; linarith only [this, hCareaDivHalf]
        rw [hp2Eq, mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hnPos)]
        have hM := mul_le_mul (stage_cell_velocity_le s c₂) hAreaUp
          (div_nonneg (mul_nonneg (hAreaHalf c₂ hActP.1 hC2Ne).1.le (sq_nonneg _)) hN2Pos.le) (by norm_num)
        linarith only [hM, show unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ *
          (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * (n : ℝ) ^ 2 =
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ *
          (polyArea p.R0 M_dir c₂ * (n : ℝ) ^ 2 / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) by ring]
      have hDqcDiv : |∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have hMacroEq : (∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩) =
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) -
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ := by
          have h := sum_egloDeltaQTot_eq_macro_diff hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st c₂
          exact h
        have hDiff := not_ruleGloEgloQ_implies_macro_open_diff p hn M_dir RB2 (egloCQ p q n) jF (pathPrefix ω jF) hNotQJ c₂ hActP.1 hActP.2.2.1 hActP.2.2.2
        rw [hPtJ] at hDiff
        have hScale := hNonEmptyScale c₂ hActP.1 (hAreaHalf c₂ hActP.1 hC2Ne).1
        have hqPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ := Real.exp_pos _
        have hNum : |∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| ≤
            3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ := by
          rw [hMacroEq]
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale
            (mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5)))) hqPos.le
          linarith only [hDiff, hM]
        have hDen : (1 / 2 : ℝ) * c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
          have hB := hBetaLoLe j hj.le c₂
          have h1 : c_beta * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
              concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
            mul_le_mul_of_nonneg_right hB hqPos.le
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hN2Pos.le)
          linarith only [hLo.1, h2,
            show (1 / 2 : ℝ) * c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ =
              ((1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
                (c_beta * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) by ring]
        have hNumNN : 0 ≤ 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (egloCQ_pos p q (n := n) (by omega)).le)
            (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))) hN2Pos.le) hqPos.le
        have hDenPos : 0 < (1 / 2 : ℝ) * c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
          mul_pos (mul_pos (mul_pos (by norm_num) hcBetaPos) hN2Pos) hqPos
        have hDiv := div_le_div₀ hNumNN hNum hDenPos hDen
        have hEq : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ /
            ((1 / 2 : ℝ) * c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) =
            (6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
          have hC := div_cancel_3_half (A := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5))
            hcBetaPos.ne' hN2Pos.ne' hqPos.ne'
          simpa only [mul_assoc] using hC
        linarith only [hDiv, hEq]
      have hT3Sum : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) ≤
          320000 * 24 * (n : ℝ) * Real.log (n : ℝ) := by
        have h1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) * egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) ≤
            (320000 / ((n : ℝ) * NB)) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
              ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := by
          calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (320000 / (n : ℝ)) * egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B :=
                  Finset.sum_le_sum fun c₁ _ => mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hj.le c₁) hnPos.le) (egloT3_nonneg _ _ _ _ _ _ _ _)
            _ = (320000 / ((n : ℝ) * NB)) * ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                  ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
                    (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c₁ _ => ?_
                  unfold egloT3 egloBTrip; rw [if_neg hNBPos.ne']; dsimp only [NB]; ring
            _ = _ := by rw [Finset.sum_comm]
        have h2 : (∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
              ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ)) ≤
            NB * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
          calc _ ≤ ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
                  refine Finset.sum_le_sum fun v _ => ?_
                  have hBi := band3CollinearPairs_biUnion RB2 v (paperRefinedCellFinset p.R0 M_dir)
                    (paperRefinedCellPts hn p.R0 M_dir) hDisjCells {c₂} (paperRefinedCellPts hn p.R0 M_dir)
                    (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton c₂ _)
                  simp only [Finset.sum_singleton, Finset.biUnion_singleton] at hBi
                  rw [← hBi]; exact band3CollinearPairs_le_24_sq_log hn3 hRB2Pos v _ _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ (320000 / ((n : ℝ) * NB)) * (NB * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) :=
              le_trans h1 (mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num) (mul_pos hnPos hNBPos).le))
          _ = _ := div_cancel_n_NB hnPos.ne' hNBPos.ne'
      have hP := mul_le_mul
        (mul_le_mul hpN2 hDqcDiv (div_nonneg (abs_nonneg _) hQ2Pos.le) (div_nonneg (by norm_num) (sq_pos_of_pos hnPos).le))
        hT3Sum
        (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (egloT3_nonneg _ _ _ _ _ _ _ _))
        (mul_nonneg (div_nonneg (by norm_num) (sq_pos_of_pos hnPos).le)
          (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) (egloCQ_pos p q (n := n) (by omega)).le)
            (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))))
      have hEqR : 640000 / (n : ℝ) ^ 2 * ((6 / c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) *
          (320000 * 24 * (n : ℝ) * Real.log (n : ℝ)) =
          ((640000 / c_beta) * (320000 : ℝ) * 24 * 6) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ)) := by
        field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
      linarith only [hP, hEqR]
    have hActSub : spec.A_cur j ⊆ paperRefinedCellFinset p.R0 M_dir := fun c₂ hc₂ =>
      (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂).1
    have hSum : (∑ c₂ ∈ spec.A_cur j,
          (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (|∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| /
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
            egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B)) ≤
        (K_ref * (640000 / c_beta) * (320000 : ℝ) * 24 * 6) *
          (C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc _ ≤ ((spec.A_cur j).card : ℝ) * (((640000 / c_beta) * (320000 : ℝ) * 24 * 6) * egloCQ p q n *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ))) := by
              refine le_trans (Finset.sum_le_sum hPerC2) ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ref * (((640000 / c_beta) * (320000 : ℝ) * 24 * 6) * egloCQ p q n *
            (egloEClock p n j) ^ ((6 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_right (by dsimp only [K_ref]; rw [K.hKrefEq]; exact Nat.cast_le.mpr (Finset.card_le_card hActSub))
                (by have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
        _ ≤ _ := by
              have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQeClock
                (show 0 ≤ K_ref * (640000 / c_beta) * (320000 : ℝ) * 24 * 6 by positivity)) (div_nonneg hLogPos.le hnPos.le)
              linarith only [hM]
    rw [← Finset.sum_mul, mul_div_assoc]
    have hM := mul_le_mul hSum hQHat3Div (by positivity) (by positivity)
    dsimp only [C_dqc_tot]; rw [K.hCdqcTotEq]; linarith only [hM]
  have hTerm6 : ((C_area / (n : ℝ)) *
        ((1 / NB) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))) *
        |egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1|) / (NB * q1) ≤
      3 * C_area1 * certAlphaDiscDerivMax * (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * |y0 σ| := by
    have hAvg : (1 / NB) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)) ≤
        certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc _ ≤ (1 / NB) * ∑ _v ∈ microSubCellPts hn p.R0 M_dir hm B, (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le v) (div_nonneg hLogPos.le hnPos.le)) (by positivity)
        _ = _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              change (1 / NB) * (NB * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) = _
              rw [← mul_assoc, one_div_mul_cancel hNBPos.ne', one_mul]
    have hAvgNN : 0 ≤ (1 / NB) * ∑ v ∈ microSubCellPts hn p.R0 M_dir hm B,
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_nonneg (div_nonneg zero_le_one hNBPos.le) (Finset.sum_nonneg fun v _ => mul_nonneg (concreteAlphaDiscDerivGen_nonneg _ _ _ _ _ _ _ _ _ _) (div_nonneg hLogPos.le hnPos.le))
    rw [mul_div_assoc]
    have hA : C_area / (n : ℝ) ≤ C_area1 * (1 / (n : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hCarea1Ge hnPos.le
    have hM := mul_le_mul (mul_le_mul hA hAvg hAvgNN (by positivity)) hQHat3Div (by positivity)
      (by unfold certAlphaDiscDerivMax; positivity)
    linarith only [hM]
  have hTerm7 : (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ).card : ℝ) * osc_bd *
        (Real.log (n : ℝ) / (n : ℝ))) / (NB * q1) ≤
      12 * C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hCard : ((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ).card : ℝ) ≤
        ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have h1 : ((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ).card : ℝ) / (NB * q1) ≤ 12 :=
      le_trans (div_le_div_of_nonneg_right hCard (mul_pos hNBPos hq1Pos).le) hOpenDiv
    have hM := mul_le_mul_of_nonneg_right h1 (mul_nonneg hOscNN (div_nonneg hLogPos.le hnPos.le))
    dsimp only [osc_bd] at hM ⊢; linarith only [hM,
      show (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ).card : ℝ) * (C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3))) *
        (Real.log (n : ℝ) / (n : ℝ))) / (NB * q1) =
        ((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ).card : ℝ) / (NB * q1) *
        (C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ))) by ring]
  -- Overlap error `err_ov / (NB * q1) ≤ 12 * C_ov_rate * ((ln n)^2 / n^{1 + 0.96 ε₀})` via `sum_stateLabeledDriftErr_le_of_bounds`:
  have hSiteLe : ∀ v ∈ st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B,
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') {v} ≤ (160000 : ℝ) / Q_min := fun v _ => by
    unfold realHitProb
    calc _ ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' * ((1 : ℝ) / Q_min) := by
          refine Finset.sum_le_sum fun c' hc' => ?_
          dsimp only
          split_ifs with h0
          · exact mul_nonneg (spec.hp0 j c' hc') (div_nonneg zero_le_one hQMinPos.le)
          · refine mul_le_mul_of_nonneg_left ?_ (spec.hp0 j c' hc')
            have hC1 : (({v} ∩ (st.openSet ∩ spec.cellPts c')).card : ℝ) ≤ 1 := by
              have hNat : ({v} ∩ (st.openSet ∩ spec.cellPts c')).card ≤ 1 := by
                calc ({v} ∩ (st.openSet ∩ spec.cellPts c')).card
                    ≤ ({v} : Finset (Fin n × Fin n)).card := Finset.card_le_card Finset.inter_subset_left
                  _ = 1 := Finset.card_singleton v
              exact_mod_cast hNat
            exact div_le_div₀ zero_le_one hC1 hQMinPos (hQGe c' hc')
      _ = 1 * ((1 : ℝ) / Q_min) := by rw [← Finset.sum_mul, spec.hpSum j]
      _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hQMinPos.le
  have hDetScale : detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
        ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
        ((certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)))
        (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD ≤
      C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
    set sc : ℝ := (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)
    have hscPos : 0 < sc := by dsimp only [sc]; positivity
    have hpSiteSc : (160000 : ℝ) / Q_min ≤ (640000 / c_cell) * sc := by
      have hDen : (1 / 4 : ℝ) * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤ Q_min := by
        unfold Q_min charQMin; rw [mul_assoc, mul_assoc]
        have hP : 0 < c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) :=
          mul_pos hcCellPos (Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0))
        nlinarith only [certGloCoreRelTol_le_quarter, hP]
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 160000) (by positivity) hDen
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe2]
      have hEq : (160000 : ℝ) / ((1 / 4 : ℝ) * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) =
          (640000 / c_cell) * (1 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
        field_simp [hcCellPos.ne', (Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)).ne'] <;> ring
      rw [hEq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL1 (by positivity)) (by positivity))
    have hSqSc : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ sc := by
      dsimp only [sc]; rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by rw [← Real.rpow_natCast (n : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hR1Sc : certBand1RateConst / (n : ℝ) ≤ certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by have := certBand1RateConst_pos.le; nlinarith only [hLogGe2, this]) hnPos.le
    have hB3Sc : (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by unfold certAlphaDiscDerivMax; norm_num) (div_nonneg hLogPos.le hnPos.le)
    have hDetMono : detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
          ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
          ((certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)))
          (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD ≤
        detSiteDriftErrBudget D_r ((640000 / c_cell) * sc) (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))
          ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
          ((2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)))
          (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD := by
      exact detSiteDriftErrBudget_mono hDrNN hpSiteSc
        (div_nonneg certBand1RateConst_pos.le hnPos.le) hR1Sc
        (by positivity) (by unfold certAlphaDiscDerivMax; positivity) hB3Sc
        (by unfold certAlphaDiscDerivMax; positivity) h2DPos.le
    refine le_trans hDetMono ?_
    dsimp only [C_ov_rate]; rw [K.hCovRateEq]; unfold detSiteDriftErrBudget
    have hAlg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * (Real.log (n : ℝ) / (n : ℝ)) * (b * (Real.log (n : ℝ) / (n : ℝ))) ≤ (a * b) * sc :=
      fun a b ha hb => by
        have hEq : a * (Real.log (n : ℝ) / (n : ℝ)) * (b * (Real.log (n : ℝ) / (n : ℝ))) = (a * b) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hSqSc (mul_nonneg ha hb)
    have hD0 : 0 ≤ D_r := hDrNN
    have hR1c : 0 ≤ certBand1RateConst := certBand1RateConst_pos.le
    have hHc : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := by positivity
    have hB3c : 0 ≤ 2 * certAlphaDiscDerivMax + 1 := by unfold certAlphaDiscDerivMax; positivity
    have hPc : 0 ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
    have hS1 : (D_r * ((640000 / c_cell) * sc) +
        ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) + (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) *
          (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) +
        D_r * D_r * ((640000 / c_cell) * sc + 3 * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) ≤
        (D_r * (640000 / c_cell) + (20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1)) * (D_r * certBand1RateConst) +
          D_r * D_r * (640000 / c_cell + 3 * certBand1RateConst ^ 2)) * sc := by
      have hM1 := hAlg (20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1)) (D_r * certBand1RateConst) (by positivity) (by positivity)
      have hM2 := mul_le_mul_of_nonneg_left hSqSc (show 0 ≤ D_r * D_r * (3 * certBand1RateConst ^ 2) by positivity)
      linarith only [hM1, hM2,
        show ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) + (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) *
            (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) =
          (20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1)) * (Real.log (n : ℝ) / (n : ℝ)) *
            ((D_r * certBand1RateConst) * (Real.log (n : ℝ) / (n : ℝ))) by ring,
        show D_r * D_r * ((640000 / c_cell) * sc + 3 * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) ^ 2) =
          (D_r * D_r * (640000 / c_cell)) * sc + (D_r * D_r * (3 * certBand1RateConst ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
    have hS2 : ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) *
        (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) + (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
          (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) ≤
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) *
          (D_r * certBand1RateConst + 20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1))) * sc := by
      have hM := hAlg (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax)
        (D_r * certBand1RateConst + 20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1)) (by positivity) (by positivity)
      linarith only [hM, show ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) *
          (D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) + (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
            (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) =
        (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) *
          ((D_r * certBand1RateConst + 20 * p.C0 * p.uMax * p.eta1 + (2 * certAlphaDiscDerivMax + 1)) * (Real.log (n : ℝ) / (n : ℝ))) by ring]
    have hS3 : twoPowD * (D_r * ((640000 / c_cell) * sc +
          (3 * ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) + (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) +
            3 * D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) + 2 * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
            (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) +
          D_r * D_r * ((640000 / c_cell) * sc + 3 * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) ≤
        (twoPowD * (D_r * (640000 / c_cell + (3 * (20 * p.C0 * p.uMax * p.eta1) + (2 * certAlphaDiscDerivMax + 1) +
            3 * D_r * certBand1RateConst + 2 * certAlphaDiscDerivMax) * certBand1RateConst) +
          D_r * D_r * (640000 / c_cell + 3 * certBand1RateConst ^ 2))) * sc := by
      have hM1 := hAlg (3 * (20 * p.C0 * p.uMax * p.eta1) + (2 * certAlphaDiscDerivMax + 1) + 3 * D_r * certBand1RateConst + 2 * certAlphaDiscDerivMax)
        certBand1RateConst (by positivity) hR1c
      have hM2 := mul_le_mul_of_nonneg_left hSqSc (show 0 ≤ D_r * D_r * (3 * certBand1RateConst ^ 2) by positivity)
      have hIn : D_r * ((640000 / c_cell) * sc +
          (3 * ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) + (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) +
            3 * D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) + 2 * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
            (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) +
          D_r * D_r * ((640000 / c_cell) * sc + 3 * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) ^ 2) ≤
        (D_r * (640000 / c_cell + (3 * (20 * p.C0 * p.uMax * p.eta1) + (2 * certAlphaDiscDerivMax + 1) +
            3 * D_r * certBand1RateConst + 2 * certAlphaDiscDerivMax) * certBand1RateConst) +
          D_r * D_r * (640000 / c_cell + 3 * certBand1RateConst ^ 2)) * sc := by
        have hM1' := mul_le_mul_of_nonneg_left hM1 hD0
        linarith only [hM1', hM2,
          show D_r * ((3 * ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ))) + (2 * certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) +
            3 * D_r * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) + 2 * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) *
            (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) =
            D_r * ((3 * (20 * p.C0 * p.uMax * p.eta1) + (2 * certAlphaDiscDerivMax + 1) + 3 * D_r * certBand1RateConst + 2 * certAlphaDiscDerivMax) *
              (Real.log (n : ℝ) / (n : ℝ)) * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ)))) by ring,
          show D_r * D_r * ((640000 / c_cell) * sc + 3 * (certBand1RateConst * (Real.log (n : ℝ) / (n : ℝ))) ^ 2) =
            (D_r * D_r * (640000 / c_cell)) * sc + (D_r * D_r * (3 * certBand1RateConst ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 by ring]
      have hM3 := mul_le_mul_of_nonneg_left hIn h2DPos.le; linarith only [hM3]
    dsimp only [D_r, twoPowD, p] at hS1 hS2 hS3 ⊢
    linarith only [hS1, hS2, hS3]
  have hOvBound :
      let A := microSubCellPts hn p.R0 M_dir hm B
      let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop :=
        fun v ω' => v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet
      let hit : (Fin n × Fin n) → PaperBand1DirIdx p.R0 →
          (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop :=
        fun v d ω' => (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
          bumpLineState (st.lineState (band1LineOfPtDir d v))
      let pairErr : (Fin n × Fin n) → ℝ := fun v =>
        (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => siteStateSig st v d = false),
            μ.condExp ℱ j (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
        (∑ d₁ : PaperBand1DirIdx p.R0, ∑ d₂ ∈ Finset.univ.erase d₁,
            μ.condExp ℱ j (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
      (∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec j st v +
         (spec.hLowMax j + spec.pSub j v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + spec.hLowMax j + band3DelProb spec j st v) +
         pairErr v)) +
      (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) ≤
      ((st.openSet ∩ A).card : ℝ) *
        (C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) := by
    intro A died hit pairErr
    have hHLowEq : spec.hLowMax j = (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
      change (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ) = _; ring
    have hSumErr := sum_stateLabeledDriftErr_le_of_bounds hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj c A ω hFib
      hNotAb hNonempty hInv1 hSlackAll
      (p_site := (160000 : ℝ) / Q_min)
      (R1 := certBand1RateConst / (n : ℝ))
      (H_low := (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
      (B3_rate := (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)))
      (P_sub := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
      (by positivity) (by have := certBand1RateConst_pos.le; positivity)
      (by positivity) (by unfold certAlphaDiscDerivMax; positivity) (by unfold certAlphaDiscDerivMax; positivity)
      hSiteLe (fun l => concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l)
      ⟨by change 0 ≤ (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ); positivity,
        le_of_eq hHLowEq⟩
      (fun v hv => le_trans (hDelJ v (Finset.mem_inter.mp hv).1).1 (le_of_eq hHLowEq))
      (fun v hv => (hDelJ v (Finset.mem_inter.mp hv).1).2.2)
      (fun v _ => concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le v)
    let ovOf : Band1StateSig p.R0 → ℝ := fun τ =>
      (∑ v ∈ stateLabeledOpenSet st A τ,
        (step3OverlapErr spec j st v +
         (spec.hLowMax j + spec.pSub j v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + spec.hLowMax j + band3DelProb spec j st v) +
         pairErr v)) +
      (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ τ then pairErr v else 0)
    have hOvNN : ∀ τ, 0 ≤ ovOf τ := fun τ => by
      have hPair0 : ∀ v, 0 ≤ pairErr v := fun v => by
        dsimp only [pairErr]
        refine add_nonneg (Finset.sum_nonneg fun _ _ => ?_) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        · unfold FinProbSpace.condExp; split_ifs; exact le_rfl
          exact div_nonneg (Finset.sum_nonneg fun ω' _ => by split_ifs; exact mul_nonneg (μ.prob_nonneg ω') (by dsimp only; split_ifs <;> norm_num); exact le_rfl)
            (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
        · unfold FinProbSpace.condExp; split_ifs; exact le_rfl
          exact div_nonneg (Finset.sum_nonneg fun ω' _ => by split_ifs; exact mul_nonneg (μ.prob_nonneg ω') (by dsimp only; split_ifs <;> norm_num); exact le_rfl)
            (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
      refine add_nonneg (Finset.sum_nonneg fun v _ => add_nonneg (add_nonneg ?_ ?_) (hPair0 v))
        (Finset.sum_nonneg fun v _ => by split_ifs; exact hPair0 v; exact le_rfl)
      · have hHitNN : ∀ T, 0 ≤ realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) T := fun T =>
          (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
        have hTgtNN : ∀ l, 0 ≤ spec.targetRate j l := fun l => band1BlockTargetRate_nonneg _ _ _ _ _
        unfold step3OverlapErr
        exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hHitNN _)
          (mul_nonneg (add_nonneg (hHitNN _) (hHitNN _)) (Finset.sum_nonneg fun _ _ => hTgtNN _)))
          (Finset.sum_nonneg fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
            add_nonneg (hHitNN _) (mul_nonneg (by norm_num) (mul_nonneg (hTgtNN l₁) (hTgtNN l₂))))
      · have hLow0 : 0 ≤ spec.hLowMax j := by change 0 ≤ (20 * p.C0 * p.uMax * p.eta1 * Real.log (n : ℝ)) / (n : ℝ); positivity
        have hPSub0 : 0 ≤ spec.pSub j v := concretePSubGen_nonneg _ _ _ _ (by omega) p.R0 M_dir RB2 j v
        have hClose0 : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate j l :=
          Finset.sum_nonneg fun l _ => (band1BlockTargetRate_nonneg _ _ _ _ _)
        have hB30 : 0 ≤ band3DelProb spec j st v :=
          (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
        positivity
    have hSplit : (∑ τ : Band1StateSig p.R0, stateLabeledDriftErr hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj c A τ ω) =
        (∑ v ∈ st.openSet ∩ A, |band3DelProb spec j st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))|) +
        ∑ τ : Band1StateSig p.R0, ovOf τ := by
      have hEach : ∀ τ : Band1StateSig p.R0, stateLabeledDriftErr hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 hj c A τ ω =
          (∑ v ∈ stateLabeledOpenSet st A τ, |band3DelProb spec j st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))|) + ovOf τ := fun τ => by
        unfold stateLabeledDriftErr; dsimp only [ovOf, pairErr, died, hit, st, spec, jF, ℱ, μ, N]; simp only [Finset.sum_add_distrib, add_assoc]
      rw [Finset.sum_congr rfl fun τ _ => hEach τ, Finset.sum_add_distrib]
      congr 1; unfold stateLabeledOpenSet; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by simp
    have hSumOv : ∑ τ : Band1StateSig p.R0, ovOf τ ≤ ((st.openSet ∩ A).card : ℝ) *
        detSiteDriftErrBudget D_r ((160000 : ℝ) / Q_min) (certBand1RateConst / (n : ℝ))
          ((20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))
          ((certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)))
          (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) twoPowD := by
      have hAbsSum0 : 0 ≤ ∑ v ∈ st.openSet ∩ A, |band3DelProb spec j st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only at hSumErr; rw [← K.hDrEq, ← K.h2DEq] at hSumErr
      dsimp only [D_r, twoPowD]; linarith only [hSumErr, hSplit, hAbsSum0]
    exact le_trans (Finset.single_le_sum (fun τ _ => hOvNN τ) (Finset.mem_univ σ))
      (le_trans hSumOv (mul_le_mul_of_nonneg_left hDetScale (Nat.cast_nonneg _)))
  -- Combine all 7 terms of `hB3` + `hOvBound` inside `charYVec_oneStep_condExp_signed`!
  have hY := charYVec_oneStep_condExp_signed hn3 p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1
    p.C0_pos.le huMaxPos.le p.eta1_pos.le hj c ij hBNe idx.1 idx.2.1 σ ω hFib
    hNotAb hNonempty
    (fun v hv => mem_livePts_of_live_le_exitTick (RB2 := RB2) hn p.C0 p.uMax p.eta1 hLive hExJ
      (microSubCellPts_subset_cell hn p.R0 M_dir hm B (Finset.mem_inter.mp hv).2))
    (fun v hv => (hDelJ v (Finset.mem_inter.mp hv).1).1)
    (fun v hv => (hDelJ v (Finset.mem_inter.mp hv).1).2.1)
    hSlackAll hΔLe1 (hQStepAll j hj c hc).2.2 hB3 hOvBound
  refine le_trans hY ?_
  have hSplitRem : (∑ c₂ ∈ spec.A_cur j,
      let p2 := spec.pCell j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
      let N2 := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
      let DQC2 := ∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩
      let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij' =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij'.1, ij'.2⟩).Nonempty).filter fun ij' =>
        ¬ (microSquarePts hn hm ij'.1 ij'.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
      (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
        |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ idx.1 idx.2.1 -
         egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ idx.1 idx.2.1|) +
      (p2 / Q2) * (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ ∩
        paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) +
      (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B idx.1 idx.2.1| * qHat2 * q3) +
      (p2 / Q2) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          |∑ ij' ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm idx.1 idx.2.1 c₁ ⟨c₂, ij'.1, ij'.2⟩ B *
            (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij'.1, ij'.2⟩ σ₂ idx.1 idx.2.1)| * q3) +
      (p2 / N2) * (|DQC2| / Q2) *
        (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
          (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) *
        |egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1|) =
    (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
        |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B σ₂ σ idx.1 idx.2.1 -
         egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B σ₂ σ idx.1 idx.2.1|)) +
    (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (((stateLabeledOpenSet st (microSubCellPts hn p.R0 M_dir hm B) σ ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) +
    ((∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        |egloWhRhoHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) c₁ c₂ B idx.1 idx.2.1| *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ * q3)) +
     (∑ c₂ ∈ spec.A_cur j,
      let bdySq := ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij' =>
        (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij'.1, ij'.2⟩).Nonempty).filter fun ij' =>
        ¬ (microSquarePts hn hm ij'.1 ij'.2 ⊆ paperRefinedCellPts hn p.R0 M_dir c₂)
      (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          |∑ ij' ∈ bdySq, egloT2Hat hn p.R0 M_dir RB2 D₀ hm idx.1 idx.2.1 c₁ ⟨c₂, ij'.1, ij'.2⟩ B *
            (∑ σ₂ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ st ⟨c₂, ij'.1, ij'.2⟩ σ₂ idx.1 idx.2.1)| * q3))) +
    (∑ c₂ ∈ spec.A_cur j, (spec.pCell j c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (|∑ ij' : Fin m × Fin m, egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j st ⟨c₂, ij'.1, ij'.2⟩| /
        ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
        egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B) *
      |egloQHat hn p.R0 M_dir hm D₀ st B σ idx.1 idx.2.1|) := by
    simp_rw [Finset.sum_add_distrib]; ring
  have hOvDiv : (((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B).card : ℝ) *
      (C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)))) / (NB * q1) ≤
      12 * C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
    rw [mul_div_right_comm]
    have hM := mul_le_mul_of_nonneg_right hOpenDiv (show 0 ≤ C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) by positivity)
    linarith only [hM]
  rw [hSplitRem]; simp_rw [add_div]; rw [add_div] at hTerm34
  have hDist : ((3 * charDeltaMax E.R.K n ^ 2 + 3 * (certAlphaDiscStepLip / 2 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) +
      E.R.K.C_dqc_tot * Real.log (n : ℝ) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
      3 * E.R.K.C_area1 * certAlphaDiscDerivMax * (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))) * |y0 σ| =
    (3 * charDeltaMax E.R.K n ^ 2 + 3 * (certAlphaDiscStepLip / 2 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) * |y0 σ| +
    E.R.K.C_dqc_tot * Real.log (n : ℝ) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) * |y0 σ| +
    3 * E.R.K.C_area1 * certAlphaDiscDerivMax * (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) * |y0 σ| := by ring
  dsimp only [F_rem_S_main, F_rem_rho, K, C_dqc_tot, C_area1, C_osc_tot, C_ov_rate, Δ_max, Q_min, NB, q1, st, spec, B, y0, rC, p] at hTerm1 hTerm2 hTerm34 hTerm5 hTerm6 hTerm7 hOvDiv hDist ⊢
  unfold charFRemE charFRemS charFRemSRem
  linarith only [hTerm1, hTerm2, hTerm34, hTerm5, hTerm6, hTerm7, hOvDiv, hDist]


private noncomputable def charGamma {M_dir n : ℕ} (hn3 : 3 ≤ n) (j : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (c₂ : PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let s := certStageOfStep n j
  let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
  let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂
  let Q2 := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
  if c₂ ∈ spec.A_cur j ∧ u2 ≠ 0 ∧ Q2 ≠ 0 then (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) else 0

private noncomputable def charDeltaGamma {M_dir n : ℕ} (hn3 : 3 ≤ n) (j : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (c₂ : PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  let p := certScheduleBaseActual
  let hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let s := certStageOfStep n j
  if c₂ ∈ spec.A_cur j ∧ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ ≠ 0
  then charGamma (M_dir := M_dir) hn3 j st c₂ - 1 else 0

private lemma charEnergy_selfStage_BP_bound (n c E Φ migration : ℝ)
    (hn : 0 < n) (hc : 0 < c)
    (hMigration : migration ≤ (8 * 320000 * 160000 / n) * E)
    (hE : E ≤ 2 * Φ ^ 2)
    (hLog : 16 * 320000 * 160000 / (0.04 * c) ≤ Real.log n) :
    migration ≤ 0.04 * c * (Real.log n / n) * Φ ^ 2 := by
  have hc04 : 0 < (0.04 : ℝ) * c := by positivity
  have hCoeff : 16 * 320000 * 160000 / n ≤ 0.04 * c * (Real.log n / n) := by
    have h1 : 16 * 320000 * 160000 ≤ Real.log n * (0.04 * c) := (div_le_iff₀ hc04).mp hLog
    have h2 : 16 * 320000 * 160000 / n ≤ Real.log n * (0.04 * c) / n :=
      div_le_div_of_nonneg_right h1 hn.le
    linarith only [h2, show Real.log n * (0.04 * c) / n = 0.04 * c * (Real.log n / n) by ring]
  calc migration ≤ (8 * 320000 * 160000 / n) * E := hMigration
    _ ≤ (8 * 320000 * 160000 / n) * (2 * Φ ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (16 * 320000 * 160000 / n) * Φ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)

private theorem charEnergy_selfStage_BP_apply
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (c Φ : ℝ) (hc : 0 < c)
    (hEs : charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st
      (a, isIm, certStageOfStep n j) ≤ 2 * Φ ^ 2)
    (hLog : 16 * 320000 * 160000 / (0.04 * c) ≤ Real.log (n : ℝ)) :
    -(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st a isIm
        (certStageOfStep n j) (fun _ => 1) ≤ 0.04 * c * (Real.log (n : ℝ) / (n : ℝ)) * Φ ^ 2 := by
  let stage := certStageOfStep n j
  exact charEnergy_selfStage_BP_bound (n : ℝ) c
    (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, stage))
    Φ (-(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st a isIm stage (fun _ => 1))
    (Nat.cast_pos.mpr hn) hc
    (charEnergyStageInt_self_stage_bp_le hn R0 M_dir RB2 D₀ hm C0 uMax eta1 hj st a isIm)
    hEs hLog

private lemma charEnergy_neg_of_abs_mul_le {a B M K r1 r2 bound : ℝ}
    (hAbs : |a * B| ≤ M * K * r1 * r2)
    (hProd : M * K * (r1 * r2) ≤ bound) :
    -a * B ≤ bound := by
  have h1 : -(M * K * r1 * r2) ≤ a * B := (abs_le.mp hAbs).1
  linarith only [h1, hProd, show M * K * r1 * r2 = M * K * (r1 * r2) by ring,
    show -a * B = -(a * B) by ring]

private lemma charEnergy_split_mig_le {a Bγ B1 Bδ c r Φ2 : ℝ}
    (hSplit : Bγ = B1 + Bδ)
    (h1 : -a * B1 ≤ 0.04 * c * r * Φ2)
    (h2 : -a * Bδ ≤ 0.04 * c * r * Φ2)
    (ht : 0 ≤ c * r * Φ2) :
    -a * Bγ ≤ 0.5 * c * r * Φ2 := by
  rw [hSplit, mul_add]; linarith only [h1, h2, ht]

private lemma charEnergy_remTot_le {r1 r2 r3 ito c r Φ2 : ℝ}
    (h1 : r1 ≤ 0.04 * c * r * Φ2)
    (h2 : r2 ≤ 0.08 * c * r * Φ2)
    (h3 : r3 ≤ 0.12 * c * r * Φ2)
    (hIto : ito = 0.04 * c * r * Φ2)
    (ht : 0 ≤ c * r * Φ2) :
    r1 + r2 + r3 + ito ≤ 0.4 * c * r * Φ2 := by
  subst hIto; linarith only [h1, h2, h3, ht]

private lemma charEnergy_stepCE_combine
    {CE mig A B C fS fMain fRem fRho rtE ito bar mig' A' B' C' : ℝ}
    (hStep : CE ≤ mig + A + B + C * (fS + fRho) * rtE + ito)
    (hMig : mig = mig') (hA : A = A') (hB : B = B') (hC : C = C')
    (hFS : fS = fMain + fRem)
    (hDEM : mig' + C' * fMain * rtE + C' * fRho * rtE + (A' + B' + C' * fRem * rtE + ito) - bar ≤ 0) :
    CE - bar ≤ 0 := by
  subst hMig; subst hA; subst hB; subst hC; subst hFS
  linarith only [hStep, hDEM, show C * (fMain + fRem + fRho) * rtE =
    C * fMain * rtE + C * fRem * rtE + C * fRho * rtE by ring]

private theorem charEnergy_stepCE_apply
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) (hRB2 : 1 ≤ RB2)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hj : j < N) (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (idx : CharEnergyIdx D₀)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace
      (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j ω ≠ 0)
    {c_beta ε_v ε_β Δ_max R1_tot M_γ F_rem_S F_rem_S_main F_rem_S_rem F_rem_rho F_rem_E ito_bd bar : ℝ}
    {twoPowD_ext C_force_ext : ℝ}
    (h2DEq : twoPowD_ext = (Fintype.card (Band1StateSig R0) : ℝ))
    (hCforceEq : C_force_ext = 2 * (1 + 2 * twoPowD_ext / c_beta) * twoPowD_ext * (400 : ℝ))
    (hFS : F_rem_S = F_rem_S_main + F_rem_S_rem)
    (γ_ext : PaperRefinedCell R0 → ℝ)
    (hγExt : ∀ c₂,
      (let hn : 0 < n := by omega
       let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
       let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
       let s := certStageOfStep n j
       let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
       let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
         certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
       let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
       if c₂ ∈ spec.A_cur j ∧ u2 ≠ 0 ∧ Q2 ≠ 0 then (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) else 0) = γ_ext c₂)
    (hcBeta : 0 < c_beta) (hεv0 : 0 ≤ ε_v) (hεβ0 : 0 ≤ ε_β) (hΔ0 : 0 ≤ Δ_max) (hΔLe1 : Δ_max ≤ 1)
    (hR10 : 0 ≤ R1_tot) (hMγ0 : 0 ≤ M_γ) (hFS0 : 0 ≤ F_rem_S) (hFRho0 : 0 ≤ F_rem_rho) (hFE0 : 0 ≤ F_rem_E)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      c_beta ≤ charBetaTot M_dir n j c ∧ c_beta ≤ charBetaTot M_dir n (j + 1) c)
    (hVStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir, ∀ σ : Band1StateSig R0,
      |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ ε_v)
    (hBStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ ε_β)
    (hR1Bound : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      (∀ d : PaperBand1DirIdx R0, 0 ≤ band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ∧
      (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ R1_tot)
    (hQStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      let hn : 0 < n := by omega
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      q0 / q1 ≤ 3 ∧ |q0 / q1 - 1| ≤ 2 * Δ_max)
    (hγLe : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₂
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2) ≤ M_γ * u2)
    (hYDrift : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c →
      ∀ ij ∈ fullMicroSquares (by omega : 0 < n) R0 M_dir hm c,
      (microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 →
      ∀ σ : Band1StateSig R0,
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
        let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
        let NB := ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
        let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
        let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let y0 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
        |μ.condExp ℱ j (fun ω' =>
            charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ -
            charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B idx.1 idx.2.1 σ) ω +
          (q0 / q1) * (egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1 / NB) *
            band1SigProbStep M_dir n j c σ| ≤
          3 * |metzlerOp rC y0 σ - y0 σ| + F_rem_E * |y0 σ| + F_rem_S + F_rem_rho)
    (hIto :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      μ.condExp ℱ j (fun ω' =>
        charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤ ito_bd)
    (hDEM :
      let hn : 0 < n := by omega;
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩;
      let s := certStageOfStep n j;
      let E_s := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (idx.1, idx.2.1, s);
      let E_s' := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx;
      (-(2 / ((n : ℝ) ^ 5)) * band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 γ_ext) +
      C_force_ext * F_rem_S_main * Real.sqrt E_s' +
      C_force_ext * F_rem_rho * Real.sqrt E_s' +
      (((2 * Δ_max + 3 * (ε_β / c_beta) + 3 * twoPowD_ext * (ε_v + ε_β / c_beta)) *
          M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) * Real.sqrt E_s * Real.sqrt E_s' +
        (4 * twoPowD_ext * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) + 4 * twoPowD_ext * (ε_β / c_beta + ε_v)) * E_s' +
        C_force_ext * F_rem_S_rem * Real.sqrt E_s' +
        ito_bd) - bar ≤ 0) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    μ.condExp ℱ j (fun ω' =>
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) ω - bar ≤ 0 := by
  intro hn spec μ ℱ
  let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  let s := certStageOfStep n j
  let E_s := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (idx.1, idx.2.1, s)
  let E_s' := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx
  let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
  let γ : PaperRefinedCell R0 → ℝ := fun c₂ =>
    let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
    let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
    let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    if c₂ ∈ spec.A_cur j ∧ u2 ≠ 0 ∧ Q2 ≠ 0 then (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) else 0
  let C_err : ℝ := 4 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) + 4 * twoPowD * (ε_β / c_beta + ε_v)
  let C_migRem : ℝ := (2 * Δ_max + 3 * (ε_β / c_beta) + 3 * twoPowD * (ε_v + ε_β / c_beta)) *
      M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
  let C_force : ℝ := 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
  have hStepCE := charEnergyStageInt_oneStep_condExp_le hn3 R0 M_dir RB2 D₀ hRB2 hm C0 uMax eta1
    hj hjN idx ω hFiber hcBeta hεv0 hεβ0 hΔ0 hΔLe1 hR10 hMγ0 hFS0 hFRho0 hFE0
    hBetaLo hVStep hBStep hR1Bound hQStep hγLe hYDrift hIto
  exact charEnergy_stepCE_combine
    (CE := μ.condExp ℱ j (fun ω' =>
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
      charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) ω)
    (mig := -(2 / ((n : ℝ) ^ 5)) * band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 γ)
    (A := C_migRem * Real.sqrt E_s * Real.sqrt E_s')
    (B := C_err * E_s')
    (C := C_force)
    (fS := F_rem_S) (fMain := F_rem_S_main) (fRem := F_rem_S_rem) (fRho := F_rem_rho)
    (rtE := Real.sqrt E_s') (ito := ito_bd) (bar := bar)
    (mig' := -(2 / ((n : ℝ) ^ 5)) * band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 γ_ext)
    (A' := ((2 * Δ_max + 3 * (ε_β / c_beta) + 3 * twoPowD_ext * (ε_v + ε_β / c_beta)) *
      M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) * Real.sqrt E_s * Real.sqrt E_s')
    (B' := (4 * twoPowD_ext * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) + 4 * twoPowD_ext * (ε_β / c_beta + ε_v)) * E_s')
    (C' := C_force_ext)
    hStepCE
    (congrArg (fun f => -(2 / ((n : ℝ) ^ 5)) * band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 f) (funext hγExt))
    (by dsimp only [C_migRem, twoPowD]; rw [h2DEq])
    (by dsimp only [C_err, twoPowD]; rw [h2DEq])
    (by dsimp only [C_force, twoPowD]; rw [hCforceEq, h2DEq])
    hFS hDEM

private lemma charEnergyPhi_step_ratio
    {M_dir n : ℕ} {q : certScheduleBaseActual.DEMParams} (hn3 : 3 ≤ n)
    (j : ℕ) {s s' : ℕ} (hLt : s < s') :
    (4 * charEnergyCM / certScheduleBaseActual.c0) * charEnergyPhi M_dir q n j s ≤
      charEnergyPhi M_dir q n j s' :=
  PhiStage_step_ratio certScheduleBaseActual.c0_pos charEnergyCM_pos charEnergyCM_ratio
    (charEnergyCfl_pos M_dir).le (charEnergyCrho_pos M_dir).le
    (egloCS_pos certScheduleBaseActual q (n := n) (by omega)).le
    (egloCQ_pos certScheduleBaseActual q (n := n) (by omega)).le
    (egloL_pos (n := n) (by omega))
    (Real.rpow_nonneg (egloEClock_pos certScheduleBaseActual n j).le ((6 : ℝ) / 5)) hLt

private theorem charEnergy_drift_nonpos_phi
    {M_dir n : ℕ} {q : certScheduleBaseActual.DEMParams} (hn3 : 3 ≤ n)
    (j s' : ℕ) {drift_mig drift_S drift_rho drift_rem barrier_inc : ℝ}
    (hMig : drift_mig ≤ 0.5 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
      (charEnergyPhi M_dir q n j s') ^ 2)
    (hS : drift_S ≤ 2 * charEnergyCfl M_dir * egloCS certScheduleBaseActual q n *
      (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * 1 * ((egloL n) ^ 2 / (n : ℝ)) *
      charEnergyPhi M_dir q n j s')
    (hRho : drift_rho ≤ 2 * (charEnergyCrho M_dir / certScheduleBaseActual.c0) * egloCQ certScheduleBaseActual q n *
      (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) *
      charEnergyPhi M_dir q n j s')
    (hRem : drift_rem ≤ 0.4 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
      (charEnergyPhi M_dir q n j s') ^ 2)
    (hBar : 2.4 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
      (charEnergyPhi M_dir q n j s') ^ 2 ≤ barrier_inc) :
    drift_mig + drift_S + drift_rho + drift_rem - barrier_inc ≤ 0 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hLogPos.le
  exact char_energy_drift_nonpos (c0 := certScheduleBaseActual.c0) (CM := charEnergyCM)
    (Cfl := charEnergyCfl M_dir) (Crho := charEnergyCrho M_dir)
    (cS := egloCS certScheduleBaseActual q n) (cQ := egloCQ certScheduleBaseActual q n)
    (L := egloL n) (ePow := (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5))
    (Ψ' := 1) (n := (n : ℝ)) (s' := s')
    (drift_mig := drift_mig) (drift_S := drift_S) (drift_rho := drift_rho)
    (drift_rem := drift_rem) (barrier_inc := barrier_inc)
    certScheduleBaseActual.c0_pos charEnergyCM_pos charEnergyCM_ratio
    (charEnergyCfl_pos M_dir) (charEnergyCrho_pos M_dir)
    (egloCS_pos certScheduleBaseActual q (n := n) (by omega))
    (egloCQ_pos certScheduleBaseActual q (n := n) (by omega))
    (egloL_pos (n := n) (by omega))
    (Real.rpow_pos_of_pos (egloEClock_pos certScheduleBaseActual n j) _) le_rfl hnPos
    (by rw [hLSq, mul_one]; exact hMig) hS hRho
    (by rw [hLSq, mul_one]; exact hRem)
    (by rw [hLSq, mul_one]; exact hBar)

private theorem charEnergy_cQeClock_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) :
    egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      E.R.K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) ∧
    egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 := by
  let p := certScheduleBaseActual
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let K := E.R.K
  have hCstCeilPos : 0 < K.C_st_ceil := K.hCstCeilPos
  refine ⟨?_, ?_⟩
  · have hCQEq : egloCQ p q n = (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) * (Real.log (n : ℝ)) ^ 25 := by
      unfold egloCQ egloCS egloCR egloL
      have hSq : (Real.sqrt (Real.log (n : ℝ))) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hLogPos.le
      have h10 : (Real.sqrt (Real.log (n : ℝ))) ^ 10 = (Real.log (n : ℝ)) ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hSq]
      have h40 : (Real.sqrt (Real.log (n : ℝ))) ^ 40 = (Real.log (n : ℝ)) ^ 20 := by
        rw [show (40 : ℕ) = 2 * 20 by norm_num, pow_mul, hSq]
      rw [h10, h40]; ring
    have hEP : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
      have h1 := Real.rpow_le_rpow (egloEClock_pos p n j).le
        (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
      rw [← Real.rpow_mul hnPos.le] at h1
      have hE : -(p.eta1 / 8) * ((6 : ℝ) / 5) = -(3 / 20 : ℝ) * p.eta1 := by ring
      rwa [hE] at h1
    rw [hCQEq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right K.hCstCeilGe (by positivity)) hEP
      (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5)) (by positivity)
  · have h1 := E.R.hTolCalN j hj
    rw [← K.hcBetaEq] at h1
    have hTolLe := certGloCoreRelTol_le_quarter; have hTol0 := certGloCoreRelTol_nonneg
    have hQ0 : 0 ≤ egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
      mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))
    nlinarith only [h1, K.hcBetaLe1, K.hcBetaPos, hTolLe, hTol0, hQ0]

private theorem charEnergy_gamma3_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hOpenLoJ : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂ ≤
      ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card ≠ 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let s := certStageOfStep n j
    ∀ c₂ ∈ spec.A_cur j,
      (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (((n : ℝ) ^ 2) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) ≤
      3 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ := by
  intro p hn RB2 spec s c₂ hc₂
  have hActP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc₂
  have hLo := hOpenLoJ c₂ hc₂
  have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 =>
    hLo.2 (by rw [Finset.card_eq_zero.mp h0]; simp)
  have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
  have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo.2)
  have hqHatPos : 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
    mul_pos (charBetaTot_pos M_dir n j c₂) (Real.exp_pos _)
  have hp2Eq : spec.pCell j c₂ = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass s c₂ * polyArea p.R0 M_dir c₂ :=
    unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir s hc₂
  have hAreaUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 3 / 2 := by
    have := (abs_le.mp (E.hAreaHalf c₂ hActP.1 hC2Ne).2).2; linarith only [this, E.hCareaDivHalf]
  have hRatQ : (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
      concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) /
      ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hQ2Pos]; have hLo1 := hLo.1; rw [mul_assoc] at hLo1; linarith only [hLo1]
  have hId : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      (((n : ℝ) ^ 2) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) =
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ *
        ((polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        ((((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) := by
    rw [hp2Eq]; exact prod_div_cancel_gamma3 hN2Pos.ne' hQ2Pos.ne'
  rw [hId]
  have hProd : (polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
      ((((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) /
        ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) ≤ 3 := by
    have hM := mul_le_mul hAreaUp hRatQ (div_nonneg (mul_nonneg hN2Pos.le hqHatPos.le) hQ2Pos.le) (by norm_num); linarith only [hM]
  have hM2 := mul_le_mul_of_nonneg_left hProd
    (unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂)
  linarith only [hM2]

set_option maxHeartbeats 1600000 in
private theorem charEnergy_deltaGamma_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotQJ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n)
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hOpenLoJ : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂ ≤
      (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) ∧
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card ≠ 0)
    (hCQeClock : egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      E.R.K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1)) :
    let p := certScheduleBaseActual
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
      |charDeltaGamma (M_dir := M_dir) hn3 j st c₂| ≤
        12 * (E.R.K.C_area1 + E.R.K.C_st_ceil / E.R.K.c_beta) *
        (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
  intro p st c₂ _
  have hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let s := certStageOfStep n j
  let K := E.R.K
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcBetaPos : 0 < K.c_beta := K.hcBetaPos
  have hCarea1Pos : 0 < K.C_area1 := K.hCarea1Pos
  have hCstCeilPos : 0 < K.C_st_ceil := K.hCstCeilPos
  have hMδNN : 0 ≤ 12 * (K.C_area1 + K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
    positivity
  unfold charDeltaGamma; dsimp only
  by_cases hC2 : c₂ ∈ spec.A_cur j ∧ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ ≠ 0
  · rcases hC2 with ⟨hc2A, hu2Ne⟩
    rw [if_pos ⟨hc2A, hu2Ne⟩]
    let N := Nat.floor (certMass * (n : ℝ))
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    have hActP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hj hc2A
    have hLo := hOpenLoJ c₂ hc2A
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun h0 => hLo.2 (by rw [Finset.card_eq_zero.mp h0]; simp)
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLo.2)
    have hγEq : charGamma (M_dir := M_dir) hn3 j st c₂ =
        (polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        (((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
      unfold charGamma; dsimp only; rw [if_pos ⟨hc2A, hu2Ne, hQ2Pos.ne'⟩]
      have hp2Eq : spec.pCell j c₂ = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass s c₂ * polyArea p.R0 M_dir c₂ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir s hc2A
      rw [hp2Eq]
      exact prod_div_cancel_gamma hu2Ne hN2Pos.ne' hQ2Pos.ne'
    set a_r := polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
    set b_r := ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
      concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ /
      ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)
    have haDiff : |a_r - 1| ≤ C_area / (n : ℝ) := (E.hAreaHalf c₂ hActP.1 hC2Ne).2
    have hbLe2 : |b_r| ≤ 2 := by
      have hbPos : 0 < b_r := div_pos (mul_pos hN2Pos (mul_pos (charBetaTot_pos M_dir n j c₂) (Real.exp_pos _))) hQ2Pos
      rw [abs_of_pos hbPos, div_le_iff₀ hQ2Pos]; have hLo1 := hLo.1; rw [mul_assoc] at hLo1; linarith only [hLo1]
    have hbDiff : |b_r - 1| ≤ (6 / K.c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
      have hDiff := not_ruleGloEgloQ_implies_macro_open_diff p hn M_dir RB2 (egloCQ p q n) jF (pathPrefix ω jF) hNotQJ c₂ hActP.1 hActP.2.2.1 hActP.2.2.2
      rw [hPtJ] at hDiff
      have hScale := E.R.hNonEmptyScale c₂ hActP.1 (E.hAreaHalf c₂ hActP.1 hC2Ne).1
      have hqPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ := Real.exp_pos _
      have hNum : |concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ - ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)| ≤
          3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ := by
        rw [abs_sub_comm]
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale
          (mul_nonneg (egloCQ_pos p q (n := n) (by omega)).le (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5)))) hqPos.le
        linarith only [hDiff, hM]
      have hDen : (1 / 2 : ℝ) * K.c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        have h1 : K.c_beta * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
          mul_le_mul_of_nonneg_right (E.R.hBetaLoLe j hj.le c₂) hqPos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hN2Pos.le)
        linarith only [hLo.1, h2,
          show (1 / 2 : ℝ) * K.c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ =
            ((1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
              (K.c_beta * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) by ring]
      have hSubEq : b_r - 1 = (concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ -
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        dsimp only [b_r]; unfold concreteQRef concreteQRefGen; exact sub_one_div_eq hQ2Pos.ne'
      rw [hSubEq, abs_div, abs_of_pos hQ2Pos]
      have hNumNN : 0 ≤ 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (egloCQ_pos p q (n := n) (by omega)).le)
          (Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5))) hN2Pos.le) hqPos.le
      have hDenPos : 0 < (1 / 2 : ℝ) * K.c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ :=
        mul_pos (mul_pos (mul_pos (by norm_num) hcBetaPos) hN2Pos) hqPos
      have hDiv := div_le_div₀ hNumNN hNum hDenPos hDen
      have hEq : 3 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ /
          ((1 / 2 : ℝ) * K.c_beta * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂) =
          (6 / K.c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) := by
        have hC := div_cancel_3_half (A := egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5))
          hcBetaPos.ne' hN2Pos.ne' hqPos.ne'
        simpa only [mul_assoc] using hC
      linarith only [hDiv, hEq]
    rw [hγEq, show a_r * b_r - 1 = (a_r - 1) * b_r + (b_r - 1) by ring]
    have h1 : |(a_r - 1) * b_r| ≤ 2 * (K.C_area1 / (n : ℝ)) := by
      rw [abs_mul]; have hM := mul_le_mul haDiff hbLe2 (abs_nonneg _) (div_nonneg K.hCarea0 hnPos.le)
      have hA := div_le_div_of_nonneg_right K.hCarea1Ge hnPos.le; linarith only [hM, hA]
    have hInvLe : 1 / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
      have hP : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [K.hEtaSmall])
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [E.R.hLogGe2])
      rw [Real.rpow_neg_one, ← one_div] at hP
      nlinarith only [hP, hL1, Real.rpow_pos_of_pos hnPos (-(3 / 20 : ℝ) * p.eta1)]
    have hT1 : 2 * (K.C_area1 / (n : ℝ)) ≤ 12 * K.C_area1 * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
      have hM := mul_le_mul_of_nonneg_left hInvLe (show 0 ≤ 2 * K.C_area1 by positivity)
      have h0 : 0 ≤ K.C_area1 * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by positivity
      linarith only [hM, h0, show 2 * K.C_area1 * (1 / (n : ℝ)) = 2 * (K.C_area1 / (n : ℝ)) by ring]
    have hT2 : (6 / K.c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
        12 * (K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
      have hM := mul_le_mul_of_nonneg_left hCQeClock (show 0 ≤ 6 / K.c_beta by positivity)
      have h0 : 0 ≤ (K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by positivity
      linarith only [hM, h0,
        show (6 / K.c_beta) * (egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5)) =
          (6 / K.c_beta) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) by ring,
        show (6 / K.c_beta) * (K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) =
          6 * ((K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) by ring,
        show 12 * (K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) =
          12 * ((K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) by ring]
    exact le_trans (abs_add_le _ _) (by linarith only [h1, hbDiff, hT1, hT2])
  · rw [if_neg hC2, abs_zero]; exact hMδNN

private theorem charEnergy_formSplit
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (j : ℕ) (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let hm := egloMicroGridM_pos p n
    band3WeightedKernelForm hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st a isIm s'
      (charGamma (M_dir := M_dir) hn3 j st) =
    band3WeightedKernelForm hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st a isIm s' (fun _ => 1) +
    band3WeightedKernelForm hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j st a isIm s'
      (charDeltaGamma (M_dir := M_dir) hn3 j st) := by
  intro p hn RB2 hm
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let s := certStageOfStep n j
  unfold band3WeightedKernelForm
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c₃ _ => Finset.sum_congr rfl fun ij₃ _ =>
    Finset.sum_congr rfl fun c₂ hc₂ => Finset.sum_congr rfl fun ij₂ _ => ?_
  by_cases hu0 : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ = 0
  · dsimp only [s] at hu0; simp [hu0]
  · by_cases hc2A : c₂ ∈ spec.A_cur j
    · have hSum : (1 : ℝ) + charDeltaGamma (M_dir := M_dir) hn3 j st c₂ = charGamma (M_dir := M_dir) hn3 j st c₂ := by
        unfold charDeltaGamma; dsimp only; rw [if_pos ⟨hc2A, hu0⟩]; ring
      rw [← hSum]; ring
    · by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c₂).card = 0
      · have hEmp : microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩ = ∅ :=
          Finset.subset_empty.mp ((microSubCellPts_subset_cell hn p.R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).trans
            (by rw [Finset.card_eq_zero.mp hC0]))
        have hCos0 : ∀ c₁ v, band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn p.R0 M_dir c₁)
            (microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false = 0 := fun c₁ v => by
          unfold band3CollinearPairsCos; rw [hEmp, Finset.product_empty]; simp
        simp [hCos0]
      · exact absurd (unifiedStageCellVelGen_eq_zero_of_not_active (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass p.R0 M_dir s hc₂ (E.hAreaHalf c₂ hc₂ hC0).1 hc2A) hu0

private theorem charEnergy_mig_delta_scalar
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (j sIdx : ℕ) (E_s : ℝ)
    (hEsLe : E_s ≤ 2 * (charEnergyPhi M_dir q n j sIdx) ^ 2) :
    let p := certScheduleBaseActual
    let K := E.R.K
    let M_δ : ℝ := 12 * (K.C_area1 + K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)
    M_δ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * (Real.sqrt E_s * Real.sqrt E_s) ≤
      0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j sIdx) ^ 2 := by
  intro p K M_δ
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hcBetaPos : 0 < K.c_beta := K.hcBetaPos
  have hCarea1Pos : 0 < K.C_area1 := K.hCarea1Pos
  have hCstCeilPos : 0 < K.C_st_ceil := K.hCstCeilPos
  have hCmBigPos : 0 < K.C_m_big := K.hCmBigPos
  set Φ := charEnergyPhi M_dir q n j sIdx
  have hΦPos : 0 < Φ := charEnergyPhi_pos M_dir q (by omega) j _
  have hMδNN : 0 ≤ M_δ := by dsimp only [M_δ]; positivity
  have hRtEs : Real.sqrt E_s ≤ Real.sqrt 2 * Φ := by
    have := Real.sqrt_le_sqrt hEsLe
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦPos.le] at this
  have hP : Real.sqrt E_s * Real.sqrt E_s ≤ 2 * Φ ^ 2 := by
    have hM := mul_le_mul hRtEs hRtEs (Real.sqrt_nonneg _) (by positivity)
    have hEq : (Real.sqrt 2 * Φ) * (Real.sqrt 2 * Φ) = (Real.sqrt 2 * Real.sqrt 2) * Φ ^ 2 := by ring
    have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hEq, hSq2] at hM; exact hM
  have h2 : M_δ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * (Real.sqrt E_s * Real.sqrt E_s) ≤
      (M_δ * 2 * (48 * (160000 : ℝ) * (320000 : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) * Φ ^ 2 := by
    have hM := mul_le_mul_of_nonneg_left hP (show 0 ≤ M_δ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) by positivity)
    linarith only [hM]
  have hLogPowGe : (Real.log (n : ℝ)) ^ 25 ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) :=
    pow_le_pow_right₀ (by linarith only [E.R.hLogGe2]) (by omega)
  have hCoef : M_δ * 2 * (48 * (160000 : ℝ) * (320000 : ℝ)) ≤ 0.04 * p.c0 := by
    have hExp : K.δ_min ≤ (3 / 20 : ℝ) * p.eta1 := le_trans K.hδMinLe1 (by linarith only [hEtaPos])
    have hPow : (48 * (160000 : ℝ) * (320000 : ℝ) * 24 * (K.C_area1 + K.C_st_ceil / K.c_beta) / (0.04 * p.c0)) * (Real.log (n : ℝ)) ^ 25 ≤
        (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) := by
      have hC : 48 * (160000 : ℝ) * (320000 : ℝ) * 24 * (K.C_area1 + K.C_st_ceil / K.c_beta) / (0.04 * p.c0) ≤ K.C_m_big := by
        have hNum : 48 * (160000 : ℝ) * (320000 : ℝ) * 24 * (K.C_area1 + K.C_st_ceil / K.c_beta) ≤
            48 * (160000 : ℝ) * (320000 : ℝ) * 32 * (K.C_area1 + K.C_st_ceil / K.c_beta + 1) := by
          have : 0 ≤ K.C_area1 + K.C_st_ceil / K.c_beta := by positivity
          nlinarith only [this]
        exact le_trans (div_le_div_of_nonneg_right hNum (by positivity)) K.hCm9
      calc _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul hC hLogPowGe (by positivity) (by positivity)
        _ ≤ (n : ℝ) ^ K.δ_min := E.R.hPowMaster
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hExp
    have hM := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) by positivity)
    have hEqL : 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) *
        ((48 * (160000 : ℝ) * (320000 : ℝ) * 24 * (K.C_area1 + K.C_st_ceil / K.c_beta) / (0.04 * p.c0)) * (Real.log (n : ℝ)) ^ 25) =
        M_δ * 2 * (48 * (160000 : ℝ) * (320000 : ℝ)) := by
      have : (0.04 : ℝ) * p.c0 ≠ 0 := by positivity
      dsimp only [M_δ]; field_simp [this] <;> ring
    have hEqR : 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) = 0.04 * p.c0 := by
      rw [mul_assoc, ← Real.rpow_add hnPos, show -(3 / 20 : ℝ) * p.eta1 + (3 / 20 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero, mul_one]
    linarith only [hM, hEqL, hEqR]
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (div_nonneg hLogPos.le hnPos.le)) (sq_nonneg Φ)
  exact le_trans h2 h3

private theorem charEnergy_mig_bound_eq
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotQJ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n)
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hOpenLoJ : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂ ≤
      (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) ∧
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card ≠ 0)
    (hCQeClock : egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      E.R.K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1))
    (hEsLe : charEnergyStageInt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (a, isIm, certStageOfStep n j) ≤
      2 * (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2) :
    -(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) a isIm (certStageOfStep n j)
        (charGamma (M_dir := M_dir) hn3 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) ≤
    0.5 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2 := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < certScheduleBaseActual.c0 := certScheduleBaseActual.c0_pos
  have hFormSplit := charEnergy_formSplit E a isIm (certStageOfStep n j) j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
  have hBPLog : 16 * (320000 : ℝ) * (160000 : ℝ) / (0.04 * certScheduleBaseActual.c0) ≤ Real.log (n : ℝ) :=
    le_trans E.R.K.hCm6 E.R.hLogBig
  have hBP := charEnergy_selfStage_BP_apply (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
    (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
    certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    hj.le (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) a isIm certScheduleBaseActual.c0
    (charEnergyPhi M_dir q n j (certStageOfStep n j).1) hc0Pos hEsLe hBPLog
  let K := E.R.K
  let M_δ : ℝ := 12 * (K.C_area1 + K.C_st_ceil / K.c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1)
  have hMδNN : 0 ≤ M_δ := by
    have := K.hCarea1Pos; have := K.hCstCeilPos; have := K.hcBetaPos; dsimp only [M_δ]; positivity
  have hδLe : ∀ c₂ ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      |charDeltaGamma (M_dir := M_dir) hn3 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) c₂| ≤ M_δ :=
    charEnergy_deltaGamma_bound E j hj ω hNotQJ hOpenLoJ hCQeClock
  have hSchurδ := charEnergyStageInt_kernel_schur_le hn3 certScheduleBaseActual.R0 M_dir
    (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ E.R.hRB2Pos
    (egloMicroGridM_pos certScheduleBaseActual n)
    certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    hj.le (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) a isIm (certStageOfStep n j)
    (charDeltaGamma (M_dir := M_dir) hn3 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) hMδNN hδLe
  have hScalar := charEnergy_mig_delta_scalar E j (certStageOfStep n j).1 _ hEsLe
  have hδPart := charEnergy_neg_of_abs_mul_le hSchurδ hScalar
  have hTNN : 0 ≤ certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
      (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2 := by positivity
  exact charEnergy_split_mig_le hFormSplit hBP hδPart hTNN

private theorem charEnergy_mig_lt_scalar
    {M_dir n : ℕ} {q : certScheduleBaseActual.DEMParams} (hn3 : 3 ≤ n)
    (j : ℕ) {s s' : ℕ} (hsLt : s < s') (E_s E_s' : ℝ)
    (hEsLe : E_s ≤ 2 * (charEnergyPhi M_dir q n j s) ^ 2)
    (hEs'Le : E_s' ≤ 2 * (charEnergyPhi M_dir q n j s') ^ 2) :
    3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * (Real.sqrt E_s * Real.sqrt E_s') ≤
      0.5 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s') ^ 2 := by
  let p := certScheduleBaseActual
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  set Φj := charEnergyPhi M_dir q n j s'
  set Φs := charEnergyPhi M_dir q n j s
  have hΦjPos : 0 < Φj := charEnergyPhi_pos M_dir q (by omega) j _
  have hΦsPos : 0 < Φs := charEnergyPhi_pos M_dir q (by omega) j _
  have hRtEs : Real.sqrt E_s ≤ Real.sqrt 2 * Φs := by
    have := Real.sqrt_le_sqrt hEsLe
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦsPos.le] at this
  have hRtEs' : Real.sqrt E_s' ≤ Real.sqrt 2 * Φj := by
    have := Real.sqrt_le_sqrt hEs'Le
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦjPos.le] at this
  have hRtProd : Real.sqrt E_s * Real.sqrt E_s' ≤ 2 * Φs * Φj := by
    have hM := mul_le_mul hRtEs hRtEs' (Real.sqrt_nonneg _) (by positivity)
    have hEq : (Real.sqrt 2 * Φs) * (Real.sqrt 2 * Φj) = (Real.sqrt 2 * Real.sqrt 2) * Φs * Φj := by ring
    rw [hEq, Real.mul_self_sqrt (by norm_num)] at hM; exact hM
  have hRatioS := charEnergyPhi_step_ratio (M_dir := M_dir) (q := q) hn3 j hsLt
  have hCMGe : 3 * 48 * (160000 : ℝ) * (320000 : ℝ) ≤ charEnergyCM := le_max_right _ _
  have hM1 : 3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * (Real.sqrt E_s * Real.sqrt E_s') ≤
      charEnergyCM * (Real.log (n : ℝ) / (n : ℝ)) * (2 * Φs * Φj) := by
    have hA : 3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) ≤ charEnergyCM * (Real.log (n : ℝ) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hCMGe (div_nonneg hLogPos.le hnPos.le); linarith only [this]
    exact mul_le_mul hA hRtProd (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by have := charEnergyCM_pos.le; positivity)
  have hM2 : charEnergyCM * (2 * Φs) ≤ 0.5 * p.c0 * Φj := by
    have hM := mul_le_mul_of_nonneg_left hRatioS (show 0 ≤ 0.5 * p.c0 by positivity)
    have hEqL : 0.5 * p.c0 * ((4 * charEnergyCM / p.c0) * Φs) = charEnergyCM * (2 * Φs) := by field_simp [hc0Pos.ne'] <;> ring
    linarith only [hM, hEqL]
  have hM3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 (div_nonneg hLogPos.le hnPos.le)) hΦjPos.le
  linarith only [hM1, hM3]

private theorem charEnergy_mig_bound_lt
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hsLt : (certStageOfStep n j).1 < s'.1)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hγ3 : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell j c₂ /
        ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ)) *
        (((n : ℝ) ^ 2) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂) ≤
      3 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂)
    (hEsLe : charEnergyStageInt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
      st (a, isIm, certStageOfStep n j) ≤
      2 * (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2)
    (hEs'Le : charEnergyStageInt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
      st (a, isIm, s') ≤
      2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    -(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
        st a isIm s' (charGamma (M_dir := M_dir) hn3 j st) ≤
    0.5 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s'.1) ^ 2 := by
  let p := certScheduleBaseActual
  have hn : 0 < n := by omega
  let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
  let hm := egloMicroGridM_pos p n
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let s := certStageOfStep n j
  have hγAbs : ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir, |charGamma (M_dir := M_dir) hn3 j st c₂| ≤ 3 := fun c₂ _ => by
    unfold charGamma; dsimp only; split_ifs with hC
    · rcases hC with ⟨hc2A, hu2Ne, _⟩
      have hu2Pos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ :=
        lt_of_le_of_ne (unifiedStageCellVelGen_nonneg _ _ _ _ _) hu2Ne.symm
      have hNonneg : 0 ≤ (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          (((n : ℝ) ^ 2) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ /
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂) :=
        mul_nonneg (div_nonneg (spec.hp0 j c₂ hc2A) (Nat.cast_nonneg _))
          (div_nonneg (mul_nonneg (sq_nonneg _) (mul_pos (charBetaTot_pos M_dir n j c₂) (Real.exp_pos _)).le) hu2Pos.le)
      rw [abs_of_nonneg hNonneg, ← mul_div_assoc, div_le_iff₀ hu2Pos]
      exact hγ3 c₂ hc2A
    · rw [abs_zero]; norm_num
  have hSch := charEnergyStageInt_kernel_schur_le hn3 p.R0 M_dir RB2 D₀ E.R.hRB2Pos hm p.C0 p.uMax p.eta1
    hj.le st a isIm s' (charGamma (M_dir := M_dir) hn3 j st) (by norm_num) hγAbs
  have hScalar := charEnergy_mig_lt_scalar (M_dir := M_dir) (q := q) hn3 j hsLt _ _ hEsLe hEs'Le
  exact charEnergy_neg_of_abs_mul_le hSch hScalar

private theorem charEnergy_mig_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hsJ : (certStageOfStep n j).1 ≤ s'.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotQJ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) (egloCQ certScheduleBaseActual q n)
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hOpenLoJ : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂ ≤
      (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ) ∧
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card ≠ 0)
    (hγ3 : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell j c₂ /
        (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c₂).card : ℝ)) *
        (((n : ℝ) ^ 2) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
          certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j c₂) ≤
      3 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂)
    (hCQeClock : egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      E.R.K.C_st_ceil * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1))
    (hEsLe : charEnergyStageInt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (a, isIm, certStageOfStep n j) ≤
      2 * (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2)
    (hEs'Le : charEnergyStageInt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (a, isIm, s') ≤
      2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    -(2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) a isIm s'
        (charGamma (M_dir := M_dir) hn3 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) ≤
    0.5 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s'.1) ^ 2 := by
  by_cases hEqS : certStageOfStep n j = s'
  · subst hEqS
    exact charEnergy_mig_bound_eq E a isIm j hj ω hNotQJ hOpenLoJ hCQeClock hEsLe
  · exact charEnergy_mig_bound_lt E a isIm s' j hj (lt_of_le_of_ne hsJ (fun h => hEqS (Fin.ext h)))
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hγ3 hEsLe hEs'Le

private theorem charEnergy_migRem_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (s' : Fin 10594) (j : ℕ) (hsJ : (certStageOfStep n j).1 ≤ s'.1)
    (E_s E_s' : ℝ)
    (hEsLe : E_s ≤ 2 * (charEnergyPhi M_dir q n j (certStageOfStep n j).1) ^ 2)
    (hEs'Le : E_s' ≤ 2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    let K := E.R.K
    ((2 * charDeltaMax K n + 3 * (charEpsBeta K n / K.c_beta) + 3 * K.twoPowD * (charEpsV K n + charEpsBeta K n / K.c_beta)) *
      3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) * Real.sqrt E_s * Real.sqrt E_s' ≤
    0.04 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s'.1) ^ 2 := by
  intro K
  let p := certScheduleBaseActual
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hcBetaPos : 0 < K.c_beta := K.hcBetaPos
  have h2DPos : 0 < K.twoPowD := K.h2DPos
  have hCv1NN : 0 ≤ K.C_v1 := K.hCv1NN
  have hCβ1NN : 0 ≤ K.C_β1 := K.hCβ1NN
  have hStepRateNN : 0 ≤ K.C_step_rate := K.hStepRateNN
  have hCmBigPos : 0 < K.C_m_big := K.hCmBigPos
  set Φj := charEnergyPhi M_dir q n j s'.1
  set Φs := charEnergyPhi M_dir q n j (certStageOfStep n j).1
  have hΦjPos : 0 < Φj := charEnergyPhi_pos M_dir q (by omega) j _
  have hΦsPos : 0 < Φs := charEnergyPhi_pos M_dir q (by omega) j _
  have hΦsLeΦj : Φs ≤ Φj := charEnergyPhi_mono_s M_dir q (by omega) j hsJ
  have hRtEs : Real.sqrt E_s ≤ Real.sqrt 2 * Φs := by
    have := Real.sqrt_le_sqrt hEsLe
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦsPos.le] at this
  have hRtEs' : Real.sqrt E_s' ≤ Real.sqrt 2 * Φj := by
    have := Real.sqrt_le_sqrt hEs'Le
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦjPos.le] at this
  have hRtProd : Real.sqrt E_s * Real.sqrt E_s' ≤ 2 * Φs * Φj := by
    have hM := mul_le_mul hRtEs hRtEs' (Real.sqrt_nonneg _) (by positivity)
    have hEq : (Real.sqrt 2 * Φs) * (Real.sqrt 2 * Φj) = (Real.sqrt 2 * Real.sqrt 2) * Φs * Φj := by ring
    rw [hEq, Real.mul_self_sqrt (by norm_num)] at hM; exact hM
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [E.R.hLogGe2]) hk
  have hPowSub : ∀ δ', K.δ_min ≤ δ' → K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans E.R.hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have h1LeLog : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [E.R.hLogGe2]
  have hInvL : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right h1LeLog hnPos.le
  have hBr : 2 * charDeltaMax K n + 3 * (charEpsBeta K n / K.c_beta) + 3 * K.twoPowD * (charEpsV K n + charEpsBeta K n / K.c_beta) ≤
      (2 * K.C_step_rate + 3 * K.C_β1 / K.c_beta +
        3 * K.twoPowD * (K.C_v1 + K.C_β1 / K.c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hB1 : charEpsBeta K n / K.c_beta ≤ (K.C_β1 / K.c_beta) * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold charEpsBeta; rw [div_right_comm, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hInvL (by positivity)
    have hV1 : charEpsV K n ≤ K.C_v1 * (Real.log (n : ℝ) / (n : ℝ)) := by
      unfold charEpsV; rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hInvL hCv1NN
    have hM1 := mul_le_mul_of_nonneg_left (add_le_add hV1 hB1) (show 0 ≤ 3 * K.twoPowD by positivity)
    unfold charDeltaMax
    linarith only [hB1, hM1,
      show (2 * K.C_step_rate + 3 * K.C_β1 / K.c_beta + 3 * K.twoPowD * (K.C_v1 + K.C_β1 / K.c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) =
        2 * (K.C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) +
        3 * (K.C_β1 / K.c_beta * (Real.log (n : ℝ) / (n : ℝ))) +
        3 * K.twoPowD * (K.C_v1 * (Real.log (n : ℝ) / (n : ℝ)) + K.C_β1 / K.c_beta * (Real.log (n : ℝ) / (n : ℝ))) by ring]
  have hP : Real.sqrt E_s * Real.sqrt E_s' ≤ 2 * Φj ^ 2 := by
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦsLeΦj (by norm_num : (0 : ℝ) ≤ 2)) hΦjPos.le
    linarith only [hRtProd, hM]
  have hC : 2 * K.C_mig_rem_1 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 0.04 * p.c0 := by
    have hδ1 : K.δ_min ≤ 1 := le_trans K.hδMinLe1 (by linarith only [K.hEtaSmall])
    have h1 : (2 * K.C_mig_rem_1 / (0.04 * p.c0)) * Real.log (n : ℝ) ≤ (n : ℝ) := by
      calc _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) :=
            mul_le_mul K.hCm10 (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)
        _ ≤ (n : ℝ) ^ (1 : ℝ) := hPowSub 1 hδ1
        _ = (n : ℝ) := Real.rpow_one _
    have hM := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.04 * p.c0 / (n : ℝ) by positivity)
    have hEqL : 0.04 * p.c0 / (n : ℝ) * ((2 * K.C_mig_rem_1 / (0.04 * p.c0)) * Real.log (n : ℝ)) =
        2 * K.C_mig_rem_1 * (Real.log (n : ℝ) / (n : ℝ)) := by have : (0.04 : ℝ) * p.c0 ≠ 0 := (by positivity); field_simp [this, hnPos.ne']
    have hEqR : 0.04 * p.c0 / (n : ℝ) * (n : ℝ) = 0.04 * p.c0 := by field_simp [hnPos.ne']
    linarith only [hM, hEqL, hEqR]
  have hM1 := mul_le_mul (mul_le_mul_of_nonneg_right hBr (show 0 ≤ 3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) by positivity))
    hP (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have hM2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 by positivity)
  rw [K.hCmigRem1Eq] at hM2
  have hEqMig : ((2 * K.C_step_rate + 3 * K.C_β1 / K.c_beta +
        3 * K.twoPowD * (K.C_v1 + K.C_β1 / K.c_beta)) * (Real.log (n : ℝ) / (n : ℝ)) *
        (3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))))) * (2 * Φj ^ 2) =
      2 * ((2 * K.C_step_rate + 3 * K.C_β1 / K.c_beta +
        3 * K.twoPowD * (K.C_v1 + K.C_β1 / K.c_beta)) * 3 * (48 * (160000 : ℝ) * (320000 : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ)) * ((Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2) := by ring
  have hEqMigL : ((2 * charDeltaMax K n + 3 * (charEpsBeta K n / K.c_beta) + 3 * K.twoPowD * (charEpsV K n + charEpsBeta K n / K.c_beta)) *
        3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))) * Real.sqrt E_s * Real.sqrt E_s' =
      ((2 * charDeltaMax K n + 3 * (charEpsBeta K n / K.c_beta) + 3 * K.twoPowD * (charEpsV K n + charEpsBeta K n / K.c_beta)) *
        (3 * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))))) * (Real.sqrt E_s * Real.sqrt E_s') := by ring
  linarith only [hM1, hM2, hEqMig, hEqMigL]

private theorem charEnergy_errRem_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (s' : Fin 10594) (j : ℕ) (E_s' : ℝ)
    (hEs'Le : E_s' ≤ 2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    let K := E.R.K
    (4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n + charFRemE K n) +
      4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n)) * E_s' ≤
    0.08 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s'.1) ^ 2 := by
  intro K
  let p := certScheduleBaseActual
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hcBetaPos : 0 < K.c_beta := K.hcBetaPos
  have h2DPos : 0 < K.twoPowD := K.h2DPos
  have hCarea1Pos : 0 < K.C_area1 := K.hCarea1Pos
  have hCdqcTotNN : 0 ≤ K.C_dqc_tot := K.hCdqcTotNN
  have hStepRateNN : 0 ≤ K.C_step_rate := K.hStepRateNN
  have hCmBigPos : 0 < K.C_m_big := K.hCmBigPos
  set Φj := charEnergyPhi M_dir q n j s'.1
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [E.R.hLogGe2]) hk
  have hPowSub : ∀ δ', K.δ_min ≤ δ' → K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans E.R.hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hR1TotNN : 0 ≤ charR1Tot K n := by unfold charR1Tot; have := certBand1RateConst_pos.le; have := K.hDrNN; positivity
  have hEpsVNN : 0 ≤ charEpsV K n := by unfold charEpsV; have := K.hCv1NN; positivity
  have hEpsBNN : 0 ≤ charEpsBeta K n := by unfold charEpsBeta; have := K.hCβ1NN; positivity
  have hFE0 : 0 ≤ charFRemE K n := by unfold charFRemE charDeltaMax certAlphaDiscStepLip certAlphaDiscDerivMax; positivity
  have hPartA : (4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n) + 4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n)) * (2 * Φj ^ 2) ≤
      0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by
    have hC : 4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n) + 4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n) ≤ K.C_err_1 * (1 / (n : ℝ)) := by
      unfold charR1Tot charEpsBeta charEpsV
      rw [K.hCerr1Eq]
      have h0 : 0 ≤ 4 * K.twoPowD * (1 + 1 / K.c_beta) * (1 / (n : ℝ)) := by positivity
      linarith only [h0, show 4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * (K.D_r * certBand1RateConst / (n : ℝ))) +
          4 * K.twoPowD * (K.C_β1 / (n : ℝ) / K.c_beta + K.C_v1 / (n : ℝ)) +
          4 * K.twoPowD * (1 + 1 / K.c_beta) * (1 / (n : ℝ)) =
        (4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * K.D_r * certBand1RateConst + 1) +
          4 * K.twoPowD * (K.C_β1 / K.c_beta + K.C_v1)) * (1 / (n : ℝ)) by ring]
    have hL := le_trans K.hCm5 E.R.hLogBig
    have hM := mul_le_mul_of_nonneg_left hL (show 0 ≤ 0.04 * p.c0 / (n : ℝ) by positivity)
    have hEqL : 0.04 * p.c0 / (n : ℝ) * (2 * K.C_err_1 / (0.04 * p.c0)) = 2 * K.C_err_1 * (1 / (n : ℝ)) := by
      have : (0.04 : ℝ) * p.c0 ≠ 0 := (by positivity); field_simp [this, hnPos.ne']
    have hM2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2 * Φj ^ 2 by positivity)
    have hEqR : 0.04 * p.c0 / (n : ℝ) * Real.log (n : ℝ) = 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hM3 := mul_le_mul_of_nonneg_right
      (show 2 * K.C_err_1 * (1 / (n : ℝ)) ≤ 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by linarith only [hM, hEqL, hEqR])
      (sq_nonneg Φj)
    linarith only [hM2, hM3,
      show K.C_err_1 * (1 / (n : ℝ)) * (2 * Φj ^ 2) = 2 * K.C_err_1 * (1 / (n : ℝ)) * Φj ^ 2 by ring]
  have hPartB : (4 * K.twoPowD * (1 + 1 / K.c_beta) * charFRemE K n) * (2 * Φj ^ 2) ≤
      0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by
    have hInvPow : 1 / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) := by
      have hP := Real.rpow_le_rpow_of_exponent_le hn1 (show (-1 : ℝ) ≤ -(3 / 20 : ℝ) * p.eta1 by linarith only [K.hEtaSmall])
      rw [Real.rpow_neg_one, ← one_div] at hP
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [E.R.hLogGe2])
      nlinarith only [hP, hL1, Real.rpow_pos_of_pos hnPos (-(3 / 20 : ℝ) * p.eta1)]
    have hFE : charFRemE K n ≤ (K.C_dqc_tot + 3 * K.C_area1 * certAlphaDiscDerivMax + 3 * K.C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1) *
        (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [E.R.hLogGe2]
      have hP1 : 3 * (charDeltaMax K n) ^ 2 ≤ (3 * K.C_step_rate ^ 2) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hM := mul_le_mul_of_nonneg_left hInvPow (show 0 ≤ 3 * K.C_step_rate ^ 2 * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
        unfold charDeltaMax; linarith only [hM,
          show 3 * K.C_step_rate ^ 2 * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (n : ℝ)) = 3 * (K.C_step_rate * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 by ring,
          show 3 * K.C_step_rate ^ 2 * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * ((Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) =
            (3 * K.C_step_rate ^ 2) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
      have hP2 : 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤
          (3 * certAlphaDiscStepLip) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
        have h1 : Real.log (n : ℝ) / (2 * ((n : ℝ) ^ 2)) ≤ (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [div_mul_div_comm, one_mul, ← sq]; exact div_le_div_of_nonneg_left hLogPos.le (sq_pos_of_pos hnPos) (by nlinarith only [sq_pos_of_pos hnPos])
        have h2 : (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          have hPow26 : (Real.log (n : ℝ)) ^ 25 ≤ (Real.log (n : ℝ)) ^ 26 := pow_le_pow_right₀ hL1 (by norm_num)
          exact mul_le_mul_of_nonneg_right (le_trans hInvPow (mul_le_mul_of_nonneg_right hPow26 (Real.rpow_nonneg hnPos.le _))) (div_nonneg hLogPos.le hnPos.le)
        have hM := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 3 * certAlphaDiscStepLip by positivity)
        linarith only [hM, show 3 * certAlphaDiscStepLip * (Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)) = 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) by ring]
      have hP3 : K.C_dqc_tot * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) ≤
          K.C_dqc_tot * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hPow26 : (Real.log (n : ℝ)) ^ 25 ≤ (Real.log (n : ℝ)) ^ 26 := pow_le_pow_right₀ hL1 (by norm_num)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow26 hCdqcTotNN)
          (show 0 ≤ (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
        rw [← mul_assoc, ← mul_assoc] at hM; exact hM
      have hP4 : 3 * K.C_area1 * certAlphaDiscDerivMax * (1 / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) ≤
          (3 * K.C_area1 * certAlphaDiscDerivMax) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hPow26 : (Real.log (n : ℝ)) ^ 25 ≤ (Real.log (n : ℝ)) ^ 26 := pow_le_pow_right₀ hL1 (by norm_num)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hInvPow (mul_le_mul_of_nonneg_right hPow26 (Real.rpow_nonneg hnPos.le _)))
          (show 0 ≤ 3 * K.C_area1 * certAlphaDiscDerivMax by unfold certAlphaDiscDerivMax; positivity)) (div_nonneg hLogPos.le hnPos.le)
        linarith only [hM, show (3 * K.C_area1 * certAlphaDiscDerivMax) * ((Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1)) * (Real.log (n : ℝ) / (n : ℝ)) =
          (3 * K.C_area1 * certAlphaDiscDerivMax) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
      have h0 : 0 ≤ (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
      unfold charFRemE
      dsimp only [p] at hP1 hP2 hP3 hP4 h0 ⊢
      linarith only [hP1, hP2, hP3, hP4, h0,
        show (K.C_dqc_tot + 3 * K.C_area1 * certAlphaDiscDerivMax + 3 * K.C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1) *
            (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) =
          (3 * K.C_step_rate ^ 2) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
          (3 * certAlphaDiscStepLip) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
          K.C_dqc_tot * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
          (3 * K.C_area1 * certAlphaDiscDerivMax) * (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) +
          (Real.log (n : ℝ)) ^ 26 * (n : ℝ) ^ (-(3 / 20 : ℝ) * certScheduleBaseActual.eta1) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
    have hExp : K.δ_min ≤ (3 / 20 : ℝ) * p.eta1 := le_trans K.hδMinLe1 (by linarith only [hEtaPos])
    have hPow : (2 * (4 * K.twoPowD * (1 + 1 / K.c_beta) * (K.C_dqc_tot + 3 * K.C_area1 * certAlphaDiscDerivMax +
        3 * K.C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * p.c0)) * (Real.log (n : ℝ)) ^ 26 ≤
        (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) := by
      calc _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul K.hCm8 (hLogPowGe 26 (by omega)) (by positivity) (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hM := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 by positivity)
    have hEqR : 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) =
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by
      have hP0 : (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1) = 1 := by
        rw [← Real.rpow_add hnPos, show -(3 / 20 : ℝ) * p.eta1 + (3 / 20 : ℝ) * p.eta1 = 0 by ring, Real.rpow_zero]
      calc _ = 0.04 * p.c0 * ((n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (n : ℝ) ^ ((3 / 20 : ℝ) * p.eta1)) * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by ring
        _ = _ := by rw [hP0, mul_one]
    have hEqL : 0.04 * p.c0 * (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 *
        ((2 * (4 * K.twoPowD * (1 + 1 / K.c_beta) * (K.C_dqc_tot + 3 * K.C_area1 * certAlphaDiscDerivMax +
          3 * K.C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1)) / (0.04 * p.c0)) * (Real.log (n : ℝ)) ^ 26) =
        (4 * K.twoPowD * (1 + 1 / K.c_beta) * ((K.C_dqc_tot + 3 * K.C_area1 * certAlphaDiscDerivMax +
          3 * K.C_step_rate ^ 2 + 3 * certAlphaDiscStepLip + 1) * (Real.log (n : ℝ)) ^ 26 *
          (n : ℝ) ^ (-(3 / 20 : ℝ) * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)))) * (2 * Φj ^ 2) := by
      have : (0.04 : ℝ) * p.c0 ≠ 0 := (by positivity); field_simp [this] <;> ring
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFE (show 0 ≤ 4 * K.twoPowD * (1 + 1 / K.c_beta) by positivity)) (show 0 ≤ 2 * Φj ^ 2 by positivity)
    linarith only [hM, hEqL, hEqR, hM2]
  have hMon := mul_le_mul_of_nonneg_left hEs'Le (show 0 ≤ 4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n + charFRemE K n) +
    4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n) by positivity)
  linarith only [hMon, hPartA, hPartB,
    show (4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n + charFRemE K n) + 4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n)) * (2 * Φj ^ 2) =
      (4 * K.twoPowD * (1 + 1 / K.c_beta) * (6 * charR1Tot K n) + 4 * K.twoPowD * (charEpsBeta K n / K.c_beta + charEpsV K n)) * (2 * Φj ^ 2) +
      (4 * K.twoPowD * (1 + 1 / K.c_beta) * charFRemE K n) * (2 * Φj ^ 2) by ring]

private theorem charEnergy_forceRem_bound
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (s' : Fin 10594) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (E_s' : ℝ) (hEs'Le : E_s' ≤ 2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    let K := E.R.K
    K.C_force * charFRemSRem K n * Real.sqrt E_s' ≤
    0.12 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (charEnergyPhi M_dir q n j s'.1) ^ 2 := by
  intro K
  let p := certScheduleBaseActual
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hCforcePos : 0 < K.C_force := K.hCforcePos
  have hcCellPos : 0 < c_cell := K.hcCellPos
  have hPhiLoCPos : 0 < K.Φ_lo_c := K.hPhiLoCPos
  have hCoscTotNN : 0 ≤ K.C_osc_tot := K.hCoscTotNN
  have hCovNN : 0 ≤ K.C_ov_rate := K.hCovNN
  have hCmBigPos : 0 < K.C_m_big := K.hCmBigPos
  set Φj := charEnergyPhi M_dir q n j s'.1
  have hΦjPos : 0 < Φj := charEnergyPhi_pos M_dir q (by omega) j _
  have hΦjLo : K.Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤ Φj := by
    rw [K.hPhiLoCEq]; exact (charEnergyPhi_bounds M_dir q hn3 E.R.hLogGe2 hj.le s'.1).1
  have hRtEs' : Real.sqrt E_s' ≤ Real.sqrt 2 * Φj := by
    have := Real.sqrt_le_sqrt hEs'Le
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦjPos.le] at this
  have hRtEs'2 : Real.sqrt E_s' ≤ 2 * Φj :=
    le_trans hRtEs' (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hΦjPos.le)
  have hLogPowGe : ∀ k ≤ A_stk + 35, (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := fun k hk =>
    pow_le_pow_right₀ (by linarith only [E.R.hLogGe2]) hk
  have hPowSub : ∀ δ', K.δ_min ≤ δ' → K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans E.R.hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hT_osc : K.C_force * (12 * K.C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ))) * (2 * Φj) ≤
      0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by
    have hExp : K.δ_min ≤ p.eta1 / 30 := K.hδMinLe1
    have hPow : (2 * K.C_force * (12 * K.C_osc_tot) / (0.04 * p.c0 * K.Φ_lo_c)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 30) := by
      calc _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) :=
            mul_le_mul K.hCm3 (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hM := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 0.04 * p.c0 * K.Φ_lo_c * (n : ℝ) ^ (-(p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) * Φj by positivity)
    have hP : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 30) = (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    have hEqL : 0.04 * p.c0 * K.Φ_lo_c * (n : ℝ) ^ (-(p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) * Φj *
        ((2 * K.C_force * (12 * K.C_osc_tot) / (0.04 * p.c0 * K.Φ_lo_c)) * Real.log (n : ℝ)) =
        K.C_force * (12 * K.C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ))) * (2 * Φj) := by
      have : (0.04 : ℝ) * p.c0 ≠ 0 := by positivity
      rw [Real.rpow_neg hnPos.le]; field_simp [this, hPhiLoCPos.ne', (Real.rpow_pos_of_pos hnPos (p.eta1 / 3)).ne'] <;> ring
    have hEqR : 0.04 * p.c0 * K.Φ_lo_c * (n : ℝ) ^ (-(p.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) * Φj * (n : ℝ) ^ (p.eta1 / 30) =
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (K.Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * Φj := by
      calc _ = 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (K.Φ_lo_c * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 30))) * Φj := by ring
        _ = _ := by rw [hP]
    have hPhiM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦjLo (show 0 ≤ 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by positivity)) hΦjPos.le
    linarith only [hM, hEqL, hEqR, hPhiM,
      show 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj * Φj =
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 by ring]
  have hT_qov : K.C_force * (12 / charQMin K n + 12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) * (2 * Φj) ≤
      0.08 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by
    have hQmin1 : 12 / charQMin K n ≤ 12 * (640000 / c_cell) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
      have hDen : (1 / 4 : ℝ) * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤ charQMin K n := by
        unfold charQMin; rw [mul_assoc, mul_assoc]
        have hP : 0 < c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) :=
          mul_pos hcCellPos (Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0))
        nlinarith only [certGloCoreRelTol_le_quarter, hP]
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12) (by positivity) hDen
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [E.R.hLogGe2]
      have h2 : 12 / ((1 / 4 : ℝ) * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          12 * (640000 / c_cell) * (1 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
        have hEq : 12 / ((1 / 4 : ℝ) * c_cell * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) =
            (48 / c_cell) * (1 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by
          field_simp [hcCellPos.ne', (Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)).ne'] <;> ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right
          (show (48 : ℝ) / c_cell ≤ 12 * (640000 / c_cell) by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hcCellPos.le)
          (by positivity)
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL1 (by positivity)) (by positivity)))
    have hExp : K.δ_min ≤ (96 / 100 : ℝ) * certEps0 - (3 / 10 : ℝ) * p.eta1 :=
      le_trans K.hδMinLe2 (by have hc0 : certEps0 = 3999 / 4000000 := rfl; rw [hc0]; linarith only [K.hEtaSmall, hEtaPos])
    have hPow : (2 * K.C_force * (12 * K.C_ov_rate + 12 * (640000 / c_cell)) / (0.04 * p.c0 * K.Φ_lo_c)) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0 - (3 / 10 : ℝ) * p.eta1) := by
      have hC : 2 * K.C_force * (12 * K.C_ov_rate + 12 * (640000 / c_cell)) / (0.04 * p.c0 * K.Φ_lo_c) ≤ K.C_m_big := by
        have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
        have hNum : 2 * K.C_force * (12 * K.C_ov_rate + 12 * (640000 / c_cell)) ≤
            2 * K.C_force * (12 * K.C_ov_rate + 12 * (640000 / c_cell) + 3 * certAlphaDiscStepLip + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hLip0]) (by positivity)
        exact le_trans (div_le_div_of_nonneg_right hNum (by positivity)) K.hCm7
      calc _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) :=
            mul_le_mul hC (by simpa only [pow_one] using hLogPowGe 1 (by omega)) hLogPos.le (by positivity)
        _ ≤ _ := hPowSub _ hExp
    have hM := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 0.04 * p.c0 * K.Φ_lo_c * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) * Φj by positivity)
    have hP : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0 - (3 / 10 : ℝ) * p.eta1) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) =
        (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) / (n : ℝ) := by
      rw [← Real.rpow_sub hnPos]; symm
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnPos]; congr 1; ring
    have hEqL : 0.04 * p.c0 * K.Φ_lo_c * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) * Φj *
        ((2 * K.C_force * (12 * K.C_ov_rate + 12 * (640000 / c_cell)) / (0.04 * p.c0 * K.Φ_lo_c)) * Real.log (n : ℝ)) =
        K.C_force * ((12 * K.C_ov_rate + 12 * (640000 / c_cell)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) * (2 * Φj) := by
      have : (0.04 : ℝ) * p.c0 ≠ 0 := (by positivity)
      field_simp [this, hPhiLoCPos.ne', (Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)).ne'] <;> ring
    have hEqR : 0.04 * p.c0 * K.Φ_lo_c * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) * Φj *
        (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0 - (3 / 10 : ℝ) * p.eta1) =
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (K.Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) * Φj := by
      calc _ = 0.04 * p.c0 * K.Φ_lo_c * Real.log (n : ℝ) * Φj *
            ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0 - (3 / 10 : ℝ) * p.eta1) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by ring
        _ = 0.04 * p.c0 * K.Φ_lo_c * Real.log (n : ℝ) * Φj * ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) / (n : ℝ)) := by rw [hP]
        _ = _ := by ring
    have hPhiM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦjLo (show 0 ≤ 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) by positivity)) hΦjPos.le
    have hComb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hQmin1 (le_refl (12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))))) hCforcePos.le) (show 0 ≤ 2 * Φj by positivity)
    rw [show 12 * (640000 / c_cell) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) +
        12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) =
      (12 * K.C_ov_rate + 12 * (640000 / c_cell)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) by ring] at hComb
    have h0 : 0 ≤ 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by positivity
    linarith only [hComb, hM, hEqL, hEqR, hPhiM, h0,
      show 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj * Φj =
        0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 by ring]
  have hTolPos : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
  have hMon := mul_le_mul_of_nonneg_left hRtEs'2 (show 0 ≤ K.C_force * charFRemSRem K n by unfold charFRemSRem charQMin; positivity)
  unfold charFRemSRem at hMon ⊢
  dsimp only [p] at hMon hT_osc hT_qov ⊢
  linarith only [hMon, hT_osc, hT_qov,
    show K.C_force * (12 / charQMin K n +
        12 * K.C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ)) +
        12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) * (2 * Φj) =
      K.C_force * (12 * K.C_osc_tot * (Real.log (n : ℝ) / (n : ℝ) ^ (certScheduleBaseActual.eta1 / 3)) * (Real.log (n : ℝ) / (n : ℝ))) * (2 * Φj) +
      K.C_force * (12 / charQMin K n + 12 * K.C_ov_rate * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) * (2 * Φj) by ring]

private theorem charEnergy_driftS_rho_bounds
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (s' : Fin 10594) (j : ℕ) (E_s' : ℝ)
    (hEs'Le : E_s' ≤ 2 * (charEnergyPhi M_dir q n j s'.1) ^ 2) :
    let K := E.R.K
    let p := certScheduleBaseActual
    K.C_force * charFRemSMain K n j * Real.sqrt E_s' ≤
      2 * charEnergyCfl M_dir * egloCS p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * 1 * ((egloL n) ^ 2 / (n : ℝ)) *
        charEnergyPhi M_dir q n j s'.1 ∧
    K.C_force * charFRemRho K n j * Real.sqrt E_s' ≤
      2 * (charEnergyCrho M_dir / p.c0) * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) *
        charEnergyPhi M_dir q n j s'.1 := by
  intro K p
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hcBetaPos : 0 < K.c_beta := K.hcBetaPos
  have hKrefPos : 0 < K.K_ref := K.hKrefPos
  have hKbdyPos : (0 : ℝ) < (K.K_bdy : ℝ) := K.hKbdyPos
  have hCforcePos : 0 < K.C_force := K.hCforcePos
  set Φj := charEnergyPhi M_dir q n j s'.1
  have hΦjPos : 0 < Φj := charEnergyPhi_pos M_dir q (by omega) j _
  have hRtEs' : Real.sqrt E_s' ≤ Real.sqrt 2 * Φj := by
    have := Real.sqrt_le_sqrt hEs'Le
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΦjPos.le] at this
  have hRtEs'2 : Real.sqrt E_s' ≤ 2 * Φj :=
    le_trans hRtEs' (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hΦjPos.le)
  refine ⟨?_, ?_⟩
  · have hLSq : (egloL n) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hLogPos.le
    have hCflGe : K.C_force * (6 * K.K_ref ^ 2 * (640000 / K.c_beta)) ≤ charEnergyCfl M_dir := by
      unfold charEnergyCfl; dsimp only; rw [K.hCforceEq, K.hKrefEq, K.h2DEq, K.hcBetaEq]
      have hEq : (6 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) ^ 2 *
          (640000 / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))) =
          6 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) ^ 2 * (640000 : ℝ) /
            ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) := by ring
      rw [hEq]; linarith only []
    have hM1 := mul_le_mul_of_nonneg_left hRtEs'2 (show 0 ≤ K.C_force * charFRemSMain K n j by
      unfold charFRemSMain; have := (egloCS_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
    have hM2 := mul_le_mul_of_nonneg_right hCflGe (show 0 ≤ 2 * egloCS p q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * Φj by
      have := (egloCS_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
    rw [hLSq]; unfold charFRemSMain at hM1 ⊢
    dsimp only [p] at hM1 hM2 ⊢
    linarith only [hM1, hM2,
      show K.C_force * ((6 * K.K_ref ^ 2 * (640000 / K.c_beta)) * egloCS certScheduleBaseActual q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5)) * (2 * Φj) =
        (K.C_force * (6 * K.K_ref ^ 2 * (640000 / K.c_beta))) * (2 * egloCS certScheduleBaseActual q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * Φj) by ring,
      show charEnergyCfl M_dir * (2 * egloCS certScheduleBaseActual q n * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * Φj) =
        2 * charEnergyCfl M_dir * egloCS certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * 1 * (Real.log (n : ℝ) / (n : ℝ)) * Φj by ring]
  · have hCrhoGe : K.C_force * ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / ((6 / 5 : ℝ) * p.c0) + 1) ≤
        charEnergyCrho M_dir / p.c0 := by
      have hEq : (K.C_force * ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / (6 / 5 : ℝ) + p.c0) + p.c0) / p.c0 =
          K.C_force * ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / ((6 / 5 : ℝ) * p.c0) + 1) + 1 := by
        field_simp [hc0Pos.ne'] <;> ring
      have hRhoEq : charEnergyCrho M_dir = K.C_force * ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / (6 / 5 : ℝ) + p.c0) + p.c0 := by
        dsimp only [p]; unfold charEnergyCrho; dsimp only; rw [K.hCforceEq, K.hKrefEq, K.hKbdyEq, K.h2DEq, K.hcBetaEq]
      rw [hRhoEq, hEq]; linarith only []
    have hFRho0 : 0 ≤ charFRemRho K n j := by
      unfold charFRemRho; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity
    have hM1 := mul_le_mul_of_nonneg_left hRtEs'2 (mul_nonneg hCforcePos.le hFRho0)
    have hM2 := mul_le_mul_of_nonneg_right hCrhoGe (show 0 ≤ 2 * egloCQ p q n * (egloEClock p n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * Φj by
      have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le; positivity)
    unfold charFRemRho at hM1 ⊢
    dsimp only [p] at hM1 hM2 ⊢
    linarith only [hM1, hM2,
      show K.C_force * (((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / ((6 / 5 : ℝ) * certScheduleBaseActual.c0) + 1) *
          egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ))) * (2 * Φj) =
        (K.C_force * ((6 * (48 + 33 * (K.K_bdy : ℝ)) * K.K_ref ^ 2 * (640000 : ℝ) * (640000 / K.c_beta)) / ((6 / 5 : ℝ) * certScheduleBaseActual.c0) + 1)) *
          (2 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * Φj) by ring,
      show (charEnergyCrho M_dir / certScheduleBaseActual.c0) * (2 * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * Φj) =
        2 * (charEnergyCrho M_dir / certScheduleBaseActual.c0) * egloCQ certScheduleBaseActual q n * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) * (1 / (n : ℝ)) * Φj by ring]

private theorem charEnergy_condExp_dZ_eq
    {M_dir D₀ n : ℕ} {q : certScheduleBaseActual.DEMParams} (hn3 : 3 ≤ n)
    (idx : CharEnergyIdx D₀) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hs' : (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hFib : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).fiberProb
      (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))) j ω ≠ 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let hm := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let Z_pref := charZPref M_dir D₀ q hn3
    let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
    μ.condExp ℱ j (fun ω' => liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ω =
      μ.condExp ℱ j (fun ω' =>
        charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
        charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) ω -
      (PhiSq idx (j + 1) - PhiSq idx j) := by
  intro p hn N RB2 hm spec μ ℱ Z_pref PhiSq
  have hPt : ∀ ω', liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
      (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
       charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) +
      (-(PhiSq idx (j + 1) - PhiSq idx j)) := fun ω' => by
    have h1 : liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
        liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx (j + 1) ω' -
        liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx j ω' := by
      unfold liftPrefixProc; dsimp only [N, Z_pref, charZPref, p, RB2, PhiSq]; split_ifs <;> first | omega | ring
    rw [h1, charEnergyIntFrozenExcess_step_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx hj ω', if_pos hs']; ring
  have hFn : (fun ω' => liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') =
      fun ω' => (charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
        charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) +
        (-(PhiSq idx (j + 1) - PhiSq idx j)) := funext hPt
  rw [hFn, μ.condExp_add ℱ j, μ.condExp_const ℱ j _ ω hFib]; ring

private theorem charEnergy_condExp_dZ_retired
    {M_dir D₀ n : ℕ} {q : certScheduleBaseActual.DEMParams} (hn3 : 3 ≤ n)
    (idx : CharEnergyIdx D₀) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hs' : ¬ (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hFib : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).fiberProb
      (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))) j ω ≠ 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let Z_pref := charZPref M_dir D₀ q hn3
    μ.condExp ℱ j (fun ω' => liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ω ≤ 0 := by
  intro p hn N RB2 spec μ ℱ Z_pref
  let hm := egloMicroGridM_pos p n
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  have hZeroFn : (fun ω' => liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') = fun _ => (0 : ℝ) := by
    funext ω'
    have h1 : liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω' =
        liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx (j + 1) ω' -
        liftPrefixProc (charEnergyIntFrozenExcess (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq) idx j ω' := by
      unfold liftPrefixProc; dsimp only [N, Z_pref, charZPref, p, RB2, PhiSq]; split_ifs <;> first | omega | ring
    rw [h1, charEnergyIntFrozenExcess_step_eq hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq idx hj ω', if_neg hs']
  rw [hZeroFn, μ.condExp_const ℱ j 0 ω hFib]

private theorem charEnergy_prefix_track_bounds
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjStop : j < prefixStop (orFailureRule rStop ruleStateAborted) ω)
    (hFib : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
      (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
      certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).fiberProb
      (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))) j ω ≠ 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
    let st := ω jF
    FullBand1Invariant spec st ∧
    StateInvariant j st.toProcessState ∧
    (¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) jF (pathPrefix ω jF)) ∧
    (¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) jF (pathPrefix ω jF)) ∧
    (∀ t : Fin (j + 1), ∀ c ∈ spec.A_cur t.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
      (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0) ∧
    (∀ c₂ ∈ spec.A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
      ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0) ∧
    (∀ t : Fin (j + 1), ∀ c₁ ∈ spec.A_cur t.1, ∀ ij : Fin m × Fin m,
      ∀ (a₀ : NonTrivCharIdx D₀) (isIm₀ : Bool),
      (∑ σ₁ : Band1StateSig p.R0,
        |egloQHat hn p.R0 M_dir hm D₀ (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩ σ₁ a₀ isIm₀|) ≤
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
        (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) ∧
    (∀ c' ∈ spec.A_cur j, charQMin E.R.K n ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ)) := by
  intro p hn N RB2 m hm spec jF st
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let rStopEff := orFailureRule rStop ruleStateAborted
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
  have hExPos : ∃ ω₀, ℱ.hist j ω₀ = ℱ.hist j ω ∧ 0 < μ.prob ω₀ := by
    by_contra hNo; push Not at hNo; apply hFib; unfold FinProbSpace.fiberProb
    refine Finset.sum_eq_zero fun ω₀ _ => ?_
    split_ifs with hH
    · exact le_antisymm (hNo ω₀ hH) (μ.prob_nonneg ω₀)
    · rfl
  rcases hExPos with ⟨ω₀, hH0, hP0⟩
  have hEqJ0 : ω₀ jF = st := agree_of_pathFiltration_eq hj.le hH0 jF le_rfl
  have hInv1 : FullBand1Invariant spec st := hEqJ0 ▸ fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω₀ hP0 j hj.le
  have hInvSt : StateInvariant j st.toProcessState := hEqJ0 ▸ (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω₀ hP0).2.2 j hj.le
  have hNotStopT : ∀ t : Fin (j + 1), ¬ rStop ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩
      (pathPrefix ω ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩) := fun t hF => by
    have hLe : prefixStop rStopEff ω ≤ t.1 :=
      (firstFailure_le_iff _ ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hj.le)⟩).mpr ⟨_, le_rfl, Or.inl hF⟩
    dsimp only [rStopEff] at hLe hjStop; have := t.2; omega
  have hNotCoreJ := E.R.hCovCore jF (pathPrefix ω jF) (hNotStopT (Fin.last j))
  have hNotQJ := E.R.hCovQ jF (pathPrefix ω jF) (hNotStopT (Fin.last j))
  have hNotSHatJ := E.R.hCovSHat jF (pathPrefix ω jF) (hNotStopT (Fin.last j))
  have hOpenLoAll : ∀ t : Fin (j + 1), ∀ c ∈ spec.A_cur t.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
      (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := by
    intro t c hc
    have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
    let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_le htLt.le⟩
    have hPtT : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; congr 1
    have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 tF (pathPrefix ω tF) :=
      fun h => E.R.hCovCore tF (pathPrefix ω tF) (hNotStopT t) (Or.inl h)
    have hAbs : |(((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c| ≤
        certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c := by
      by_contra hGt; push Not at hGt; exact hNotM ⟨htLt, c, hc, by rw [hPtT]; exact hGt⟩
    have hQRefGe2 := (E.R.hActN t.1 htLt c hc).2.2
    have hLo : (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c ≤
        (((pathPrefix ω jF t).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have h1 := (abs_le.mp hAbs).1; have h2 := certGloCoreRelTol_le_quarter; nlinarith only [h1, h2, hQRefGe2]
    refine ⟨by unfold concreteQRef concreteQRefGen at hLo; linarith only [hLo], fun h0 => ?_⟩
    rw [h0, Nat.cast_zero] at hLo; linarith only [hLo, hQRefGe2]
  have hOpenLoJ : ∀ c₂ ∈ spec.A_cur j,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ ≤
      ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ∧
      (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 := fun c₂ hc₂ => by
    have hLo := hOpenLoAll (Fin.last j) c₂ hc₂; rw [hPtJ] at hLo; simpa only [Fin.val_last] using hLo
  have hQHatAll : ∀ t : Fin (j + 1), ∀ c₁ ∈ spec.A_cur t.1, ∀ ij : Fin m × Fin m,
      ∀ (a₀ : NonTrivCharIdx D₀) (isIm₀ : Bool),
      (∑ σ₁ : Band1StateSig p.R0,
        |egloQHat hn p.R0 M_dir hm D₀ (pathPrefix ω jF t) ⟨c₁, ij.1, ij.2⟩ σ₁ a₀ isIm₀|) ≤
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t.1 c₁ *
        (egloCQ p q n * (egloEClock p n t.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
    intro t c₁ hc₁ ij a₀ isIm₀
    have htLt : t.1 < N := lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj
    let tF : Fin (N + 1) := ⟨t.1, Nat.lt_succ_of_le htLt.le⟩
    have hPtT : pathPrefix ω tF (Fin.last t.1) = pathPrefix ω jF t := by unfold pathPrefix; congr 1
    have hNotQH := E.R.hCovQHat tF (pathPrefix ω tF) (hNotStopT t)
    have hActP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) htLt hc₁
    let B₁ : LiveMicroCellIdx p.R0 M_dir m := ⟨⟨c₁, ij.1, ij.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(c₁, ij), Finset.mem_product.mpr ⟨hActP.1, Finset.mem_univ ij⟩, rfl⟩, hActP.2.2.1⟩⟩
    by_contra hGt; push Not at hGt
    exact hNotQH ⟨B₁, a₀, isIm₀, hActP.2.2.2, by rw [hPtT]; exact hGt⟩
  have hQGe : ∀ c' ∈ spec.A_cur j, charQMin E.R.K n ≤ ((st.openSet ∩ spec.cellPts c').card : ℝ) := fun c' hc' => by
    have hNotM : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCoreJ (Or.inl h)
    have hAbs : |((st.openSet ∩ spec.cellPts c').card : ℝ) - concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c'| ≤
        certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c' := by
      by_contra hGt; push Not at hGt; exact hNotM ⟨hj, c', hc', by rw [hPtJ]; exact hGt⟩
    have hRefGe := (E.R.hActN j hj c' hc').2.1
    unfold charQMin
    nlinarith only [(abs_le.mp hAbs).1, hRefGe, certGloCoreRelTol_le_quarter, E.R.K.hcCellPos, Real.rpow_pos_of_pos hnPos (1 + (96 / 100 : ℝ) * certEps0)]
  exact ⟨hInv1, hInvSt, hNotQJ, hNotSHatJ, hOpenLoAll, hOpenLoJ, hQHatAll, hQGe⟩

private lemma charEnergyPhiSq_def_eq {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    (n : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool) (s : Fin 10594) (j : ℕ) :
    charEnergyPhiSq M_dir D₀ q n (a, isIm, s) j = (charEnergyPhi M_dir q n j s.1) ^ 2 := rfl

set_option maxHeartbeats 2400000 in
private theorem charEnergy_superCrit_le
    {M_dir D₀ : ℕ} {q : certScheduleBaseActual.DEMParams}
    {C_stk : ℝ} {A_stk n : ℕ} {hn3 : 3 ≤ n} {c_cell C_area : ℝ}
    {rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop)
    (hItoStepLe : ∀ idx : CharEnergyIdx D₀, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      (certStageOfStep n (j + 1)).1 ≤ idx.2.2.1 →
      ∀ ω, j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
        (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) certScheduleBaseActual.C0
        certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
        (Nat.floor (certMass * (n : ℝ)))).condExp
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
          (Nat.floor (certMass * (n : ℝ)))) j (fun ω' =>
        charEnergyStepL2 (by omega : 0 < n) certScheduleBaseActual.R0 M_dir
          (Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)) D₀ (egloMicroGridM_pos certScheduleBaseActual n)
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤
        0.04 * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) * charEnergyPhiSq M_dir D₀ q n idx j) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let Z_pref := charZPref M_dir D₀ q hn3
    let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => charEnergyPhiSq M_dir D₀ q n idx 0
    ∀ idx : CharEnergyIdx D₀, ∀ j < N, 0 < j → ∀ ω,
      j < prefixStop (orFailureRule rStop ruleStateAborted) ω →
      -W_crit idx j < liftPrefixProc Z_pref idx j ω →
      liftPrefixProc Z_pref idx j ω < 0 →
      μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
        (fun ω' => liftPrefixProc Z_pref idx (j + 1) ω' - liftPrefixProc Z_pref idx j ω') ω ≤ 0 := by
  intro p hn N RB2 spec μ Z_pref W_crit idx j hj _ ω hjStop _ _
  rcases idx with ⟨a, isIm, s'⟩
  let hm := egloMicroGridM_pos p n
  let K := E.R.K
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]
  · by_cases hs' : (certStageOfStep n (j + 1)).1 ≤ s'.1
    · have hsJ : (certStageOfStep n j).1 ≤ s'.1 := le_trans (certStageOfStep_mono n (Nat.le_succ j)) hs'
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      have hCEZ := charEnergy_condExp_dZ_eq (M_dir := M_dir) (q := q) hn3 (a, isIm, s') j hj hs' ω hFib
      rw [hCEZ]
      have ⟨hInv1, hInvSt, hNotQJ, hNotSHatJ, hOpenLoAll, hOpenLoJ, hQHatAll, hQGe⟩ :=
        charEnergy_prefix_track_bounds E j hj ω hjStop hFib
      have ⟨_, _, _, _, hCharAll, _⟩ := E.hGoodAtJ j hj ω hjStop
      have hγ3 := charEnergy_gamma3_bound E j hj st hOpenLoJ
      have ⟨hCQeClock, hcQ1⟩ := charEnergy_cQeClock_bound E j hj
      have hYDrift := charEnergy_yDrift_bound E (a, isIm, s') j hj hs' ω hjStop hFib hInv1 hInvSt
        hNotQJ hNotSHatJ hOpenLoAll hQHatAll hQGe hCQeClock hcQ1
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hc0Pos : 0 < p.c0 := p.c0_pos
      have hTolPos : 0 < 1 - certGloCoreRelTol := by linarith only [certGloCoreRelTol_le_quarter]
      have hFE0 : 0 ≤ charFRemE K n := by
        unfold charFRemE charDeltaMax certAlphaDiscStepLip certAlphaDiscDerivMax
        have := K.hCdqcTotNN; have := K.hCarea1Pos; have := K.hStepRateNN; positivity
      have hFS0 : 0 ≤ charFRemS K n j := by
        unfold charFRemS charFRemSMain charFRemSRem charQMin
        have := (egloCS_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le
        have := K.hcBetaPos; have := K.hKrefPos; have := K.hcCellPos; have := K.hCoscTotNN; have := K.hCovNN; positivity
      have hFRho0 : 0 ≤ charFRemRho K n j := by
        unfold charFRemRho; have := (egloCQ_pos p q (n := n) (by omega)).le; have := (egloEClock_pos p n j).le
        have := K.hcBetaPos; have := K.hKrefPos; have := K.hKbdyPos; positivity
      have hEpsVNN : 0 ≤ charEpsV K n := by unfold charEpsV; have := K.hCv1NN; positivity
      have hEpsBNN : 0 ≤ charEpsBeta K n := by unfold charEpsBeta; have := K.hCβ1NN; positivity
      have hΔNN : 0 ≤ charDeltaMax K n := by unfold charDeltaMax; have := K.hStepRateNN; positivity
      have hR1TotNN : 0 ≤ charR1Tot K n := by unfold charR1Tot; have := certBand1RateConst_pos.le; have := K.hDrNN; positivity
      let Φj := charEnergyPhi M_dir q n j s'.1
      have hEsLe := hCharAll (a, isIm, certStageOfStep n j) le_rfl
      rw [charEnergyPhiSq_def_eq] at hEsLe
      have hEs'Le := hCharAll (a, isIm, s') hsJ
      rw [charEnergyPhiSq_def_eq] at hEs'Le
      have hMigBound := charEnergy_mig_bound E a isIm s' j hj hsJ ω hNotQJ hOpenLoJ hγ3 hCQeClock hEsLe hEs'Le
      have hMigRem := charEnergy_migRem_bound E s' j hsJ _ _ hEsLe hEs'Le
      have hErrRem := charEnergy_errRem_bound E s' j _ hEs'Le
      have hForceRem := charEnergy_forceRem_bound E s' j hj _ hEs'Le
      have ⟨hDriftS, hDriftRho⟩ := charEnergy_driftS_rho_bounds E s' j _ hEs'Le
      have hBarLo : 2.4 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 ≤
          charEnergyPhiSq M_dir D₀ q n (a, isIm, s') (j + 1) - charEnergyPhiSq M_dir D₀ q n (a, isIm, s') j :=
        phiStage_sq_step_lower p (by omega) j s'.1
      have hTNN : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * Φj ^ 2 := by positivity
      have hRemTot := charEnergy_remTot_le
        (ito := 0.04 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * charEnergyPhiSq M_dir D₀ q n (a, isIm, s') j)
        hMigRem hErrRem hForceRem rfl hTNN
      have hDEM := charEnergy_drift_nonpos_phi (M_dir := M_dir) (q := q) hn3 j s'.1
        hMigBound hDriftS hDriftRho hRemTot hBarLo
      exact charEnergy_stepCE_apply
        (M_γ := 3)
        (F_rem_S := charFRemS K n j)
        (F_rem_S_main := charFRemSMain K n j)
        (F_rem_S_rem := charFRemSRem K n)
        (bar := charEnergyPhiSq M_dir D₀ q n (a, isIm, s') (j + 1) - charEnergyPhiSq M_dir D₀ q n (a, isIm, s') j)
        hn3 p.R0 M_dir RB2 D₀ E.R.hRB2Pos hm p.C0 p.uMax p.eta1
        hj hj.le (a, isIm, s') ω hFib K.h2DEq K.hCforceEq rfl
        (charGamma (M_dir := M_dir) hn3 j st) (fun _ => by unfold charGamma; rfl)
        K.hcBetaPos hEpsVNN hEpsBNN hΔNN E.hΔLe1 hR1TotNN
        (by norm_num : (0 : ℝ) ≤ 3) hFS0 hFRho0 hFE0
        (fun c hc => (E.hBand1Step j hj c hc).1) (fun c hc => (E.hBand1Step j hj c hc).2.1)
        (fun c hc => (E.hBand1Step j hj c hc).2.2.1) (fun c hc => (E.hBand1Step j hj c hc).2.2.2)
        (fun c hc => ⟨(E.hQStepAll j hj c hc).1, (E.hQStepAll j hj c hc).2.1⟩)
        hγ3 hYDrift (hItoStepLe (a, isIm, s') j hj hs' ω hjStop) hDEM
    · exact charEnergy_condExp_dZ_retired (M_dir := M_dir) (q := q) hn3 (a, isIm, s') j hj hs' ω hFib


set_option maxHeartbeats 2000000 in
/-- **COMPLETE ACTUAL `I_stk` CHARACTER-ENERGY FIRST-FAILURE TAIL (`concretePaperSpecFull_charEnergyInt_tail_discharged`)**:
    Discharges `ruleStkCharIntFrozen` directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
    at `certScheduleBaseActual` via `ConcreteCriticalFreedman.stopped_criticalWindow_failureRule_tail` +
    `charEnergyStageInt_oneStep_condExp_le` + `charEnergyStepL2Raw_condExp_le` + `DEM.char_energy_drift_nonpos`! -/
theorem concretePaperSpecFull_charEnergyInt_tail_discharged
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    (C_stk : ℝ) (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    ∃ N_ch : ℕ, 3 ≤ N_ch ∧ ∀ n ≥ N_ch, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ (egloCQ p q n) k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ (egloCS p q n) k pref) →
        (∀ k pref, ¬ rStop k pref →
          ¬ ruleStkCharIntFrozen hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (charEnergyPhiSq M_dir D₀ q n) k pref) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        μ.probOf (fun ω =>
            prefixStop (ruleStkCharIntFrozen hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1
              (charEnergyPhiSq M_dir D₀ q n)) ω ≤ N ∧
            prefixStop (ruleStkCharIntFrozen hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1
              (charEnergyPhiSq M_dir D₀ q n)) ω ≤ prefixStop rStop ω) ≤
          charEnergyTailBound M_dir D₀ n := by
  intro p
  obtain ⟨c_cell, C_area, hcCellPos, hCarea0, N_cal, hNcal3, hCal⟩ :=
    exists_N_egloRS_base_calibrations hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive C_stk hCstk A_stk
  let K := mkCharEnergyConsts (M_dir := M_dir) hD₀ q C_stk hCstk A_stk c_cell C_area hcCellPos hCarea0
  obtain ⟨N_pow, hNpow3, hNpow⟩ := exists_N_const_mul_log_pow_le_rpow (C := K.C_m_big) (δ := K.δ_min) K.hδMinPos (A_stk + 35)
  obtain ⟨N_exp, hNexp3, hNexp⟩ := exists_N_poly_mul_exp_neg_sqLog_lt (C := K.C_exp_big) (p := 10) (c := 1)
    K.hCexpBigPos.le (by norm_num) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 100)
  let N_log : ℕ := max 3 (Nat.ceil (Real.exp K.C_m_big))
  let N_ch : ℕ := max N_cal (max N_pow (max N_exp N_log))
  refine ⟨N_ch, le_trans hNcal3 (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  intro hn N RB2 m hm spec μ rExtExtra rStop hCovCore hCovExt hCovQ hCovQHat hCovSHat hCovChar hStk
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) hnGe
  have hnPow : N_pow ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
  have hnExp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnLog : N_log ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLogBig : K.C_m_big ≤ Real.log (n : ℝ) := by
    have hExpLe : Real.exp K.C_m_big ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (Real.exp K.C_m_big)) (by exact_mod_cast le_trans (le_max_right 3 _) hnLog)
    calc K.C_m_big = Real.log (Real.exp K.C_m_big) := (Real.log_exp K.C_m_big).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hExpLe
  have hCalN := hCal n hnCal hn
  rcases hCalN with ⟨⟨hRB2Pos, hR0RB2, hRB2LeN, hRB2Lo, hRB2Hi, hLogGe2, hmGe1, hmLeN, hmLo, hmHi, hScaleLe4, hScaleRatio, hnSize, hStepLip⟩,
    ⟨hQSlN, hActN, hTgtLt1, hLineSum, hGeomN, hAreaN, hNonEmptyScale, _, hTolCalN⟩,
    ⟨hGrazN, _, ⟨_, hδYLeLog, _, _⟩, ⟨_, hPthinLe1, _, _, _, _⟩⟩, _⟩
  have hPowMaster : K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ K.δ_min := hNpow n hnPow
  have hExpMaster : K.C_exp_big * ((n : ℝ) ^ 10) * Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) < 1 / 100 := by
    have h := hNexp n hnExp
    rwa [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir :=
    fun d hd x y => (certM400_all_directions_pure d hd x y).1
  have hBetaLoLe : ∀ k ≤ N, ∀ c : PaperRefinedCell p.R0, K.c_beta ≤ charBetaTot M_dir n k c := by
    intro k hk c
    rw [K.hcBetaEq]
    have hEach : ∀ d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir : ℝ) ≤ band1BetaTotStep M_dir n k d.1 (c.band1Band d) := fun d => by
      unfold band1BetaTotStep band1BetaTotStepGen
      apply betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d (c.band1Band d)
      have hMono : band1CumLoadStep M_dir n k d.1 (c.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
            fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (div_nonneg zero_le_one hnPos.le)
      rw [show (45 / 100 : ℝ) = (0.45 : ℝ) by norm_num] at hEnd
      exact le_trans hMono hEnd
    have hP := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0)))
      (fun _ _ => by unfold certEpsDir; norm_num) (fun d _ => hEach d)
    rwa [Finset.prod_const, Finset.card_univ] at hP
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith only [h1, h2, hnPos]
  let PhiSq : CharEnergyIdx D₀ → ℕ → ℝ := charEnergyPhiSq M_dir D₀ q n
  let rPure := ruleStkCharIntPure (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq
  let rFroz := ruleStkCharIntFrozen (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 PhiSq
  let rStopEff := orFailureRule rStop ruleStateAborted
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hNS => not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      (fun k' hk' c hc => (hActN k' hk' c hc).2.2) k pref (hCovCore k pref hNS)
  have hStopEffLe : ∀ ω, prefixStop rStopEff ω ≤ prefixStop rStop ω := fun ω => by
    dsimp only [rStopEff]; rw [prefixStop_orFailureRule]; exact min_le_left _ _
  have hProbEqPure : μ.probOf (fun ω => prefixStop rFroz ω ≤ N ∧ prefixStop rFroz ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop rPure ω ≤ N ∧ prefixStop rPure ω ≤ prefixStop rStopEff ω) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) :=
        (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hP).1
      have hEqRule : (fun t => rFroz t (pathPrefix ω t)) = (fun t => rPure t (pathPrefix ω t)) := by
        funext t; refine propext ⟨fun h => h.resolve_left (by change ¬ (ω 0 ≠ _); push Not; exact hInit0), Or.inr⟩
      have hStopEq : prefixStop rFroz ω = prefixStop rPure ω := by unfold prefixStop; rw [hEqRule]
      have hStopEffEq : prefixStop rStopEff ω = prefixStop rStop ω :=
        prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty ω hP
      dsimp only
      by_cases hC : prefixStop rFroz ω ≤ N ∧ prefixStop rFroz ω ≤ prefixStop rStop ω
      · rw [if_pos hC, if_pos (by rwa [← hStopEq, hStopEffEq])]
      · rw [if_neg hC, if_neg (by rwa [← hStopEq, hStopEffEq])]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  refine le_trans hProbEqPure ?_
  let Rraw : CharEnergyRaw M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop := {
    K := K, hM := hM, hDiv80k := hDiv80k, hD₀ := hD₀, hMSize := hMSize, hCstk := hCstk,
    hCovCore := hCovCore, hCovExt := hCovExt, hCovQ := hCovQ, hCovQHat := hCovQHat,
    hCovSHat := hCovSHat, hCovChar := hCovChar, hStk := hStk,
    hRB2Pos := hRB2Pos, hR0RB2 := hR0RB2, hRB2LeN := hRB2LeN, hRB2Lo := hRB2Lo, hRB2Hi := hRB2Hi,
    hLogGe2 := hLogGe2, hmGe1 := hmGe1, hmLeN := hmLeN, hmLo := hmLo, hmHi := hmHi,
    hScaleLe4 := hScaleLe4, hScaleRatio := hScaleRatio, hnSize := hnSize, hStepLip := hStepLip,
    hQSlN := hQSlN, hActN := hActN, hTgtLt1 := hTgtLt1, hLineSum := hLineSum, hGeomN := hGeomN,
    hAreaN := hAreaN, hNonEmptyScale := hNonEmptyScale, hTolCalN := hTolCalN,
    hGrazN := hGrazN, hδYLeLog := hδYLeLog, hPthinLe1 := hPthinLe1,
    hLogBig := hLogBig, hPowMaster := hPowMaster, hExpMaster := hExpMaster,
    hDirCap := hDirCap, hBetaLoLe := hBetaLoLe, hNLe2n := hNLe2n,
    hCovEmpty := hCovEmpty, hStopEffLe := hStopEffLe
  }
  have ⟨hqSlMinEq, hNBLoGe, hNM1Le, hΔLe1, hBmicroNN, hBmacroNN, hBmicroLe, hBmacroLe,
      hCdetLe, hS2RawCapLe, hMrawPoly, hPbadPoly, hRFLeN2, hRB2Ratio, hCareaDivHalf, hAreaHalf⟩ :=
    charEnergy_scaleBounds Rraw
  have hGoodAtJ := charEnergy_goodAtJ Rraw
  have hQStepAll := charEnergy_qStepAll Rraw hΔLe1
  have hBand1Step := charEnergy_band1Step Rraw
  have hDelAtJ := charEnergy_delAtJ Rraw
  let E : CharEnergyRun M_dir D₀ q C_stk A_stk n hn3 c_cell C_area rExtExtra rStop := {
    R := Rraw, hqSlMinEq := hqSlMinEq, hNBLoGe := hNBLoGe, hNM1Le := hNM1Le, hΔLe1 := hΔLe1,
    hBmicroNN := hBmicroNN, hBmacroNN := hBmacroNN, hBmicroLe := hBmicroLe, hBmacroLe := hBmacroLe,
    hCdetLe := hCdetLe, hS2RawCapLe := hS2RawCapLe, hMrawPoly := hMrawPoly, hPbadPoly := hPbadPoly,
    hRFLeN2 := hRFLeN2, hRB2Ratio := hRB2Ratio, hCareaDivHalf := hCareaDivHalf, hAreaHalf := hAreaHalf,
    hGoodAtJ := hGoodAtJ, hQStepAll := hQStepAll, hBand1Step := hBand1Step, hDelAtJ := hDelAtJ
  }
  let Z_pref := charZPref M_dir D₀ q hn3
  let R_F := charRF n
  have hRFGe4 : (4 : ℝ) ≤ R_F := by unfold R_F charRF; nlinarith only [hLogGe2]
  have hRFPos : 0 < R_F := by linarith only [hRFGe4]
  let W_crit : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0
  let B_jump : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => PhiSq idx 0 / (16 * R_F)
  let ν_quad : CharEnergyIdx D₀ → ℕ → ℝ := fun idx _ => (PhiSq idx 0) ^ 2 / (16 * R_F)
  let badEv := charBadEv K hn3
  let p_bad_step := charPBadStep K n
  have hPhiSq0Pos : ∀ idx : CharEnergyIdx D₀, 0 < PhiSq idx 0 := fun idx =>
    sq_pos_of_pos (charEnergyPhi_pos M_dir q (by omega) 0 idx.2.2.1)
  have hPowSub : ∀ δ', K.δ_min ≤ δ' → K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) ≤ (n : ℝ) ^ δ' := fun δ' hδ' =>
    le_trans hPowMaster (Real.rpow_le_rpow_of_exponent_le hn1 hδ')
  have hInitEnergy : ∀ idx : CharEnergyIdx D₀,
      charEnergyStageInt hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 0
        (initFullState n (PaperBand1LineIdx n p.R0)) idx ≤ PhiSq idx 0 := by
    intro idx
    have hE0 := charEnergyStageInt_init_le hn p.R0 M_dir RB2 D₀ hM hD₀ hm hmLeN p.C0 p.uMax p.eta1 idx
    rw [← K.hKchEq] at hE0
    have hPhi0 : K.Φ_lo_c * (n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1) ≤ charEnergyPhi M_dir q n 0 idx.2.2.1 := by
      rw [K.hPhiLoCEq]; exact (charEnergyPhi_bounds M_dir q hn3 hLogGe2 (Nat.zero_le N) idx.2.2.1).1
    have hPhiSqLo : K.Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) ≤ PhiSq idx 0 := by
      have hSq := pow_le_pow_left₀ (by have := K.hPhiLoCPos; positivity) hPhi0 2
      have hPow : ((n : ℝ) ^ (-(3 / 10 : ℝ) * p.eta1)) ^ 2 = (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow, hPow] at hSq; exact hSq
    have hmN : (m : ℝ) / (n : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3 - 1) := by
      rw [div_le_iff₀ hnPos]
      have hEq : 2 * (n : ℝ) ^ (p.eta1 / 3 - 1) * (n : ℝ) = 2 * (n : ℝ) ^ (p.eta1 / 3) := by
        rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [hnPos.ne']
      linarith only [hmHi, hEq]
    have hE0' : (160000 : ℝ) * (4 * K.K_ch * ((m : ℝ) / (n : ℝ))) ^ 2 ≤
        (160000 * (8 * K.K_ch) ^ 2) * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1 - 2) := by
      have h1 : 4 * K.K_ch * ((m : ℝ) / (n : ℝ)) ≤ (8 * K.K_ch) * (n : ℝ) ^ (p.eta1 / 3 - 1) := by
        have := mul_le_mul_of_nonneg_left hmN (show 0 ≤ 4 * K.K_ch by have := K.hKchPos; positivity); linarith only [this]
      have hSq := pow_le_pow_left₀ (by have := K.hKchPos; positivity) h1 2
      have hPow : ((n : ℝ) ^ (p.eta1 / 3 - 1)) ^ 2 = (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1 - 2) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]; congr 1; ring
      rw [mul_pow (8 * K.K_ch), hPow] at hSq
      have hM := mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 160000)
      linarith only [hM]
    have hC1 : 160000 * (8 * K.K_ch) ^ 2 / K.Φ_lo_c ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) : ℝ) := by
      have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (A_stk + 35) := one_le_pow₀ (by linarith only [hLogGe2])
      have hδ1 : K.δ_min ≤ 1 := le_trans K.hδMinLe1 (by linarith only [K.hEtaSmall])
      calc 160000 * (8 * K.K_ch) ^ 2 / K.Φ_lo_c ^ 2 ≤ K.C_m_big * 1 := by linarith only [K.hCm1]
        _ ≤ K.C_m_big * (Real.log (n : ℝ)) ^ (A_stk + 35) := mul_le_mul_of_nonneg_left hL1 K.hCmBigPos.le
        _ ≤ (n : ℝ) ^ (1 : ℝ) := hPowSub 1 hδ1
    have hRatioLe : (160000 * (8 * K.K_ch) ^ 2) * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1 - 2) ≤
        K.Φ_lo_c ^ 2 * (n : ℝ) ^ (-(6 / 10 : ℝ) * p.eta1) := by
      have hExp : (1 : ℝ) + ((2 / 3 : ℝ) * p.eta1 - 2) ≤ -(6 / 10 : ℝ) * p.eta1 := by linarith only [K.hEtaSmall]
      have hStep := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hnPos.le ((2 / 3 : ℝ) * p.eta1 - 2))
      rw [← Real.rpow_add hnPos] at hStep
      have hStep2 := le_trans hStep (Real.rpow_le_rpow_of_exponent_le hn1 hExp)
      have hMul := mul_le_mul_of_nonneg_left hStep2 (sq_nonneg K.Φ_lo_c)
      have hSimp : K.Φ_lo_c ^ 2 * (160000 * (8 * K.K_ch) ^ 2 / K.Φ_lo_c ^ 2 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1 - 2)) =
          (160000 * (8 * K.K_ch) ^ 2) * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1 - 2) := by field_simp [K.hPhiLoCPos.ne']
      linarith only [hMul, hSimp]
    linarith only [hE0, hE0', hRatioLe, hPhiSqLo]
  have hInit : ∀ idx : CharEnergyIdx D₀, ∀ ω, 0 < prefixStop rStopEff ω →
      liftPrefixProc Z_pref idx 0 ω ≤ -W_crit idx 0 := by
    intro idx ω _
    simp only [liftPrefixProc, Nat.zero_le, ↓reduceDIte]
    unfold Z_pref charZPref
    rw [charEnergyIntFrozenExcess_zero]; dsimp only [W_crit]; linarith only [hInitEnergy idx]
  have hFailImp : ∀ k pref, rPure k pref → ∃ idx : CharEnergyIdx D₀, 0 < k.1 ∧ 0 ≤ Z_pref idx k pref := by
    rintro k pref ⟨idx, hGe⟩
    refine ⟨idx, ?_, by unfold Z_pref charZPref; linarith only [hGe]⟩
    by_contra hK0; push Not at hK0
    have hkZero : k = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext (by dsimp only; omega)
    subst hkZero
    rw [charEnergyIntFrozenExcess_zero] at hGe
    linarith only [hGe, hInitEnergy idx, hPhiSq0Pos idx]
  have hRatio : ∀ idx : CharEnergyIdx D₀, ∀ k' ∈ Finset.Ico 0 N,
      R_F * (2 * (ν_quad idx k' + (W_crit idx k' - B_jump idx k') * B_jump idx k' / 3)) ≤
        (W_crit idx k' - B_jump idx k') ^ 2 := by
    intro idx k' _; set W := PhiSq idx 0; dsimp only [W_crit, B_jump, ν_quad]
    have hEqL : R_F * (2 * (W ^ 2 / (16 * R_F) + (W - W / (16 * R_F)) * (W / (16 * R_F)) / 3)) =
        (1 / 8 + (1 - 1 / (16 * R_F)) / 24) * W ^ 2 := by field_simp [hRFPos.ne'] <;> ring
    have hEqR : (W - W / (16 * R_F)) ^ 2 = (1 - 1 / (16 * R_F)) ^ 2 * W ^ 2 := by ring
    have hInvLe : 1 / (16 * R_F) ≤ 1 / 64 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hRFGe4]
    have hCoef : 1 / 8 + (1 - 1 / (16 * R_F)) / 24 ≤ (1 - 1 / (16 * R_F)) ^ 2 := by
      nlinarith only [hInvLe, (show (0 : ℝ) ≤ 1 / (16 * R_F) by positivity)]
    rw [hEqL, hEqR]; exact mul_le_mul_of_nonneg_right hCoef (sq_nonneg W)
  have hCondBad := charEnergy_condBad_le E
  have hS2TotCap := charEnergy_s2TotCap E
  have hJumpGood := charEnergy_jumpGood E hS2TotCap
  have hItoRawLe := charEnergy_itoRaw_le E hCondBad
  have hItoStepLe := charEnergy_itoStep_le E hItoRawLe
  have hQuad := charEnergy_quadVar_le E hCondBad hS2TotCap hItoRawLe
  have hSuperCrit := charEnergy_superCrit_le E hItoStepLe
  have hTail := stopped_criticalWindow_failureRule_tail μ rStopEff rPure Z_pref (fun _ => 0)
    (fun _ => Nat.zero_le N) hFailImp W_crit badEv hInit B_jump ν_quad
    (fun idx _ _ => div_pos (hPhiSq0Pos idx) (by positivity))
    (fun idx _ _ => div_pos (sq_pos_of_pos (hPhiSq0Pos idx)) (by positivity))
    (fun idx _ _ => by
      dsimp only [W_crit, B_jump]
      have h1 : PhiSq idx 0 / (16 * R_F) ≤ PhiSq idx 0 / 64 := div_le_div_of_nonneg_left (hPhiSq0Pos idx).le (by norm_num) (by linarith only [hRFGe4])
      linarith only [h1, hPhiSq0Pos idx])
    hRatio hSuperCrit hJumpGood hQuad
  have hBadTail := probOf_exists_prefixStop_bad_le μ rStopEff badEv (by unfold charPBadStep charRF; have := K.hKrefPos; have := K.h2DPos; positivity) hCondBad
  have hFinalLe : (N : ℝ) * p_bad_step + (Fintype.card (CharEnergyIdx D₀) : ℝ) * (N : ℝ) * Real.exp (-R_F) ≤
      charEnergyTailBound M_dir D₀ n := by
    unfold charEnergyTailBound; dsimp only [p_bad_step, R_F]; unfold charPBadStep charRF; rw [K.hKrefEq, K.h2DEq]
    have h1 := mul_le_mul_of_nonneg_right hNLe2n (show 0 ≤ (10594 : ℝ) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
      (Fintype.card (Band1StateSig p.R0) : ℝ) * (((egloMicroGridM p n : ℝ) ^ 2) + 1) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNLe2n (Nat.cast_nonneg (α := ℝ) (Fintype.card (CharEnergyIdx D₀))))
      (Real.exp_pos (-((Real.log (n : ℝ)) ^ 2))).le
    linarith only [h1, h2,
      show (2 * (n : ℝ)) * ((10594 : ℝ) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * (((egloMicroGridM p n : ℝ) ^ 2) + 1) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))) =
        (2 * (n : ℝ)) * (10594 : ℝ) * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) *
          (Fintype.card (Band1StateSig p.R0) : ℝ) * (((egloMicroGridM p n : ℝ) ^ 2) + 1) * (2 * Real.exp (-((Real.log (n : ℝ)) ^ 2))) by ring]
  exact le_trans hTail (le_trans (add_le_add hBadTail le_rfl) hFinalLe)

end NoThreeInLine.Closure
