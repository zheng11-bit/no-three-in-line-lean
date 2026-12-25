import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloOsc2Good

/-!
# Concrete `I_glo` Triple-Residual Closure (`R_k, S_k, R̂_k, Ŝ_k`) via Product-Metzler–Doob (`ConcreteGloRSDischarge`)

Discharges the remaining Band-3 triple-residual stopping rule `ruleGloEgloRSActual` for `I_glo`
directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Sliver-Free Scales, Live-Window Rules & `DS_clean_err` / `DS_hat_err` Discharges**:
   - `egloRScale n m := n² * ln n * egloScaleB n m`, `egloSScale n m := n * ln n * egloScaleB n m`;
   - `ruleGloEgloR`, `ruleGloEgloS`, `ruleGloEgloRHat`, `ruleGloEgloSHat`, `ruleGloEgloRSActual`;
   - Deterministic `ds_clean_err_le_of_not_egloS` and `ds_hat_err_le_of_not_egloSHat` plugging directly
     into `ConcreteGloFinalDischarge` (`c_S / c_Q = L^{-10} → 0`, ZERO `1 / qSl` loss).
2. **Polymorphic Truncated Product-Metzler–Doob First-Failure Engine**:
   - `prod3SigEquiv`, `prod2SigEquiv`, `metzler_prod3_doob_l1_bound_init`, `metzler_prod2_doob_l1_bound_init`;
   - `concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail`: unified observable-bad-step
     truncated Doob + `metzler_2D_doob_l1_bound_init` + `egloEClock_rpow_sum_le` engine covering
     all four triple-residual rules (`R_k, S_k, R̂_k, Ŝ_k`) without `g_V`, `ϑ`, or `k_act`.
3. **Band-3 Triple Line-Disjointness & Exact Initial-Value Discharges**:
   - `band3Triple_band1Lines_disjoint`: every Band-3 collinear triple `(p, w, v)` (`r_∞ > RB2 ≥ R0`)
     has `3 D` pairwise-distinct Band-1 lines (no two vertices share a Band-1 line!);
   - `egloROpen_sub_egloTR_zero = 0`, `egloSOpen_sub_egloTSClean_zero = 0`, `egloSHat_sub_egloTSHat_zero = 0`;
   - `band3CollinearPairs_line_univ_le`: `band3CollinearPairs RB2 v L univ ≤ 2 * n² / RB2` for any
     line `L` of height `≤ RB2`, giving `O(D₀ n^{-η₁})` initial discrepancy on `egloRHat - egloTRHat`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Sliver-Free Scales, Live-Window Cutoffs, `ruleGloEgloRSActual` & `DS` Error Bounds -/

/-- Sliver-free uniform geometric scale `n² ln n · egloScaleB n m` for `R_k, R̂_k`. -/
noncomputable def egloRScale (n m : ℕ) : ℝ :=
  ((n : ℝ) ^ 2) * Real.log (n : ℝ) * egloScaleB n m

/-- Sliver-free uniform geometric scale `n ln n · egloScaleB n m` for `S_k, Ŝ_k`. -/
noncomputable def egloSScale (n m : ℕ) : ℝ :=
  (n : ℝ) * Real.log (n : ℝ) * egloScaleB n m

lemma egloRScale_pos {n : ℕ} (hn2 : 2 ≤ n) (m : ℕ) : 0 < egloRScale n m := by
  unfold egloRScale
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB := egloScaleB_pos n m
  positivity

lemma egloSScale_pos {n : ℕ} (hn2 : 2 ≤ n) (m : ℕ) : 0 < egloSScale n m := by
  unfold egloSScale
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB := egloScaleB_pos n m
  positivity

/-- Simultaneous live exit tick for `R_k, R̂_k`: all three open vertices `(c₁, c₂, B₃.cell)` live. -/
noncomputable def egloExitR (n R0 : ℕ) {m : ℕ} (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℕ :=
  min (paperRefinedCellExitTick n R0 c₁)
    (min (paperRefinedCellExitTick n R0 c₂) (paperRefinedCellExitTick n R0 B₃.cell))

/-- Simultaneous live exit tick for `S_k, Ŝ_k`: both open vertices `(c₂, B₃.cell)` live. -/
noncomputable def egloExitS (n R0 : ℕ) {m : ℕ} (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : ℕ :=
  min (paperRefinedCellExitTick n R0 c₂) (paperRefinedCellExitTick n R0 B₃.cell)

/-- Live predicate for `R_k, R̂_k` triples. -/
def egloRIsLive (R0 : ℕ) {m : ℕ} (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : Prop :=
  paperRefinedCellIsLive R0 c₁ ∧ paperRefinedCellIsLive R0 c₂ ∧ paperRefinedCellIsLive R0 B₃.cell

/-- Live predicate for `S_k, Ŝ_k` triples. -/
def egloSIsLive (R0 : ℕ) {m : ℕ} (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) : Prop :=
  paperRefinedCellIsLive R0 c₂ ∧ paperRefinedCellIsLive R0 B₃.cell

/-- Finite macro-macro-micro index for `R_k, S_k` (`χ = 1`). -/
abbrev EgloTripIdx (R0 M_dir m : ℕ) :=
  { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
  { c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir } ×
  LiveMicroCellIdx R0 M_dir m

/-- Finite macro-macro-micro + character index for `R̂_k, Ŝ_k` (`χ ≠ 1`). -/
abbrev EgloTripCharIdx (R0 M_dir D₀ m : ℕ) :=
  EgloTripIdx R0 M_dir m × NonTrivCharIdx D₀ × Bool

/-- Prefix-adapted `R_k` (`χ = 1`) Band-3 triple tracking rule in `L¹` over `2^{3 D}` states. -/
def ruleGloEgloR (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) (c_R : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ idx : EgloTripIdx p.R0 M_dir m,
      egloRIsLive p.R0 idx.1.1 idx.2.1.1 idx.2.2.1 ∧
      k.1 ≤ egloExitR n p.R0 idx.1.1 idx.2.1.1 idx.2.2.1 ∧
      let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.1
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.2.1.1
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.2.2.1.cell
      (qSl1 * qSl2 * qSl3) * (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) <
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloROpen hn p.R0 M_dir RB2 hm st idx.1.1 idx.2.1.1 idx.2.2.1 σ₁ σ₂ σ₃ -
           egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st idx.1.1 idx.2.1.1 idx.2.2.1 σ₁ σ₂ σ₃|

/-- Prefix-adapted `S_k` (`χ = 1`) Band-3 triple tracking rule against `egloTSClean` in `L¹` over `2^{2 D}` states. -/
def ruleGloEgloS (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) (c_S : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ idx : EgloTripIdx p.R0 M_dir m,
      egloSIsLive p.R0 idx.2.1.1 idx.2.2.1 ∧
      k.1 ≤ egloExitS n p.R0 idx.2.1.1 idx.2.2.1 ∧
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.2.1.1
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.2.2.1.cell
      (qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) <
        ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloSOpen hn p.R0 M_dir RB2 hm st idx.1.1 idx.2.1.1 idx.2.2.1 σ₂ σ₃ -
           egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref idx.1.1 idx.2.1.1 idx.2.2.1 σ₂ σ₃|

/-- Prefix-adapted `R̂_k` (`χ ≠ 1`) Band-3 character triple tracking rule in `L¹` over `2^{3 D}` states. -/
def ruleGloEgloRHat (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (c_R : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ idx : EgloTripCharIdx p.R0 M_dir D₀ m,
      egloRIsLive p.R0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ∧
      k.1 ≤ egloExitR n p.R0 idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 ∧
      let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.1.1
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.2.1.1
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.2.2.1.cell
      (qSl1 * qSl2 * qSl3) * (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) <
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloRHat hn p.R0 M_dir RB2 D₀ hm st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2 -
           egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₁ σ₂ σ₃ idx.2.1 idx.2.2|

/-- Prefix-adapted `Ŝ_k` (`χ ≠ 1`) Band-3 character triple tracking rule in `L¹` over `2^{2 D}` states. -/
def ruleGloEgloSHat (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (c_S : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  let m := egloMicroGridM p n
  let hm : 0 < m := egloMicroGridM_pos p n
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ idx : EgloTripCharIdx p.R0 M_dir D₀ m,
      egloSIsLive p.R0 idx.1.2.1.1 idx.1.2.2.1 ∧
      k.1 ≤ egloExitS n p.R0 idx.1.2.1.1 idx.1.2.2.1 ∧
      let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.2.1.1
      let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 idx.1.2.2.1.cell
      (qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) <
        ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₂ σ₃ idx.2.1 idx.2.2 -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref idx.1.1.1 idx.1.2.1.1 idx.1.2.2.1 σ₂ σ₃ idx.2.1 idx.2.2|

/-- Unified prefix-adapted `E_glo` triple-residual stopping rule `rEgloRS` combining `(R, S, R̂, Ŝ)`. -/
def ruleGloEgloRSActual (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) (c_R c_S : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  or4FailureRule
    (ruleGloEgloR p hn M_dir RB2 c_R)
    (ruleGloEgloS p hn M_dir RB2 c_S)
    (ruleGloEgloRHat p hn M_dir RB2 D₀ c_R)
    (ruleGloEgloSHat p hn M_dir RB2 D₀ c_S)

/-- **DETERMINISTIC `DS_clean_err` BOUND FROM `¬ ruleGloEgloS`**:
    Cancels `qSl(k, c₂)` identically against `Q_k(c₂) ≥ (1/2) N₂ q̂_k(c₂)`! -/
theorem ds_clean_err_le_of_not_egloS (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {c_S ε_area c_beta : ℝ}
    (hcS0 : 0 ≤ c_S) (hεHalf : ε_area ≤ 1 / 2) (hcBetaPos : 0 < c_beta)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotS : ¬ ruleGloEgloS p hn M_dir RB2 c_S k pref)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d))
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
      (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (hkEx3 : k.1 ≤ paperRefinedCellExitTick n p.R0 B₃.1.cell) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 B₃.1.cell
    (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
           egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃)|) ≤
      (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
  intro m hm spec st K_ref qSl3
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hqSl3Pos : 0 < qSl3 := Real.exp_pos _
  -- Swap `∑ σ₃` inside `∑ c₂ ∈ spec.A_cur k.1` and `∑ c₁ ∈ paperRefinedCellFinset`!
  rw [Finset.sum_comm]
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (∑ σ₃ : Band1StateSig p.R0,
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
             egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃)|) ≤
        K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    intro c₂ hc₂
    have hc₂Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc₂
    have hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir := hc₂Prop.1
    have hc₂Live : paperRefinedCellIsLive p.R0 c₂ := hc₂Prop.2.2.1
    have hkEx2 : k.1 ≤ paperRefinedCellExitTick n p.R0 c₂ := hc₂Prop.2.2.2
    have hLo2 := (hOpenLo c₂ hc₂).1
    have hNe2 := (hOpenLo c₂ hc₂).2
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
      fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    have hqSl2Pos : 0 < qSl2 := Real.exp_pos _
    have hProd2Ge : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₂.band1Band d) :=
      hBetaLo c₂ hc₂Fin
    have hPCell2 : spec.pCell k.1 c₂ =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
          polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₂
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hVelNN : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ :=
      unifiedStageCellVelGen_nonneg _ _ _ _ c₂
    have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hAcc := (hAreaAcc c₂ hc₂Fin hC2Ne).2
      have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
        linarith [(abs_le.mp hAcc).2, hεHalf]
      rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hN2Pos).mp hUp; linarith
    have hPrefLe : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 ≤
        (640000 / c_beta) / ((n : ℝ) ^ 2) := by
      have hQHatEq : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ =
          (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₂.band1Band d)) * qSl2 := rfl
      have hQ2Ge : (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2) ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [hQHatEq] at hLo2
        have h1 : c_beta * qSl2 ≤ (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₂.band1Band d)) * qSl2 :=
          mul_le_mul_of_nonneg_right hProd2Ge hqSl2Pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))
        linarith
      have hInvQ : qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]
        have hMul := mul_le_mul_of_nonneg_left hQ2Ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcBetaPos.le)
        have hLhs : (2 / c_beta) * ((1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2)) =
            qSl2 * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by field_simp [hcBetaPos.ne']
        linarith
      have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
      calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2
          = spec.pCell k.1 c₂ * (qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
        _ ≤ spec.pCell k.1 c₂ * ((2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hInvQ hp2NN
        _ = (2 / c_beta) * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ *
            (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by rw [hPCell2]; ring
        _ ≤ (2 / c_beta) * 160000 * (2 / ((n : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hVelLe (by positivity)) hAreaDiv
              (div_nonneg (hAreaAcc c₂ hc₂Fin hC2Ne).1.le hN2Pos.le) (by positivity)
        _ = (640000 / c_beta) / ((n : ℝ) ^ 2) := by ring
    have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
          |egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
           egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃|) ≤
        (qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
      intro c₁ hc₁
      rw [Finset.sum_comm]
      by_contra hGt; push Not at hGt
      exact hNotS ⟨(⟨c₁, hc₁⟩, ⟨c₂, hc₂Fin⟩, B₃), ⟨hc₂Live, B₃.isLive⟩, le_min hkEx2 hkEx3, hGt⟩
    have hSumAbs : (∑ σ₃ : Band1StateSig p.R0,
          |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
             egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃)|) ≤
        K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
      calc _ ≤ ∑ σ₃ : Band1StateSig p.R0, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
              |egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
               egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃| :=
            Finset.sum_le_sum fun σ₃ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun c₁ _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
              |egloSOpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₂ σ₃ -
               egloTSClean hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃| := Finset.sum_comm
        _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) :=
            Finset.sum_le_sum hPerC1
        _ = K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
    have hTailNN : 0 ≤ K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3) := by
      have := egloScaleB_pos n m; unfold egloSScale
      have hE := Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5)
      positivity
    calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * _
        ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m))) :=
          mul_le_mul_of_nonneg_left hSumAbs hpDivNN
      _ = ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3)) := by ring
      _ ≤ ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3)) :=
          mul_le_mul_of_nonneg_right hPrefLe hTailNN
      _ = K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
          unfold egloSScale; field_simp [hnPos.ne']
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := by
    dsimp only [K_ref]; exact_mod_cast Finset.card_le_card hActSub
  have hRhsNN : 0 ≤ K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
      (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    have := egloScaleB_pos n m
    have hE := Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5)
    positivity
  calc ∑ c₂ ∈ spec.A_cur k.1, _
      ≤ ∑ _c₂ ∈ spec.A_cur k.1,
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) := Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) *
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) :=
          mul_le_mul_of_nonneg_right hCardLe hRhsNN
    _ = (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by ring

/-- **DETERMINISTIC `DS_hat_err` BOUND FROM `¬ ruleGloEgloSHat`**:
    Exact `χ ≠ 1` character analogue of `ds_clean_err_le_of_not_egloS`! -/
theorem ds_hat_err_le_of_not_egloSHat (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) {c_S ε_area c_beta : ℝ}
    (hcS0 : 0 ≤ c_S) (hεHalf : ε_area ≤ 1 / 2) (hcBetaPos : 0 < c_beta)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotSHat : ¬ ruleGloEgloSHat p hn M_dir RB2 D₀ c_S k pref)
    (hAreaAcc : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c.band1Band d))
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
      (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ∧
      ((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hkEx3 : k.1 ≤ paperRefinedCellExitTick n p.R0 B₃.1.cell) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 B₃.1.cell
    (∑ σ₃ : Band1StateSig p.R0, ∑ c₂ ∈ spec.A_cur k.1,
      (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
        |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
          (egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm)|) ≤
      (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
        (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
  intro m hm spec st K_ref qSl3
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hqSl3Pos : 0 < qSl3 := Real.exp_pos _
  rw [Finset.sum_comm]
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k.1,
      (∑ σ₃ : Band1StateSig p.R0,
        (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
          |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm)|) ≤
        K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    intro c₂ hc₂
    have hc₂Prop := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc₂
    have hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir := hc₂Prop.1
    have hc₂Live : paperRefinedCellIsLive p.R0 c₂ := hc₂Prop.2.2.1
    have hkEx2 : k.1 ≤ paperRefinedCellExitTick n p.R0 c₂ := hc₂Prop.2.2.2
    have hLo2 := (hOpenLo c₂ hc₂).1
    have hNe2 := (hOpenLo c₂ hc₂).2
    have hQ2Pos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe2)
    have hC2Ne : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 :=
      fun h0 => hNe2 (by simp [Finset.card_eq_zero.mp h0])
    have hN2Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC2Ne)
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    have hqSl2Pos : 0 < qSl2 := Real.exp_pos _
    have hProd2Ge := hBetaLo c₂ hc₂Fin
    have hPCell2 : spec.pCell k.1 c₂ =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₂ *
          polyArea p.R0 M_dir c₂ :=
      unifiedStagePCellGen_eq_vel_mul_polyArea
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass p.R0 M_dir (certStageOfStep n k.1) hc₂
    have hVelLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n k.1) c₂ ≤ 160000 :=
      stage_cell_velocity_le (certStageOfStep n k.1) c₂
    have hAreaDiv : polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hAcc := (hAreaAcc c₂ hc₂Fin hC2Ne).2
      have hUp : polyArea p.R0 M_dir c₂ * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤ 2 := by
        linarith [(abs_le.mp hAcc).2, hεHalf]
      rw [div_le_div_iff₀ hN2Pos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hN2Pos).mp hUp; linarith
    have hPrefLe : (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2 ≤
        (640000 / c_beta) / ((n : ℝ) ^ 2) := by
      have hQHatEq : concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂ =
          (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₂.band1Band d)) * qSl2 := rfl
      have hQ2Ge : (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2) ≤
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [hQHatEq] at hLo2
        have h1 := mul_le_mul_of_nonneg_right hProd2Ge hqSl2Pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))
        linarith
      have hInvQ : qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) ≤
          (2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by
        rw [div_le_div_iff₀ hQ2Pos hN2Pos]
        have hMul := mul_le_mul_of_nonneg_left hQ2Ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcBetaPos.le)
        have hLhs : (2 / c_beta) * ((1 / 2 : ℝ) * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) * (c_beta * qSl2)) =
            qSl2 * ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) := by field_simp [hcBetaPos.ne']
        linarith
      have hp2NN : 0 ≤ spec.pCell k.1 c₂ := spec.hp0 k.1 c₂ hc₂
      calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2
          = spec.pCell k.1 c₂ * (qSl2 / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by ring
        _ ≤ spec.pCell k.1 c₂ * ((2 / c_beta) / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hInvQ hp2NN
        _ = (2 / c_beta) * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n k.1) c₂ *
            (polyArea p.R0 M_dir c₂ / ((paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) := by
              change spec.pCell k.1 c₂ * _ = _; rw [hPCell2]; ring
        _ ≤ (2 / c_beta) * 160000 * (2 / ((n : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hVelLe (by positivity)) hAreaDiv
              (div_nonneg (hAreaAcc c₂ hc₂Fin hC2Ne).1.le hN2Pos.le) (by positivity)
        _ = (640000 / c_beta) / ((n : ℝ) ^ 2) := by ring
    have hPerC1 : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
        (∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
          |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
           egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm|) ≤
        (qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m) := by
      intro c₁ hc₁
      rw [Finset.sum_comm]
      by_contra hGt; push Not at hGt
      exact hNotSHat ⟨((⟨c₁, hc₁⟩, ⟨c₂, hc₂Fin⟩, B₃), a, isIm), ⟨hc₂Live, B₃.isLive⟩, le_min hkEx2 hkEx3, hGt⟩
    have hSumAbs : (∑ σ₃ : Band1StateSig p.R0,
          |∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
             egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm)|) ≤
        K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
      calc _ ≤ ∑ σ₃ : Band1StateSig p.R0, ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
              |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
               egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm| :=
            Finset.sum_le_sum fun σ₃ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun c₁ _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₃ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0,
              |egloSHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₂ σ₃ a isIm -
               egloTSHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k pref c₁ c₂ B₃.1 σ₂ σ₃ a isIm| := Finset.sum_comm
        _ ≤ ∑ _c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) :=
            Finset.sum_le_sum hPerC1
        _ = K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hpDivNN : 0 ≤ spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) :=
      div_nonneg (spec.hp0 k.1 c₂ hc₂) hQ2Pos.le
    have hTailNN : 0 ≤ K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3) := by
      have := egloScaleB_pos n m; unfold egloSScale
      have hE := Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5)
      positivity
    calc (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * _
        ≤ (spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) *
            (K_ref * ((qSl2 * qSl3) * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m))) :=
          mul_le_mul_of_nonneg_left hSumAbs hpDivNN
      _ = ((spec.pCell k.1 c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ)) * qSl2) *
            (K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3)) := by ring
      _ ≤ ((640000 / c_beta) / ((n : ℝ) ^ 2)) *
            (K_ref * (c_S * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m * qSl3)) :=
          mul_le_mul_of_nonneg_right hPrefLe hTailNN
      _ = K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
          unfold egloSScale; field_simp [hnPos.ne']
  have hActSub : spec.A_cur k.1 ⊆ paperRefinedCellFinset p.R0 M_dir := fun c hc =>
    (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hkLt hc).1
  have hCardLe : ((spec.A_cur k.1).card : ℝ) ≤ K_ref := by
    dsimp only [K_ref]; exact_mod_cast Finset.card_le_card hActSub
  have hRhsNN : 0 ≤ K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
      (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by
    have := egloScaleB_pos n m
    have hE := Real.rpow_nonneg (egloEClock_pos p n k.1).le ((6 : ℝ) / 5)
    positivity
  calc ∑ c₂ ∈ spec.A_cur k.1, _
      ≤ ∑ _c₂ ∈ spec.A_cur k.1,
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) := Finset.sum_le_sum hPerC2
    _ = ((spec.A_cur k.1).card : ℝ) *
          (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * (K_ref * (640000 / c_beta) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
            (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3) :=
          mul_le_mul_of_nonneg_right hCardLe hRhsNN
    _ = (K_ref ^ 2 * (640000 / c_beta)) * c_S * (Real.log (n : ℝ) / (n : ℝ)) *
          (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m * qSl3 := by ring

/-! ### 2. Product-Metzler Equivalences & Polymorphic Truncated Doob-Metzler First-Failure Engine -/

/-- Canonical equivalence between triple Band-1 signatures and `Fin 3 × PaperBand1DirIdx R0 → Bool`. -/
def prod3SigEquiv (R0 : ℕ) :
    (Band1StateSig R0 × Band1StateSig R0 × Band1StateSig R0) ≃
    (Fin 3 × PaperBand1DirIdx R0 → Bool) where
  toFun := fun ⟨σ₁, σ₂, σ₃⟩ ⟨i, d⟩ =>
    match i with
    | ⟨0, _⟩ => σ₁ d
    | ⟨1, _⟩ => σ₂ d
    | ⟨2, _⟩ => σ₃ d
  invFun := fun σ => (fun d => σ (0, d), fun d => σ (1, d), fun d => σ (2, d))
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun σ => funext fun ⟨⟨i, hi⟩, d⟩ => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

/-- Canonical equivalence between pair Band-1 signatures and `Fin 2 × PaperBand1DirIdx R0 → Bool`. -/
def prod2SigEquiv (R0 : ℕ) :
    (Band1StateSig R0 × Band1StateSig R0) ≃
    (Fin 2 × PaperBand1DirIdx R0 → Bool) where
  toFun := fun ⟨σ₂, σ₃⟩ ⟨i, d⟩ =>
    match i with
    | ⟨0, _⟩ => σ₂ d
    | ⟨1, _⟩ => σ₃ d
  invFun := fun σ => (fun d => σ (0, d), fun d => σ (1, d))
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun σ => funext fun ⟨⟨i, hi⟩, d⟩ => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

/-- Product Band-1 rate vector on `Fin 3 × PaperBand1DirIdx R0` for cells `(c₁, c₂, c₃)`. -/
noncomputable def prod3Rates {R0 : ℕ} (M_dir n j : ℕ)
    (c₁ c₂ c₃ : PaperRefinedCell R0) : Fin 3 × PaperBand1DirIdx R0 → ℝ :=
  fun ⟨i, d⟩ =>
    match i with
    | ⟨0, _⟩ => band1BlockTargetRate M_dir n j d.1 (c₁.band1Band d)
    | ⟨1, _⟩ => band1BlockTargetRate M_dir n j d.1 (c₂.band1Band d)
    | ⟨2, _⟩ => band1BlockTargetRate M_dir n j d.1 (c₃.band1Band d)

/-- Product Band-1 rate vector on `Fin 2 × PaperBand1DirIdx R0` for cells `(c₂, c₃)`. -/
noncomputable def prod2Rates {R0 : ℕ} (M_dir n j : ℕ)
    (c₂ c₃ : PaperRefinedCell R0) : Fin 2 × PaperBand1DirIdx R0 → ℝ :=
  fun ⟨i, d⟩ =>
    match i with
    | ⟨0, _⟩ => band1BlockTargetRate M_dir n j d.1 (c₂.band1Band d)
    | ⟨1, _⟩ => band1BlockTargetRate M_dir n j d.1 (c₃.band1Band d)

/-- **UNIFIED POLYMORPHIC TRUNCATED PRODUCT-METZLER–DOOB FIRST-FAILURE TAIL**:
    For ANY finite index type `ι`, ANY finite direction type `D` (`Fin 3 × PaperBand1DirIdx R0` or
    `Fin 2 × PaperBand1DirIdx R0`), ANY adapted raw discrepancy `X : ι → (D → Bool) → ℕ → Path → ℝ`
    normalized by deterministic `qDen : ι → ℕ → ℝ > 0`, proves the complete first-failure tail for
    `rFail`:
    ```
      ℙ(prefixStop rFail ≤ N ∧ prefixStop rFail ≤ prefixStop rStop)
        ≤ 2 * |ι| * 2^|D| * exp(-R_F) + |ι| * 2^|D| * (N * p_bad)
    ```
    using observable normalized bad-step truncation `|(1 / qDen r (j + 1)) * (X(j+1) - X(j))| > B_norm`,
    automatic quadratic cap `V_max = max 1 N * (2 * B_norm)^2`, `stopped_freedman_firstFailure_bound`,
    `metzler_2D_doob_l1_bound_init`, and `egloEClock_rpow_sum_le`! -/
theorem concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail
    (p : ScheduleBase) {n M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι D : Type*} [Fintype ι] [Fintype D] [DecidableEq D]
    (isLive : ι → Prop)
    (T_exit : ι → ℕ)
    (X : ι → (D → Bool) → (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ)
    (qDen : ι → ℕ → ℝ)
    (rRate : ι → ℕ → D → ℝ)
    {c_bar Scale c_drift R_tot qDen_min B_norm M_abs lam R_F p_bad : ℝ}
    (hcBarPos : 0 < c_bar) (hScalePos : 0 < Scale)
    (hcDrift0 : 0 ≤ c_drift) (hcDrift : c_drift ≤ (6 / 10 : ℝ) * p.c0)
    (hqDenPos : ∀ r k, 0 < qDen r k)
    (hqDenMinPos : 0 < qDen_min) (hBnormPos : 0 < B_norm) (hMabs0 : 0 ≤ M_abs)
    (hLamPos : 0 < lam) (hpBad0 : 0 ≤ p_bad)
    (hRatio :
      let N := Nat.floor (certMass * (n : ℝ))
      R_F * (2 * (max 1 (N : ℝ) * (2 * B_norm) ^ 2 + (2 * B_norm) * lam / 3)) ≤ lam ^ 2)
    (hQDenLo : ∀ r, isLive r → ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ T_exit r →
      qDen_min ≤ qDen r (j + 1))
    (hRates : ∀ r, isLive r → ∀ j < Nat.floor (certMass * (n : ℝ)),
      (∀ d : D, 0 ≤ rRate r j d) ∧ (∑ d : D, rRate r j d ≤ 1))
    (hRateSum : ∀ r, isLive r →
      (∑ j ∈ Finset.range (Nat.floor (certMass * (n : ℝ))), ∑ d : D, rRate r j d) ≤ R_tot)
    (hInitAndMart :
      let N := Nat.floor (certMass * (n : ℝ))
      let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
      ∀ r, isLive r →
        ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
        0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
              (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω →
        (∑ σ : D → Bool, |X r σ 0 (pathPrefix ω 0) / qDen r 0|) +
        (1 + 2 * R_tot) * ((Fintype.card (D → Bool) : ℝ) * (lam + bias)) ≤
          (1 / 2 : ℝ) * c_bar * (egloEClock p n 0) ^ ((6 : ℝ) / 5) * Scale)
    (hRawAbs : ∀ r, isLive r → ∀ σ : D → Bool, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
      |X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
       X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)| ≤ M_abs)
    (hCondBad : ∀ r, isLive r → ∀ σ : D → Bool, ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop (ruleOrCut rStop (T_exit r)) ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let rawDiff := fun ω' =>
        X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)
      μ.condExp ℱ j (badIndicator (fun ω' => B_norm < |(1 / qDen r (j + 1)) * rawDiff ω'|)) ω ≤ p_bad)
    (hStepDrift : ∀ r, isLive r → ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ T_exit r → ∀ ω, j < prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
            (initFullState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
      let e : ℕ → (D → Bool) → ℝ := fun t τ =>
        if ht : t ≤ N then X r τ ⟨t, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨t, Nat.lt_succ_of_le ht⟩) / qDen r t else 0
      (∑ σ : D → Bool,
        |((1 / qDen r (j + 1)) *
            μ.condExp ℱ j (fun ω' =>
              X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
              X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩)) ω +
          (1 / qDen r (j + 1) - 1 / qDen r j) *
            X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)) -
          (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
        c_drift * c_bar * (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) * Scale) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let rFail : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N := fun k pref =>
      ∃ r : ι, isLive r ∧ k.1 ≤ T_exit r ∧
        qDen r k.1 * (c_bar * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * Scale) <
          ∑ σ : D → Bool, |X r σ k pref|
    μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ rFail
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let V_max : ℝ := max 1 (N : ℝ) * (2 * B_norm) ^ 2
  have hVpos : 0 < V_max := by
    dsimp only [V_max]
    have h1 : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let bias : ℝ := (N : ℝ) * (M_abs / qDen_min) * p_bad
  let EvR : ι → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun r ω =>
    isLive r ∧ ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ T_exit r ∧ k ≤ prefixStop rStop ω ∧
      qDen r k * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) <
        ∑ σ : D → Bool, |X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩)|
  have hSubUnion : μ.probOf (fun ω => prefixStop rFail ω ≤ N ∧ prefixStop rFail ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι, EvR r ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop rFail ω
    have hF : rFail ⟨k0, Nat.lt_succ_of_le hLeN⟩ (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => rFail j (pathPrefix ω j)) ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    rcases hF with ⟨r, hLive, hkEx, hGt⟩
    exact ⟨r, hLive, k0, hLeN, hkEx, hLeStop, hGt⟩
  have hPerR : ∀ r : ι, μ.probOf (EvR r) ≤
      2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
    intro r
    by_cases hLive : isLive r
    · let rStopR := ruleOrCut rStop (T_exit r)
      let I_r := prefixStop rStopR
      have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_r ω)) :=
        fun j hj => prefixStop_gt_isMeasurable hj.le rStopR
      let rawDiff : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ j ω =>
          if hj : j < N then
            X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)
          else 0
      let normDiff : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ j ω => (1 / qDen r (j + 1)) * rawDiff σ j ω
      let badR : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop :=
        fun σ j ω => B_norm < |normDiff σ j ω|
      let Mt : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ k ω => ∑ j ∈ Finset.range k, centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω
      let MtNeg : (D → Bool) → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
        fun σ k ω => -Mt σ k ω
      have hMtStep : ∀ σ j ω, Mt σ (j + 1) ω - Mt σ j ω =
          centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω := fun σ j ω => by
        dsimp only [Mt]; rw [Finset.sum_range_succ]; ring
      have hMtMeas : ∀ σ k, k ≤ N → IsMeasurable ℱ k (Mt σ k) := fun σ k hk ω₁ ω₂ hEq => by
        dsimp only [Mt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hjN : j < N := lt_of_lt_of_le hjk hk
        have hNormEq : normDiff σ j ω₁ = normDiff σ j ω₂ := by
          dsimp only [normDiff, rawDiff]; rw [dif_pos hjN, dif_pos hjN]
          have hP1 : pathPrefix ω₁ ⟨j + 1, Nat.succ_lt_succ hjN⟩ = pathPrefix ω₂ ⟨j + 1, Nat.succ_lt_succ hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk)
          have hP0 : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_lt hjN⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_lt hjN⟩ :=
            funext fun t => agree_of_pathFiltration_eq hk hEq ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hjN.le)⟩ (le_trans (Nat.le_of_lt_succ t.2) hjk.le)
          rw [hP1, hP0]
        have hGoodEq : goodPart (badR σ j) (normDiff σ j) ω₁ = goodPart (badR σ j) (normDiff σ j) ω₂ := by
          unfold goodPart; dsimp only [badR]; simp only [hNormEq]
        have hCondEq := isMeasurable_mono hjk.le (μ.condExp_isMeasurable ℱ j (goodPart (badR σ j) (normDiff σ j))) ω₁ ω₂ hEq
        unfold centeredTruncation; rw [hGoodEq, hCondEq]
      have hMtMart : ∀ σ j, j < N → ∀ ω, μ.condExp ℱ j (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') ω = 0 := fun σ j _ ω => by
        have hFn : (fun ω' => Mt σ (j + 1) ω' - Mt σ j ω') =
            fun ω' => centeredTruncation μ ℱ j (badR σ j) (normDiff σ j) ω' :=
          funext fun ω' => hMtStep σ j ω'
        rw [hFn, centeredTruncation_condExp_zero]
      have hStepCap : ∀ σ j, j < N → ∀ ω, |Mt σ (j + 1) ω - Mt σ j ω| ≤ 2 * B_norm := fun σ j _ ω => by
        rw [hMtStep]
        exact centeredTruncation_cap μ ℱ j (badR σ j) (normDiff σ j) ω hBnormPos.le (fun x hx => not_lt.mp hx)
      have hQuadMt : ∀ σ k, k ≤ N → ∀ ω, k ≤ I_r ω →
          (∑ j ∈ Finset.range k,
            if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤ V_max := by
        intro σ k hkN ω _
        have hTerm : ∀ j ∈ Finset.range k,
            (if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) ≤
              (2 * B_norm) ^ 2 := fun j hj => by
          have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkN
          split_ifs
          · have hPt : ∀ ω', (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2 ≤ (2 * B_norm) ^ 2 := fun ω' => by
              have hA := hStepCap σ j hjN ω'
              have hSq : (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2 = |Mt σ (j + 1) ω' - Mt σ j ω'| ^ 2 := (sq_abs _).symm
              rw [hSq]
              exact pow_le_pow_left₀ (abs_nonneg _) hA 2
            unfold FinProbSpace.condExp
            split_ifs with hFib
            · positivity
            · have hFibPos : 0 < μ.fiberProb ℱ j ω :=
                lt_of_le_of_ne (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Ne.symm hFib)
              rw [div_le_iff₀ hFibPos]
              calc ∑ x, (if ℱ.hist j x = ℱ.hist j ω then μ.prob x * (Mt σ (j + 1) x - Mt σ j x) ^ 2 else 0)
                  ≤ ∑ x, (if ℱ.hist j x = ℱ.hist j ω then μ.prob x * (2 * B_norm) ^ 2 else 0) :=
                    Finset.sum_le_sum fun x _ => by
                      split_ifs
                      · exact mul_le_mul_of_nonneg_left (hPt x) (μ.prob_nonneg x)
                      · exact le_rfl
                _ = (2 * B_norm) ^ 2 * μ.fiberProb ℱ j ω := by
                    unfold FinProbSpace.fiberProb; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          · positivity
        calc _ ≤ ∑ _j ∈ Finset.range k, (2 * B_norm) ^ 2 := Finset.sum_le_sum hTerm
          _ = (k : ℝ) * (2 * B_norm) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ max 1 (N : ℝ) * (2 * B_norm) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hkN) (le_max_right _ _)) (sq_nonneg _)
      have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I_r hIAdapt Mt
        (fun σ ω => by dsimp only [Mt]; simp) hMtMeas
        (M_step := 2 * B_norm) (V_max := V_max) (lam := lam) (R_F := R_F)
        (by positivity) hVpos hLamPos hRatio
        (fun σ j hj ω _ => le_of_eq (hMtMart σ j hj ω))
        (fun σ j hj ω _ => le_trans (le_abs_self _) (hStepCap σ j hj ω)) hQuadMt
      have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I_r hIAdapt MtNeg
        (fun σ ω => by dsimp only [MtNeg, Mt]; simp)
        (fun σ k hk ω₁ ω₂ hEq => by dsimp only [MtNeg]; rw [hMtMeas σ k hk ω₁ ω₂ hEq])
        (M_step := 2 * B_norm) (V_max := V_max) (lam := lam) (R_F := R_F)
        (by positivity) hVpos hLamPos hRatio
        (fun σ j hj ω _ => by
          have hFn : (fun ω' => MtNeg σ (j + 1) ω' - MtNeg σ j ω') = fun ω' => -(1 : ℝ) * (Mt σ (j + 1) ω' - Mt σ j ω') := by
            funext ω'; dsimp only [MtNeg]; ring
          rw [hFn, μ.condExp_const_mul ℱ j, hMtMart σ j hj ω, mul_zero])
        (fun σ j hj ω _ => by
          have hEq : MtNeg σ (j + 1) ω - MtNeg σ j ω = -(Mt σ (j + 1) ω - Mt σ j ω) := by dsimp only [MtNeg]; ring
          rw [hEq]; exact le_trans (neg_le_abs _) (hStepCap σ j hj ω))
        (fun σ k hk ω hkI => by
          have hEq : ∀ j ∈ Finset.range k,
              (if j < I_r ω then μ.condExp ℱ j (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) ω else 0) =
              (if j < I_r ω then μ.condExp ℱ j (fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2) ω else 0) := fun j _ => by
            have hSq : (fun ω' => (MtNeg σ (j + 1) ω' - MtNeg σ j ω') ^ 2) = fun ω' => (Mt σ (j + 1) ω' - Mt σ j ω') ^ 2 := by
              funext ω'; dsimp only [MtNeg]; ring
            rw [hSq]
          rw [Finset.sum_congr rfl hEq]; exact hQuadMt σ k hk ω hkI)
      have hBadTail : μ.probOf (fun ω => ∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω) ≤
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
        have hEach : ∀ σ : D → Bool,
            μ.probOf (fun ω => ∃ j < N, j < I_r ω ∧ badR σ j ω) ≤ (N : ℝ) * p_bad := fun σ =>
          probOf_exists_stopped_bad_le μ ℱ N I_r hIAdapt (badR σ) hpBad0 fun j hj ω hjI => by
            have hC := hCondBad r hLive σ j hj ω hjI
            have hEq : badR σ j = fun ω' => B_norm < |(1 / qDen r (j + 1)) *
                (X r σ ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
                 X r σ ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hj⟩))| := by
              funext ω'; dsimp only [badR, normDiff, rawDiff]; simp only [hj, ↓reduceDIte]
            rw [hEq]; exact hC
        calc _ ≤ ∑ σ : D → Bool, μ.probOf (fun ω => ∃ j < N, j < I_r ω ∧ badR σ j ω) :=
              μ.probOf_exists_univ_le _
          _ ≤ ∑ _σ : D → Bool, ((N : ℝ) * p_bad) := Finset.sum_le_sum fun σ _ => hEach σ
          _ = (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      -- Deterministic `metzler_2D_doob_l1_bound_init` + `egloEClock_rpow_sum_le`!
      have hCombine : μ.probOf (EvR r) ≤
          μ.probOf (fun ω =>
            (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt σ k ω) ∨
            (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω) ∨
            (∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω)) := by
        unfold FinProbSpace.probOf
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hPos : 0 < μ.prob ω
        · split_ifs with hE hG
          · exact le_rfl
          · exfalso; push Not at hG
            rcases hG with ⟨hPosB, hNegB, hNoBad⟩
            rcases hE with ⟨_, k, hkN, hkEx, hkI, hGt⟩
            have hkIr : k ≤ I_r ω := le_prefixStop_ruleOrCut_of_le rStop (T_exit r) ω hkN hkEx hkI
            let e : ℕ → (D → Bool) → ℝ := fun t τ =>
              if ht : t ≤ N then X r τ ⟨t, Nat.lt_succ_of_le ht⟩ (pathPrefix ω ⟨t, Nat.lt_succ_of_le ht⟩) / qDen r t else 0
            let M_m : ℕ → (D → Bool) → ℝ := fun t τ =>
              ∑ i ∈ Finset.range t, (normDiff τ i ω - μ.condExp ℱ i (normDiff τ i) ω)
            have hM_le : ∀ j ≤ k, ∀ σ : D → Bool, |M_m j σ| ≤ lam + bias := by
              intro j hjk σ
              have hMtAbs : |Mt σ j ω| ≤ lam := abs_le.mpr
                ⟨by have := (hNegB σ j (le_trans hjk hkN) (le_trans hjk hkIr)).le; dsimp only [MtNeg] at this; linarith,
                 (hPosB σ j (le_trans hjk hkN) (le_trans hjk hkIr)).le⟩
              have hDiffBias : |M_m j σ - Mt σ j ω| ≤ bias := by
                dsimp only [M_m, Mt]; rw [← Finset.sum_sub_distrib]
                calc |∑ i ∈ Finset.range j, _|
                    ≤ ∑ i ∈ Finset.range j, |(normDiff σ i ω - μ.condExp ℱ i (normDiff σ i) ω) -
                        centeredTruncation μ ℱ i (badR σ i) (normDiff σ i) ω| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _i ∈ Finset.range j, ((M_abs / qDen_min) * p_bad) := by
                      refine Finset.sum_le_sum fun i hi => ?_
                      have hij : i < j := Finset.mem_range.mp hi
                      have hiN : i < N := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkN
                      have hiIr : i < I_r ω := lt_of_lt_of_le (lt_of_lt_of_le hij hjk) hkIr
                      have hBoth := (lt_prefixStop_ruleOrCut_iff rStop (T_exit r) ω hiN.le).mp hiIr
                      have hqGe : qDen_min ≤ qDen r (i + 1) := hQDenLo r hLive i hiN (Nat.succ_le_of_lt hBoth.2)
                      have hBias1 := centeredTruncation_raw_bias_le μ ℱ i (badR σ i) (normDiff σ i) ω
                        (hNoBad σ i hiN hiIr) (M := M_abs / qDen_min) (fun x _ => by
                          dsimp only [normDiff, rawDiff]; rw [dif_pos hiN, abs_mul,
                            abs_of_pos (one_div_pos.mpr (hqDenPos r (i + 1)))]
                          calc (1 / qDen r (i + 1)) * _ ≤ (1 / qDen r (i + 1)) * M_abs :=
                                mul_le_mul_of_nonneg_left (hRawAbs r hLive σ i hiN x) (one_div_pos.mpr (hqDenPos r (i + 1))).le
                            _ = M_abs / qDen r (i + 1) := by ring
                            _ ≤ M_abs / qDen_min := div_le_div_of_nonneg_left hMabs0 hqDenMinPos hqGe)
                      rw [abs_sub_comm] at hBias1
                      have hC : μ.condExp ℱ i (badIndicator (badR σ i)) ω ≤ p_bad := by
                        have hRaw0 := hCondBad r hLive σ i hiN ω hiIr
                        have hIndEq : badIndicator (badR σ i) =
                            badIndicator (fun ω' => B_norm < |(1 / qDen r (i + 1)) *
                              (X r σ ⟨i + 1, Nat.succ_lt_succ hiN⟩ (pathPrefix ω' ⟨i + 1, Nat.succ_lt_succ hiN⟩) -
                               X r σ ⟨i, Nat.lt_succ_of_lt hiN⟩ (pathPrefix ω' ⟨i, Nat.lt_succ_of_lt hiN⟩))|) := by
                          funext ω'; unfold badIndicator; dsimp only [badR, normDiff, rawDiff]; simp only [hiN, ↓reduceDIte]
                        rw [hIndEq]; exact hRaw0
                      exact le_trans hBias1 (mul_le_mul_of_nonneg_left hC (div_nonneg hMabs0 hqDenMinPos.le))
                  _ = (j : ℝ) * ((M_abs / qDen_min) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  _ ≤ (N : ℝ) * ((M_abs / qDen_min) * p_bad) :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans hjk hkN)) (by positivity)
                  _ = bias := by dsimp only [bias]; ring
              have hTri : |M_m j σ| ≤ |Mt σ j ω| + |M_m j σ - Mt σ j ω| := by
                have hEq : M_m j σ = Mt σ j ω + (M_m j σ - Mt σ j ω) := by ring
                conv_lhs => rw [hEq]
                exact abs_add_le _ _
              linarith
            have hStepId : ∀ (j : ℕ) (hjk : j < k), ∀ σ : D → Bool,
                ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) =
                (1 / qDen r (j + 1)) *
                  μ.condExp ℱ j (fun ω' =>
                    X r σ ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hkN)⟩) -
                    X r σ ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩)) ω +
                (1 / qDen r (j + 1) - 1 / qDen r j) *
                  X r σ ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hkN)⟩) := by
              intro j hjk σ
              have hjN : j < N := lt_of_lt_of_le hjk hkN
              have hMSub : M_m (j + 1) σ - M_m j σ =
                  (1 / qDen r (j + 1)) * (rawDiff σ j ω - μ.condExp ℱ j (rawDiff σ j) ω) := by
                dsimp only [M_m]
                rw [Finset.sum_range_succ]
                have hCE : μ.condExp ℱ j (normDiff σ j) ω = (1 / qDen r (j + 1)) * μ.condExp ℱ j (rawDiff σ j) ω :=
                  μ.condExp_const_mul ℱ j (1 / qDen r (j + 1)) (rawDiff σ j) ω
                dsimp only [normDiff]
                rw [hCE]; ring
              have hRawEq : rawDiff σ j = fun ω' =>
                  X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                  X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩) := by
                funext ω'; dsimp only [rawDiff]; rw [dif_pos hjN]
              have he1 : e (j + 1) σ = X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) := by
                dsimp only [e]; rw [dif_pos (Nat.succ_le_of_lt hjN)]
              have he0 : e j σ = X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j := by
                dsimp only [e]; rw [dif_pos hjN.le]
              rw [he1, he0]
              have hSub : (X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) - M_m (j + 1) σ) -
                  (X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j - M_m j σ) =
                  (X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hjN⟩) / qDen r (j + 1) -
                   X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩) / qDen r j) - (M_m (j + 1) σ - M_m j σ) := by ring
              rw [hSub, hMSub, hRawEq]
              ring
            have hMetz := metzler_2D_doob_l1_bound_init (rRate r) e M_m
              (fun j σ => |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|)
              (M_max := (Fintype.card (D → Bool) : ℝ) * (lam + bias))
              (fun σ => by dsimp only [M_m]; simp) k
              (fun j hj => (hRates r hLive j (lt_of_lt_of_le hj hkN)).1)
              (fun j hj => (hRates r hLive j (lt_of_lt_of_le hj hkN)).2)
              (fun _ _ _ => le_rfl)
              (fun j hj => by
                calc (∑ σ : D → Bool, |M_m j σ|)
                    ≤ ∑ _σ : D → Bool, (lam + bias) := Finset.sum_le_sum fun σ _ => hM_le j hj σ
                  _ = (Fintype.card (D → Bool) : ℝ) * (lam + bias) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
            have hRateTot : (∑ j ∈ Finset.range k, ∑ d : D, rRate r j d) ≤ R_tot :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
                fun j hj _ => Finset.sum_nonneg fun d _ => (hRates r hLive j (Finset.mem_range.mp hj)).1 d)
                (hRateSum r hLive)
            have hDriftTot :
                (∑ j ∈ Finset.range k, ∑ σ : D → Bool,
                  |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
                (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by
              have hEach : ∀ j ∈ Finset.range k,
                  (∑ σ : D → Bool,
                    |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) ≤
                  (c_drift * c_bar * Scale) * ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := by
                intro j hj
                have hjk : j < k := Finset.mem_range.mp hj
                have hjN : j < N := lt_of_lt_of_le hjk hkN
                have hS := hStepDrift r hLive j hjN (le_trans hjk.le hkEx) ω (lt_of_lt_of_le hjk hkI) hPos
                have hCongr : (∑ σ : D → Bool,
                      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rRate r j) (e j) σ - e j σ)|) =
                    ∑ σ : D → Bool,
                      |((1 / qDen r (j + 1)) *
                          μ.condExp ℱ j (fun ω' =>
                            X r σ ⟨j + 1, Nat.succ_lt_succ hjN⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) -
                            X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω' ⟨j, Nat.lt_succ_of_lt hjN⟩)) ω +
                        (1 / qDen r (j + 1) - 1 / qDen r j) *
                          X r σ ⟨j, Nat.lt_succ_of_lt hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hjN⟩)) -
                        (metzlerOp (rRate r j) (e j) σ - e j σ)| :=
                  Finset.sum_congr rfl fun σ _ => by rw [hStepId j hjk σ]
                rw [hCongr]; linarith only [hS]
              have hInt := egloEClock_rpow_sum_le p (by omega : 1 < n) (by norm_num : (0 : ℝ) < (6 : ℝ) / 5) k
              have hCoeff : c_drift / (((6 : ℝ) / 5) * p.c0) ≤ 1 / 2 := by
                rw [div_le_iff₀ (mul_pos (by norm_num) p.c0_pos)]; linarith
              have hEClockNN : 0 ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
                Real.rpow_nonneg (egloEClock_pos p n k).le _
              calc _ ≤ ∑ j ∈ Finset.range k, (c_drift * c_bar * Scale) *
                      ((Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5)) := Finset.sum_le_sum hEach
                _ = (c_drift * c_bar * Scale) * ∑ j ∈ Finset.range k, (Real.log (n : ℝ) / (n : ℝ)) * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
                      (Finset.mul_sum _ _ _).symm
                _ ≤ (c_drift * c_bar * Scale) * ((egloEClock p n k) ^ ((6 : ℝ) / 5) / (((6 : ℝ) / 5) * p.c0)) :=
                      mul_le_mul_of_nonneg_left hInt (by positivity)
                _ = (c_drift / (((6 : ℝ) / 5) * p.c0)) * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) := by ring
                _ ≤ (1 / 2 : ℝ) * (c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale) :=
                      mul_le_mul_of_nonneg_right hCoeff (by positivity)
                _ = (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by ring
            have hE0LeEk : (egloEClock p n 0) ^ ((6 : ℝ) / 5) ≤ (egloEClock p n k) ^ ((6 : ℝ) / 5) :=
              Real.rpow_le_rpow (egloEClock_pos p n 0).le (egloEClock_mono p (by omega) (Nat.zero_le k)) (by norm_num)
            have hMNN : 0 ≤ (Fintype.card (D → Bool) : ℝ) * (lam + bias) := by dsimp only [bias]; positivity
            have hInitEq : (∑ σ : D → Bool, |e 0 σ|) = ∑ σ : D → Bool, |X r σ 0 (pathPrefix ω 0) / qDen r 0| :=
              Finset.sum_congr rfl fun σ _ => by dsimp only [e]; rw [dif_pos (Nat.zero_le N)]; rfl
            have hInitMart := hInitAndMart r hLive ω hPos
            have hInitPart : (∑ σ : D → Bool, |e 0 σ|) +
                (1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, rRate r j d) * ((Fintype.card (D → Bool) : ℝ) * (lam + bias)) ≤
                (1 / 2 : ℝ) * c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by
              have h1 := mul_le_mul_of_nonneg_right (show 1 + 2 * ∑ j ∈ Finset.range k, ∑ d : D, rRate r j d ≤ 1 + 2 * R_tot by linarith) hMNN
              have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0LeEk (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * c_bar)) hScalePos.le
              linarith [hInitEq, hInitMart, h1, h2]
            have hNormLe : (∑ σ : D → Bool, |e k σ|) ≤ c_bar * (egloEClock p n k) ^ ((6 : ℝ) / 5) * Scale := by linarith
            have hMulQ : (∑ σ : D → Bool, |X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩)|) =
                qDen r k * ∑ σ : D → Bool, |e k σ| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hEq : X r σ ⟨k, Nat.lt_succ_of_le hkN⟩ (pathPrefix ω ⟨k, Nat.lt_succ_of_le hkN⟩) = qDen r k * e k σ := by
                dsimp only [e]; rw [dif_pos hkN]; field_simp [(hqDenPos r k).ne']
              rw [hEq, abs_mul, abs_of_pos (hqDenPos r k)]
            have hCont := mul_le_mul_of_nonneg_left hNormLe (hqDenPos r k).le
            rw [← hMulQ] at hCont
            exact not_lt_of_ge hCont hGt
          · exact μ.prob_nonneg ω
          · exact le_rfl
        · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω); simp [h0]
      have hU1 := μ.probOf_or_le
        (fun ω => ∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ Mt σ k ω)
        (fun ω => (∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω) ∨
          (∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω))
      have hU2 := μ.probOf_or_le
        (fun ω => ∃ σ : D → Bool, ∃ k ≤ N, k ≤ I_r ω ∧ lam ≤ MtNeg σ k ω)
        (fun ω => ∃ σ : D → Bool, ∃ j < N, j < I_r ω ∧ badR σ j ω)
      linarith only [hCombine, hU1, hU2, hPosTail, hNegTail, hBadTail]
    · have h0 : μ.probOf (EvR r) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd h.1 hLive
        · rfl
      rw [h0]; positivity
  calc μ.probOf _
      ≤ μ.probOf (fun ω => ∃ r : ι, EvR r ω) := hSubUnion
    _ ≤ ∑ r : ι, μ.probOf (EvR r) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι, (2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun r _ => hPerR r
    _ = (Fintype.card ι : ℝ) * (2 * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * Real.exp (-R_F) +
        (Fintype.card ι : ℝ) * (Fintype.card (D → Bool) : ℝ) * ((N : ℝ) * p_bad) := by ring

/-! ### 3. Band-3 Triple Line-Disjointness, Line-Pair Bound & Exact Initial-Value Discharges -/

/-- **EXACT BAND-3 TRIPLE BAND-1-LINE DISJOINTNESS (`band3Triple_band1Lines_disjoint`)**:
    For ANY two distinct lattice points `u ≠ v` with `rInfVec (primVec (v - u)) > RB2 ≥ R0`,
    NO Band-1 line `L_d(u)` (`rInfVec d ≤ R0`) can equal ANY Band-1 line `L_{d'}(v)`!
    Hence every Band-3 collinear triple `(p, w, v)` carries `3 D` pairwise-distinct Band-1 lines! -/
theorem band3Triple_band1Lines_disjoint {n R0 RB2 : ℕ} (hR0RB2 : R0 ≤ RB2)
    {u v : Fin n × Fin n} (huv : u ≠ v)
    (hB3 : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))))
    (d₁ d₂ : PaperBand1DirIdx R0) :
    band1LineOfPtDir d₁ u ≠ band1LineOfPtDir d₂ v := by
  intro hEq
  have hDirEq : d₁ = d₂ := by
    have := congrArg PaperBand1LineIdx.dirIdx hEq
    simpa only [band1LineOfPtDir_dirIdx] using this
  subst hDirEq
  set l := band1LineOfPtDir d₁ u
  have huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept := mem_latticeLinePts_band1LineOfPtDir d₁ u
  have hvL : v ∈ latticeLinePts l.dir l.toLatticeIntercept := by
    rw [show l = band1LineOfPtDir d₁ v from hEq]; exact mem_latticeLinePts_band1LineOfPtDir d₁ v
  have h1 := (Finset.mem_filter.mp huL).2
  have h2 := (Finset.mem_filter.mp hvL).2
  have hDet : det2 l.dir ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) = 0 := by
    unfold det2; dsimp only; linarith
  have hVecNe : ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) ≠ (0, 0) := by
    intro h0; apply huv
    have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
    dsimp only at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hRinfEq := primVec_rInf_eq_of_det2_zero l.dir_ne_zero hVecNe hDet
  have hDirMem : isPaperBand1Dir R0 l.dir := (Finset.mem_filter.mp d₁.2).2
  have hPrimL : IsPrimitiveVec l.dir := by
    rcases hDirMem with ⟨_, h10 | h01⟩ | ⟨hP, _⟩
    · rw [h10]; unfold IsPrimitiveVec; decide
    · rw [h01]; unfold IsPrimitiveVec; decide
    · exact hP
  have hPrimEq : rInfVec (primVec l.dir) = rInfVec l.dir := by
    unfold primVec gcdVec
    have hG : l.dir.1.natAbs.gcd l.dir.2.natAbs = 1 := hPrimL
    rw [hG]; simp
  have hDirLe : rInfVec l.dir ≤ R0 := by
    rcases hDirMem with ⟨hR1, h10 | h01⟩ | ⟨_, _, hLe, _⟩
    · rw [h10]; unfold rInfVec; simpa using hR1
    · rw [h01]; unfold rInfVec; simpa using hR1
    · exact hLe
  omega

/-- **EXACT SUBSET-PAIR UPPER BOUND (`band3CollinearPairs_subset_univ_le`)**:
    For ANY fixed point `v` and ANY subset `S : Finset (Fin n × Fin n)`,
    `band3CollinearPairs RB2 v S Finset.univ ≤ S.card * (2 * (n / RB2) + 1)`! -/
theorem band3CollinearPairs_subset_univ_le {n RB2 : ℕ} (hn : 0 < n) (hRB2 : 1 ≤ RB2)
    (v : Fin n × Fin n) (S : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v S Finset.univ ≤ S.card * (2 * (n / RB2) + 1) := by
  have hSplit := band3CollinearPairs_biUnion RB2 v S (fun w => {w})
    (fun a _ b _ hNe => Finset.disjoint_singleton.mpr hNe)
    ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
  rw [Finset.biUnion_singleton_eq_self, Finset.singleton_biUnion] at hSplit
  simp only [Finset.sum_singleton] at hSplit
  have hNat : band3CollinearPairs RB2 v S Finset.univ =
      ∑ w ∈ S, band3CollinearPairs RB2 v {w} Finset.univ := by exact_mod_cast hSplit
  rw [hNat]
  have hPerW : ∀ w ∈ S, band3CollinearPairs RB2 v {w} Finset.univ ≤ 2 * (n / RB2) + 1 := by
    intro w _
    by_cases hvw : v = w
    · unfold band3CollinearPairs
      have hEmp : (({w} ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
          v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
          RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hP, hne, _⟩
        have h1 : wz.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp hP).1
        exact hne (hvw.trans h1.symm)
      rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
    · set d : ℤ × ℤ := ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
      have hdNe : d ≠ (0, 0) := by
        intro h0; apply hvw
        have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
        dsimp only [d] at hx hy
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      set e := primVec d
      by_cases hR : RB2 < rInfVec e
      · have hPrim : IsPrimitiveVec e := isPrimitiveVec_primVec hdNe
        have heNe : e ≠ (0, 0) := fun h0 => by
          have : rInfVec e = 0 := by rw [h0]; rfl
          omega
        set K := n / RB2
        refine le_trans (Finset.card_le_card_of_injOn
          (fun wz => if e.1 ≠ 0 then ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ)) / e.1 else ((wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) / e.2)
          (t := Finset.Icc (-(K : ℤ)) (K : ℤ)) ?_ ?_) ?_
        · intro wz hwz
          rcases Finset.mem_filter.mp hwz with ⟨hP, _, _, _, hCol, _⟩
          have hw1 : wz.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp hP).1
          rw [hw1] at hCol
          set d₂ : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ))
          have hDet : det2 e d₂ = 0 := by
            have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
            change det2 d d₂ = 0 at hC
            rw [← mul_primVec_eq d, det2_smul_left] at hC
            exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdNe).ne')
          have hb := Int.gcd_eq_gcd_ab e.1 e.2
          change (Int.gcd e.1 e.2) = 1 at hPrim
          rw [hPrim] at hb; norm_num at hb
          set t : ℤ := Int.gcdA e.1 e.2 * d₂.1 + Int.gcdB e.1 e.2 * d₂.2
          have ht1 : d₂.1 = t * e.1 := by unfold det2 at hDet; dsimp only [t]; linear_combination d₂.1 * hb - Int.gcdB e.1 e.2 * hDet
          have ht2 : d₂.2 = t * e.2 := by unfold det2 at hDet; dsimp only [t]; linear_combination d₂.2 * hb + Int.gcdA e.1 e.2 * hDet
          have htEq : (if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2) = t := by
            by_cases h1 : e.1 ≠ 0
            · rw [if_pos h1, ht1, Int.mul_ediv_cancel _ h1]
            · push Not at h1
              have h2 : e.2 ≠ 0 := fun h20 => heNe (Prod.ext h1 h20)
              rw [if_neg (by simp [h1]), ht2, Int.mul_ediv_cancel _ h2]
          change (if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
          rw [htEq]
          have hRinf2 : rInfVec d₂ < n := by
            unfold rInfVec; dsimp only [d₂]; have := wz.2.1.2; have := wz.2.2.2; have := v.1.2; have := v.2.2; omega
          have hMulR : rInfVec d₂ = t.natAbs * rInfVec e := by
            unfold rInfVec; rw [ht1, ht2, Int.natAbs_mul, Int.natAbs_mul, Nat.mul_max_mul_left]
          have htLe : t.natAbs ≤ K := (Nat.le_div_iff_mul_le hRB2).mpr (by nlinarith)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro wz₁ hwz₁ wz₂ hwz₂ hEq
          rcases Finset.mem_filter.mp hwz₁ with ⟨hP1, _, _, _, hCol1, _⟩
          rcases Finset.mem_filter.mp hwz₂ with ⟨hP2, _, _, _, hCol2, _⟩
          have hw1 : wz₁.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp hP1).1
          have hw2 : wz₂.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp hP2).1
          rw [hw1] at hCol1; rw [hw2] at hCol2
          have hParam : ∀ z : Fin n × Fin n, Collinear (toZ v) (toZ w) (toZ z) →
              let d₂ : ℤ × ℤ := ((z.1.1 : ℤ) - (v.1.1 : ℤ), (z.2.1 : ℤ) - (v.2.1 : ℤ))
              let t := if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2
              d₂ = (t * e.1, t * e.2) := by
            intro z hCol
            set d₂ : ℤ × ℤ := ((z.1.1 : ℤ) - (v.1.1 : ℤ), (z.2.1 : ℤ) - (v.2.1 : ℤ))
            have hDet : det2 e d₂ = 0 := by
              have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
              change det2 d d₂ = 0 at hC
              rw [← mul_primVec_eq d, det2_smul_left] at hC
              exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdNe).ne')
            have hb := Int.gcd_eq_gcd_ab e.1 e.2
            have hP := hPrim; change (Int.gcd e.1 e.2) = 1 at hP
            rw [hP] at hb; norm_num at hb
            set t0 : ℤ := Int.gcdA e.1 e.2 * d₂.1 + Int.gcdB e.1 e.2 * d₂.2
            have ht1 : d₂.1 = t0 * e.1 := by unfold det2 at hDet; dsimp only [t0]; linear_combination d₂.1 * hb - Int.gcdB e.1 e.2 * hDet
            have ht2 : d₂.2 = t0 * e.2 := by unfold det2 at hDet; dsimp only [t0]; linear_combination d₂.2 * hb + Int.gcdA e.1 e.2 * hDet
            have htEq : (if e.1 ≠ 0 then d₂.1 / e.1 else d₂.2 / e.2) = t0 := by
              by_cases h1 : e.1 ≠ 0
              · rw [if_pos h1, ht1, Int.mul_ediv_cancel _ h1]
              · push Not at h1
                have h2 : e.2 ≠ 0 := fun h20 => heNe (Prod.ext h1 h20)
                rw [if_neg (by simp [h1]), ht2, Int.mul_ediv_cancel _ h2]
            dsimp only; rw [htEq]; exact Prod.ext ht1 ht2
          have hp1 := hParam wz₁.2 hCol1
          have hp2 := hParam wz₂.2 hCol2
          dsimp only at hp1 hp2 hEq
          have hdEq : ((wz₁.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz₁.2.2.1 : ℤ) - (v.2.1 : ℤ)) =
              ((wz₂.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz₂.2.2.1 : ℤ) - (v.2.1 : ℤ)) := by
            rw [hp1, hp2, hEq]
          have hzEq : wz₁.2 = wz₂.2 := Prod.ext
            (Fin.ext (by have := congrArg Prod.fst hdEq; dsimp only at this; omega))
            (Fin.ext (by have := congrArg Prod.snd hdEq; dsimp only at this; omega))
          exact Prod.ext (hw1.trans hw2.symm) hzEq
        · rw [Int.card_Icc]; omega
      · unfold band3CollinearPairs
        have hEmp : (({w} ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
            v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
            RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro wz hwz
          rcases Finset.mem_filter.mp hwz with ⟨hP, _, _, _, _, hGt⟩
          have hw1 : wz.1 = w := Finset.mem_singleton.mp (Finset.mem_product.mp hP).1
          rw [hw1] at hGt; exact hR hGt
        rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
  calc ∑ w ∈ S, band3CollinearPairs RB2 v {w} Finset.univ
      ≤ ∑ _w ∈ S, (2 * (n / RB2) + 1) := Finset.sum_le_sum hPerW
    _ = S.card * (2 * (n / RB2) + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Exact line-pair upper bound (`L.card ≤ n`) as immediate corollary. -/
theorem band3CollinearPairs_line_univ_le {n RB2 : ℕ} (hn : 0 < n) (hRB2 : 1 ≤ RB2)
    (v : Fin n × Fin n) (L : Finset (Fin n × Fin n)) (hLCard : L.card ≤ n) :
    band3CollinearPairs RB2 v L Finset.univ ≤ n * (2 * (n / RB2) + 1) :=
  le_trans (band3CollinearPairs_subset_univ_le hn hRB2 v L) (Nat.mul_le_mul_right _ hLCard)

lemma band3CollinearPairs_univ_subset_le {n RB2 : ℕ} (hn : 0 < n) (hRB2 : 1 ≤ RB2)
    (v : Fin n × Fin n) (S : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v Finset.univ S ≤ S.card * (2 * (n / RB2) + 1) := by
  have hSym := band3CollinearPairs_symm RB2 v Finset.univ S
  have hEq : band3CollinearPairs RB2 v Finset.univ S = band3CollinearPairs RB2 v S Finset.univ := by
    exact_mod_cast hSym
  rw [hEq]
  exact band3CollinearPairs_subset_univ_le hn hRB2 v S

/-- Exact `k = 0` vanishing of `egloROpen - egloTR`, `egloSOpen - egloTSClean`, and `egloSHat - egloTSHat`! -/
lemma egloDeltaQ_init_eq_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (B : MicroSubCell R0 m) (σ : Band1StateSig R0) :
    egloDeltaQ hn R0 M_dir RB2 hm C0 uMax eta1 0 (initFullState n (PaperBand1LineIdx n R0)) B σ = 0 := by
  unfold egloDeltaQ egloQOpen
  have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 B.cell = 1 := by
    unfold concreteQSlHatGen concreteAlphaTotGen; simp
  rw [hQSl0, mul_one, band1SigProbStep, band1SigProbStepGen_zero]
  by_cases hAll : σ = (fun _ => false)
  · subst hAll; rw [if_pos rfl, mul_one]
    have hSet : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) (microSubCellPts hn R0 M_dir hm B) (fun _ => false) =
        microSubCellPts hn R0 M_dir hm B := by
      ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
      constructor
      · exact fun h => h.1.2
      · intro hu; refine ⟨⟨Finset.mem_univ u, hu⟩, funext fun d => ?_⟩
        unfold siteStateSig initFullState; rfl
    rw [hSet, sub_self]
  · rw [if_neg hAll, mul_zero, sub_zero]
    have hEmp : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) (microSubCellPts hn R0 M_dir hm B) σ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      apply hAll; rw [← (Finset.mem_filter.mp hu).2]; funext d; unfold siteStateSig initFullState; rfl
    rw [hEmp, Finset.card_empty, Nat.cast_zero]

theorem egloROpen_sub_egloTR_init_eq_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (σ₁ σ₂ σ₃ : Band1StateSig R0) :
    egloROpen hn R0 M_dir RB2 hm (initFullState n (PaperBand1LineIdx n R0)) c₁ c₂ B₃ σ₁ σ₂ σ₃ -
    egloTR hn R0 M_dir RB2 hm C0 uMax eta1 0 (initFullState n (PaperBand1LineIdx n R0)) c₁ c₂ B₃ σ₁ σ₂ σ₃ = 0 := by
  unfold egloTR
  simp_rw [egloDeltaQ_init_eq_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hQSl0 : ∀ c : PaperRefinedCell R0,
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := fun c => by
    unfold concreteQSlHatGen concreteAlphaTotGen; simp
  simp_rw [hQSl0, mul_one, band1SigProbStep, band1SigProbStepGen_zero]
  have hSetInit : ∀ (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ =
        if σ = (fun _ => false) then A else ∅ := fun A σ => by
    by_cases hAll : σ = (fun _ => false)
    · subst hAll; rw [if_pos rfl]
      ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => h.1.2, fun hu => ⟨⟨Finset.mem_univ u, hu⟩, funext fun d => rfl⟩⟩
    · rw [if_neg hAll]; rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      apply hAll; rw [← (Finset.mem_filter.mp hu).2]; funext d; rfl
  unfold egloROpen egloBTrip
  rw [hSetInit, hSetInit, hSetInit]
  by_cases h1 : σ₁ = (fun _ => false) <;> by_cases h2 : σ₂ = (fun _ => false) <;> by_cases h3 : σ₃ = (fun _ => false)
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, band3CollinearPairs]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, band3CollinearPairs]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, band3CollinearPairs]
  · simp [h1, h2, h3]

theorem egloSOpen_sub_egloTSClean_init_eq_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (pref0 : Fin 1 → FullProcessState n (PaperBand1LineIdx n R0))
    (h0 : pref0 0 = initFullState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0) :
    egloSOpen hn R0 M_dir RB2 hm (pref0 0) c₁ c₂ B₃ σ₂ σ₃ -
    egloTSClean (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 0 pref0 c₁ c₂ B₃ σ₂ σ₃ = 0 := by
  have hS0 : egloSOpen hn R0 M_dir RB2 hm (pref0 0) c₁ c₂ B₃ σ₂ σ₃ = 0 := by
    rw [h0]; unfold egloSOpen initFullState band3CollinearPairs; simp
  have hWh0 : egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 0 pref0 c₁ c₂ B₃ = 0 := by
    unfold egloWhRho
    exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
  have hRho0 : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n 0 c₁ = 0 := by
    unfold unifiedStepCellDensityGen; simp
  rw [hS0]
  unfold egloTSClean
  simp only [Fin.val_zero, hWh0, hRho0, zero_div, zero_mul, mul_zero, add_zero, sub_self]

theorem egloSHat_sub_egloTSHat_init_eq_zero {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (pref0 : Fin 1 → FullProcessState n (PaperBand1LineIdx n R0))
    (h0 : pref0 0 = initFullState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (σ₂ σ₃ : Band1StateSig R0)
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    egloSHat hn R0 M_dir RB2 D₀ hm (pref0 0) c₁ c₂ B₃ σ₂ σ₃ a isIm -
    egloTSHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 pref0 c₁ c₂ B₃ σ₂ σ₃ a isIm = 0 := by
  have hS0 : egloSHat hn R0 M_dir RB2 D₀ hm (pref0 0) c₁ c₂ B₃ σ₂ σ₃ a isIm = 0 := by
    rw [h0]; unfold egloSHat initFullState band3CollinearPairs; simp
  have hWh0 : egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 pref0 c₁ c₂ B₃ a isIm = 0 := by
    unfold egloWhRhoHat
    exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
  have hRho0 : unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n 0 c₁ = 0 := by
    unfold unifiedStepCellDensityGen; simp
  rw [hS0]
  unfold egloTSHat
  simp only [Fin.val_zero, hWh0, hRho0, zero_div, zero_mul, mul_zero, add_zero, sub_self]

/-! ### 4. Translation-Collar `egloRHat(0)` Bound & Universal Inclusion-Exclusion One-Step Lemma -/

/-- Cardinality of a linear strip `{u ∈ [0, n)² : T - W ≤ α u.1 + β u.2 ≤ T + W}` when `(α, β) ≠ (0, 0)`. -/
lemma card_linear_strip_pts_le {n W : ℕ} (α β T : ℤ) (hNe : α ≠ 0 ∨ β ≠ 0) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun u =>
      T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
      α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card ≤ (2 * W + 1) * n := by
  rcases hNe with hα | hβ
  · have hFib : ∀ y : Fin n,
        ((Finset.univ : Finset (Fin n)).filter fun x =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card ≤ 2 * W + 1 := by
      intro y
      let F := (Finset.univ : Finset (Fin n)).filter fun x =>
        T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
        α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)
      refine le_trans (Finset.card_le_card_of_injOn (fun x => α * (x.1 : ℤ) + β * (y.1 : ℤ))
        (t := Finset.Icc (T - (W : ℤ)) (T + (W : ℤ))) ?_ ?_) ?_
      · intro x hx
        have hP := (Finset.mem_filter.mp hx).2
        exact Finset.mem_Icc.mpr hP
      · intro x₁ _ x₂ _ hEq
        have hMul : α * ((x₁.1 : ℤ) - (x₂.1 : ℤ)) = 0 := by linarith
        have hSub : (x₁.1 : ℤ) - (x₂.1 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left hα
        exact Fin.ext (by omega)
      · rw [Int.card_Icc]; omega
    have hEq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun u =>
          T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
          α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card =
        ∑ y : Fin n, ((Finset.univ : Finset (Fin n)).filter fun x =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hEq]
    calc ∑ y : Fin n, _ ≤ ∑ _y : Fin n, (2 * W + 1) := Finset.sum_le_sum fun y _ => hFib y
      _ = n * (2 * W + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (2 * W + 1) * n := Nat.mul_comm _ _
  · have hFib : ∀ x : Fin n,
        ((Finset.univ : Finset (Fin n)).filter fun y =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card ≤ 2 * W + 1 := by
      intro x
      refine le_trans (Finset.card_le_card_of_injOn (fun y => α * (x.1 : ℤ) + β * (y.1 : ℤ))
        (t := Finset.Icc (T - (W : ℤ)) (T + (W : ℤ))) ?_ ?_) ?_
      · intro y hy; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ hEq
        have hMul : β * ((y₁.1 : ℤ) - (y₂.1 : ℤ)) = 0 := by linarith
        have hSub : (y₁.1 : ℤ) - (y₂.1 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left hβ
        exact Fin.ext (by omega)
      · rw [Int.card_Icc]; omega
    have hEq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun u =>
          T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
          α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card =
        ∑ x : Fin n, ((Finset.univ : Finset (Fin n)).filter fun y =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hEq]
    calc ∑ x : Fin n, _ ≤ ∑ _x : Fin n, (2 * W + 1) := Finset.sum_le_sum fun x _ => hFib x
      _ = n * (2 * W + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (2 * W + 1) * n := Nat.mul_comm _ _

/-- **EXACT `D₀`-TRANSLATION COLLAR BOUND ON `paperRefinedCellPts c`**:
    For ANY integer shift `(dx, dy)` with `|dx| ≤ D₀, |dy| ≤ D₀`, the set of points `p ∈ C`
    whose shifted point `p + (dx, dy)` either leaves `[0, n)²` or leaves `C` has cardinality
    `≤ (12 + 2 * |D_R0|) * (4 * max 1 R0 * D₀ + 1) * n`! -/
theorem paperRefinedCellPts_shift_collar_le {n R0 M_dir D₀ : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) (dx dy : ℤ) (hdx : dx.natAbs ≤ D₀) (hdy : dy.natAbs ≤ D₀) :
    ((paperRefinedCellPts hn R0 M_dir c).filter fun p =>
      ¬ (∃ (hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ))
           (hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)),
        (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩) ∈
          paperRefinedCellPts hn R0 M_dir c)).card ≤
      (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n := by
  let R := max 1 R0
  let W := 2 * R * D₀
  let strip : ℤ → ℤ → ℤ → Finset (Fin n × Fin n) := fun α β T =>
    (Finset.univ : Finset (Fin n × Fin n)).filter fun u =>
      T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
      α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)
  have hStripLe : ∀ α β T, (α ≠ 0 ∨ β ≠ 0) → (strip α β T).card ≤ (4 * R * D₀ + 1) * n := by
    intro α β T hNe
    simpa only [strip, W, show 2 * (2 * R * D₀) + 1 = 4 * R * D₀ + 1 by ring] using
      card_linear_strip_pts_le (n := n) (W := W) α β T hNe
  let xLoC : ℤ := ((c.coarseCell.1.1 : ℤ) * (n : ℤ) + 399) / 400
  let xHiC : ℤ := (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yLoC : ℤ := ((c.coarseCell.2.1 : ℤ) * (n : ℤ) + 399) / 400
  let yHiC : ℤ := (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yP1Cut : ℤ := (3 * (n : ℤ) + 7) / 8
  let yP1Lo : ℤ := match c.phase1Slice with
    | some s => ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let yP1Hi : ℤ := match c.phase1Slice with
    | some s => (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let bLo : PaperBand1DirIdx R0 → ℤ := fun d => (c.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let bHi : PaperBand1DirIdx R0 → ℤ := fun d => ((c.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let F_fixed : Finset (Finset (Fin n × Fin n)) :=
    { strip 1 0 0, strip 1 0 (n : ℤ), strip 0 1 0, strip 0 1 (n : ℤ),
      strip 1 0 xLoC, strip 1 0 xHiC, strip 0 1 yLoC, strip 0 1 yHiC,
      strip 0 1 yP1Cut, strip 0 1 yP1Lo, strip 0 1 yP1Hi }
  let U_dirLo : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun d : PaperBand1DirIdx R0 => strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d)
  let U_dirHi : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun d : PaperBand1DirIdx R0 => strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)
  let U_all : Finset (Fin n × Fin n) :=
    strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪
    strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪
    strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo ∪ strip 0 1 yP1Hi ∪ U_dirLo ∪ U_dirHi
  have hdxB : -(D₀ : ℤ) ≤ dx ∧ dx ≤ (D₀ : ℤ) := by omega
  have hdyB : -(D₀ : ℤ) ≤ dy ∧ dy ≤ (D₀ : ℤ) := by omega
  have hR1 : (1 : ℤ) ≤ (R : ℤ) := by dsimp only [R]; omega
  have hWGeD : (D₀ : ℤ) ≤ (W : ℤ) := by dsimp only [W]; push_cast; nlinarith
  have hSub : ((paperRefinedCellPts hn R0 M_dir c).filter fun p =>
      ¬ (∃ (hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ))
           (hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)),
        (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩) ∈
          paperRefinedCellPts hn R0 M_dir c)) ⊆ U_all := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpC, hNot⟩
    by_cases hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ)
    · by_cases hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)
      · let q : Fin n × Fin n := (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩)
        have hqNot : q ∉ paperRefinedCellPts hn R0 M_dir c := fun hq => hNot ⟨hx, hy, hq⟩
        have hq1 : (q.1.1 : ℤ) = (p.1.1 : ℤ) + dx := by dsimp only [q]; omega
        have hq2 : (q.2.1 : ℤ) = (p.2.1 : ℤ) + dy := by dsimp only [q]; omega
        have hSep := paperRefinedCellPts_sep_linear hn R0 hM c hpC hqNot
        have hInStrip1 : ∀ (T : ℤ), ((q.1.1 : ℤ) < T ∧ T ≤ (p.1.1 : ℤ)) ∨ ((p.1.1 : ℤ) < T ∧ T ≤ (q.1.1 : ℤ)) →
            p ∈ strip 1 0 T := by
          intro T h; refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          rw [hq1] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        have hInStrip2 : ∀ (T : ℤ), ((q.2.1 : ℤ) < T ∧ T ≤ (p.2.1 : ℤ)) ∨ ((p.2.1 : ℤ) < T ∧ T ≤ (q.2.1 : ℤ)) →
            p ∈ strip 0 1 T := by
          intro T h; refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          rw [hq2] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        rcases hSep with (h | h) | (h | h) | (h | h) | (h | h) | ⟨d, h | h⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip1 xLoC (Or.inl h))))))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip1 xHiC (Or.inr h)))))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip2 yLoC (Or.inl h))))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (hInStrip2 yHiC (Or.inr h)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip2 yP1Cut (Or.inr h))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip2 yP1Cut (Or.inl h))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip2 yP1Lo (Or.inl h)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hInStrip2 yP1Hi (Or.inr h))))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩))
          have hP := paperBand1Coeff_props d
          have hαB : -(R : ℤ) ≤ (paperBand1Coeff d.1).1 ∧ (paperBand1Coeff d.1).1 ≤ (R : ℤ) := by
            have := hP.2.1; dsimp only [R]; omega
          have hβB : -(R : ℤ) ≤ (paperBand1Coeff d.1).2 ∧ (paperBand1Coeff d.1).2 ≤ (R : ℤ) := by
            have := hP.2.2; dsimp only [R]; omega
          have hStep : |(paperBand1Coeff d.1).1 * dx + (paperBand1Coeff d.1).2 * dy| ≤ (W : ℤ) := by
            have h1 : |(paperBand1Coeff d.1).1 * dx| ≤ (R : ℤ) * (D₀ : ℤ) := by
              rw [abs_mul]; exact mul_le_mul (abs_le.mpr hαB) (abs_le.mpr hdxB) (abs_nonneg _) (by positivity)
            have h2 : |(paperBand1Coeff d.1).2 * dy| ≤ (R : ℤ) * (D₀ : ℤ) := by
              rw [abs_mul]; exact mul_le_mul (abs_le.mpr hβB) (abs_le.mpr hdyB) (abs_nonneg _) (by positivity)
            have h3 := abs_add_le ((paperBand1Coeff d.1).1 * dx) ((paperBand1Coeff d.1).2 * dy)
            dsimp only [W]; push_cast; linarith
          have hStepB := abs_le.mp hStep
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          rw [hq1, hq2] at h; constructor <;> linarith
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩)
          have hP := paperBand1Coeff_props d
          have hαB : -(R : ℤ) ≤ (paperBand1Coeff d.1).1 ∧ (paperBand1Coeff d.1).1 ≤ (R : ℤ) := by
            have := hP.2.1; dsimp only [R]; omega
          have hβB : -(R : ℤ) ≤ (paperBand1Coeff d.1).2 ∧ (paperBand1Coeff d.1).2 ≤ (R : ℤ) := by
            have := hP.2.2; dsimp only [R]; omega
          have hStep : |(paperBand1Coeff d.1).1 * dx + (paperBand1Coeff d.1).2 * dy| ≤ (W : ℤ) := by
            have h1 : |(paperBand1Coeff d.1).1 * dx| ≤ (R : ℤ) * (D₀ : ℤ) := by
              rw [abs_mul]; exact mul_le_mul (abs_le.mpr hαB) (abs_le.mpr hdxB) (abs_nonneg _) (by positivity)
            have h2 : |(paperBand1Coeff d.1).2 * dy| ≤ (R : ℤ) * (D₀ : ℤ) := by
              rw [abs_mul]; exact mul_le_mul (abs_le.mpr hβB) (abs_le.mpr hdyB) (abs_nonneg _) (by positivity)
            have h3 := abs_add_le ((paperBand1Coeff d.1).1 * dx) ((paperBand1Coeff d.1).2 * dy)
            dsimp only [W]; push_cast; linarith
          have hStepB := abs_le.mp hStep
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          rw [hq1, hq2] at h; constructor <;> linarith
      · -- `y + dy ∉ [0, n)`
        rcases not_and_or.mp hy with hNeg | hGe
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))))))))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          have : (p.2.1 : ℤ) ≥ 0 := Int.natCast_nonneg _; constructor <;> linarith
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))))))))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          have : (p.2.1 : ℤ) < (n : ℤ) := by exact_mod_cast p.2.2
          constructor <;> linarith
    · -- `x + dx ∉ [0, n)`
      rcases not_and_or.mp hx with hNeg | hGe
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))))))))))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        have : (p.1.1 : ℤ) ≥ 0 := Int.natCast_nonneg _; constructor <;> linarith
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))))))))))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        have : (p.1.1 : ℤ) < (n : ℤ) := by exact_mod_cast p.1.2
        constructor <;> linarith
  have hDirLo : U_dirLo.card ≤ Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) := by
    calc U_dirLo.card
        ≤ ∑ d : PaperBand1DirIdx R0, (strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, ((4 * R * D₀ + 1) * n) :=
          Finset.sum_le_sum fun d _ => hStripLe _ _ _ (paperBand1Coeff_props d).1
      _ = Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hDirHi : U_dirHi.card ≤ Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) := by
    calc U_dirHi.card
        ≤ ∑ d : PaperBand1DirIdx R0, (strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, ((4 * R * D₀ + 1) * n) :=
          Finset.sum_le_sum fun d _ => hStripLe _ _ _ (paperBand1Coeff_props d).1
      _ = Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hCardU : U_all.card ≤
      (11 + 2 * Fintype.card (PaperBand1DirIdx R0)) * ((4 * R * D₀ + 1) * n) := by
    have h1 := hStripLe 1 0 0 (Or.inl one_ne_zero)
    have h2 := hStripLe 1 0 (n : ℤ) (Or.inl one_ne_zero)
    have h3 := hStripLe 0 1 0 (Or.inr one_ne_zero)
    have h4 := hStripLe 0 1 (n : ℤ) (Or.inr one_ne_zero)
    have h5 := hStripLe 1 0 xLoC (Or.inl one_ne_zero)
    have h6 := hStripLe 1 0 xHiC (Or.inl one_ne_zero)
    have h7 := hStripLe 0 1 yLoC (Or.inr one_ne_zero)
    have h8 := hStripLe 0 1 yHiC (Or.inr one_ne_zero)
    have h9 := hStripLe 0 1 yP1Cut (Or.inr one_ne_zero)
    have h10 := hStripLe 0 1 yP1Lo (Or.inr one_ne_zero)
    have h11 := hStripLe 0 1 yP1Hi (Or.inr one_ne_zero)
    have hUn : U_all.card ≤
        (strip 1 0 0).card + (strip 1 0 (n : ℤ)).card + (strip 0 1 0).card + (strip 0 1 (n : ℤ)).card +
        (strip 1 0 xLoC).card + (strip 1 0 xHiC).card + (strip 0 1 yLoC).card + (strip 0 1 yHiC).card +
        (strip 0 1 yP1Cut).card + (strip 0 1 yP1Lo).card + (strip 0 1 yP1Hi).card +
        U_dirLo.card + U_dirHi.card := by
      dsimp only [U_all]
      have u1 := Finset.card_union_le (strip 1 0 0) (strip 1 0 (n : ℤ))
      have u2 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ)) (strip 0 1 0)
      have u3 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0) (strip 0 1 (n : ℤ))
      have u4 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ)) (strip 1 0 xLoC)
      have u5 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC) (strip 1 0 xHiC)
      have u6 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC) (strip 0 1 yLoC)
      have u7 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC) (strip 0 1 yHiC)
      have u8 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC) (strip 0 1 yP1Cut)
      have u9 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut) (strip 0 1 yP1Lo)
      have u10 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo) (strip 0 1 yP1Hi)
      have u11 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo ∪ strip 0 1 yP1Hi) U_dirLo
      have u12 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo ∪ strip 0 1 yP1Hi ∪ U_dirLo) U_dirHi
      omega
    have hMul : (11 + 2 * Fintype.card (PaperBand1DirIdx R0)) * ((4 * R * D₀ + 1) * n) =
        11 * ((4 * R * D₀ + 1) * n) + Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) +
        Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * n) := by ring
    omega
  refine le_trans (Finset.card_le_card hSub) (le_trans hCardU ?_)
  have h1 : 11 + 2 * Fintype.card (PaperBand1DirIdx R0) ≤ 12 + 2 * Fintype.card (PaperBand1DirIdx R0) := by omega
  calc (11 + 2 * Fintype.card (PaperBand1DirIdx R0)) * ((4 * R * D₀ + 1) * n)
      ≤ (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * ((4 * R * D₀ + 1) * n) := Nat.mul_le_mul_right _ h1
    _ = (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n := by dsimp only [R]; ring

/-- **TRANSLATION INVARIANCE OF `band3CollinearPairs` UP TO `O_{R₀}(D₀ · n² / RB2)` COLLAR**:
    For ANY `v, v' ∈ [0, n)²` with `|v'.1 - v.1| ≤ D₀, |v'.2 - v.2| ≤ D₀`:
    ```
      |band3CollinearPairs RB2 v C₁ C₂ - band3CollinearPairs RB2 v' C₁ C₂|
        ≤ 2 * (12 + 2 * D) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1)!
    ``` -/
theorem band3CollinearPairs_shift_diff_le {n R0 M_dir RB2 D₀ : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (c₁ c₂ : PaperRefinedCell R0) {v v' : Fin n × Fin n}
    (hdx : ((v'.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs ≤ D₀)
    (hdy : ((v'.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs ≤ D₀) :
    |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
     (band3CollinearPairs RB2 v' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)| ≤
      ((2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n *
        (2 * (n / RB2) + 1) : ℕ) : ℝ) := by
  have hOneSide : ∀ (a b : Fin n × Fin n),
      ((b.1.1 : ℤ) - (a.1.1 : ℤ)).natAbs ≤ D₀ →
      ((b.2.1 : ℤ) - (a.2.1 : ℤ)).natAbs ≤ D₀ →
      band3CollinearPairs RB2 a (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) ≤
      band3CollinearPairs RB2 b (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) +
      2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) := by
    intro a b hax hay
    let dx : ℤ := (b.1.1 : ℤ) - (a.1.1 : ℤ)
    let dy : ℤ := (b.2.1 : ℤ) - (a.2.1 : ℤ)
    let C₁ := paperRefinedCellPts hn R0 M_dir c₁
    let C₂ := paperRefinedCellPts hn R0 M_dir c₂
    let Good : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) := fun C =>
      C.filter fun p =>
        ∃ (hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ))
          (hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)),
          (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩) ∈ C
    let Bad : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) := fun C =>
      C.filter fun p =>
        ¬ (∃ (hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ))
             (hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)),
          (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩) ∈ C)
    let pairsA := (C₁ ×ˢ C₂).filter fun wz =>
      a ≠ wz.1 ∧ a ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ a) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (a.1 : ℤ), (wz.1.2 : ℤ) - (a.2 : ℤ)))
    let pairsB := (C₁ ×ˢ C₂).filter fun wz =>
      b ≠ wz.1 ∧ b ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ b) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (b.1 : ℤ), (wz.1.2 : ℤ) - (b.2 : ℤ)))
    let pGood := pairsA.filter fun wz => wz.1 ∈ Good C₁ ∧ wz.2 ∈ Good C₂
    let pBad1 := ((Bad C₁) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
      a ≠ wz.1 ∧ a ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ a) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (a.1 : ℤ), (wz.1.2 : ℤ) - (a.2 : ℤ)))
    let pBad2 := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Bad C₂)).filter fun wz =>
      a ≠ wz.1 ∧ a ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ a) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (a.1 : ℤ), (wz.1.2 : ℤ) - (a.2 : ℤ)))
    have hCov : pairsA ⊆ pGood ∪ pBad1 ∪ pBad2 := by
      intro wz hwz
      rcases Finset.mem_filter.mp hwz with ⟨hP, hRest⟩
      rcases Finset.mem_product.mp hP with ⟨hw1, hw2⟩
      by_cases hg1 : wz.1 ∈ Good C₁
      · by_cases hg2 : wz.2 ∈ Good C₂
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwz, hg1, hg2⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hRest⟩)
          exact Finset.mem_filter.mpr ⟨hw2, fun h => hg2 (Finset.mem_filter.mpr ⟨hw2, h⟩)⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hRest⟩))
        exact Finset.mem_filter.mpr ⟨hw1, fun h => hg1 (Finset.mem_filter.mpr ⟨hw1, h⟩)⟩
    have hGoodInj : pGood.card ≤ pairsB.card := by
      let sh : Fin n × Fin n → Fin n × Fin n := fun p =>
        if h : (0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ)) ∧
               (0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)) then
          (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩)
        else a
      have hShEq : ∀ (p : Fin n × Fin n)
          (hx : 0 ≤ (p.1.1 : ℤ) + dx ∧ (p.1.1 : ℤ) + dx < (n : ℤ))
          (hy : 0 ≤ (p.2.1 : ℤ) + dy ∧ (p.2.1 : ℤ) + dy < (n : ℤ)),
          sh p = (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩) := fun p hx hy => by
        dsimp only [sh]; rw [dif_pos ⟨hx, hy⟩]
      refine Finset.card_le_card_of_injOn (fun wz => (sh wz.1, sh wz.2)) ?_ ?_
      · intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hInA, hg1, hg2⟩
        rcases (Finset.mem_filter.mp hInA).2 with ⟨ha1, ha2, h12, hCol, hR⟩
        rcases (Finset.mem_filter.mp hg1).2 with ⟨hx1, hy1, hMem1⟩
        rcases (Finset.mem_filter.mp hg2).2 with ⟨hx2, hy2, hMem2⟩
        have hs1 := hShEq wz.1 hx1 hy1
        have hs2 := hShEq wz.2 hx2 hy2
        have e1x : ((sh wz.1).1.1 : ℤ) - (b.1.1 : ℤ) = (wz.1.1.1 : ℤ) - (a.1.1 : ℤ) := by rw [hs1]; dsimp only [dx]; omega
        have e1y : ((sh wz.1).2.1 : ℤ) - (b.2.1 : ℤ) = (wz.1.2.1 : ℤ) - (a.2.1 : ℤ) := by rw [hs1]; dsimp only [dy]; omega
        have e2x : ((sh wz.2).1.1 : ℤ) - (b.1.1 : ℤ) = (wz.2.1.1 : ℤ) - (a.1.1 : ℤ) := by rw [hs2]; dsimp only [dx]; omega
        have e2y : ((sh wz.2).2.1 : ℤ) - (b.2.1 : ℤ) = (wz.2.2.1 : ℤ) - (a.2.1 : ℤ) := by rw [hs2]; dsimp only [dy]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by dsimp only; rw [hs1]; exact hMem1, by dsimp only; rw [hs2]; exact hMem2⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro hEq; dsimp only at hEq; apply ha1
          rw [← hEq] at e1x e1y
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro hEq; dsimp only at hEq; apply ha2
          rw [← hEq] at e2x e2y
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro hEq; dsimp only at hEq; apply h12
          rw [hEq] at e1x e1y
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · rw [collinear_iff_det2_eq_zero] at hCol ⊢
          change det2 (((sh wz.1).1.1 : ℤ) - (b.1.1 : ℤ), ((sh wz.1).2.1 : ℤ) - (b.2.1 : ℤ))
                      (((sh wz.2).1.1 : ℤ) - (b.1.1 : ℤ), ((sh wz.2).2.1 : ℤ) - (b.2.1 : ℤ)) = 0
          rw [e1x, e1y, e2x, e2y]; exact hCol
        · simpa only [e1x, e1y] using hR
      · intro wz₁ h1 wz₂ h2 hEq
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2 with ⟨hx1a, hy1a, _⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2 with ⟨hx2a, hy2a, _⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2 with ⟨hx1b, hy1b, _⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2 with ⟨hx2b, hy2b, _⟩
        have hs1a := hShEq wz₁.1 hx1a hy1a
        have hs2a := hShEq wz₁.2 hx2a hy2a
        have hs1b := hShEq wz₂.1 hx1b hy1b
        have hs2b := hShEq wz₂.2 hx2b hy2b
        have hP1 : sh wz₁.1 = sh wz₂.1 := congrArg Prod.fst hEq
        have hP2 : sh wz₁.2 = sh wz₂.2 := congrArg Prod.snd hEq
        rw [hs1a, hs1b] at hP1
        rw [hs2a, hs2b] at hP2
        have e1x := congrArg (fun p : Fin n × Fin n => p.1.1) hP1
        have e1y := congrArg (fun p : Fin n × Fin n => p.2.1) hP1
        have e2x := congrArg (fun p : Fin n × Fin n => p.1.1) hP2
        have e2y := congrArg (fun p : Fin n × Fin n => p.2.1) hP2
        dsimp only at e1x e1y e2x e2y
        exact Prod.ext
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hBad1Le : pBad1.card ≤ (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) := by
      have h1 : pBad1.card = band3CollinearPairs RB2 a (Bad C₁) Finset.univ := rfl
      rw [h1]
      exact le_trans (band3CollinearPairs_subset_univ_le hn hRB2 a (Bad C₁))
        (Nat.mul_le_mul_right _ (paperRefinedCellPts_shift_collar_le hn hM c₁ dx dy hax hay))
    have hBad2Le : pBad2.card ≤ (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) := by
      have h1 : pBad2.card = band3CollinearPairs RB2 a Finset.univ (Bad C₂) := rfl
      rw [h1]
      exact le_trans (band3CollinearPairs_univ_subset_le hn hRB2 a (Bad C₂))
        (Nat.mul_le_mul_right _ (paperRefinedCellPts_shift_collar_le hn hM c₂ dx dy hax hay))
    have hUn : pairsA.card ≤ pGood.card + pBad1.card + pBad2.card :=
      le_trans (Finset.card_le_card hCov) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    change pairsA.card ≤ pairsB.card + _
    have h2 : 2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) =
        (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) +
        (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) := by ring
    omega
  have h1 := hOneSide v v' hdx hdy
  have hdx' : ((v.1.1 : ℤ) - (v'.1.1 : ℤ)).natAbs ≤ D₀ := by
    have : ((v.1.1 : ℤ) - (v'.1.1 : ℤ)).natAbs = ((v'.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [this]; exact hdx
  have hdy' : ((v.2.1 : ℤ) - (v'.2.1 : ℤ)).natAbs ≤ D₀ := by
    have : ((v.2.1 : ℤ) - (v'.2.1 : ℤ)).natAbs = ((v'.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [this]; exact hdy
  have h2 := hOneSide v' v hdx' hdy'
  have h1R : (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
      (band3CollinearPairs RB2 v' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
      ((2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2R : (band3CollinearPairs RB2 v' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
      (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) +
      ((2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **UNIVERSAL INCLUSION-EXCLUSION ONE-STEP TRANSITION LEMMA (`oneStep_atMostOne_events_err_le`)**:
    For ANY finite probability weights `w : Ω → ℝ` (`w ≥ 0`, `∑ w = 1`), ANY finite family of events
    `E : ι → Ω → Prop`, and ANY observable `f : Ω → ℝ` bounded by `|f ω| ≤ M_f` that equals `c₀`
    when no `E i` occurs and equals `c₁ i` when `E i` is the UNIQUE event occurring:
    ```
      |∑ ω, w ω * f ω - (c₀ + ∑ i, (c₁ i - c₀) * P(E i))|
        ≤ (M_f + |c₀| + ∑ i, |c₁ i - c₀|) * ∑_{i, j : i ≠ j} P(E i ∧ E j)!
    ``` -/
theorem oneStep_atMostOne_events_err_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : (∑ ω : Ω, w ω) = 1)
    (E : ι → Ω → Prop) (f : Ω → ℝ) (c₀ : ℝ) (c₁ : ι → ℝ) {M_f : ℝ} (hMf0 : 0 ≤ M_f)
    (hBound : ∀ ω, |f ω| ≤ M_f)
    (hNone : ∀ ω, (∀ i, ¬ E i ω) → f ω = c₀)
    (hUnique : ∀ i ω, E i ω → (∀ j, j ≠ i → ¬ E j ω) → f ω = c₁ i) :
    |((∑ ω : Ω, w ω * f ω) -
      (c₀ + ∑ i : ι, (c₁ i - c₀) * (∑ ω : Ω, if E i ω then w ω else 0)))| ≤
    (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) *
      ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i, (∑ ω : Ω, if E i ω ∧ E j ω then w ω else 0) := by
  let g : Ω → ℝ := fun ω => c₀ + ∑ i : ι, if E i ω then (c₁ i - c₀) else 0
  have hExpG : (∑ ω : Ω, w ω * g ω) =
      c₀ + ∑ i : ι, (c₁ i - c₀) * (∑ ω : Ω, if E i ω then w ω else 0) := by
    dsimp only [g]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [← hExpG, ← Finset.sum_sub_distrib]
  have hPerOmega : ∀ ω : Ω,
      |w ω * f ω - w ω * g ω| ≤
        (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) *
          (∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i, if E i ω ∧ E j ω then w ω else 0) := by
    intro ω
    have hFactor : w ω * f ω - w ω * g ω = w ω * (f ω - g ω) := by ring
    rw [hFactor, abs_mul, abs_of_nonneg (hw0 ω)]
    by_cases hTwo : ∃ i : ι, ∃ j ∈ (Finset.univ : Finset ι).erase i, E i ω ∧ E j ω
    · rcases hTwo with ⟨i₀, j₀, hj₀, hEi, hEj⟩
      have hGE1 : w ω ≤ ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i, if E i ω ∧ E j ω then w ω else 0 := by
        have hIn : w ω ≤ ∑ j ∈ (Finset.univ : Finset ι).erase i₀, if E i₀ ω ∧ E j ω then w ω else 0 := by
          have := Finset.single_le_sum (f := fun j => if E i₀ ω ∧ E j ω then w ω else 0)
            (fun j _ => by split_ifs <;> [exact hw0 ω; exact le_rfl]) hj₀
          simpa only [hEi, hEj, and_self, ↓reduceIte] using this
        exact le_trans hIn (Finset.single_le_sum
          (f := fun i => ∑ j ∈ (Finset.univ : Finset ι).erase i, if E i ω ∧ E j ω then w ω else 0)
          (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hw0 ω; exact le_rfl])
          (Finset.mem_univ i₀))
      have hAbsDiff : |f ω - g ω| ≤ M_f + |c₀| + ∑ i : ι, |c₁ i - c₀| := by
        have hG : |g ω| ≤ |c₀| + ∑ i : ι, |c₁ i - c₀| := by
          dsimp only [g]
          refine le_trans (abs_add_le _ _) (add_le_add le_rfl (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_))
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _
        have hF := hBound ω
        have hSub := abs_sub (f ω) (g ω)
        linarith
      have hCoefNN : 0 ≤ M_f + |c₀| + ∑ i : ι, |c₁ i - c₀| := by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (c₁ i - c₀)
        linarith [abs_nonneg c₀]
      calc w ω * |f ω - g ω|
          ≤ w ω * (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) := mul_le_mul_of_nonneg_left hAbsDiff (hw0 ω)
        _ = (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) * w ω := mul_comm _ _
        _ ≤ (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) * _ := mul_le_mul_of_nonneg_left hGE1 hCoefNN
    · -- At most one `E i ω` holds, so `f ω = g ω` identically!
      have hEqFG : f ω = g ω := by
        by_cases hEx : ∃ i : ι, E i ω
        · rcases hEx with ⟨i₀, hEi⟩
          have hUniq : ∀ j, j ≠ i₀ → ¬ E j ω := fun j hj hEj =>
            hTwo ⟨i₀, j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hEi, hEj⟩
          rw [hUnique i₀ ω hEi hUniq]
          dsimp only [g]
          have hSum : (∑ i : ι, if E i ω then (c₁ i - c₀) else 0) = c₁ i₀ - c₀ := by
            rw [Finset.sum_eq_single i₀]
            · simp [hEi]
            · intro j _ hji; simp [hUniq j hji]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hSum]; ring
        · push Not at hEx
          rw [hNone ω hEx]
          dsimp only [g]
          have hSum : (∑ i : ι, if E i ω then (c₁ i - c₀) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hEx i]
          rw [hSum, add_zero]
      rw [hEqFG, sub_self, abs_zero, mul_zero]
      have hCoefNN : 0 ≤ M_f + |c₀| + ∑ i : ι, |c₁ i - c₀| := by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (c₁ i - c₀)
        linarith [abs_nonneg c₀]
      exact mul_nonneg hCoefNN (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hw0 ω; exact le_rfl])
  calc |∑ ω : Ω, (w ω * f ω - w ω * g ω)|
      ≤ ∑ ω : Ω, |w ω * f ω - w ω * g ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω : Ω, (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) *
          (∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i, if E i ω ∧ E j ω then w ω else 0) :=
        Finset.sum_le_sum fun ω _ => hPerOmega ω
    _ = (M_f + |c₀| + ∑ i : ι, |c₁ i - c₀|) *
          ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i, (∑ ω : Ω, if E i ω ∧ E j ω then w ω else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Linear strip restricted to a `microSquarePts` box has cardinality `≤ (2 * W + 1) * (n / m + 1)`. -/
lemma card_linear_strip_inter_microSquare_le {n m W : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ix iy : Fin m) (α β T : ℤ) (hNe : α ≠ 0 ∨ β ≠ 0) :
    ((microSquarePts hn hm ix iy).filter fun u =>
      T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
      α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card ≤ (2 * W + 1) * (n / m + 1) := by
  let X : Finset (Fin n) := Finset.univ.filter fun x => (m * x.1) / n = ix.1
  let Y : Finset (Fin n) := Finset.univ.filter fun y => (m * y.1) / n = iy.1
  have hXLe : X.card ≤ n / m + 1 := (microCoord_card_bounds hn hm ix).2
  have hYLe : Y.card ≤ n / m + 1 := (microCoord_card_bounds hn hm iy).2
  have hEqProd : microSquarePts hn hm ix iy = X ×ˢ Y := by
    ext ⟨x, y⟩
    simp only [microSquarePts, microSquareOfPt, X, Y, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_product, true_and, Prod.mk.injEq, Fin.ext_iff]
  rw [hEqProd]
  rcases hNe with hα | hβ
  · have hEq : ((X ×ˢ Y).filter fun u =>
          T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
          α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card =
        ∑ y ∈ Y, (X.filter fun x =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hEq]
    have hFib : ∀ y ∈ Y, (X.filter fun x =>
        T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
        α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card ≤ 2 * W + 1 := fun y _ => by
      refine le_trans (Finset.card_le_card_of_injOn (fun x => α * (x.1 : ℤ) + β * (y.1 : ℤ))
        (t := Finset.Icc (T - (W : ℤ)) (T + (W : ℤ)))
        (fun x hx => Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ hEq => by
          have hMul : α * ((x₁.1 : ℤ) - (x₂.1 : ℤ)) = 0 := by linarith
          have hSub : (x₁.1 : ℤ) - (x₂.1 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left hα
          exact Fin.ext (by omega))) ?_
      rw [Int.card_Icc]; omega
    calc ∑ y ∈ Y, _ ≤ ∑ _y ∈ Y, (2 * W + 1) := Finset.sum_le_sum hFib
      _ = Y.card * (2 * W + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n / m + 1) * (2 * W + 1) := Nat.mul_le_mul_right _ hYLe
      _ = (2 * W + 1) * (n / m + 1) := Nat.mul_comm _ _
  · have hEq : ((X ×ˢ Y).filter fun u =>
          T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
          α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)).card =
        ∑ x ∈ X, (Y.filter fun y =>
          T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
          α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hEq]
    have hFib : ∀ x ∈ X, (Y.filter fun y =>
        T - (W : ℤ) ≤ α * (x.1 : ℤ) + β * (y.1 : ℤ) ∧
        α * (x.1 : ℤ) + β * (y.1 : ℤ) ≤ T + (W : ℤ)).card ≤ 2 * W + 1 := fun x _ => by
      refine le_trans (Finset.card_le_card_of_injOn (fun y => α * (x.1 : ℤ) + β * (y.1 : ℤ))
        (t := Finset.Icc (T - (W : ℤ)) (T + (W : ℤ)))
        (fun y hy => Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ hEq => by
          have hMul : β * ((y₁.1 : ℤ) - (y₂.1 : ℤ)) = 0 := by linarith
          have hSub : (y₁.1 : ℤ) - (y₂.1 : ℤ) = 0 := (mul_eq_zero.mp hMul).resolve_left hβ
          exact Fin.ext (by omega))) ?_
      rw [Int.card_Icc]; omega
    calc ∑ x ∈ X, _ ≤ ∑ _x ∈ X, (2 * W + 1) := Finset.sum_le_sum hFib
      _ = X.card * (2 * W + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n / m + 1) * (2 * W + 1) := Nat.mul_le_mul_right _ hXLe
      _ = (2 * W + 1) * (n / m + 1) := Nat.mul_comm _ _

/-- **EXACT `blockBoundaryPts` CARDINALITY BOUND ON ANY MICRO-CELL `B`** (linear in `D₀ * (n/m + 1)`!):
    `(blockBoundaryPts D₀ (microSubCellPts B)).card ≤ (16 + 2 * D) * (4 * max 1 R0 * D₀ + 1) * (n / m + 1)`! -/
theorem card_blockBoundaryPts_microSubCellPts_le {n R0 M_dir m D₀ : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (hm : 0 < m) (hD₀ : 0 < D₀) (B : MicroSubCell R0 m) :
    (blockBoundaryPts D₀ (microSubCellPts hn R0 M_dir hm B)).card ≤
      (16 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * (n / m + 1) := by
  let R := max 1 R0
  let W := 2 * R * D₀
  let Sq := microSquarePts hn hm B.ix B.iy
  let strip : ℤ → ℤ → ℤ → Finset (Fin n × Fin n) := fun α β T =>
    Sq.filter fun u =>
      T - (W : ℤ) ≤ α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ∧
      α * (u.1.1 : ℤ) + β * (u.2.1 : ℤ) ≤ T + (W : ℤ)
  have hStripLe : ∀ α β T, (α ≠ 0 ∨ β ≠ 0) → (strip α β T).card ≤ (4 * R * D₀ + 1) * (n / m + 1) := by
    intro α β T hNe
    simpa only [strip, W, show 2 * (2 * R * D₀) + 1 = 4 * R * D₀ + 1 by ring] using
      card_linear_strip_inter_microSquare_le hn hm B.ix B.iy (W := W) α β T hNe
  let loX : ℤ := (((B.ix.1 * n + m - 1) / m : ℕ) : ℤ)
  let hiX : ℤ := ((((B.ix.1 + 1) * n + m - 1) / m : ℕ) : ℤ)
  let loY : ℤ := (((B.iy.1 * n + m - 1) / m : ℕ) : ℤ)
  let hiY : ℤ := ((((B.iy.1 + 1) * n + m - 1) / m : ℕ) : ℤ)
  let c := B.cell
  let xLoC : ℤ := ((c.coarseCell.1.1 : ℤ) * (n : ℤ) + 399) / 400
  let xHiC : ℤ := (((c.coarseCell.1.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yLoC : ℤ := ((c.coarseCell.2.1 : ℤ) * (n : ℤ) + 399) / 400
  let yHiC : ℤ := (((c.coarseCell.2.1 + 1 : ℕ) : ℤ) * (n : ℤ) + 399) / 400
  let yP1Cut : ℤ := (3 * (n : ℤ) + 7) / 8
  let yP1Lo : ℤ := match c.phase1Slice with
    | some s => ((s.1 : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let yP1Hi : ℤ := match c.phase1Slice with
    | some s => (((s.1 + 1 : ℕ) : ℤ) * (3 * (n : ℤ)) + 79999) / 80000
    | none => 0
  let bLo : PaperBand1DirIdx R0 → ℤ := fun d => (c.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let bHi : PaperBand1DirIdx R0 → ℤ := fun d => ((c.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
  let U_dirLo : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun d : PaperBand1DirIdx R0 => strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d)
  let U_dirHi : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun d : PaperBand1DirIdx R0 => strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)
  let U_sq : Finset (Fin n × Fin n) :=
    strip 1 0 loX ∪ strip 1 0 hiX ∪ strip 0 1 loY ∪ strip 0 1 hiY
  let U_cell : Finset (Fin n × Fin n) :=
    strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪
    strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪
    strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo ∪ strip 0 1 yP1Hi
  let U_all : Finset (Fin n × Fin n) := U_sq ∪ U_cell ∪ U_dirLo ∪ U_dirHi
  have hR1 : (1 : ℤ) ≤ (R : ℤ) := by dsimp only [R]; omega
  have hWGeD : (D₀ : ℤ) ≤ (W : ℤ) := by dsimp only [W]; push_cast; nlinarith
  have hSub : blockBoundaryPts D₀ (microSubCellPts hn R0 M_dir hm B) ⊆ U_all := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpB, hNotInt⟩
    have hpSq : p ∈ Sq := microSubCellPts_subset_square hn R0 M_dir hm B hpB
    have hpC : p ∈ paperRefinedCellPts hn R0 M_dir c := microSubCellPts_subset_cell hn R0 M_dir hm B hpB
    let bx := p.1.1 / D₀
    let by_ := p.2.1 / D₀
    have hp1Lo : bx * D₀ ≤ p.1.1 := by dsimp only [bx]; rw [Nat.mul_comm]; exact Nat.mul_div_le p.1.1 D₀
    have hp1Hi : p.1.1 < (bx + 1) * D₀ := by
      dsimp only [bx]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact Nat.lt_mul_div_succ p.1.1 hD₀
    have hp2Lo : by_ * D₀ ≤ p.2.1 := by dsimp only [by_]; rw [Nat.mul_comm]; exact Nat.mul_div_le p.2.1 D₀
    have hp2Hi : p.2.1 < (by_ + 1) * D₀ := by
      dsimp only [by_]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact Nat.lt_mul_div_succ p.2.1 hD₀
    -- Either the block overflows `n`, or some point `q` in the block is outside `microSubCellPts B`!
    by_cases hN1 : (bx + 1) * D₀ ≤ n
    · by_cases hN2 : (by_ + 1) * D₀ ≤ n
      · have hExOut : ∃ dx < D₀, ∃ dy < D₀,
            ∃ (h1 : bx * D₀ + dx < n) (h2 : by_ * D₀ + dy < n),
              (⟨bx * D₀ + dx, h1⟩, ⟨by_ * D₀ + dy, h2⟩) ∉ microSubCellPts hn R0 M_dir hm B := by
          by_contra hAll; push Not at hAll
          apply hNotInt
          refine ⟨hN1, hN2, fun dx hdx dy hdy => ?_⟩
          have h1 : bx * D₀ + dx < n := by
            have : (bx + 1) * D₀ = bx * D₀ + D₀ := by ring
            omega
          have h2 : by_ * D₀ + dy < n := by
            have : (by_ + 1) * D₀ = by_ * D₀ + D₀ := by ring
            omega
          exact ⟨h1, h2, hAll dx hdx dy hdy h1 h2⟩
        rcases hExOut with ⟨dx, hdx, dy, hdy, h1, h2, hqOut⟩
        let q : Fin n × Fin n := (⟨bx * D₀ + dx, h1⟩, ⟨by_ * D₀ + dy, h2⟩)
        have hbxS : (bx + 1) * D₀ = bx * D₀ + D₀ := by ring
        have hbyS : (by_ + 1) * D₀ = by_ * D₀ + D₀ := by ring
        have hdxB : -((D₀ : ℤ)) ≤ (q.1.1 : ℤ) - (p.1.1 : ℤ) ∧ (q.1.1 : ℤ) - (p.1.1 : ℤ) ≤ (D₀ : ℤ) := by
          dsimp only [q]; constructor <;> omega
        have hdyB : -((D₀ : ℤ)) ≤ (q.2.1 : ℤ) - (p.2.1 : ℤ) ∧ (q.2.1 : ℤ) - (p.2.1 : ℤ) ≤ (D₀ : ℤ) := by
          dsimp only [q]; constructor <;> omega
        by_cases hqC : q ∈ paperRefinedCellPts hn R0 M_dir c
        · -- `q ∈ C` but `q ∉ B`, so `q ∉ Sq`!
          have hqNotSq : q ∉ Sq := fun hqS =>
            hqOut ((mem_microSubCellPts_iff hn R0 M_dir hm B q).mpr ⟨hqC, (Finset.mem_filter.mp hqS).2⟩)
          have hCoordIff : ∀ (idx : Fin m) (x : ℕ),
              (m * x) / n = idx.1 ↔ (idx.1 * n + m - 1) / m ≤ x ∧ x < ((idx.1 + 1) * n + m - 1) / m := fun idx x => by
            constructor
            · intro hEq
              have hb := microCoord_bounds hn hm hEq
              have hDM1 := Nat.div_add_mod (idx.1 * n + m - 1) m
              have hDM2 := Nat.div_add_mod ((idx.1 + 1) * n + m - 1) m
              have hM1 := Nat.mod_lt (idx.1 * n + m - 1) hm
              have hM2 := Nat.mod_lt ((idx.1 + 1) * n + m - 1) hm
              constructor
              · by_contra hLt; push Not at hLt
                have h1' : m * (x + 1) ≤ m * ((idx.1 * n + m - 1) / m) := Nat.mul_le_mul_left m hLt
                have h2' : m * (x + 1) = m * x + m := by ring
                omega
              · by_contra hGe; push Not at hGe
                have h1' : m * (((idx.1 + 1) * n + m - 1) / m) ≤ m * x := Nat.mul_le_mul_left m hGe
                omega
            · rintro ⟨hL, hU⟩
              have hDM1 := Nat.div_add_mod (idx.1 * n + m - 1) m
              have hDM2 := Nat.div_add_mod ((idx.1 + 1) * n + m - 1) m
              have hM1 := Nat.mod_lt (idx.1 * n + m - 1) hm
              have hM2 := Nat.mod_lt ((idx.1 + 1) * n + m - 1) hm
              have hLoM : idx.1 * n ≤ m * x := by
                have h1' : m * ((idx.1 * n + m - 1) / m) ≤ m * x := Nat.mul_le_mul_left m hL
                omega
              have hHiM : m * x < (idx.1 + 1) * n := by
                have h2' : m * (x + 1) ≤ m * (((idx.1 + 1) * n + m - 1) / m) := Nat.mul_le_mul_left m hU
                have h3' : m * (x + 1) = m * x + m := by ring
                omega
              have hG : idx.1 ≤ (m * x) / n := (Nat.le_div_iff_mul_le hn).mpr hLoM
              have hLt : (m * x) / n < idx.1 + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hHiM
              omega
          have hBoundP := (hCoordIff B.ix p.1.1).mp (by
            have := (Finset.mem_filter.mp hpSq).2; exact congrArg (fun z : Fin m × Fin m => z.1.1) this)
          have hBoundPy := (hCoordIff B.iy p.2.1).mp (by
            have := (Finset.mem_filter.mp hpSq).2; exact congrArg (fun z : Fin m × Fin m => z.2.1) this)
          have hNotXY : ¬ ((m * q.1.1) / n = B.ix.1 ∧ (m * q.2.1) / n = B.iy.1) := fun h =>
            hqNotSq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩)
          rcases not_and_or.mp hNotXY with hNx | hNy
          · have hOutX : q.1.1 < (B.ix.1 * n + m - 1) / m ∨ ((B.ix.1 + 1) * n + m - 1) / m ≤ q.1.1 := by
              have h1 := (hCoordIff B.ix q.1.1).not.mp hNx; omega
            rcases hOutX with hLt | hGe
            · have hM : p ∈ strip 1 0 loX := Finset.mem_filter.mpr ⟨hpSq, by
                have hPL : loX ≤ (p.1.1 : ℤ) := by dsimp only [loX]; exact_mod_cast hBoundP.1
                have hQL : (q.1.1 : ℤ) < loX := by dsimp only [loX]; exact_mod_cast hLt
                constructor <;> linarith⟩
              simp only [U_all, U_sq, Finset.mem_union, hM, or_true, true_or]
            · have hM : p ∈ strip 1 0 hiX := Finset.mem_filter.mpr ⟨hpSq, by
                have hPU : (p.1.1 : ℤ) < hiX := by dsimp only [hiX]; exact_mod_cast hBoundP.2
                have hQU : hiX ≤ (q.1.1 : ℤ) := by dsimp only [hiX]; exact_mod_cast hGe
                constructor <;> linarith⟩
              simp only [U_all, U_sq, Finset.mem_union, hM, or_true, true_or]
          · have hOutY : q.2.1 < (B.iy.1 * n + m - 1) / m ∨ ((B.iy.1 + 1) * n + m - 1) / m ≤ q.2.1 := by
              have h1 := (hCoordIff B.iy q.2.1).not.mp hNy; omega
            rcases hOutY with hLt | hGe
            · have hM : p ∈ strip 0 1 loY := Finset.mem_filter.mpr ⟨hpSq, by
                have hPL : loY ≤ (p.2.1 : ℤ) := by dsimp only [loY]; exact_mod_cast hBoundPy.1
                have hQL : (q.2.1 : ℤ) < loY := by dsimp only [loY]; exact_mod_cast hLt
                constructor <;> linarith⟩
              simp only [U_all, U_sq, Finset.mem_union, hM, or_true, true_or]
            · have hM : p ∈ strip 0 1 hiY := Finset.mem_filter.mpr ⟨hpSq, by
                have hPU : (p.2.1 : ℤ) < hiY := by dsimp only [hiY]; exact_mod_cast hBoundPy.2
                have hQU : hiY ≤ (q.2.1 : ℤ) := by dsimp only [hiY]; exact_mod_cast hGe
                constructor <;> linarith⟩
              simp only [U_all, U_sq, Finset.mem_union, hM, or_true, true_or]
        · -- `q ∉ C`: apply `paperRefinedCellPts_sep_linear`!
          have hSep := paperRefinedCellPts_sep_linear hn R0 hM c hpC hqC
          have hS1 : ∀ T : ℤ, ((q.1.1 : ℤ) < T ∧ T ≤ (p.1.1 : ℤ)) ∨ ((p.1.1 : ℤ) < T ∧ T ≤ (q.1.1 : ℤ)) →
              p ∈ strip 1 0 T := fun T h => Finset.mem_filter.mpr ⟨hpSq, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith⟩
          have hS2 : ∀ T : ℤ, ((q.2.1 : ℤ) < T ∧ T ≤ (p.2.1 : ℤ)) ∨ ((p.2.1 : ℤ) < T ∧ T ≤ (q.2.1 : ℤ)) →
              p ∈ strip 0 1 T := fun T h => Finset.mem_filter.mpr ⟨hpSq, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith⟩
          rcases hSep with (h | h) | (h | h) | (h | h) | (h | h) | ⟨d, h | h⟩
          · have hM := hS1 xLoC (Or.inl h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS1 xHiC (Or.inr h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yLoC (Or.inl h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yHiC (Or.inr h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yP1Cut (Or.inr h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yP1Cut (Or.inl h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yP1Lo (Or.inl h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · have hM := hS2 yP1Hi (Or.inr h); simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩))
            have hP := paperBand1Coeff_props d
            have hαB : -(R : ℤ) ≤ (paperBand1Coeff d.1).1 ∧ (paperBand1Coeff d.1).1 ≤ (R : ℤ) := by have := hP.2.1; dsimp only [R]; omega
            have hβB : -(R : ℤ) ≤ (paperBand1Coeff d.1).2 ∧ (paperBand1Coeff d.1).2 ≤ (R : ℤ) := by have := hP.2.2; dsimp only [R]; omega
            have hStep : |(paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ)) +
                (paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ))| ≤ (W : ℤ) := by
              have h1' : |(paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ))| ≤ (R : ℤ) * (D₀ : ℤ) := by
                rw [abs_mul]; exact mul_le_mul (abs_le.mpr hαB) (abs_le.mpr hdxB) (abs_nonneg _) (by positivity)
              have h2' : |(paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ))| ≤ (R : ℤ) * (D₀ : ℤ) := by
                rw [abs_mul]; exact mul_le_mul (abs_le.mpr hβB) (abs_le.mpr hdyB) (abs_nonneg _) (by positivity)
              have h3' := abs_add_le ((paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ)))
                ((paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ)))
              dsimp only [W]; push_cast; linarith
            have hSB := abs_le.mp hStep
            refine Finset.mem_filter.mpr ⟨hpSq, ?_⟩
            constructor <;> linarith
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, ?_⟩)
            have hP := paperBand1Coeff_props d
            have hαB : -(R : ℤ) ≤ (paperBand1Coeff d.1).1 ∧ (paperBand1Coeff d.1).1 ≤ (R : ℤ) := by have := hP.2.1; dsimp only [R]; omega
            have hβB : -(R : ℤ) ≤ (paperBand1Coeff d.1).2 ∧ (paperBand1Coeff d.1).2 ≤ (R : ℤ) := by have := hP.2.2; dsimp only [R]; omega
            have hStep : |(paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ)) +
                (paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ))| ≤ (W : ℤ) := by
              have h1' : |(paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ))| ≤ (R : ℤ) * (D₀ : ℤ) := by
                rw [abs_mul]; exact mul_le_mul (abs_le.mpr hαB) (abs_le.mpr hdxB) (abs_nonneg _) (by positivity)
              have h2' : |(paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ))| ≤ (R : ℤ) * (D₀ : ℤ) := by
                rw [abs_mul]; exact mul_le_mul (abs_le.mpr hβB) (abs_le.mpr hdyB) (abs_nonneg _) (by positivity)
              have h3' := abs_add_le ((paperBand1Coeff d.1).1 * ((q.1.1 : ℤ) - (p.1.1 : ℤ)))
                ((paperBand1Coeff d.1).2 * ((q.2.1 : ℤ) - (p.2.1 : ℤ)))
              dsimp only [W]; push_cast; linarith
            have hSB := abs_le.mp hStep
            refine Finset.mem_filter.mpr ⟨hpSq, ?_⟩
            constructor <;> linarith
      · -- `(by_ + 1) * D₀ > n`: `p.2` within `D₀` of `n`!
        have hM : p ∈ strip 0 1 (n : ℤ) := Finset.mem_filter.mpr ⟨hpSq, by
          have hP2Lt : (p.2.1 : ℤ) < (n : ℤ) := by exact_mod_cast p.2.2
          have hN2' : (n : ℤ) < ((by_ + 1) * D₀ : ℤ) := by exact_mod_cast (not_le.mp hN2)
          have hP2Lo' : (by_ * D₀ : ℤ) ≤ (p.2.1 : ℤ) := by exact_mod_cast hp2Lo
          constructor <;> linarith⟩
        simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
    · -- `(bx + 1) * D₀ > n`: `p.1` within `D₀` of `n`!
      have hM : p ∈ strip 1 0 (n : ℤ) := Finset.mem_filter.mpr ⟨hpSq, by
        have hP1Lt : (p.1.1 : ℤ) < (n : ℤ) := by exact_mod_cast p.1.2
        have hN1' : (n : ℤ) < ((bx + 1) * D₀ : ℤ) := by exact_mod_cast (not_le.mp hN1)
        have hP1Lo' : (bx * D₀ : ℤ) ≤ (p.1.1 : ℤ) := by exact_mod_cast hp1Lo
        constructor <;> linarith⟩
      simp only [U_all, U_cell, Finset.mem_union, hM, or_true, true_or]
  have hDirLo : U_dirLo.card ≤ Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) := by
    calc U_dirLo.card
        ≤ ∑ d : PaperBand1DirIdx R0, (strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bLo d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, ((4 * R * D₀ + 1) * (n / m + 1)) :=
          Finset.sum_le_sum fun d _ => hStripLe _ _ _ (paperBand1Coeff_props d).1
      _ = Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hDirHi : U_dirHi.card ≤ Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) := by
    calc U_dirHi.card
        ≤ ∑ d : PaperBand1DirIdx R0, (strip (paperBand1Coeff d.1).1 (paperBand1Coeff d.1).2 (bHi d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, ((4 * R * D₀ + 1) * (n / m + 1)) :=
          Finset.sum_le_sum fun d _ => hStripLe _ _ _ (paperBand1Coeff_props d).1
      _ = Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hSqLe : U_sq.card ≤ 4 * ((4 * R * D₀ + 1) * (n / m + 1)) := by
    dsimp only [U_sq]
    have u1 := Finset.card_union_le (strip 1 0 loX) (strip 1 0 hiX)
    have u2 := Finset.card_union_le (strip 1 0 loX ∪ strip 1 0 hiX) (strip 0 1 loY)
    have u3 := Finset.card_union_le (strip 1 0 loX ∪ strip 1 0 hiX ∪ strip 0 1 loY) (strip 0 1 hiY)
    have s1 := hStripLe 1 0 loX (Or.inl one_ne_zero)
    have s2 := hStripLe 1 0 hiX (Or.inl one_ne_zero)
    have s3 := hStripLe 0 1 loY (Or.inr one_ne_zero)
    have s4 := hStripLe 0 1 hiY (Or.inr one_ne_zero)
    omega
  have hCellLe : U_cell.card ≤ 11 * ((4 * R * D₀ + 1) * (n / m + 1)) := by
    dsimp only [U_cell]
    have s1 := hStripLe 1 0 0 (Or.inl one_ne_zero)
    have s2 := hStripLe 1 0 (n : ℤ) (Or.inl one_ne_zero)
    have s3 := hStripLe 0 1 0 (Or.inr one_ne_zero)
    have s4 := hStripLe 0 1 (n : ℤ) (Or.inr one_ne_zero)
    have s5 := hStripLe 1 0 xLoC (Or.inl one_ne_zero)
    have s6 := hStripLe 1 0 xHiC (Or.inl one_ne_zero)
    have s7 := hStripLe 0 1 yLoC (Or.inr one_ne_zero)
    have s8 := hStripLe 0 1 yHiC (Or.inr one_ne_zero)
    have s9 := hStripLe 0 1 yP1Cut (Or.inr one_ne_zero)
    have s10 := hStripLe 0 1 yP1Lo (Or.inr one_ne_zero)
    have s11 := hStripLe 0 1 yP1Hi (Or.inr one_ne_zero)
    have u1 := Finset.card_union_le (strip 1 0 0) (strip 1 0 (n : ℤ))
    have u2 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ)) (strip 0 1 0)
    have u3 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0) (strip 0 1 (n : ℤ))
    have u4 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ)) (strip 1 0 xLoC)
    have u5 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC) (strip 1 0 xHiC)
    have u6 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC) (strip 0 1 yLoC)
    have u7 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC) (strip 0 1 yHiC)
    have u8 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC) (strip 0 1 yP1Cut)
    have u9 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut) (strip 0 1 yP1Lo)
    have u10 := Finset.card_union_le (strip 1 0 0 ∪ strip 1 0 (n : ℤ) ∪ strip 0 1 0 ∪ strip 0 1 (n : ℤ) ∪ strip 1 0 xLoC ∪ strip 1 0 xHiC ∪ strip 0 1 yLoC ∪ strip 0 1 yHiC ∪ strip 0 1 yP1Cut ∪ strip 0 1 yP1Lo) (strip 0 1 yP1Hi)
    omega
  have hAll : U_all.card ≤ U_sq.card + U_cell.card + U_dirLo.card + U_dirHi.card := by
    dsimp only [U_all]
    have u1 := Finset.card_union_le U_sq U_cell
    have u2 := Finset.card_union_le (U_sq ∪ U_cell) U_dirLo
    have u3 := Finset.card_union_le (U_sq ∪ U_cell ∪ U_dirLo) U_dirHi
    omega
  refine le_trans (Finset.card_le_card hSub) ?_
  have hMul : (16 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * (n / m + 1) =
      16 * ((4 * R * D₀ + 1) * (n / m + 1)) +
      Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) +
      Fintype.card (PaperBand1DirIdx R0) * ((4 * R * D₀ + 1) * (n / m + 1)) := by dsimp only [R]; ring
  omega

/-- **EXACT INITIAL BOUND FOR `egloRHat(0) - egloTRHat(0)` (`egloRHat_sub_egloTRHat_init_le`)**:
    Combines `complete_block_char_sum_zero`, `band3CollinearPairs_shift_diff_le`,
    `card_blockBoundaryPts_microSubCellPts_le`, `microSubCell_char_re_im_le`, and
    `band3CollinearPairs_box_univ_le` to prove:
    ```
      ∑_{σ₁, σ₂, σ₃} |egloRHat(0) - egloTRHat(0)|
        ≤ C_init(R0, D₀) * (n / RB2 + 1 / (n / m + 1)) * egloRScale n m!
    ``` -/
theorem egloRHat_sub_egloTRHat_init_le {n R0 M_dir RB2 D₀ m : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hD₀ : 0 < D₀) (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let hn : 0 < n := by omega
    let st0 := initFullState n (PaperBand1LineIdx n R0)
    let C_col : ℝ := ((16 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) : ℕ)
    let C_blk : ℝ := ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) : ℕ) : ℝ)
    (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
       egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm|) ≤
      2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m +
      (C_col + C_blk * (3 : ℝ)) * ((n / m + 1 : ℕ) : ℝ) *
        (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
      2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
  intro hn st0 C_col C_blk
  have hn2 : 2 ≤ n := by omega
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hNonTriv : ¬ ((D₀ : ℤ) ∣ (a.1.1 : ℤ) ∧ (D₀ : ℤ) ∣ (a.1.2 : ℤ)) := nonTrivCharIdx_not_dvd a
  have hQSl0 : ∀ c : PaperRefinedCell R0,
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := fun c => by
    unfold concreteQSlHatGen concreteAlphaTotGen; simp
  have hSetInit : ∀ (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0),
      stateLabeledOpenSet st0 A σ = if σ = (fun _ => false) then A else ∅ := fun A σ => by
    by_cases hAll : σ = (fun _ => false)
    · subst hAll; rw [if_pos rfl]
      ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => h.1.2, fun hu => ⟨⟨Finset.mem_univ u, hu⟩, funext fun d => rfl⟩⟩
    · rw [if_neg hAll]; rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      apply hAll; rw [← (Finset.mem_filter.mp hu).2]; funext d; rfl
  -- All terms with `(σ₁, σ₂, σ₃) ≠ (0, 0, 0)` vanish identically!
  have hOnlyZero :
      (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
        |egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm|) =
      |egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm -
       egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm| := by
    have hZeroOut : ∀ σ₁ σ₂ σ₃, ¬ (σ₁ = (fun _ => false) ∧ σ₂ = (fun _ => false) ∧ σ₃ = (fun _ => false)) →
        |egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm -
         egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm| = 0 := by
      intro σ₁ σ₂ σ₃ hNe
      have hRH0 : egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm = 0 := by
        unfold egloRHat; rw [hSetInit, hSetInit, hSetInit]
        by_cases h1 : σ₁ = (fun _ => false) <;> by_cases h2 : σ₂ = (fun _ => false) <;> by_cases h3 : σ₃ = (fun _ => false)
        · exact absurd ⟨h1, h2, h3⟩ hNe
        · simp only [h3, ↓reduceIte, Finset.sum_empty]
        · simp only [h2, ↓reduceIte, band3CollinearPairs, Finset.product_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
        · simp only [h3, ↓reduceIte, Finset.sum_empty]
        · simp only [h1, ↓reduceIte, band3CollinearPairs, Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
        · simp only [h3, ↓reduceIte, Finset.sum_empty]
        · simp only [h1, ↓reduceIte, band3CollinearPairs, Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
        · simp only [h3, ↓reduceIte, Finset.sum_empty]
      have hTR0 : egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ σ₁ σ₂ σ₃ a isIm = 0 := by
        unfold egloTRHat egloQHat
        simp_rw [hQSl0, mul_one, band1SigProbStep, band1SigProbStepGen_zero, hSetInit]
        by_cases h1 : σ₁ = (fun _ => false) <;> by_cases h2 : σ₂ = (fun _ => false) <;> by_cases h3 : σ₃ = (fun _ => false)
        · exact absurd ⟨h1, h2, h3⟩ hNe
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
        · simp only [h1, h2, h3, ↓reduceIte, Finset.sum_empty, mul_zero, zero_mul, add_zero, zero_add]
      rw [hRH0, hTR0, sub_self, abs_zero]
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · rw [Finset.sum_eq_single (fun _ => false)]
        · intro σ₃ _ h3; exact hZeroOut (fun _ => false) (fun _ => false) σ₃ (fun h => h3 h.2.2)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro σ₂ _ h2; exact Finset.sum_eq_zero fun σ₃ _ => hZeroOut (fun _ => false) σ₂ σ₃ (fun h => h2 h.2.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ₁ _ h1
      exact Finset.sum_eq_zero fun σ₂ _ => Finset.sum_eq_zero fun σ₃ _ => hZeroOut σ₁ σ₂ σ₃ (fun h => h1 h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hOnlyZero]
  -- Helper: uniform `N_0(v; C₁, C₂)` upper bound `≤ 8 n² (1 + ln n) + 4 (n / RB2)²`!
  have hPairAllLe : ∀ v : Fin n × Fin n,
      (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
        8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := fun v => by
    have hMono : band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) ≤
        band3CollinearPairs RB2 v (Finset.univ.filter fun p : Fin n × Fin n =>
          0 ≤ p.1.1 ∧ p.1.1 < 0 + n ∧ 0 ≤ p.2.1 ∧ p.2.1 < 0 + n) Finset.univ := by
      unfold band3CollinearPairs
      refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product ?_ (Finset.subset_univ _)))
      intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, Nat.zero_le _, by simpa using p.1.2, Nat.zero_le _, by simpa using p.2.2⟩
    have hBox := band3CollinearPairs_box_univ_le hn2 hRB2 hn 0 0 v
    have hR : (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
        8 * (n : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 :=
      le_trans (by exact_mod_cast hMono) hBox
    linarith [show 8 * (n : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) = 8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) by ring]
  -- Helper: `|egloQHat 0 B| ≤ C_blk * 3 * (n / m + 1)`!
  have hQHat0Le : ∀ B : MicroSubCell R0 m,
      |egloQHat hn R0 M_dir hm D₀ st0 B (fun _ => false) a isIm| ≤
        C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ) := fun B => by
    unfold egloQHat
    rw [hSetInit, if_pos rfl]
    have hReIm := microSubCell_char_re_im_le hn R0 hM hm B hD₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) hNonTriv
    have hVal : |∑ u ∈ microSubCellPts hn R0 M_dir hm B, egloCharWeight D₀ a isIm u| ≤
        ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
          ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) := by
      unfold egloCharWeight
      cases isIm
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hReIm.1
      · simpa only [↓reduceIte] using hReIm.2
    have hDivLe : ((n / m + 1) / D₀ + 2 : ℕ) ≤ 3 * (n / m + 1) := by
      have h1 : (n / m + 1) / D₀ ≤ n / m + 1 := Nat.div_le_self _ _
      have h2 : 1 ≤ n / m + 1 := Nat.succ_pos _
      omega
    have hNatLe : D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
          ((n / m + 1) / D₀ + 2)) ≤
        D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * (3 * (n / m + 1)) := by
      rw [Nat.mul_assoc (D₀ ^ 2)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDivLe)
    refine le_trans hVal ?_
    have hR : ((D₀ ^ 2 * ((57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) *
          ((n / m + 1) / D₀ + 2)) : ℕ) : ℝ) ≤
        ((D₀ ^ 2 * (57 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)) * (3 * (n / m + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hNatLe
    refine le_trans hR ?_
    dsimp only [C_blk]; push_cast; linarith
  -- Part A: Bound `|egloRHat(0; 0,0,0)|` via `S_int ⊔ S_bdy` + `complete_block_char_sum_zero` + `band3CollinearPairs_shift_diff_le`!
  have hRHatBound :
      |egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm| ≤
        2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m +
        C_col * ((n / m + 1 : ℕ) : ℝ) *
          (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
    unfold egloRHat
    rw [hSetInit, hSetInit, hSetInit]
    simp only [↓reduceIte]
    let S := microSubCellPts hn R0 M_dir hm B₃
    let S_int := S.filter (isBlockInterior D₀ S)
    let S_bdy := blockBoundaryPts D₀ S
    have hDisj : Disjoint S_int S_bdy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hPart : S_int ∪ S_bdy = S := by
      ext u; simp only [S_int, S_bdy, blockBoundaryPts, Finset.mem_union, Finset.mem_filter]
      tauto
    let N0 : Fin n × Fin n → ℝ := fun v =>
      (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    have hSplit : (∑ v ∈ S, egloCharWeight D₀ a isIm v * N0 v) =
        (∑ v ∈ S_int, egloCharWeight D₀ a isIm v * N0 v) + ∑ v ∈ S_bdy, egloCharWeight D₀ a isIm v * N0 v := by
      conv_lhs => rw [← hPart]
      exact Finset.sum_union hDisj
    change |∑ v ∈ S, egloCharWeight D₀ a isIm v * N0 v| ≤ _
    rw [hSplit]
    -- Anchor each interior point `v` to its block corner `anc(v) = (v.1 / D₀ * D₀, v.2 / D₀ * D₀)`!
    let anc : Fin n × Fin n → Fin n × Fin n := fun v =>
      (⟨(v.1.1 / D₀) * D₀, lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_div_le v.1.1 D₀) v.1.2⟩,
       ⟨(v.2.1 / D₀) * D₀, lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_div_le v.2.1 D₀) v.2.2⟩)
    have hIntAncZero : (∑ v ∈ S_int, egloCharWeight D₀ a isIm v * N0 (anc v)) = 0 := by
      let blocks := S_int.image fun u => (u.1.1 / D₀, u.2.1 / D₀)
      have hFib := Finset.sum_fiberwise_of_maps_to (s := S_int) (t := blocks)
        (g := fun u => (u.1.1 / D₀, u.2.1 / D₀))
        (f := fun v => egloCharWeight D₀ a isIm v * N0 (anc v))
        (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      rw [← hFib]
      refine Finset.sum_eq_zero fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, rfl⟩
      set bx := u₀.1.1 / D₀; set by_ := u₀.2.1 / D₀
      have hInt0 : isBlockInterior D₀ S u₀ := (Finset.mem_filter.mp hu₀).2
      have hConstAnc : ∀ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
          anc v = anc u₀ := fun v hv => by
        have hEq := (Finset.mem_filter.mp hv).2
        have h1 : v.1.1 / D₀ = bx := congrArg Prod.fst hEq
        have h2 : v.2.1 / D₀ = by_ := congrArg Prod.snd hEq
        exact Prod.ext (Fin.ext (by dsimp only [anc]; rw [h1])) (Fin.ext (by dsimp only [anc]; rw [h2]))
      have hFactor : (∑ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
            egloCharWeight D₀ a isIm v * N0 (anc v)) =
          N0 (anc u₀) * ∑ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
            egloCharWeight D₀ a isIm v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => by rw [hConstAnc v hv, mul_comm]
      rw [hFactor]
      have hCharZero : (∑ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
            egloCharWeight D₀ a isIm v) = 0 := by
        have hSumC : (∑ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
              addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ v)) = 0 := by
          have hEqSum : (∑ v ∈ S_int.filter (fun u => (u.1.1 / D₀, u.2.1 / D₀) = (bx, by_)),
                addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ v)) =
              ∑ dx ∈ Finset.range D₀, ∑ dy ∈ Finset.range D₀,
                addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((bx * D₀ : ℤ) + (dx : ℤ), (by_ * D₀ : ℤ) + (dy : ℤ)) := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun u _ => (u.1.1 % D₀, u.2.1 % D₀)) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD₀), Finset.mem_range.mpr (Nat.mod_lt _ hD₀)⟩
            · intro u₁ hu₁ u₂ hu₂ hMod
              have hB1 := (Finset.mem_filter.mp hu₁).2; have hB2 := (Finset.mem_filter.mp hu₂).2
              have hDiv1 : u₁.1.1 / D₀ = u₂.1.1 / D₀ := (congrArg Prod.fst hB1).trans (congrArg Prod.fst hB2).symm
              have hDiv2 : u₁.2.1 / D₀ = u₂.2.1 / D₀ := (congrArg Prod.snd hB1).trans (congrArg Prod.snd hB2).symm
              have hMod1 : u₁.1.1 % D₀ = u₂.1.1 % D₀ := congrArg Prod.fst hMod
              have hMod2 : u₁.2.1 % D₀ = u₂.2.1 % D₀ := congrArg Prod.snd hMod
              have hX : u₁.1.1 = u₂.1.1 := by
                have hA := Nat.div_add_mod u₁.1.1 D₀; have hB := Nat.div_add_mod u₂.1.1 D₀; rw [hDiv1, hMod1] at hA; omega
              have hY : u₁.2.1 = u₂.2.1 := by
                have hA := Nat.div_add_mod u₁.2.1 D₀; have hB := Nat.div_add_mod u₂.2.1 D₀; rw [hDiv2, hMod2] at hA; omega
              exact Prod.ext (Fin.ext hX) (Fin.ext hY)
            · intro ⟨dx, dy⟩ hd
              have hdx : dx < D₀ := Finset.mem_range.mp (Finset.mem_product.mp hd).1
              have hdy : dy < D₀ := Finset.mem_range.mp (Finset.mem_product.mp hd).2
              rcases hInt0.2.2 dx hdx dy hdy with ⟨h1, h2, hMemS⟩
              let pt : Fin n × Fin n := (⟨bx * D₀ + dx, h1⟩, ⟨by_ * D₀ + dy, h2⟩)
              have hDivX : (bx * D₀ + dx) / D₀ = bx := by rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt hdx, Nat.add_zero]
              have hDivY : (by_ * D₀ + dy) / D₀ = by_ := by rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt hdy, Nat.add_zero]
              have hModX : (bx * D₀ + dx) % D₀ = dx := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx]
              have hModY : (by_ * D₀ + dy) % D₀ = dy := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdy]
              refine ⟨pt, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hMemS, ?_⟩, Prod.ext hDivX hDivY⟩, Prod.ext hModX hModY⟩
              unfold isBlockInterior; dsimp only [pt]; rw [hDivX, hDivY]; exact hInt0
            · intro u hu
              have hBu := (Finset.mem_filter.mp hu).2
              have hDx : u.1.1 / D₀ = bx := congrArg Prod.fst hBu
              have hDy : u.2.1 / D₀ = by_ := congrArg Prod.snd hBu
              have hEq1 : (u.1.1 : ℤ) = (bx : ℤ) * (D₀ : ℤ) + ((u.1.1 % D₀ : ℕ) : ℤ) := by
                have h1 : bx * D₀ + u.1.1 % D₀ = u.1.1 := by rw [← hDx, Nat.mul_comm]; exact Nat.div_add_mod u.1.1 D₀
                conv_lhs => rw [← h1]
                rw [Nat.cast_add, Nat.cast_mul]
              have hEq2 : (u.2.1 : ℤ) = (by_ : ℤ) * (D₀ : ℤ) + ((u.2.1 % D₀ : ℕ) : ℤ) := by
                have h2 : by_ * D₀ + u.2.1 % D₀ = u.2.1 := by rw [← hDy, Nat.mul_comm]; exact Nat.div_add_mod u.2.1 D₀
                conv_lhs => rw [← h2]
                rw [Nat.cast_add, Nat.cast_mul]
              unfold Process.toZ; dsimp only; rw [hEq1, hEq2]
          rw [hEqSum]
          exact complete_block_char_sum_zero hD₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((bx * D₀ : ℤ), (by_ * D₀ : ℤ)) hNonTriv
        unfold egloCharWeight
        cases isIm
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← Complex.re_sum, hSumC, Complex.zero_re]
        · simp only [↓reduceIte]; rw [← Complex.im_sum, hSumC, Complex.zero_im]
      rw [hCharZero, mul_zero]
    have hIntBound : |∑ v ∈ S_int, egloCharWeight D₀ a isIm v * N0 v| ≤
        2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m := by
      have hSub : (∑ v ∈ S_int, egloCharWeight D₀ a isIm v * N0 v) =
          ∑ v ∈ S_int, egloCharWeight D₀ a isIm v * (N0 v - N0 (anc v)) := by
        rw [← sub_zero (∑ v ∈ S_int, egloCharWeight D₀ a isIm v * N0 v), ← hIntAncZero, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hSub]
      have hCardInt : (S_int.card : ℝ) ≤ egloScaleB n m := by
        have h1 : S_int.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : S.card ≤ (n / m + 1) ^ 2 := microSubCellPts_card_le hn R0 M_dir hm B₃
        unfold egloScaleB; exact_mod_cast le_trans h1 h2
      have hDiffLe : ∀ v ∈ S_int, |N0 v - N0 (anc v)| ≤
          2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) := fun v _ => by
        have hdx : (((anc v).1.1 : ℤ) - (v.1.1 : ℤ)).natAbs ≤ D₀ := by
          dsimp only [anc]
          have h1 : (v.1.1 / D₀) * D₀ ≤ v.1.1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le v.1.1 D₀
          have h2 : v.1.1 < (v.1.1 / D₀) * D₀ + D₀ := by
            have := Nat.lt_mul_div_succ v.1.1 hD₀; rw [Nat.mul_comm]; linarith
          omega
        have hdy : (((anc v).2.1 : ℤ) - (v.2.1 : ℤ)).natAbs ≤ D₀ := by
          dsimp only [anc]
          have h1 : (v.2.1 / D₀) * D₀ ≤ v.2.1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le v.2.1 D₀
          have h2 : v.2.1 < (v.2.1 / D₀) * D₀ + D₀ := by
            have := Nat.lt_mul_div_succ v.2.1 hD₀; rw [Nat.mul_comm]; linarith
          omega
        refine le_trans (band3CollinearPairs_shift_diff_le hn hM hRB2 c₁ c₂ hdx hdy) ?_
        have hNat : 2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) ≤
            2 * ((16 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1)) * n * (2 * (n / RB2) + 1) := by
          have h12 : 12 + 2 * Fintype.card (PaperBand1DirIdx R0) ≤ 16 + 2 * Fintype.card (PaperBand1DirIdx R0) := by omega
          have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (4 * max 1 R0 * D₀ + 1) h12)
          have h2 : 2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) =
              2 * ((12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1)) := by ring
          rw [h2]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have hR : ((2 * (12 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1) * n * (2 * (n / RB2) + 1) : ℕ) : ℝ) ≤
            ((2 * ((16 + 2 * Fintype.card (PaperBand1DirIdx R0)) * (4 * max 1 R0 * D₀ + 1)) * n * (2 * (n / RB2) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hNat
        refine le_trans hR ?_
        dsimp only [C_col]; push_cast; linarith
      calc |∑ v ∈ S_int, _|
          ≤ ∑ v ∈ S_int, |egloCharWeight D₀ a isIm v * (N0 v - N0 (anc v))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ S_int, (2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (egloCharWeight_abs_le_one D₀ a isIm v) (abs_nonneg _))
              (by rw [one_mul]; exact hDiffLe v hv)
        _ = (S_int.card : ℝ) * (2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ egloScaleB n m * (2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hCardInt (by positivity)
        _ = 2 * C_col * (n : ℝ) * ((2 * (n / RB2) + 1 : ℕ) : ℝ) * egloScaleB n m := by ring
    have hBdyBound : |∑ v ∈ S_bdy, egloCharWeight D₀ a isIm v * N0 v| ≤
        C_col * ((n / m + 1 : ℕ) : ℝ) *
          (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
      have hCardBdy : (S_bdy.card : ℝ) ≤ C_col * ((n / m + 1 : ℕ) : ℝ) := by
        dsimp only [C_col, S_bdy, S]
        exact_mod_cast card_blockBoundaryPts_microSubCellPts_le hn hM hm hD₀ B₃
      calc |∑ v ∈ S_bdy, _|
          ≤ ∑ v ∈ S_bdy, |egloCharWeight D₀ a isIm v * N0 v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ S_bdy, (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hN0 : 0 ≤ N0 v := Nat.cast_nonneg _
            rw [abs_mul, abs_of_nonneg hN0]
            exact le_trans (mul_le_mul_of_nonneg_right (egloCharWeight_abs_le_one D₀ a isIm v) hN0)
              (by rw [one_mul]; exact hPairAllLe v)
        _ = (S_bdy.card : ℝ) * (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C_col * ((n / m + 1 : ℕ) : ℝ) *
              (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hCardBdy (by positivity)
    exact le_trans (abs_add_le _ _) (add_le_add hIntBound hBdyBound)
  -- Part B: Bound `|egloTRHat(0; 0,0,0)|` via `hQHat0Le` + `hPairAllLe` + `sum_egloT1_le_box_bound`!
  have hTRHatBound :
      |egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm| ≤
        C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ) *
          (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
        2 * (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
    unfold egloTRHat
    simp_rw [hQSl0, mul_one, band1SigProbStep, band1SigProbStepGen_zero]
    simp only [↓reduceIte, mul_one]
    have hT3Le : 0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ ∧
        egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤
          8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
      unfold egloT3; dsimp only
      split_ifs with h0
      · exact ⟨le_rfl, by positivity⟩
      · have hPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
        refine ⟨div_nonneg (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) hPos.le, ?_⟩
        rw [div_le_iff₀ hPos]
        unfold egloBTrip
        calc ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, _
            ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm B₃,
                (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun v _ => hPairAllLe v
          _ = (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) * _ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hT1HatLe : ∀ ij : Fin m × Fin m,
        |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| ≤
          8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := fun ij => by
      have hResLe : |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃| ≤
          egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ := by
        unfold egloT1Hat egloT1; dsimp only
        split_ifs
        · simp
        · rw [abs_div, abs_of_nonneg (a := ((microSubCellPts hn R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) (Nat.cast_nonneg _)]
          refine div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun v _ => abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ true)) (Nat.cast_nonneg _)
      have hS1 := sum_egloT1_le_box_bound hn2 R0 M_dir RB2 hRB2 hm {c₂} ⟨c₁, ij.1, ij.2⟩ B₃
      simp only [Finset.sum_singleton] at hS1
      exact le_trans hResLe hS1
    have hT2HatLe : ∀ ij : Fin m × Fin m,
        |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| ≤
          8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := fun ij => by
      have hResLe : |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃| ≤
          egloT1 hn R0 M_dir RB2 hm ⟨c₂, ij.1, ij.2⟩ c₁ B₃ := by
        unfold egloT2Hat egloT1; dsimp only
        split_ifs
        · simp
        · rw [abs_div, abs_of_nonneg (a := ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) (Nat.cast_nonneg _)]
          refine div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun v _ => by
              rw [band3CollinearPairs_symm RB2 v]
              exact abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)) (Nat.cast_nonneg _)
      have hS1 := sum_egloT1_le_box_bound hn2 R0 M_dir RB2 hRB2 hm {c₁} ⟨c₂, ij.1, ij.2⟩ B₃
      simp only [Finset.sum_singleton] at hS1
      exact le_trans hResLe hS1
    have hTerm1 : |egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st0 B₃ (fun _ => false) a isIm| ≤
        C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ) *
          (8 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hT3Le.1, mul_comm]
      exact mul_le_mul (hQHat0Le B₃) hT3Le.2 hT3Le.1 (by positivity)
    have hTerm2 : |∑ ij : Fin m × Fin m,
          egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
            egloQHat hn R0 M_dir hm D₀ st0 ⟨c₂, ij.1, ij.2⟩ (fun _ => false) a isIm| ≤
        (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
      calc |∑ ij : Fin m × Fin m, _|
          ≤ ∑ ij : Fin m × Fin m, |egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
              egloQHat hn R0 M_dir hm D₀ st0 ⟨c₂, ij.1, ij.2⟩ (fun _ => false) a isIm| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij : Fin m × Fin m, ((C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
              (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hQHat0Le ⟨c₂, ij.1, ij.2⟩) (hT2HatLe ij) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
              (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hTerm3 : |∑ ij : Fin m × Fin m,
          egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloQHat hn R0 M_dir hm D₀ st0 ⟨c₁, ij.1, ij.2⟩ (fun _ => false) a isIm| ≤
        (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
          (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
      calc |∑ ij : Fin m × Fin m, _|
          ≤ ∑ ij : Fin m × Fin m, |egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              egloQHat hn R0 M_dir hm D₀ st0 ⟨c₁, ij.1, ij.2⟩ (fun _ => false) a isIm| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij : Fin m × Fin m, ((C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
              (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hQHat0Le ⟨c₁, ij.1, ij.2⟩) (hT1HatLe ij) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) ^ 2 * (C_blk * (3 : ℝ) * ((n / m + 1 : ℕ) : ℝ)) *
              (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have t1 := abs_add_le
      (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st0 B₃ (fun _ => false) a isIm +
       ∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
         egloQHat hn R0 M_dir hm D₀ st0 ⟨c₂, ij.1, ij.2⟩ (fun _ => false) a isIm)
      (∑ ij : Fin m × Fin m, egloT1Hat hn R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
         egloQHat hn R0 M_dir hm D₀ st0 ⟨c₁, ij.1, ij.2⟩ (fun _ => false) a isIm)
    have t2 := abs_add_le
      (egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * egloQHat hn R0 M_dir hm D₀ st0 B₃ (fun _ => false) a isIm)
      (∑ ij : Fin m × Fin m, egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
         egloQHat hn R0 M_dir hm D₀ st0 ⟨c₂, ij.1, ij.2⟩ (fun _ => false) a isIm)
    linarith
  have hSub := abs_sub
    (egloRHat hn R0 M_dir RB2 D₀ hm st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm)
    (egloTRHat hn R0 M_dir RB2 D₀ hm C0 uMax eta1 0 st0 c₁ c₂ B₃ (fun _ => false) (fun _ => false) (fun _ => false) a isIm)
  linarith

end NoThreeInLine.Closure
