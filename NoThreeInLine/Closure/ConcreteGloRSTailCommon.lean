import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloSHatStepDrifts
import NoThreeInLine.Closure.ConcreteGloBaseTails

/-!
# Concrete `I_glo` Triple-Residual Tail Common Helpers (`ConcreteGloRSTailCommon`)

Provides the deterministic geometric, micro-cell, `E_stk` depth-1, live-window hazard, and
conditional bad-step union-bound bridges consumed by `ConcreteGloRSTail.lean` to discharge all
7 sub-tails of `ruleGloEgloRSWithOsc` directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Geometric, Micro-Cell & Refined-Cell Area Accuracy Helpers -/

lemma paperRefinedCellOfPt_mem_finset {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) (p : Fin n × Fin n) :
    paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEq := paperRefinedCellOfReal_eq_ofPt hn R0 M_dir p
  rw [← hEq]
  exact paperRefinedCellOfReal_mem_finset R0 M_dir
    (div_nonneg (Nat.cast_nonneg _) hnPos.le) ((div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.1.2))
    (div_nonneg (Nat.cast_nonneg _) hnPos.le) ((div_lt_one hnPos).mpr (Nat.cast_lt.mpr p.2.2))

lemma egloT1_eq_egloT2_swap {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (B₁ : MicroSubCell R0 m) (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloT1 hn R0 M_dir RB2 hm B₁ c₂ B₃ = egloT2 hn R0 M_dir RB2 hm c₂ B₁ B₃ := by
  unfold egloT1 egloT2; dsimp only; split_ifs
  · rfl
  · congr 1; exact Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_symm]

lemma egloBTrip_symm {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ = egloBTrip hn R0 M_dir RB2 hm c₂ c₁ B₃ := by
  unfold egloBTrip
  exact Finset.sum_congr rfl fun v _ => by rw [band3CollinearPairs_symm]

lemma microSubCellPts_card_le_scaleB {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    ((microSubCellPts hn R0 M_dir hm B).card : ℝ) ≤ egloScaleB n m := by
  have hSub : microSubCellPts hn R0 M_dir hm B ⊆ microSquarePts hn hm B.ix B.iy := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (mem_microSubCellPts_iff hn R0 M_dir hm B u).mp hu |>.2⟩
  have hCard : (microSubCellPts hn R0 M_dir hm B).card ≤ (n / m + 1) ^ 2 :=
    le_trans (Finset.card_le_card hSub) (microSquarePts_card_bounds hn hm B.ix B.iy).2
  unfold egloScaleB; exact_mod_cast hCard

lemma egloBTrip_le_24_egloRScale {n R0 RB2 m : ℕ} (M_dir : ℕ) (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 24 * egloRScale n m := by
  have hn : 0 < n := by omega
  have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  have hT3 := (egloT3_bounds (M_dir := M_dir) (by omega : 2 ≤ n) hRB2 hm c₁ c₂ B₃).2
  have hCard := microSubCellPts_card_le_scaleB hn R0 M_dir hm B₃
  rw [← egloT3_mul_card_eq_egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃]
  have hT3' : egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    have hn2NN : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  calc egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ * ((microSubCellPts hn R0 M_dir hm B₃).card : ℝ)
      ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * egloScaleB n m :=
        mul_le_mul hT3' hCard (Nat.cast_nonneg _) (by positivity)
    _ = 24 * egloRScale n m := by unfold egloRScale; ring

lemma egloBTrip_le_64_egloRScale {n R0 RB2 m : ℕ} (M_dir : ℕ) (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    egloBTrip (by omega : 0 < n) R0 M_dir RB2 hm c₁ c₂ B₃ ≤ 64 * egloRScale n m := by
  have h24 := egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃
  have hPos := (egloRScale_pos (by omega : 2 ≤ n) m).le
  linarith

lemma paperRefinedCellPts_card_le_half_sq {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir : ℕ)
    (c : PaperRefinedCell R0) :
    ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2) := by
  have hn : 0 < n := by omega
  have h400 : 0 < (400 : ℕ) := by decide
  have hSub : paperRefinedCellPts hn R0 M_dir c ⊆ microSquarePts hn h400 c.coarseCell.1 c.coarseCell.2 := by
    intro u hu
    have hEq : paperRefinedCellOfPt hn R0 M_dir u = c := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    exact congrArg PaperRefinedCell.coarseCell hEq
  have hCard : (paperRefinedCellPts hn R0 M_dir c).card ≤ (n / 400 + 1) ^ 2 :=
    le_trans (Finset.card_le_card hSub) (microSquarePts_card_bounds hn h400 c.coarseCell.1 c.coarseCell.2).2
  have hNat : 2 * (n / 400 + 1) ^ 2 ≤ n ^ 2 := by
    by_cases h400n : n < 400
    · have hDiv : n / 400 = 0 := Nat.div_eq_of_lt h400n
      rw [hDiv]; nlinarith
    · have hLe : 2 * (n / 400 + 1) ≤ n := by omega
      have hSq : 4 * (n / 400 + 1) ^ 2 ≤ n ^ 2 := by
        simpa [mul_pow] using Nat.pow_le_pow_left hLe 2
      omega
  have hNatC : 2 * (paperRefinedCellPts hn R0 M_dir c).card ≤ n ^ 2 := by nlinarith
  have hR : (2 : ℝ) * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hNatC
  linarith

lemma egloScaleB_sum_egloT1_le {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hScaleRatio : egloScaleB n m ≤ 2 * (((n / m) ^ 2 : ℕ) : ℝ))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)
    egloScaleB n m * (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) ≤
      2 * egloBTrip hn R0 M_dir RB2 hm c₁ c₂ B₃ +
      egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
        (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
  intro hn K_bdy
  have hSwap : (∑ ij : Fin m × Fin m, egloT1 hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) =
      ∑ ij : Fin m × Fin m, egloT2 hn R0 M_dir RB2 hm c₂ ⟨c₁, ij.1, ij.2⟩ B₃ :=
    Finset.sum_congr rfl fun ij _ => egloT1_eq_egloT2_swap hn R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃
  rw [hSwap, egloBTrip_symm hn R0 M_dir RB2 hm c₁ c₂ B₃]
  exact egloScaleB_sum_egloT2_le hn2 hM hRB2 hm hScaleRatio c₂ c₁ B₃

/-- Exact `O(1 / n)` cell-area accuracy on ALL nonempty refined cells `c ∈ paperRefinedCellFinset`:
    eliminates polylogarithmic `(ln n)^4` amplification in `hPickMatch`! -/
theorem exists_N_areaAcc_inv_n {R0 M_dir : ℕ} (hM : 0 < M_dir) :
    ∃ C_area : ℝ, 0 < C_area ∧ ∃ N_area : ℕ, 3 ≤ N_area ∧ ∀ n ≥ N_area, ∀ (hn : 0 < n),
      C_area / (n : ℝ) ≤ 1 / 4 ∧
      ∀ c ∈ paperRefinedCellFinset R0 M_dir,
        (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 →
        0 < polyArea R0 M_dir c ∧
        |polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - 1| ≤
          C_area / (n : ℝ) := by
  let S_pos := (paperRefinedCellFinset R0 M_dir).filter fun c => 0 < polyArea R0 M_dir c
  by_cases hNE : S_pos.Nonempty
  · let a_min : ℝ := S_pos.inf' hNE (polyArea R0 M_dir)
    have haMinPos : 0 < a_min :=
      (Finset.lt_inf'_iff hNE).mpr fun c hc => (Finset.mem_filter.mp hc).2
    let C_b : ℝ := 10 * (3 + (Fintype.card (PaperBand1DirIdx R0) : ℝ))
    have hCbPos : 0 < C_b := by dsimp only [C_b]; positivity
    let C_area : ℝ := 2 * C_b / a_min
    have hCareaPos : 0 < C_area := by dsimp only [C_area]; positivity
    let N_area : ℕ := max 3 (Nat.ceil (4 * C_area) + 1)
    refine ⟨C_area, hCareaPos, N_area, le_max_left _ _, fun n hnGe hn => ?_⟩
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h4C : 4 * C_area ≤ (n : ℝ) := by
      have h1 : Nat.ceil (4 * C_area) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnGe)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hDiv4 : C_area / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hnPos]; linarith
    refine ⟨hDiv4, fun c hcMem hcNE => ?_⟩
    have hcPos : 0 < polyArea R0 M_dir c :=
      paperRefinedCellPts_nonempty_imp_polyArea_pos hn R0 M_dir c hcNE
    refine ⟨hcPos, ?_⟩
    have haLe : a_min ≤ polyArea R0 M_dir c :=
      Finset.inf'_le (polyArea R0 M_dir) (Finset.mem_filter.mpr ⟨hcMem, hcPos⟩)
    have hDiff : |((paperRefinedCellPts hn R0 M_dir c).card : ℝ) -
        polyArea R0 M_dir c * ((n : ℝ) ^ 2)| ≤ C_b * (n : ℝ) := by
      simpa only [C_b] using paperRefinedCellPts_card_sub_polyArea_mul_sq_le hn hM c
    have hHalf : (1 / 2 : ℝ) * (polyArea R0 M_dir c * ((n : ℝ) ^ 2)) ≤
        ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      have hCbLe : C_b * (n : ℝ) ≤ (1 / 2 : ℝ) * (a_min * ((n : ℝ) ^ 2)) := by
        have h1 : 2 * C_b ≤ a_min * (n : ℝ) := by
          have : 2 * C_b / a_min ≤ (n : ℝ) := by dsimp only [C_area] at h4C; linarith
          linarith [(div_le_iff₀ haMinPos).mp this]
        nlinarith
      have hAreaLe : a_min * ((n : ℝ) ^ 2) ≤ polyArea R0 M_dir c * ((n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right haLe (sq_nonneg _)
      have hLo := (abs_le.mp hDiff).1
      linarith
    have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcNE)
    have hEq : polyArea R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - 1 =
        (polyArea R0 M_dir c * ((n : ℝ) ^ 2) - ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) /
          ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      field_simp [hCardPos.ne']
    rw [hEq, abs_div, abs_of_pos hCardPos, abs_sub_comm]
    calc |((paperRefinedCellPts hn R0 M_dir c).card : ℝ) - polyArea R0 M_dir c * ((n : ℝ) ^ 2)| /
            ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)
        ≤ (C_b * (n : ℝ)) / ((1 / 2 : ℝ) * (polyArea R0 M_dir c * ((n : ℝ) ^ 2))) :=
          div_le_div₀ (by positivity) hDiff (by positivity) hHalf
      _ = (2 * C_b / polyArea R0 M_dir c) / (n : ℝ) := by field_simp [hnPos.ne', hcPos.ne']
      _ ≤ (2 * C_b / a_min) / (n : ℝ) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) haMinPos haLe) hnPos.le
  · refine ⟨1, zero_lt_one, 4, by decide, fun n hnGe hn => ⟨?_, fun c hcMem hcNE => ?_⟩⟩
    · have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnGe
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith
    · exfalso
      have hcPos := paperRefinedCellPts_nonempty_imp_polyArea_pos hn R0 M_dir c hcNE
      exact hNE ⟨c, Finset.mem_filter.mpr ⟨hcMem, hcPos⟩⟩

/-! ### 2. Sliver-Safe Open, Weight, `WhRho` & Creation Bounds from `¬ ruleGloEgloQ / QHat / R / RHat` -/

lemma liveMicroCellIdx_cell_mem {R0 M_dir m : ℕ} (B : LiveMicroCellIdx R0 M_dir m) :
    B.1.cell ∈ paperRefinedCellFinset R0 M_dir := by
  have hMem : B.1 ∈ microSubCellFinset R0 M_dir m := (Finset.mem_filter.mp B.2).1
  rcases Finset.mem_image.mp hMem with ⟨p, hp, hEq⟩
  rw [← hEq]
  exact (Finset.mem_product.mp hp).1

/-- Direct micro-cell `L¹` extraction from `¬ ruleGloEgloQ`. -/
lemma eglo_not_egloQ_micro_le (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {c_Q : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref)
    (c : PaperRefinedCell p.R0) (hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir)
    (hcLive : paperRefinedCellIsLive p.R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c)
    (ix iy : Fin (egloMicroGridM p n)) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    (∑ σ : Band1StateSig p.R0, |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ix, iy⟩ σ|) ≤
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
  intro m hm st qSl
  let B : LiveMicroCellIdx p.R0 M_dir m :=
    ⟨⟨c, ix, iy⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(c, ix, iy), Finset.mem_product.mpr ⟨hcFin, Finset.mem_univ _⟩, rfl⟩, hcLive⟩⟩
  by_contra hGt; push Not at hGt
  exact hNotQ ⟨B, hkEx, hGt⟩

/-- Direct micro-cell `L¹` character extraction from `¬ ruleGloEgloQHat`. -/
lemma eglo_not_egloQHat_micro_le (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 D₀ : ℕ) {c_Q : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQHat : ¬ ruleGloEgloQHat p hn M_dir RB2 D₀ c_Q k pref)
    (c : PaperRefinedCell p.R0) (hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir)
    (hcLive : paperRefinedCellIsLive p.R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c)
    (ix iy : Fin (egloMicroGridM p n)) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    (∑ σ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ st ⟨c, ix, iy⟩ σ a isIm|) ≤
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
  intro m hm st qSl
  let B : LiveMicroCellIdx p.R0 M_dir m :=
    ⟨⟨c, ix, iy⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(c, ix, iy), Finset.mem_product.mpr ⟨hcFin, Finset.mem_univ _⟩, rfl⟩, hcLive⟩⟩
  by_contra hGt; push Not at hGt
  exact hNotQHat ⟨B, a, isIm, hkEx, hGt⟩

lemma eglo_openMicro_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {c_Q : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref)
    (c : PaperRefinedCell p.R0) (hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir)
    (hcLive : paperRefinedCellIsLive p.R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c)
    (ix iy : Fin (egloMicroGridM p n)) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) ≤
      (((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) +
        c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * qSl := by
  intro m hm st qSl
  have hL1 := eglo_not_egloQ_micro_le p hn M_dir RB2 k pref hNotQ c hcFin hcLive hkEx ix iy
  have hCard : ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) =
      ∑ σ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st ⟨c, ix, iy⟩ σ := by
    unfold egloQOpen
    exact_mod_cast (sum_stateLabeledOpenSet_card st (microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩)).symm
  have hSub : ∑ σ : Band1StateSig p.R0, egloQOpen hn p.R0 M_dir hm st ⟨c, ix, iy⟩ σ -
      ∑ σ : Band1StateSig p.R0, (((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) *
        band1SigProbStep M_dir n k.1 c σ * qSl) ≤
      qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum fun σ _ => le_abs_self _) hL1
  have hRef : (∑ σ : Band1StateSig p.R0, (((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) *
        band1SigProbStep M_dir n k.1 c σ * qSl)) ≤
      ((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) * qSl := by
    have hFac : (∑ σ : Band1StateSig p.R0, (((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) *
          band1SigProbStep M_dir n k.1 c σ * qSl)) =
        (((microSubCellPts hn p.R0 M_dir hm ⟨c, ix, iy⟩).card : ℝ) * qSl) *
          ∑ σ : Band1StateSig p.R0, band1SigProbStep M_dir n k.1 c σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hFac]
    exact (mul_le_mul_of_nonneg_left (sum_band1SigProbStep_le_one c)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans (le_of_eq (mul_one _))
  rw [hCard]; linarith

lemma eglo_openB3_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) {c_Q : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref)
    (hcQSmall : c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) ≤ 1)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 B₃.1.cell) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 B₃.1.cell
    ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) ≤ 2 * egloScaleB n m * qSl := by
  intro m hm st qSl
  have hMicro := eglo_openMicro_le_of_not_egloQ p hn M_dir RB2 k pref hNotQ B₃.1.cell
    (liveMicroCellIdx_cell_mem B₃) B₃.isLive hkEx B₃.1.ix B₃.1.iy
  have hCard := microSubCellPts_card_le_scaleB hn p.R0 M_dir hm B₃.1
  have hScalePos := (egloScaleB_pos n m).le
  have hqPos := (Real.exp_pos _ : 0 < qSl).le
  have hInner : ((microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) +
      c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m ≤ 2 * egloScaleB n m := by
    nlinarith
  exact le_trans hMicro (mul_le_mul_of_nonneg_right hInner hqPos)

/-- Sliver-safe cell-wide open bound `|(st.openSet ∩ C).card| ≤ n² * qSl` from `¬ ruleGloEgloQ`. -/
lemma eglo_openC_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ) {c_Q : ℝ}
    (hcQ0 : 0 ≤ c_Q)
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hcQSmall : 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) ≤ 1)
    (c : PaperRefinedCell p.R0) (hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir)
    (hcLive : paperRefinedCellIsLive p.R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c) :
    let hn : 0 < n := by omega
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ ((n : ℝ) ^ 2) * qSl := by
  intro hn st qSl
  by_cases hEmp : (paperRefinedCellPts hn p.R0 M_dir c).card = 0
  · have hE : paperRefinedCellPts hn p.R0 M_dir c = ∅ := Finset.card_eq_zero.mp hEmp
    rw [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  · have hcArea : 0 < polyArea p.R0 M_dir c := paperRefinedCellPts_nonempty_imp_polyArea_pos hn p.R0 M_dir c hEmp
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
    have hPart : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
        ∑ ij ∈ nonEmptySq, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      have h1 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
          ∑ ij : Fin m × Fin m, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
        exact_mod_cast (sum_inter_microSubCellPts_card hn p.R0 M_dir hm c st.openSet).symm
      rw [h1]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
      have hE : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
      rw [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    have hCardPart : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
        ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c Finset.univ
      simp only [Finset.univ_inter] at h1
      have h1R : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) =
          ∑ ij : Fin m × Fin m, ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
        exact_mod_cast h1.symm
      rw [h1R]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
      have hE : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
      rw [hE, Finset.card_empty, Nat.cast_zero]
    have hSumLe : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
        (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) +
          (nonEmptySq.card : ℝ) * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl := by
      rw [hPart]
      calc ∑ ij ∈ nonEmptySq, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)
          ≤ ∑ ij ∈ nonEmptySq,
              (((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) +
                c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) * qSl :=
            Finset.sum_le_sum fun ij _ =>
              eglo_openMicro_le_of_not_egloQ p hn M_dir RB2 k pref hNotQ c hcFin hcLive hkEx ij.1 ij.2
        _ = (∑ ij ∈ nonEmptySq, (((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) +
              c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl := (Finset.sum_mul _ _ _).symm
        _ = (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) +
              (nonEmptySq.card : ℝ) * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) * qSl := by
            rw [Finset.sum_add_distrib, ← hCardPart, Finset.sum_const, nsmul_eq_mul]
    have hSc := hScaleSum c hcFin hcArea
    have hHalf := paperRefinedCellPts_card_le_half_sq hn3 p.R0 M_dir c
    have hCoeffNN : 0 ≤ c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) :=
      mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
    have hInner : ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) +
        (nonEmptySq.card : ℝ) * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) ≤ (n : ℝ) ^ 2 := by
      have h1 : (nonEmptySq.card : ℝ) * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) =
          (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) := by ring
      rw [h1]
      have h2 : (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) ≤
          (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * (3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hSc hCoeffNN
      nlinarith
    exact le_trans hSumLe (mul_le_mul_of_nonneg_right hInner (Real.exp_pos _).le)

/-- Sliver-safe coordinate-3 weighted open bound `egloT3 * |openSet ∩ B₃| ≤ 128 * egloRScale * qSl`. -/
lemma eglo_openWt3_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    (hRB2 : 1 ≤ RB2) {c_Q : ℝ}
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hcQSmall : c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) ≤ 1)
    (c₁ c₂ : PaperRefinedCell p.R0)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 B₃.1.cell) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 B₃.1.cell
    egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 *
      ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ) ≤
      128 * egloRScale n m * qSl := by
  intro hn m hm st qSl
  have hT3 := egloT3_bounds (M_dir := M_dir) (by omega : 2 ≤ n) hRB2 hm c₁ c₂ B₃.1
  have hOpen := eglo_openB3_le_of_not_egloQ p hn M_dir RB2 k pref hNotQ hcQSmall B₃ hkEx
  have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  have hT3' : egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
    have := sq_nonneg (n : ℝ); nlinarith [hT3.2]
  calc egloT3 hn p.R0 M_dir RB2 hm c₁ c₂ B₃.1 * ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm B₃.1).card : ℝ)
      ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (2 * egloScaleB n m * qSl) :=
        mul_le_mul hT3' hOpen (Nat.cast_nonneg _) (by positivity)
    _ = 48 * egloRScale n m * qSl := by unfold egloRScale; ring
    _ ≤ 128 * egloRScale n m * qSl := by
        have hPos : 0 ≤ egloRScale n m * qSl := mul_nonneg (egloRScale_pos (by omega : 2 ≤ n) m).le (Real.exp_pos _ : 0 < qSl).le
        have h48 : 48 * egloRScale n m * qSl = 48 * (egloRScale n m * qSl) := by ring
        have h128 : 128 * egloRScale n m * qSl = 128 * (egloRScale n m * qSl) := by ring
        linarith

/-- Sliver-safe coordinate-2 weighted open bound `∑ ij, egloT2 * |openSet ∩ B₂(ij)| ≤ 128 * egloRScale * qSl`! -/
lemma eglo_openWt2_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) {M_dir RB2 : ℕ}
    (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) {c_Q : ℝ} (hcQ0 : 0 ≤ c_Q)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hBdySmall :
      let m := egloMicroGridM p n
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
        (2 * (24 * egloRScale n m) +
          egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
        64 * egloRScale n m)
    (c₁ c₂ : PaperRefinedCell p.R0) (hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir)
    (hc₂Live : paperRefinedCellIsLive p.R0 c₂) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c₂)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₂
    (∑ ij : Fin m × Fin m,
      egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * qSl := by
  intro hn m hm st qSl
  have hEach : ∀ ij : Fin m × Fin m,
      egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) ≤
      (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
        ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) +
       c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
        (egloScaleB n m * egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)) * qSl := fun ij => by
    have hO := eglo_openMicro_le_of_not_egloQ p hn M_dir RB2 k pref hNotQ c₂ hc₂Fin hc₂Live hkEx ij.1 ij.2
    have hT2NN := egloT2_nonneg hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃
    have hM := mul_le_mul_of_nonneg_left hO hT2NN
    refine le_trans hM (le_of_eq ?_); ring
  have hSumT2 := egloScaleB_sum_egloT2_le (by omega : 2 ≤ n) hM hRB2 hm hScaleRatio c₁ c₂ B₃
  have hBT24 := egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃
  have hCoeffNN : 0 ≤ c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) :=
    mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
  calc ∑ ij : Fin m × Fin m,
        egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ)
      ≤ ∑ ij : Fin m × Fin m,
        (egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ *
          ((microSubCellPts hn p.R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) +
         c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
          (egloScaleB n m * egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)) * qSl :=
        Finset.sum_le_sum fun ij _ => hEach ij
    _ = (egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ +
         c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
           (egloScaleB n m * ∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃)) * qSl := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_egloT2_mul_card_eq_egloBTrip,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (24 * egloRScale n m + 64 * egloRScale n m) * qSl := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hTerm2 : c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
            (egloScaleB n m * ∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
            64 * egloRScale n m := by
          have h1 : egloScaleB n m * ∑ ij : Fin m × Fin m, egloT2 hn p.R0 M_dir RB2 hm c₁ ⟨c₂, ij.1, ij.2⟩ B₃ ≤
              2 * (24 * egloRScale n m) +
              egloScaleB n m * (((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) * (m : ℝ) *
                (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
            dsimp only at hSumT2; linarith
          exact le_trans (mul_le_mul_of_nonneg_left h1 hCoeffNN) hBdySmall
        linarith
    _ ≤ 128 * egloRScale n m * qSl := by
        have hPos : 0 ≤ egloRScale n m * qSl := mul_nonneg (egloRScale_pos (by omega : 2 ≤ n) m).le (Real.exp_pos _ : 0 < qSl).le
        have h88 : (24 * egloRScale n m + 64 * egloRScale n m) * qSl = 88 * (egloRScale n m * qSl) := by ring
        have h128 : 128 * egloRScale n m * qSl = 128 * (egloRScale n m * qSl) := by ring
        linarith

/-- Sliver-safe coordinate-1 weighted open bound `∑ ij, egloT1 * |openSet ∩ B₁(ij)| ≤ 128 * egloRScale * qSl`! -/
lemma eglo_openWt1_le_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) {M_dir RB2 : ℕ}
    (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) {c_Q : ℝ} (hcQ0 : 0 ≤ c_Q)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hBdySmall :
      let m := egloMicroGridM p n
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) *
        (2 * (24 * egloRScale n m) +
          egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
        64 * egloRScale n m)
    (c₁ c₂ : PaperRefinedCell p.R0) (hc₁Fin : c₁ ∈ paperRefinedCellFinset p.R0 M_dir)
    (hc₁Live : paperRefinedCellIsLive p.R0 c₁) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c₁)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n)) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₁
    (∑ ij : Fin m × Fin m,
      egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) ≤
      128 * egloRScale n m * qSl := by
  intro hn m hm st qSl
  have hSwap : (∑ ij : Fin m × Fin m,
      egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
        ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
      ∑ ij : Fin m × Fin m,
        egloT2 hn p.R0 M_dir RB2 hm c₂ ⟨c₁, ij.1, ij.2⟩ B₃ *
          ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) :=
    Finset.sum_congr rfl fun ij _ => by rw [egloT1_eq_egloT2_swap]
  rw [hSwap]
  exact eglo_openWt2_le_of_not_egloQ p hn3 hM hRB2 hcQ0 hScaleRatio k pref hNotQ hBdySmall
    c₂ c₁ hc₁Fin hc₁Live hkEx B₃

/-- Exact `hPickMatch` discharge for `egloS_stepDrift_le` & `egloSHat_stepDrift_le` with `O(1 / n)` area accuracy! -/
lemma eglo_hPickMatch_of_not_egloQ (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {c_Q c_beta ε_area Δ_max u_max : ℝ} (hcQ0 : 0 ≤ c_Q) (hcBetaPos : 0 < c_beta)
    (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hΔ1 : 2 * Δ_max ≤ 1) (huMax0 : 0 ≤ u_max)
    (hC0 : 0 ≤ p.C0) (hpU : 0 ≤ p.uMax) (hEta : 0 ≤ p.eta1)
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hTolHalf : 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta)
    (c₁ c₂ : PaperRefinedCell p.R0) (hc₁Fin : c₁ ∈ paperRefinedCellFinset p.R0 M_dir)
    (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (hArea1 : (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card ≠ 0 →
      0 < polyArea p.R0 M_dir c₁ ∧
      |polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card : ℝ) - 1| ≤ ε_area)
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d))
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₁ ≤ u_max)
    (hΔLe : ∀ c ∈ ({c₂, B₃.cell} : Finset (PaperRefinedCell p.R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (k.1 + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c) * Real.log (n : ℝ) ≤ Δ_max)
    (hC1NE : (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card ≠ 0) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
    let qDen := fun t => qSl t c₂ * qSl t B₃.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k.1 then
      spec.pCell k.1 c₁ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) else 0
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₁
    let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₁
    |(qDen k.1 / qDen (k.1 + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2)| ≤
      (u_max / ((n : ℝ) ^ 2)) *
        (16 * Δ_max + 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) := by
  intro hn spec st qSl qDen pickC1 qHat1 u1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 p.R0 M_dir RB2 hC0 hpU hEta k.1 c₂ B₃.cell
    (by linarith [hΔLe c₂ (by simp), hΔLe B₃.cell (by simp), hΔ1])
  dsimp only at hRat2
  have hΔ0 : 0 ≤ Δ_max := by linarith [hRat2.1, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
  have hC1Area := (hArea1 hC1NE).1
  by_cases hAct : c₁ ∈ spec.A_cur k.1
  · have hProp := paperRefinedCell_active_properties hkLt hAct
    have hc₁Live : paperRefinedCellIsLive p.R0 c₁ := hProp.2.2.1
    have hkEx1 : k.1 ≤ paperRefinedCellExitTick n p.R0 c₁ := hProp.2.2.2
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty
    set N1 : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    set Q1 : ℝ := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    have hN1Pos : 0 < N1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
    have hqSl1Pos : 0 < qSl k.1 c₁ := Real.exp_pos _
    have hqHat1Pos : 0 < qHat1 := by
      dsimp only [qHat1, concreteQHatGen]
      exact mul_pos (lt_of_lt_of_le hcBetaPos hBeta1) hqSl1Pos
    -- Bound `|Q1 - N1 * qHat1| ≤ 3 * c_Q * e(k)^{6/5} * N1 * qSl1` from `¬ ruleGloEgloQ`:
    have hAbsQ : |Q1 - N1 * qHat1| ≤ 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl k.1 c₁ := by
      have hOpenPart : Q1 = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
          egloQOpen hn p.R0 M_dir hm st ⟨c₁, ij.1, ij.2⟩ σ := by
        have h1 : Q1 = ∑ ij : Fin m × Fin m,
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          dsimp only [Q1]; exact_mod_cast (sum_inter_microSubCellPts_card hn p.R0 M_dir hm c₁ st.openSet).symm
        rw [h1]
        have hF : (∑ ij : Fin m × Fin m,
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
            ∑ ij ∈ nonEmptySq, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
          have hE : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
          rw [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
        rw [hF]; refine Finset.sum_congr rfl fun ij _ => ?_
        unfold egloQOpen
        exact_mod_cast (sum_stateLabeledOpenSet_card st (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).symm
      have hRefPart : N1 * qHat1 = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
          (((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
            band1SigProbStep M_dir n k.1 c₁ σ * qSl k.1 c₁) := by
        have hCardPart : N1 = ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c₁ Finset.univ
          simp only [Finset.univ_inter] at h1
          have h1R : N1 = ∑ ij : Fin m × Fin m, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            dsimp only [N1]; exact_mod_cast h1.symm
          rw [h1R]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
          have hE : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
          rw [hE, Finset.card_empty, Nat.cast_zero]
        rw [hCardPart, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ => ?_
        dsimp only [qHat1, concreteQHatGen]
        change ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d)) * qSl k.1 c₁) = _
        rw [← sum_band1SigProbStep_eq_prod k.1 c₁, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hOpenPart, hRefPart, ← Finset.sum_sub_distrib]
      have hSc := hScaleSum c₁ hc₁Fin hC1Area
      have hCoeffNN : 0 ≤ c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) :=
        mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
      calc |∑ ij ∈ nonEmptySq, ((∑ σ, egloQOpen hn p.R0 M_dir hm st ⟨c₁, ij.1, ij.2⟩ σ) -
              (∑ σ, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
                band1SigProbStep M_dir n k.1 c₁ σ * qSl k.1 c₁))|
          ≤ ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
              |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₁, ij.1, ij.2⟩ σ| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij ∈ nonEmptySq, (qSl k.1 c₁ * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
            Finset.sum_le_sum fun ij _ => eglo_not_egloQ_micro_le p hn M_dir RB2 k pref hNotQ c₁ hc₁Fin hc₁Live hkEx1 ij.1 ij.2
        _ = (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl k.1 c₁ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * (3 * N1) * qSl k.1 c₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSc hCoeffNN) hqSl1Pos.le
        _ = 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl k.1 c₁ := by ring
    -- Convert to relative error `|(N1 * qHat1) / Q1 - 1| ≤ (6 / c_beta) * c_Q * e(k)^{6/5}`:
    set η_Q : ℝ := (3 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)
    have hηNN : 0 ≤ η_Q := by
      dsimp only [η_Q]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) hcQ0)
        (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
    have hηHalf : η_Q ≤ 1 / 2 := by
      dsimp only [η_Q]
      have hEq : (3 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) =
          (3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) / c_beta := by ring
      rw [hEq, div_le_iff₀ hcBetaPos]; linarith
    have hAbsRel : |Q1 - N1 * qHat1| ≤ η_Q * (N1 * qHat1) := by
      have hqHatGe : c_beta * qSl k.1 c₁ ≤ qHat1 :=
        mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
      have hMul : η_Q * (N1 * (c_beta * qSl k.1 c₁)) ≤ η_Q * (N1 * qHat1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqHatGe hN1Pos.le) hηNN
      have hEq : η_Q * (N1 * (c_beta * qSl k.1 c₁)) =
          3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl k.1 c₁ := by
        dsimp only [η_Q]; field_simp [hcBetaPos.ne']
      linarith
    have hQ1Lo : (1 / 2 : ℝ) * (N1 * qHat1) ≤ Q1 := by
      have hLo := (abs_le.mp hAbsRel).1
      nlinarith [mul_pos hN1Pos hqHat1Pos]
    have hQ1Pos : 0 < Q1 := lt_of_lt_of_le (by positivity) hQ1Lo
    set r_q : ℝ := qDen k.1 / qDen (k.1 + 1)
    set r_area : ℝ := polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1
    set r_open : ℝ := (N1 * qHat1) / Q1
    have hrqDiff : |r_q - 1| ≤ 4 * Δ_max := by
      dsimp only [r_q]
      rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
      linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe B₃.cell (by simp)]
    have hrAreaDiff : |r_area - 1| ≤ ε_area := (hArea1 hC1NE).2
    have hrAreaLe2 : |r_area| ≤ 2 := by
      have := abs_le.mp hrAreaDiff
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrOpenDiff : |r_open - 1| ≤ 2 * η_Q := by
      have hEq : r_open - 1 = (N1 * qHat1 - Q1) / Q1 := by dsimp only [r_open]; field_simp [hQ1Pos.ne']
      rw [hEq, abs_div, abs_of_pos hQ1Pos, abs_sub_comm]
      calc |Q1 - N1 * qHat1| / Q1
          ≤ (η_Q * (N1 * qHat1)) / ((1 / 2 : ℝ) * (N1 * qHat1)) :=
            div_le_div₀ (by positivity) hAbsRel (by positivity) hQ1Lo
        _ = 2 * η_Q := by field_simp [(mul_pos hN1Pos hqHat1Pos).ne']
    have hrOpenLe2 : |r_open| ≤ 2 := by
      have := abs_le.mp hrOpenDiff
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hProdId : (qDen k.1 / qDen (k.1 + 1)) * (pickC1 * qHat1) - u1 / ((n : ℝ) ^ 2) =
        (u1 / ((n : ℝ) ^ 2)) * (r_q * r_area * r_open - 1) := by
      dsimp only [pickC1]; rw [if_pos hAct]
      have hPCell : spec.pCell k.1 c₁ = u1 * polyArea p.R0 M_dir c₁ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hAct
      rw [hPCell]
      set qR := qDen k.1 / qDen (k.1 + 1)
      change qR * ((u1 * polyArea p.R0 M_dir c₁ / Q1) * qHat1) - u1 / ((n : ℝ) ^ 2) =
        (u1 / ((n : ℝ) ^ 2)) * (qR * (polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1) * ((N1 * qHat1) / Q1) - 1)
      field_simp [hQ1Pos.ne', hN1Pos.ne', hnPos.ne']
    rw [hProdId, abs_mul, abs_of_nonneg (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (sq_nonneg _))]
    have hSplit : |r_q * r_area * r_open - 1| ≤ 16 * Δ_max + 2 * ε_area + 2 * η_Q := by
      have hId : r_q * r_area * r_open - 1 =
          (r_q - 1) * r_area * r_open + (r_area - 1) * r_open + (r_open - 1) := by ring
      rw [hId]
      have t1 : |(r_q - 1) * r_area * r_open| ≤ 16 * Δ_max := by
        rw [abs_mul, abs_mul]
        have hA : |r_q - 1| * |r_area| ≤ 4 * Δ_max * 2 :=
          mul_le_mul hrqDiff hrAreaLe2 (abs_nonneg _) (by linarith only [hΔ0])
        have hB := mul_le_mul hA hrOpenLe2 (abs_nonneg _) (by linarith only [hΔ0])
        linarith only [hB]
      have t2 : |(r_area - 1) * r_open| ≤ 2 * ε_area := by
        rw [abs_mul]; have hB := mul_le_mul hrAreaDiff hrOpenLe2 (abs_nonneg _) hε0; linarith only [hB]
      linarith only [abs_add_le ((r_q - 1) * r_area * r_open + (r_area - 1) * r_open) (r_open - 1),
        abs_add_le ((r_q - 1) * r_area * r_open) ((r_area - 1) * r_open), t1, t2, hrOpenDiff]
    have h2η : 2 * η_Q = (6 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by
      dsimp only [η_Q]; ring
    rw [← h2η]
    exact mul_le_mul (div_le_div_of_nonneg_right hU1Le (sq_nonneg _)) hSplit (abs_nonneg _) (by positivity)
  · have hu0 : u1 = 0 := unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ p.R0 M_dir
      (certStageOfStep n k.1) hc₁Fin hC1Area hAct
    dsimp only [pickC1]; rw [if_neg hAct, hu0, zero_mul, mul_zero, zero_div, sub_self, abs_zero]
    have hE0 : 0 ≤ (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (egloEClock_pos p n k.1).le _
    positivity

/-- Exact `hRatioDiff` discharge for `egloS_stepDrift_le` & `egloSHat_stepDrift_le`. -/
lemma eglo_hRatioDiff_le {n k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n)
    {C0 uMax eta1 Δ_max varSum : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (hΔ1 : 2 * Δ_max ≤ 1) (c₂ c₃ : PaperRefinedCell R0)
    (hΔLe : ∀ c ∈ ({c₂, c₃} : Finset (PaperRefinedCell R0)),
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) * Real.log (n : ℝ) ≤ Δ_max)
    (hVar2 : (∑ σ₂ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c₂ σ₂ - band1SigProbStep M_dir n k c₂ σ₂|) ≤ varSum)
    (hVar3 : (∑ σ₃ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c₃ σ₃ - band1SigProbStep M_dir n k c₃ σ₃|) ≤ varSum) :
    let hn : 0 < n := by omega
    let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 t c
    let qDen := fun t => qSl t c₂ * qSl t c₃
    (∑ σ₂ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      |(qDen k / qDen (k + 1)) * (band1SigProbStep M_dir n k c₂ σ₂ * band1SigProbStep M_dir n k c₃ σ₃) -
       band1SigProbStep M_dir n (k + 1) c₂ σ₂ * band1SigProbStep M_dir n (k + 1) c₃ σ₃|) ≤
      4 * Δ_max + 2 * varSum := by
  intro hn qSl qDen
  have hRat2 := concreteQSlHatGen_prod2_ratio_le hn3 R0 M_dir RB2 hC0 huMax hEta k c₂ c₃
    (by linarith [hΔLe c₂ (by simp), hΔLe c₃ (by simp), hΔ1])
  dsimp only at hRat2
  set r : ℝ := qDen k / qDen (k + 1)
  have hrDiff : |r - 1| ≤ 4 * Δ_max := by
    dsimp only [r]; rw [abs_of_nonneg (by linarith [hRat2.2.2.2.1])]
    linarith [hRat2.2.2.2.2, hΔLe c₂ (by simp), hΔLe c₃ (by simp)]
  let b2 := fun t σ => band1SigProbStep M_dir n t c₂ σ
  let b3 := fun t σ => band1SigProbStep M_dir n t c₃ σ
  have hPt : ∀ σ₂ σ₃, |r * (b2 k σ₂ * b3 k σ₃) - b2 (k + 1) σ₂ * b3 (k + 1) σ₃| ≤
      |r - 1| * (b2 k σ₂ * b3 k σ₃) +
      |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃ +
      b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃| := fun σ₂ σ₃ => by
    have hId : r * (b2 k σ₂ * b3 k σ₃) - b2 (k + 1) σ₂ * b3 (k + 1) σ₃ =
        (r - 1) * (b2 k σ₂ * b3 k σ₃) - (b2 (k + 1) σ₂ - b2 k σ₂) * b3 k σ₃ -
        b2 (k + 1) σ₂ * (b3 (k + 1) σ₃ - b3 k σ₃) := by ring
    rw [hId]
    have h1 : |(r - 1) * (b2 k σ₂ * b3 k σ₃)| = |r - 1| * (b2 k σ₂ * b3 k σ₃) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (band1SigProbStep_bounds c₂ σ₂).1 (band1SigProbStep_bounds c₃ σ₃).1)]
    have h2 : |(b2 (k + 1) σ₂ - b2 k σ₂) * b3 k σ₃| = |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃ := by
      rw [abs_mul, abs_of_nonneg (band1SigProbStep_bounds c₃ σ₃).1]
    have h3 : |b2 (k + 1) σ₂ * (b3 (k + 1) σ₃ - b3 k σ₃)| = b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃| := by
      rw [abs_mul, abs_of_nonneg (band1SigProbStep_bounds c₂ σ₂).1]
    linarith [abs_sub ((r - 1) * (b2 k σ₂ * b3 k σ₃) - (b2 (k + 1) σ₂ - b2 k σ₂) * b3 k σ₃)
        (b2 (k + 1) σ₂ * (b3 (k + 1) σ₃ - b3 k σ₃)),
      abs_sub ((r - 1) * (b2 k σ₂ * b3 k σ₃)) ((b2 (k + 1) σ₂ - b2 k σ₂) * b3 k σ₃), h1, h2, h3]
  have hS1 : (∑ σ₂, ∑ σ₃, |r - 1| * (b2 k σ₂ * b3 k σ₃)) ≤ 4 * Δ_max := by
    have hEq : (∑ σ₂, ∑ σ₃, |r - 1| * (b2 k σ₂ * b3 k σ₃)) =
        |r - 1| * ((∑ σ₂, b2 k σ₂) * (∑ σ₃, b3 k σ₃)) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hEq]
    have hP : (∑ σ₂, b2 k σ₂) * (∑ σ₃, b3 k σ₃) ≤ 1 := by
      have h2 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) c₂
      have h3 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) c₃
      have h30 : 0 ≤ ∑ σ₃, b3 k σ₃ := Finset.sum_nonneg fun σ₃ _ => (band1SigProbStep_bounds c₃ σ₃).1
      exact (mul_le_mul h2 h3 h30 zero_le_one).trans (le_of_eq (mul_one 1))
    exact (mul_le_mul hrDiff hP (mul_nonneg (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1))
      (by linarith [abs_nonneg (r - 1)])).trans (le_of_eq (mul_one _))
  have hS2 : (∑ σ₂, ∑ σ₃, |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃) ≤ varSum := by
    have hEq : (∑ σ₂, ∑ σ₃, |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃) =
        (∑ σ₂, |b2 (k + 1) σ₂ - b2 k σ₂|) * (∑ σ₃, b3 k σ₃) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hEq]
    have hV0 : 0 ≤ varSum := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hVar2
    exact (mul_le_mul hVar2 (sum_band1SigProbStep_le_one c₃)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds c₃ _).1) hV0).trans (le_of_eq (mul_one _))
  have hS3 : (∑ σ₂, ∑ σ₃, b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃|) ≤ varSum := by
    have hEq : (∑ σ₂, ∑ σ₃, b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃|) =
        (∑ σ₂, b2 (k + 1) σ₂) * (∑ σ₃, |b3 (k + 1) σ₃ - b3 k σ₃|) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hEq]
    exact (mul_le_mul (sum_band1SigProbStep_le_one c₂) hVar3
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  calc ∑ σ₂, ∑ σ₃, |r * (b2 k σ₂ * b3 k σ₃) - b2 (k + 1) σ₂ * b3 (k + 1) σ₃|
      ≤ ∑ σ₂, ∑ σ₃, (|r - 1| * (b2 k σ₂ * b3 k σ₃) +
          |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃ +
          b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃|) :=
        Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ₃ _ => hPt σ₂ σ₃
    _ = (∑ σ₂, ∑ σ₃, |r - 1| * (b2 k σ₂ * b3 k σ₃)) +
        (∑ σ₂, ∑ σ₃, |b2 (k + 1) σ₂ - b2 k σ₂| * b3 k σ₃) +
        (∑ σ₂, ∑ σ₃, b2 (k + 1) σ₂ * |b3 (k + 1) σ₃ - b3 k σ₃|) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ 4 * Δ_max + 2 * varSum := by linarith

/-- Uniform one-step bound on `|egloWhRho(j+1) - egloWhRho(j)|` (`M_wh` for `S_k`). -/
lemma egloWhRho_step_abs_le (p : ScheduleBase) {n N j : ℕ} (hn3 : 3 ≤ n) {M_dir RB2 : ℕ}
    (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hN : N = Nat.floor (certMass * (n : ℝ))) (hj : j < N)
    {c_Q c_beta u_max : ℝ} (hcQ0 : 0 ≤ c_Q) (hcBetaPos : 0 < c_beta) (huMax0 : 0 ≤ u_max)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q ⟨j, by omega⟩
      (pathPrefix ω ⟨j, by omega⟩))
    (hArea1 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      (1 / 2 : ℝ) * concreteQRef (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
        (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₁.band1Band d))
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n j) c₁ ≤ u_max)
    (hBdySmall :
      let m := egloMicroGridM p n
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
        (2 * (24 * egloRScale n m) +
          egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
        64 * egloRScale n m) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    |egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ -
     egloWhRho (N := N) hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃| ≤
      (4 * u_max / c_beta) * (88 / (n : ℝ)) * egloSScale n m := by
  intro hn m hm
  rw [egloWhRho_step_sub hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 hj ω c₁ c₂ B₃]
  set spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  set stj := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set Qj : ℝ := ((stj.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
  set qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁
  set qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRPos : 0 < egloRScale n m := egloRScale_pos (by omega : 2 ≤ n) m
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  have hRS : egloRScale n m / ((n : ℝ) ^ 2) = (1 / (n : ℝ)) * egloSScale n m := by
    unfold egloRScale egloSScale; field_simp [hnPos.ne']
  by_cases hAct : c₁ ∈ spec.A_cur j
  · rw [if_pos hAct]
    by_cases hQ0 : Qj = 0
    · rw [if_pos hQ0, abs_zero]; positivity
    · rw [if_neg hQ0]
      have hQPos : 0 < Qj := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hQ0)
      have hC1NE : (paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 :=
        fun h0 => hQ0 (by dsimp only [Qj]; rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero])
      have hN1Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
      have hProp := paperRefinedCell_active_properties (by omega : j < Nat.floor (certMass * (n : ℝ))) hAct
      have hPCell : spec.pCell j c₁ = unifiedStageCellVelGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hAct
      have hqSl1Pos : 0 < qSl1 := Real.exp_pos _
      have hqHat1Ge : c_beta * qSl1 ≤ qHat1 := mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
      have hqHat1Pos : 0 < qHat1 := lt_of_lt_of_le (mul_pos hcBetaPos hqSl1Pos) hqHat1Ge
      have hQ1Lo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * qHat1) ≤ Qj := by
        have hL := hOpenLo c₁ hAct
        unfold concreteQRef concreteQRefGen at hL; linarith
      have hPickBound : spec.pCell j c₁ / Qj * qSl1 ≤ (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
        rw [hPCell]
        have hArea := hArea1 c₁ hProp.1 hC1NE
        have hP : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ * qSl1 ≤
            u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1 := by
          have hA : polyArea p.R0 M_dir c₁ ≤ 2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2) := by
            have := (div_le_iff₀ hN1Pos).mp hArea
            rw [le_div_iff₀ (sq_pos_of_pos hnPos)]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hU1Le hA (polyArea_nonneg _ _ _) huMax0) hqSl1Pos.le
        have hQDenLo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl1)) ≤ Qj :=
          le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqHat1Ge hN1Pos.le) (by norm_num)) hQ1Lo
        calc unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ / Qj * qSl1
            = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ * qSl1) / Qj := by ring
          _ ≤ (u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1) /
                ((1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl1))) :=
              div_le_div₀ (by positivity) hP (by positivity) hQDenLo
          _ = (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
              field_simp [hnPos.ne', hN1Pos.ne', hcBetaPos.ne', hqSl1Pos.ne']; ring
      -- Bound `|BTrip * qHat1 + ∑ T1 * ΔQ_tot| ≤ 88 * egloRScale * qSl1`:
      have hInner : |egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
          ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩| ≤
          88 * egloRScale n m * qSl1 := by
        have h1 : |egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1| ≤ 24 * egloRScale n m * qSl1 := by
          rw [abs_mul, abs_of_nonneg (egloBTrip_nonneg hn p.R0 M_dir RB2 hm c₁ c₂ B₃), abs_of_pos hqHat1Pos]
          have hqHatLe : qHat1 ≤ qSl1 := by
            dsimp only [qHat1, concreteQHatGen]
            have hP1 : (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₁.band1Band d)) ≤ 1 := by
              rw [← sum_band1SigProbStep_eq_prod j c₁]; exact sum_band1SigProbStep_le_one c₁
            exact (mul_le_mul_of_nonneg_right hP1 hqSl1Pos.le).trans (le_of_eq (one_mul _))
          exact mul_le_mul (egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃) hqHatLe hqHat1Pos.le (by positivity)
        have h2 : |∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩| ≤
            64 * egloRScale n m * qSl1 := by
          have hSumT1 := egloScaleB_sum_egloT1_le (by omega : 2 ≤ n) hM hRB2 hm hScaleRatio c₁ c₂ B₃
          have hBT24 := egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃
          have hCoeffNN : 0 ≤ c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
            mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n j).le _)
          calc |∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩|
              ≤ ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
                rw [abs_mul, abs_of_nonneg (egloT1_nonneg hn p.R0 M_dir RB2 hm _ c₂ B₃)]
            _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                  (qSl1 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) := by
                refine Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left ?_ (egloT1_nonneg _ _ _ _ _ _ _ _)
                have hDQ := eglo_not_egloQ_micro_le p hn M_dir RB2 ⟨j, by omega⟩ (pathPrefix ω ⟨j, by omega⟩)
                  hNotQ c₁ hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2
                have hPt : pathPrefix ω ⟨j, by omega⟩ (Fin.last j) = stj := by unfold pathPrefix; congr 1
                rw [hPt] at hDQ
                unfold egloDeltaQTot
                exact le_trans (Finset.abs_sum_le_sum_abs _ _) hDQ
            _ = c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
                  (egloScaleB n m * ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) * qSl1 := by
                rw [← Finset.sum_mul]; ring
            _ ≤ (64 * egloRScale n m) * qSl1 := by
                refine mul_le_mul_of_nonneg_right ?_ hqSl1Pos.le
                have hA : egloScaleB n m * ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ ≤
                    2 * (24 * egloRScale n m) +
                    egloScaleB n m * (((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) * (m : ℝ) *
                      (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
                  dsimp only at hSumT1; linarith
                exact le_trans (mul_le_mul_of_nonneg_left hA hCoeffNN) hBdySmall
        linarith [abs_add_le (egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1)
          (∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩)]
      rw [abs_mul, abs_of_nonneg (div_nonneg (spec.hp0 j c₁ hAct) hQPos.le)]
      calc (spec.pCell j c₁ / Qj) * |egloBTrip hn p.R0 M_dir RB2 hm c₁ c₂ B₃ * qHat1 +
              ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 j stj ⟨c₁, ij.1, ij.2⟩|
          ≤ (spec.pCell j c₁ / Qj) * (88 * egloRScale n m * qSl1) :=
            mul_le_mul_of_nonneg_left hInner (div_nonneg (spec.hp0 j c₁ hAct) hQPos.le)
        _ = (spec.pCell j c₁ / Qj * qSl1) * (88 * egloRScale n m) := by ring
        _ ≤ ((4 * u_max / c_beta) / ((n : ℝ) ^ 2)) * (88 * egloRScale n m) :=
            mul_le_mul_of_nonneg_right hPickBound (by positivity)
        _ = (4 * u_max / c_beta) * (88 / (n : ℝ)) * egloSScale n m := by
            have : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
            rw [this]; field_simp [hnPos.ne']
  · rw [if_neg hAct, abs_zero]; positivity

/-- Uniform one-step bound on `|egloWhRhoHat(j+1) - egloWhRhoHat(j)|` (`M_wh` for `Ŝ_k`). -/
lemma egloWhRhoHat_step_abs_le (p : ScheduleBase) {n N j : ℕ} (hn3 : 3 ≤ n) {M_dir RB2 D₀ : ℕ}
    (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hN : N = Nat.floor (certMass * (n : ℝ))) (hj : j < N)
    {c_Q c_beta u_max : ℝ} (hcQ0 : 0 ≤ c_Q) (hcBetaPos : 0 < c_beta) (huMax0 : 0 ≤ u_max)
    (hScaleRatio : egloScaleB n (egloMicroGridM p n) ≤ 2 * (((n / egloMicroGridM p n) ^ 2 : ℕ) : ℝ))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQHat : ¬ ruleGloEgloQHat p (by omega : 0 < n) M_dir RB2 D₀ c_Q ⟨j, by omega⟩
      (pathPrefix ω ⟨j, by omega⟩))
    (hArea1 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur j,
      (1 / 2 : ℝ) * concreteQRef (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
        (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (c₁ c₂ : PaperRefinedCell p.R0) (B₃ : MicroSubCell p.R0 (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₁.band1Band d))
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n j) c₁ ≤ u_max)
    (hBdySmall :
      let m := egloMicroGridM p n
      let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1)
      c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
        (2 * (24 * egloRScale n m) +
          egloScaleB n m * ((K_bdy : ℝ) * (m : ℝ) *
            (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2))) ≤
        64 * egloRScale n m) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    |egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j + 1, Nat.succ_lt_succ hj⟩
        (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) c₁ c₂ B₃ a isIm -
     egloWhRhoHat (N := N) hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_lt hj⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) c₁ c₂ B₃ a isIm| ≤
      (4 * u_max / c_beta) * (64 / (n : ℝ)) * egloSScale n m := by
  intro hn m hm
  rw [egloWhRhoHat_step_sub hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 hj ω c₁ c₂ B₃ a isIm]
  set spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  set stj := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set Qj : ℝ := ((stj.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
  set qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁
  set qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₁
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  by_cases hAct : c₁ ∈ spec.A_cur j
  · rw [if_pos hAct]
    by_cases hQ0 : Qj = 0
    · rw [if_pos hQ0, abs_zero]; positivity
    · rw [if_neg hQ0]
      have hQPos : 0 < Qj := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hQ0)
      have hC1NE : (paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 :=
        fun h0 => hQ0 (by dsimp only [Qj]; rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero])
      have hN1Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
      have hProp := paperRefinedCell_active_properties (by omega : j < Nat.floor (certMass * (n : ℝ))) hAct
      have hPCell : spec.pCell j c₁ = unifiedStageCellVelGen (gridTreeGet certStageGrid)
          (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hAct
      have hqSl1Pos : 0 < qSl1 := Real.exp_pos _
      have hqHat1Ge : c_beta * qSl1 ≤ qHat1 := mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
      have hQ1Lo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * qHat1) ≤ Qj := by
        have hL := hOpenLo c₁ hAct
        unfold concreteQRef concreteQRefGen at hL; linarith
      have hPickBound : spec.pCell j c₁ / Qj * qSl1 ≤ (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
        rw [hPCell]
        have hArea := hArea1 c₁ hProp.1 hC1NE
        have hP : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ * qSl1 ≤
            u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1 := by
          have hA : polyArea p.R0 M_dir c₁ ≤ 2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2) := by
            have := (div_le_iff₀ hN1Pos).mp hArea
            rw [le_div_iff₀ (sq_pos_of_pos hnPos)]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hU1Le hA (polyArea_nonneg _ _ _) huMax0) hqSl1Pos.le
        have hQDenLo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl1)) ≤ Qj :=
          le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqHat1Ge hN1Pos.le) (by norm_num)) hQ1Lo
        calc unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ / Qj * qSl1
            = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ * polyArea p.R0 M_dir c₁ * qSl1) / Qj := by ring
          _ ≤ (u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl1) /
                ((1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl1))) :=
              div_le_div₀ (by positivity) hP (by positivity) hQDenLo
          _ = (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
              field_simp [hnPos.ne', hN1Pos.ne', hcBetaPos.ne', hqSl1Pos.ne']; ring
      have hInner : |∑ ij : Fin m × Fin m,
          egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
            (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)| ≤
          64 * egloRScale n m * qSl1 := by
        have hSumT1 := egloScaleB_sum_egloT1_le (by omega : 2 ≤ n) hM hRB2 hm hScaleRatio c₁ c₂ B₃
        have hBT24 := egloBTrip_le_24_egloRScale M_dir hn3 hRB2 hm c₁ c₂ B₃
        have hCoeffNN : 0 ≤ c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) :=
          mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n j).le _)
        calc |∑ ij : Fin m × Fin m, egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
              (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)|
            ≤ ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (∑ σ₁ : Band1StateSig p.R0, |egloQHat hn p.R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm|) := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
              rw [abs_mul]
              exact mul_le_mul (abs_egloT1Hat_le_egloT1 hn hm a isIm _ c₂ B₃)
                (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (egloT1_nonneg _ _ _ _ _ _ _ _)
          _ ≤ ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (qSl1 * (c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) * egloScaleB n m)) := by
              refine Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left ?_ (egloT1_nonneg _ _ _ _ _ _ _ _)
              have hQH := eglo_not_egloQHat_micro_le p hn M_dir RB2 D₀ ⟨j, by omega⟩ (pathPrefix ω ⟨j, by omega⟩)
                hNotQHat c₁ hProp.1 hProp.2.2.1 hProp.2.2.2 ij.1 ij.2 a isIm
              have hPt : pathPrefix ω ⟨j, by omega⟩ (Fin.last j) = stj := by unfold pathPrefix; congr 1
              rw [hPt] at hQH; exact hQH
          _ = c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) *
                (egloScaleB n m * ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃) * qSl1 := by
              rw [← Finset.sum_mul]; ring
          _ ≤ (64 * egloRScale n m) * qSl1 := by
              refine mul_le_mul_of_nonneg_right ?_ hqSl1Pos.le
              have hA : egloScaleB n m * ∑ ij : Fin m × Fin m, egloT1 hn p.R0 M_dir RB2 hm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ ≤
                  2 * (24 * egloRScale n m) +
                  egloScaleB n m * (((35 + 2 * Fintype.card (PaperBand1DirIdx p.R0) * (4 * max 1 p.R0 + 1) : ℕ) : ℝ) * (m : ℝ) *
                    (8 * (n : ℝ) * ((n / m + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
                dsimp only at hSumT1; linarith
              exact le_trans (mul_le_mul_of_nonneg_left hA hCoeffNN) hBdySmall
      rw [abs_mul, abs_of_nonneg (div_nonneg (spec.hp0 j c₁ hAct) hQPos.le)]
      calc (spec.pCell j c₁ / Qj) * |∑ ij : Fin m × Fin m,
              egloT1Hat hn p.R0 M_dir RB2 D₀ hm a isIm ⟨c₁, ij.1, ij.2⟩ c₂ B₃ *
                (∑ σ₁ : Band1StateSig p.R0, egloQHat hn p.R0 M_dir hm D₀ stj ⟨c₁, ij.1, ij.2⟩ σ₁ a isIm)|
          ≤ (spec.pCell j c₁ / Qj) * (64 * egloRScale n m * qSl1) :=
            mul_le_mul_of_nonneg_left hInner (div_nonneg (spec.hp0 j c₁ hAct) hQPos.le)
        _ = (spec.pCell j c₁ / Qj * qSl1) * (64 * egloRScale n m) := by ring
        _ ≤ ((4 * u_max / c_beta) / ((n : ℝ) ^ 2)) * (64 * egloRScale n m) :=
            mul_le_mul_of_nonneg_right hPickBound (mul_nonneg (by norm_num) (egloRScale_pos (by omega) m).le)
        _ = (4 * u_max / c_beta) * (64 / (n : ℝ)) * egloSScale n m := by
            have : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
            rw [this]; field_simp [hnPos.ne']
  · rw [if_neg hAct, abs_zero]; positivity

/-- Telescoped cumulative bound `|egloWhRho k| ≤ k * M_step` along any trajectory with step bound `M_step`. -/
lemma egloWhRho_cur_abs_le {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hk : k ≤ N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) {M_step : ℝ}
    (hStep : ∀ (j : ℕ) (hj : j < k),
      |egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩
          (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩) c₁ c₂ B₃ -
       egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hj hk)⟩
          (pathPrefix ω ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hj hk)⟩) c₁ c₂ B₃| ≤ M_step) :
    |egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_le hk⟩
        (pathPrefix ω ⟨k, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃| ≤ (k : ℝ) * M_step := by
  induction k with
  | zero =>
    have h0 : egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨0, Nat.lt_succ_of_le hk⟩
        (pathPrefix ω ⟨0, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃ = 0 := by
      unfold egloWhRho; exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
    rw [h0, abs_zero, Nat.cast_zero, zero_mul]
  | succ t ih =>
    have htN : t ≤ N := le_trans (Nat.le_succ t) hk
    have hIH := ih htN fun j hj => hStep j (lt_trans hj (Nat.lt_succ_self t))
    have hLast := hStep t (Nat.lt_succ_self t)
    set cur := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨t, Nat.lt_succ_of_le htN⟩
      (pathPrefix ω ⟨t, Nat.lt_succ_of_le htN⟩) c₁ c₂ B₃
    set nxt := egloWhRho (N := N) hn R0 M_dir RB2 hm C0 uMax eta1 ⟨t + 1, Nat.lt_succ_of_le hk⟩
      (pathPrefix ω ⟨t + 1, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃
    have hTri : |nxt| ≤ |nxt - cur| + |cur| := by
      simpa only [sub_add_cancel] using abs_add_le (nxt - cur) cur
    push_cast; linarith

/-- Telescoped cumulative bound `|egloWhRhoHat k| ≤ k * M_step`. -/
lemma egloWhRhoHat_cur_abs_le {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hk : k ≤ N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (a : NonTrivCharIdx D₀) (isIm : Bool) {M_step : ℝ}
    (hStep : ∀ (j : ℕ) (hj : j < k),
      |egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩
          (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj hk)⟩) c₁ c₂ B₃ a isIm -
       egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hj hk)⟩
          (pathPrefix ω ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hj hk)⟩) c₁ c₂ B₃ a isIm| ≤ M_step) :
    |egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨k, Nat.lt_succ_of_le hk⟩
        (pathPrefix ω ⟨k, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃ a isIm| ≤ (k : ℝ) * M_step := by
  induction k with
  | zero =>
    have h0 : egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨0, Nat.lt_succ_of_le hk⟩
        (pathPrefix ω ⟨0, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃ a isIm = 0 := by
      unfold egloWhRhoHat; exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
    rw [h0, abs_zero, Nat.cast_zero, zero_mul]
  | succ t ih =>
    have htN : t ≤ N := le_trans (Nat.le_succ t) hk
    have hIH := ih htN fun j hj => hStep j (lt_trans hj (Nat.lt_succ_self t))
    have hLast := hStep t (Nat.lt_succ_self t)
    set cur := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨t, Nat.lt_succ_of_le htN⟩
      (pathPrefix ω ⟨t, Nat.lt_succ_of_le htN⟩) c₁ c₂ B₃ a isIm
    set nxt := egloWhRhoHat (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 ⟨t + 1, Nat.lt_succ_of_le hk⟩
      (pathPrefix ω ⟨t + 1, Nat.lt_succ_of_le hk⟩) c₁ c₂ B₃ a isIm
    have hTri : |nxt| ≤ |nxt - cur| + |cur| := by
      simpa only [sub_add_cancel] using abs_add_le (nxt - cur) cur
    push_cast; linarith

/-- Exact `hCreateR` discharge for `egloS_stepDrift_le` from `¬ ruleGloEgloR`! -/
lemma eglo_hCreateR_of_not_egloR (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {c_R c_beta u_max : ℝ} (hcR0 : 0 ≤ c_R) (hcBetaPos : 0 < c_beta) (huMax0 : 0 ≤ u_max)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotR : ¬ ruleGloEgloR p (by omega : 0 < n) M_dir RB2 c_R k pref)
    (c₁ c₂ : PaperRefinedCell p.R0) (hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (hc₂Live : paperRefinedCellIsLive p.R0 c₂) (hkExS : k.1 ≤ egloExitS n p.R0 c₂ B₃.1)
    (hArea1 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * concreteQRef (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
        (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d))
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₁ ≤ u_max)
    (hQDenRatio :
      let hn : 0 < n := by omega
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
      (qSl k.1 c₂ * qSl k.1 B₃.1.cell) / (qSl (k.1 + 1) c₂ * qSl (k.1 + 1) B₃.1.cell) ≤ 3) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
    let qDen := fun t => qSl t c₂ * qSl t B₃.1.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k.1 then
      spec.pCell k.1 c₁ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) else 0
    (pickC1 / qDen (k.1 + 1)) * (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
      |egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃.1 σ -
       egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1
         (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))|) ≤
      (12 * u_max / c_beta) * (c_R / (n : ℝ)) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m := by
  intro hn m hm spec st qSl qDen pickC1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  have hE0 : 0 ≤ (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (egloEClock_pos p n k.1).le _
  by_cases hAct : c₁ ∈ spec.A_cur k.1
  · have hProp := paperRefinedCell_active_properties hkLt hAct
    have hRLive : egloRIsLive p.R0 c₁ c₂ B₃.1 := ⟨hProp.2.2.1, hc₂Live, B₃.isLive⟩
    have hkExR : k.1 ≤ egloExitR n p.R0 c₁ c₂ B₃.1 := le_min hProp.2.2.2 hkExS
    let idx : EgloTripIdx p.R0 M_dir m := (⟨c₁, hProp.1⟩, ⟨c₂, hc₂Fin⟩, B₃)
    have hRLe : (∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
        |egloROpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ -
         egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1 σ₁ σ₂ σ₃|) ≤
        (qSl k.1 c₁ * qSl k.1 c₂ * qSl k.1 B₃.1.cell) *
          (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
      by_contra hGt; push Not at hGt
      exact hNotR ⟨idx, hRLive, hkExR, hGt⟩
    have hSumEq : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
        |egloROpenWt hn p.R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃.1 σ -
         egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1
           (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d))|) =
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloROpen hn p.R0 M_dir RB2 hm st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ -
           egloTR hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1 σ₁ σ₂ σ₃| := by
      rw [← (prod3SigEquiv p.R0).sum_comp]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      rw [egloROpenWt_eq_egloROpen]
      rfl
    rw [hSumEq]
    by_cases hQ0 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) = 0
    · dsimp only [pickC1]; rw [if_pos hAct, hQ0, div_zero, zero_div, zero_mul]; positivity
    · have hQPos : 0 < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hQ0)
      have hC1NE : (paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 :=
        fun h0 => hQ0 (by rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero])
      have hN1Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
      have hqSl1Pos : 0 < qSl k.1 c₁ := Real.exp_pos _
      have hqDenPos : 0 < qDen (k.1 + 1) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hPick0 : 0 ≤ pickC1 := by
        dsimp only [pickC1]; rw [if_pos hAct]
        exact div_nonneg (unifiedStagePCell_nonneg p.R0 M_dir _ c₁) hQPos.le
      have hPickQ : pickC1 * qSl k.1 c₁ ≤ (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
        dsimp only [pickC1]; rw [if_pos hAct]
        have hPCell : spec.pCell k.1 c₁ = unifiedStageCellVelGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hAct
        rw [hPCell]
        have hArea := hArea1 c₁ hProp.1 hC1NE
        have hA : polyArea p.R0 M_dir c₁ ≤ 2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2) := by
          have := (div_le_iff₀ hN1Pos).mp hArea
          rw [le_div_iff₀ (sq_pos_of_pos hnPos)]; linarith
        have hP : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ * qSl k.1 c₁ ≤
            u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl k.1 c₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hU1Le hA (polyArea_nonneg _ _ _) huMax0) hqSl1Pos.le
        have hQ1Lo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl k.1 c₁)) ≤
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) := by
          have hL := hOpenLo c₁ hAct
          unfold concreteQRef concreteQRefGen concreteQHatGen at hL
          have hBeta1' : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k.1 d.1 (c₁.band1Band d) := hBeta1
          have hB := mul_le_mul_of_nonneg_right hBeta1' hqSl1Pos.le
          have hM := mul_le_mul_of_nonneg_left hB hN1Pos.le
          linarith
        calc unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ /
                ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * qSl k.1 c₁
            = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ * qSl k.1 c₁) /
                ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) := by ring
          _ ≤ (u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl k.1 c₁) /
                ((1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl k.1 c₁))) :=
              div_le_div₀ (by positivity) hP (by positivity) hQ1Lo
          _ = (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
              field_simp [hnPos.ne', hN1Pos.ne', hcBetaPos.ne', hqSl1Pos.ne']; ring
      calc (pickC1 / qDen (k.1 + 1)) * _
          ≤ (pickC1 / qDen (k.1 + 1)) *
              ((qSl k.1 c₁ * qSl k.1 c₂ * qSl k.1 B₃.1.cell) *
                (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m)) :=
            mul_le_mul_of_nonneg_left hRLe (div_nonneg hPick0 hqDenPos.le)
        _ = (qDen k.1 / qDen (k.1 + 1)) * (pickC1 * qSl k.1 c₁) *
              (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
            dsimp only [qDen]; ring
        _ ≤ 3 * ((4 * u_max / c_beta) / ((n : ℝ) ^ 2)) *
              (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hQDenRatio hPickQ (mul_nonneg hPick0 hqSl1Pos.le) (by norm_num))
              (mul_nonneg (mul_nonneg hcR0 hE0) (egloRScale_pos (by omega : 2 ≤ n) m).le)
        _ = (12 * u_max / c_beta) * (c_R / (n : ℝ)) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m := by
            have : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
            rw [this]; field_simp [hnPos.ne']; ring
  · dsimp only [pickC1]; rw [if_neg hAct, zero_div, zero_mul]; positivity

/-- Exact `hCreateR` discharge for `egloSHat_stepDrift_le` from `¬ ruleGloEgloRHat`! -/
lemma eglo_hCreateRHat_of_not_egloRHat (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 D₀ : ℕ)
    {c_R c_beta u_max : ℝ} (hcR0 : 0 ≤ c_R) (hcBetaPos : 0 < c_beta) (huMax0 : 0 ≤ u_max)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotRHat : ¬ ruleGloEgloRHat p (by omega : 0 < n) M_dir RB2 D₀ c_R k pref)
    (c₁ c₂ : PaperRefinedCell p.R0) (hc₂Fin : c₂ ∈ paperRefinedCellFinset p.R0 M_dir)
    (B₃ : LiveMicroCellIdx p.R0 M_dir (egloMicroGridM p n))
    (a : NonTrivCharIdx D₀) (isIm : Bool)
    (hc₂Live : paperRefinedCellIsLive p.R0 c₂) (hkExS : k.1 ≤ egloExitS n p.R0 c₂ B₃.1)
    (hArea1 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card ≠ 0 →
      polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ) ≤ 2)
    (hOpenLo : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1).A_cur k.1,
      (1 / 2 : ℝ) * concreteQRef (by omega : 0 < n) p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c ≤
        (((pref (Fin.last k.1)).openSet ∩ paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d))
    (hU1Le : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₁ ≤ u_max)
    (hQDenRatio :
      let hn : 0 < n := by omega
      let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
      (qSl k.1 c₂ * qSl k.1 B₃.1.cell) / (qSl (k.1 + 1) c₂ * qSl (k.1 + 1) B₃.1.cell) ≤ 3) :
    let hn : 0 < n := by omega
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let qSl := fun t c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 t c
    let qDen := fun t => qSl t c₂ * qSl t B₃.1.cell
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k.1 then
      spec.pCell k.1 c₁ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) else 0
    (pickC1 / qDen (k.1 + 1)) * (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
      |egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ a isIm) st c₁ c₂ B₃.1 σ -
       egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1
         (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) a isIm|) ≤
      (12 * u_max / c_beta) * (c_R / (n : ℝ)) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m := by
  intro hn m hm spec st qSl qDen pickC1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSPos : 0 < egloSScale n m := egloSScale_pos (by omega : 2 ≤ n) m
  have hE0 : 0 ≤ (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (egloEClock_pos p n k.1).le _
  by_cases hAct : c₁ ∈ spec.A_cur k.1
  · have hProp := paperRefinedCell_active_properties hkLt hAct
    have hRLive : egloRIsLive p.R0 c₁ c₂ B₃.1 := ⟨hProp.2.2.1, hc₂Live, B₃.isLive⟩
    have hkExR : k.1 ≤ egloExitR n p.R0 c₁ c₂ B₃.1 := le_min hProp.2.2.2 hkExS
    let idx : EgloTripCharIdx p.R0 M_dir D₀ m := ((⟨c₁, hProp.1⟩, ⟨c₂, hc₂Fin⟩, B₃), a, isIm)
    have hRLe : (∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
        |egloRHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ a isIm -
         egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ a isIm|) ≤
        (qSl k.1 c₁ * qSl k.1 c₂ * qSl k.1 B₃.1.cell) *
          (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
      by_contra hGt; push Not at hGt
      exact hNotRHat ⟨idx, hRLive, hkExR, hGt⟩
    have hSumEq : (∑ σ : Fin 3 × PaperBand1DirIdx p.R0 → Bool,
        |egloROpenWt hn p.R0 M_dir RB2 hm (egloCharWeight D₀ a isIm) st c₁ c₂ B₃.1 σ -
         egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1
           (fun d => σ (0, d)) (fun d => σ (1, d)) (fun d => σ (2, d)) a isIm|) =
        ∑ σ₁ : Band1StateSig p.R0, ∑ σ₂ : Band1StateSig p.R0, ∑ σ₃ : Band1StateSig p.R0,
          |egloRHat hn p.R0 M_dir RB2 D₀ hm st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ a isIm -
           egloTRHat hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 k.1 st c₁ c₂ B₃.1 σ₁ σ₂ σ₃ a isIm| := by
      rw [← (prod3SigEquiv p.R0).sum_comp]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
      rw [egloROpenWt_eq_egloRHat]
      rfl
    rw [hSumEq]
    by_cases hQ0 : ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) = 0
    · dsimp only [pickC1]; rw [if_pos hAct, hQ0, div_zero, zero_div, zero_mul]; positivity
    · have hQPos : 0 < ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hQ0)
      have hC1NE : (paperRefinedCellPts hn p.R0 M_dir c₁).card ≠ 0 :=
        fun h0 => hQ0 (by rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero])
      have hN1Pos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
      have hqSl1Pos : 0 < qSl k.1 c₁ := Real.exp_pos _
      have hqDenPos : 0 < qDen (k.1 + 1) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hPick0 : 0 ≤ pickC1 := by
        dsimp only [pickC1]; rw [if_pos hAct]
        exact div_nonneg (unifiedStagePCell_nonneg p.R0 M_dir _ c₁) hQPos.le
      have hPickQ : pickC1 * qSl k.1 c₁ ≤ (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
        dsimp only [pickC1]; rw [if_pos hAct]
        have hPCell : spec.pCell k.1 c₁ = unifiedStageCellVelGen (gridTreeGet certStageGrid)
            (gridTreeGet certValGrid) certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hAct
        rw [hPCell]
        have hArea := hArea1 c₁ hProp.1 hC1NE
        have hA : polyArea p.R0 M_dir c₁ ≤ 2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2) := by
          have := (div_le_iff₀ hN1Pos).mp hArea
          rw [le_div_iff₀ (sq_pos_of_pos hnPos)]; linarith
        have hP : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ * qSl k.1 c₁ ≤
            u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl k.1 c₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hU1Le hA (polyArea_nonneg _ _ _) huMax0) hqSl1Pos.le
        have hQ1Lo : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl k.1 c₁)) ≤
            ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) := by
          have hL := hOpenLo c₁ hAct
          unfold concreteQRef concreteQRefGen concreteQHatGen at hL
          have hBeta1' : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0,
              band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                (certStageOfStep n) M_dir n k.1 d.1 (c₁.band1Band d) := hBeta1
          have hB := mul_le_mul_of_nonneg_right hBeta1' hqSl1Pos.le
          have hM := mul_le_mul_of_nonneg_left hB hN1Pos.le
          linarith
        calc unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ /
                ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * qSl k.1 c₁
            = (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n k.1) c₁ * polyArea p.R0 M_dir c₁ * qSl k.1 c₁) /
                ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) := by ring
          _ ≤ (u_max * (2 * ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) / ((n : ℝ) ^ 2)) * qSl k.1 c₁) /
                ((1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) * (c_beta * qSl k.1 c₁))) :=
              div_le_div₀ (by positivity) hP (by positivity) hQ1Lo
          _ = (4 * u_max / c_beta) / ((n : ℝ) ^ 2) := by
              field_simp [hnPos.ne', hN1Pos.ne', hcBetaPos.ne', hqSl1Pos.ne']; ring
      calc (pickC1 / qDen (k.1 + 1)) * _
          ≤ (pickC1 / qDen (k.1 + 1)) *
              ((qSl k.1 c₁ * qSl k.1 c₂ * qSl k.1 B₃.1.cell) *
                (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m)) :=
            mul_le_mul_of_nonneg_left hRLe (div_nonneg hPick0 hqDenPos.le)
        _ = (qDen k.1 / qDen (k.1 + 1)) * (pickC1 * qSl k.1 c₁) *
              (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
            dsimp only [qDen]; ring
        _ ≤ 3 * ((4 * u_max / c_beta) / ((n : ℝ) ^ 2)) *
              (c_R * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloRScale n m) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hQDenRatio hPickQ (mul_nonneg hPick0 hqSl1Pos.le) (by norm_num))
              (mul_nonneg (mul_nonneg hcR0 hE0) (egloRScale_pos (by omega : 2 ≤ n) m).le)
        _ = (12 * u_max / c_beta) * (c_R / (n : ℝ)) * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloSScale n m := by
            have : egloRScale n m = (n : ℝ) * egloSScale n m := by unfold egloRScale egloSScale; ring
            rw [this]; field_simp [hnPos.ne']; ring
  · dsimp only [pickC1]; rw [if_neg hAct, zero_div, zero_mul]; positivity

/-! ### 3. Depth-1 `E_stk` Deterministic Corollaries & Triple-Count Bounds -/

lemma band3CollinearPairs_le_24_sq_log {n RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v S₁ S₂ : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnPos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  have hMono : band3CollinearPairs RB2 v S₁ S₂ ≤ band3CollinearPairs RB2 v Finset.univ Finset.univ := by
    unfold band3CollinearPairs
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _)))
  have hUnivEq : (Finset.univ : Finset (Fin n × Fin n)) =
      Finset.univ.filter fun pt : Fin n × Fin n => 0 ≤ pt.1.1 ∧ pt.1.1 < 0 + n ∧ 0 ≤ pt.2.1 ∧ pt.2.1 < 0 + n := by
    ext pt; simp [pt.1.2, pt.2.2]
  have hBoxU := band3CollinearPairs_box_univ_le (by omega : 2 ≤ n) hRB2 hn 0 0 v
  rw [← hUnivEq] at hBoxU
  have hDivLe : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le (by exact_mod_cast hRB2)
  have hSqLe : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
    have h1 : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg hnPos.le (Nat.cast_nonneg (α := ℝ) RB2)]) hDivLe
    nlinarith [sq_nonneg (n : ℝ)]
  have hMonoR : (band3CollinearPairs RB2 v S₁ S₂ : ℝ) ≤ (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by
    exact_mod_cast hMono
  nlinarith [sq_nonneg (n : ℝ)]

lemma band3CollinearPairs_stateSum_open_open {n R0 : ℕ} (RB2 : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n)
    (A B : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v (st.openSet ∩ A) (st.openSet ∩ B) : ℝ) =
      ∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
        (band3CollinearPairs RB2 v (stateLabeledOpenSet st A σ₁) (stateLabeledOpenSet st B σ₂) : ℝ) := by
  have hPart : ∀ S : Finset (Fin n × Fin n),
      st.openSet ∩ S = Finset.univ.biUnion (fun σ : Band1StateSig R0 => stateLabeledOpenSet st S σ) := fun S => by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun h => ⟨siteStateSig st u, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hDisj : ∀ S : Finset (Fin n × Fin n),
      ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
        (fun σ => stateLabeledOpenSet st S σ) := fun S σ₁ _ σ₂ _ hNe =>
    Finset.disjoint_left.mpr fun u h1 h2 =>
      hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hPart A, hPart B]
  exact_mod_cast band3CollinearPairs_biUnion RB2 v Finset.univ (fun σ => stateLabeledOpenSet st A σ) (hDisj A)
    Finset.univ (fun σ => stateLabeledOpenSet st B σ) (hDisj B)

lemma band3CollinearPairs_stateSum_placed_open {n R0 : ℕ} (RB2 : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n)
    (P B : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v P (st.openSet ∩ B) : ℝ) =
      ∑ σ₂ : Band1StateSig R0,
        (band3CollinearPairs RB2 v P (stateLabeledOpenSet st B σ₂) : ℝ) := by
  have hPart : st.openSet ∩ B = Finset.univ.biUnion (fun σ : Band1StateSig R0 => stateLabeledOpenSet st B σ) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun h => ⟨siteStateSig st u, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hDisj : ((Finset.univ : Finset (Band1StateSig R0)) : Set (Band1StateSig R0)).PairwiseDisjoint
      (fun σ => stateLabeledOpenSet st B σ) := fun σ₁ _ σ₂ _ hNe =>
    Finset.disjoint_left.mpr fun u h1 h2 =>
      hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hBi := band3CollinearPairs_biUnion RB2 v ({0} : Finset (Fin 1)) (fun _ => P) (by simp)
    Finset.univ (fun σ => stateLabeledOpenSet st B σ) hDisj
  rw [Finset.singleton_biUnion, ← hPart] at hBi
  simpa only [Finset.sum_singleton] using (by exact_mod_cast hBi : (band3CollinearPairs RB2 v P (st.openSet ∩ B) : ℝ) = _)

/-- `M_v` bound for `R_k / R̂_k` (and `openTripCard` per-vertex bound) from `hStk3`! -/
lemma eglo_Mv_R_le_of_hStk3 {n k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    {C0 uMax eta1 ε_X : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c₁ c₂ : PaperRefinedCell R0)
    (v : Fin n × Fin n)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) ^ 2 * ε_X ≤ 8)
    (hStk3 : ∀ σ₁ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := by omega
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    (band3CollinearPairs RB2 v
      (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
      32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂ := by
  intro hn qSl
  rw [band3CollinearPairs_stateSum_open_open]
  set T : ℝ := (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
  have hTLe : T ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
  have hq1Pos : 0 < qSl c₁ := Real.exp_pos _
  have hq2Pos : 0 < qSl c₂ := Real.exp_pos _
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hEach : ∀ σ₁ σ₂ : Band1StateSig R0,
      (band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) ≤
      T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) * (qSl c₁ * qSl c₂) +
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂ := fun σ₁ σ₂ => by
    have h := (abs_le.mp (hStk3 σ₁ σ₂)).2
    linarith
  have hSum1 : (∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
      T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) * (qSl c₁ * qSl c₂)) ≤
      24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂ := by
    have hEq : (∑ σ₁, ∑ σ₂, T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) * (qSl c₁ * qSl c₂)) =
        T * ((∑ σ₁, band1SigProbStep M_dir n k c₁ σ₁) * (∑ σ₂, band1SigProbStep M_dir n k c₂ σ₂)) * (qSl c₁ * qSl c₂) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hEq]
    have hP1 : (∑ σ₁, band1SigProbStep M_dir n k c₁ σ₁) * (∑ σ₂, band1SigProbStep M_dir n k c₂ σ₂) ≤ 1 := by
      have h1 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) c₁
      have h2 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) c₂
      have h20 : 0 ≤ ∑ σ₂, band1SigProbStep M_dir n k c₂ σ₂ := Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1
      exact (mul_le_mul h1 h2 h20 zero_le_one).trans (le_of_eq (mul_one 1))
    have hT0 : 0 ≤ T := Nat.cast_nonneg _
    have hM := mul_le_mul hTLe hP1 (mul_nonneg (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1)) (by positivity)
    rw [mul_one] at hM
    have := mul_le_mul_of_nonneg_right hM (mul_nonneg hq1Pos.le hq2Pos.le)
    linarith
  have hSum2 : (∑ _σ₁ : Band1StateSig R0, ∑ _σ₂ : Band1StateSig R0,
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂) ≤
      8 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hEq : (Fintype.card (Band1StateSig R0) : ℝ) * ((Fintype.card (Band1StateSig R0) : ℝ) *
        (ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂)) =
        ((Fintype.card (Band1StateSig R0) : ℝ) ^ 2 * ε_X) * (((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := by ring
    rw [hEq]
    have := mul_le_mul_of_nonneg_right hεSmall (by positivity : 0 ≤ ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂)
    linarith
  calc ∑ σ₁, ∑ σ₂, _
      ≤ ∑ σ₁, ∑ σ₂, (T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) * (qSl c₁ * qSl c₂) +
          ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂) :=
        Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => hEach σ₁ σ₂
    _ = (∑ σ₁, ∑ σ₂, T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k c₂ σ₂) * (qSl c₁ * qSl c₂)) +
        (∑ _σ₁ : Band1StateSig R0, ∑ _σ₂ : Band1StateSig R0,
          ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) * qSl c₁ * qSl c₂) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- `M_w` (and `M_p` / `M_create`) bound for `R_k / R̂_k / S_k / Ŝ_k` from `hStk2`! -/
lemma eglo_Mw_R_le_of_hStk2 {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    {C0 uMax eta1 ε_X : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c₁ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (w : Fin n × Fin n)
    (hScaleLeSq : egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2))
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) ^ 2 * ε_X ≤ 1)
    (hStk2 : ∀ σ₁ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) σ₃) : ℝ) -
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_X * ((band3CollinearPairs RB2 w
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell) :
    let hn : 0 < n := by omega
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    (band3CollinearPairs RB2 w
      (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃) : ℝ) ≤
      52 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl B₃.cell := by
  intro hn qSl
  rw [band3CollinearPairs_stateSum_open_open]
  set T : ℝ := (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)
  have hTLe : T ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
  have hq1Pos : 0 < qSl c₁ := Real.exp_pos _
  have hq3Pos : 0 < qSl B₃.cell := Real.exp_pos _
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hEach : ∀ σ₁ σ₃ : Band1StateSig R0,
      (band3CollinearPairs RB2 w
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) ≤
      T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) * (qSl c₁ * qSl B₃.cell) +
      ε_X * (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell := fun σ₁ σ₃ => by
    have h := (abs_le.mp (hStk2 σ₁ σ₃)).2; linarith
  have hSum1 : (∑ σ₁ : Band1StateSig R0, ∑ σ₃ : Band1StateSig R0,
      T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) * (qSl c₁ * qSl B₃.cell)) ≤
      24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl B₃.cell := by
    have hEq : (∑ σ₁, ∑ σ₃, T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) * (qSl c₁ * qSl B₃.cell)) =
        T * ((∑ σ₁, band1SigProbStep M_dir n k c₁ σ₁) * (∑ σ₃, band1SigProbStep M_dir n k B₃.cell σ₃)) * (qSl c₁ * qSl B₃.cell) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hEq]
    have hP1 : (∑ σ₁, band1SigProbStep M_dir n k c₁ σ₁) * (∑ σ₃, band1SigProbStep M_dir n k B₃.cell σ₃) ≤ 1 := by
      have h1 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) c₁
      have h3 := sum_band1SigProbStep_le_one (R0 := R0) (M_dir := M_dir) (n := n) (k := k) B₃.cell
      have h30 : 0 ≤ ∑ σ₃, band1SigProbStep M_dir n k B₃.cell σ₃ := Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1
      exact (mul_le_mul h1 h3 h30 zero_le_one).trans (le_of_eq (mul_one 1))
    have hM := mul_le_mul hTLe hP1 (mul_nonneg (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds _ _).1)) (by positivity)
    rw [mul_one] at hM
    have := mul_le_mul_of_nonneg_right hM (mul_nonneg hq1Pos.le hq3Pos.le)
    linarith
  have hSum2 : (∑ _σ₁ : Band1StateSig R0, ∑ _σ₃ : Band1StateSig R0,
      ε_X * (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) ≤
      28 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl B₃.cell := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hBr : T + egloScaleB n m * Real.log (n : ℝ) ≤ 28 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hScaleLeSq hLogNN; linarith
    have hEq : (Fintype.card (Band1StateSig R0) : ℝ) * ((Fintype.card (Band1StateSig R0) : ℝ) *
        (ε_X * (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell)) =
        ((Fintype.card (Band1StateSig R0) : ℝ) ^ 2 * ε_X) * ((T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) := by ring
    rw [hEq]
    have hBrNN : 0 ≤ (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (egloScaleB_pos n m).le hLogNN)) hq1Pos.le) hq3Pos.le
    have h1 := (mul_le_mul_of_nonneg_right hεSmall hBrNN).trans (le_of_eq (one_mul _))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBr hq1Pos.le) hq3Pos.le
    linarith
  calc ∑ σ₁, ∑ σ₃, _
      ≤ ∑ σ₁, ∑ σ₃, (T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) * (qSl c₁ * qSl B₃.cell) +
          ε_X * (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) :=
        Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₃ _ => hEach σ₁ σ₃
    _ = (∑ σ₁, ∑ σ₃, T * (band1SigProbStep M_dir n k c₁ σ₁ * band1SigProbStep M_dir n k B₃.cell σ₃) * (qSl c₁ * qSl B₃.cell)) +
        (∑ _σ₁ : Band1StateSig R0, ∑ _σ₃ : Band1StateSig R0,
          ε_X * (T + egloScaleB n m * Real.log (n : ℝ)) * qSl c₁ * qSl B₃.cell) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- `M_v` bound for `S_k / Ŝ_k` (and `hB3Cap` / `placedTripCard` / `allPlacedTripCard` per-vertex bound) from `hStkS3`! -/
lemma eglo_Mv_S_le_of_hStkS3 {n k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) {C0 uMax eta1 ε_Y : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c₁ c₂ : PaperRefinedCell R0)
    (v : Fin n × Fin n)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) * ε_Y ≤ 1)
    (hStkS3 : ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := by omega
    let qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
    (band3CollinearPairs RB2 v
      (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
      7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl2 := by
  intro hn qSl2
  rw [band3CollinearPairs_stateSum_placed_open]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hq2Pos : 0 < qSl2 := Real.exp_pos _
  set ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
  set T : ℝ := (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
  have hρ1Le : ρ1 ≤ 320000 / (n : ℝ) :=
    div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hk c₁) hnPos.le
  have hρ1NN : 0 ≤ ρ1 := div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le
  have hTLe : T ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
  have hρT : ρ1 * T ≤ 7680000 * ((n : ℝ) * Real.log (n : ℝ)) := by
    calc ρ1 * T ≤ (320000 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
          mul_le_mul hρ1Le hTLe (Nat.cast_nonneg _) (by positivity)
      _ = 7680000 * ((n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnPos.ne']; ring
  have hEach : ∀ σ₂ : Band1StateSig R0,
      (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) ≤
      (ρ1 * T) * band1SigProbStep M_dir n k c₂ σ₂ * qSl2 +
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl2 := fun σ₂ => by
    have h := (abs_le.mp (hStkS3 σ₂)).2; linarith
  have hSum1 : (∑ σ₂ : Band1StateSig R0, (ρ1 * T) * band1SigProbStep M_dir n k c₂ σ₂ * qSl2) ≤
      7680000 * ((n : ℝ) * Real.log (n : ℝ)) * qSl2 := by
    have hEq : (∑ σ₂ : Band1StateSig R0, (ρ1 * T) * band1SigProbStep M_dir n k c₂ σ₂ * qSl2) =
        (ρ1 * T) * (∑ σ₂, band1SigProbStep M_dir n k c₂ σ₂) * qSl2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hEq]
    have hM := (mul_le_mul hρT (sum_band1SigProbStep_le_one (M_dir := M_dir) (n := n) (k := k) c₂)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k) c₂ _).1) (by positivity)).trans (le_of_eq (mul_one _))
    exact mul_le_mul_of_nonneg_right hM hq2Pos.le
  have hSum2 : (∑ _σ₂ : Band1StateSig R0, ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl2) ≤
      ((n : ℝ) * Real.log (n : ℝ)) * qSl2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hEq : (Fintype.card (Band1StateSig R0) : ℝ) * (ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl2) =
        ((Fintype.card (Band1StateSig R0) : ℝ) * ε_Y) * (((n : ℝ) * Real.log (n : ℝ)) * qSl2) := by ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right hεSmall (by positivity)).trans (le_of_eq (one_mul _))
  calc ∑ σ₂, _
      ≤ ∑ σ₂, ((ρ1 * T) * band1SigProbStep M_dir n k c₂ σ₂ * qSl2 + ε_Y * ((n : ℝ) * Real.log (n : ℝ)) * qSl2) :=
        Finset.sum_le_sum fun σ₂ _ => hEach σ₂
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ _ := by linarith

/-- `M_w` bound for `S_k / Ŝ_k` from `hStkS2`! -/
lemma eglo_Mw_S_le_of_hStkS2 {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) {C0 uMax eta1 ε_Y : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c₁ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (w : Fin n × Fin n)
    (hScaleLeSq : egloScaleB n m ≤ 4 * ((n : ℝ) ^ 2))
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) * ε_Y ≤ 1)
    (hStkS2 : ∀ σ₃ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (stateLabeledOpenSet st (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) σ₃) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) : ℝ) *
          (band1SigProbStep M_dir n k B₃.cell σ₃ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
      ε_Y * (((band3CollinearPairs RB2 w
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell) :
    let hn : 0 < n := by omega
    let qSl3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell
    (band3CollinearPairs RB2 w
      (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
      (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃) : ℝ) ≤
      7680028 * ((n : ℝ) * Real.log (n : ℝ)) * qSl3 := by
  intro hn qSl3
  rw [band3CollinearPairs_stateSum_placed_open]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hq3Pos : 0 < qSl3 := Real.exp_pos _
  set ρ1 : ℝ := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)
  set T : ℝ := (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm B₃) : ℝ)
  have hρ1Le : ρ1 ≤ 320000 / (n : ℝ) :=
    div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hk c₁) hnPos.le
  have hTLe : T ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
  have hρT : ρ1 * T ≤ 7680000 * ((n : ℝ) * Real.log (n : ℝ)) := by
    calc ρ1 * T ≤ (320000 / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
          mul_le_mul hρ1Le hTLe (Nat.cast_nonneg _) (by positivity)
      _ = 7680000 * ((n : ℝ) * Real.log (n : ℝ)) := by field_simp [hnPos.ne']; ring
  have hBr : (T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ) ≤ 28 * ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hScaleLeSq hLogNN
    rw [div_le_iff₀ hnPos]; nlinarith
  have hEach : ∀ σ₃ : Band1StateSig R0,
      (band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) ≤
      (ρ1 * T) * band1SigProbStep M_dir n k B₃.cell σ₃ * qSl3 +
      ε_Y * ((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3 := fun σ₃ => by
    have h := (abs_le.mp (hStkS2 σ₃)).2; linarith
  have hSum1 : (∑ σ₃ : Band1StateSig R0, (ρ1 * T) * band1SigProbStep M_dir n k B₃.cell σ₃ * qSl3) ≤
      7680000 * ((n : ℝ) * Real.log (n : ℝ)) * qSl3 := by
    have hEq : (∑ σ₃, (ρ1 * T) * band1SigProbStep M_dir n k B₃.cell σ₃ * qSl3) =
        (ρ1 * T) * (∑ σ₃, band1SigProbStep M_dir n k B₃.cell σ₃) * qSl3 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hEq]
    have hM := (mul_le_mul hρT (sum_band1SigProbStep_le_one (M_dir := M_dir) (n := n) (k := k) B₃.cell)
      (Finset.sum_nonneg fun _ _ => (band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k) B₃.cell _).1) (by positivity)).trans (le_of_eq (mul_one _))
    exact mul_le_mul_of_nonneg_right hM hq3Pos.le
  have hSum2 : (∑ _σ₃ : Band1StateSig R0, ε_Y * ((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3) ≤
      28 * ((n : ℝ) * Real.log (n : ℝ)) * qSl3 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hEq : (Fintype.card (Band1StateSig R0) : ℝ) * (ε_Y * ((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3) =
        ((Fintype.card (Band1StateSig R0) : ℝ) * ε_Y) * (((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3) := by ring
    rw [hEq]
    have hBrNN : 0 ≤ ((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3 :=
      mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (egloScaleB_pos n m).le hLogNN)) hnPos.le) hq3Pos.le
    exact le_trans ((mul_le_mul_of_nonneg_right hεSmall hBrNN).trans (le_of_eq (one_mul _)))
      (mul_le_mul_of_nonneg_right hBr hq3Pos.le)
  calc ∑ σ₃, _
      ≤ ∑ σ₃, ((ρ1 * T) * band1SigProbStep M_dir n k B₃.cell σ₃ * qSl3 +
          ε_Y * ((T + egloScaleB n m * Real.log (n : ℝ)) / (n : ℝ)) * qSl3) :=
        Finset.sum_le_sum fun σ₃ _ => hEach σ₃
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ _ := by linarith

/-- Partition `st.placed` across `paperRefinedCellFinset` to bound `band3CollinearPairs RB2 v st.placed (st.openSet ∩ C)`! -/
lemma band3CollinearPairs_placed_eq_sum_cells {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (v : Fin n × Fin n)
    (S : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v st.placed S : ℝ) =
      ∑ c' ∈ paperRefinedCellFinset R0 M_dir,
        (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c') S : ℝ) := by
  have hPart : st.placed = (paperRefinedCellFinset R0 M_dir).biUnion
      (fun c' => st.placed ∩ paperRefinedCellPts hn R0 M_dir c') := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hu
      exact ⟨paperRefinedCellOfPt hn R0 M_dir u, paperRefinedCellOfPt_mem_finset hn R0 M_dir u,
        hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hDisj : ((paperRefinedCellFinset R0 M_dir) : Set (PaperRefinedCell R0)).PairwiseDisjoint
      (fun c' => st.placed ∩ paperRefinedCellPts hn R0 M_dir c') := fun a _ b _ hNe =>
    (paperRefinedCellPts_disjoint hn R0 M_dir hNe).mono Finset.inter_subset_right Finset.inter_subset_right
  have hBi := band3CollinearPairs_biUnion RB2 v (paperRefinedCellFinset R0 M_dir)
    (fun c' => st.placed ∩ paperRefinedCellPts hn R0 M_dir c') hDisj
    ({0} : Finset (Fin 1)) (fun _ => S) (by simp)
  rw [← hPart, Finset.singleton_biUnion] at hBi
  simpa only [Finset.sum_singleton] using (by exact_mod_cast hBi : (band3CollinearPairs RB2 v st.placed S : ℝ) = _)

/-! ### 4. Live-Window Hazard Lower-Bound Helpers (`band1LiveOpen` & `band2CornerGrazingLive`) -/

/-- Exact live-window generalization of `concretePaperSpecFull_hCancel_of_pointwiseY`! -/
theorem concretePaperSpecFull_hCancel_live_of_pointwiseY {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 δ_Y : ℝ}
    (hδSmall : 2 * (n : ℝ) * δ_Y ≤ 1 / 2)
    (hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (hcLive : paperRefinedCellIsLive R0 c)
    (hjEx : j ≤ paperRefinedCellExitTick n R0 c)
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
  have hPerStep : ∀ i ∈ Finset.range j,
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 i c * (Real.log (n : ℝ) / (n : ℝ)) - δ_Y ≤
        extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z := by
    intro i hi
    have hiLt : i < j := Finset.mem_range.mp hi
    have hzLive : z ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts i :=
      mem_livePts_of_live_le_exitTick hn C0 uMax eta1 hcLive (le_trans hiLt.le hjEx) hz
    unfold extHLo
    refine le_trans ?_ (le_max_right _ _)
    unfold pSubLive; rw [if_pos hzLive]
    change _ ≤ concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z * (Real.log (n : ℝ) / (n : ℝ)) +
      concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 i z - δ_Y
    unfold concretePSubGen; dsimp only; rw [hCellZ]; linarith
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
  have hStepUpper : ∀ i ∈ Finset.range j,
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (i + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 i c) * Real.log (n : ℝ) ≤
        20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) +
        extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z +
        δ_Y + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    intro i hi
    have hSub := (concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) i c).2
    have hBar := hPerStep i hi
    unfold concreteHLowMax at hSub; linarith
  have hSumUpper : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c * Real.log (n : ℝ) ≤
      20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) +
      (∑ i ∈ Finset.range j, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z) + 1 := by
    rw [hTele]
    calc ∑ i ∈ Finset.range j, _
        ≤ ∑ i ∈ Finset.range j,
            (20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) +
              extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z +
              (δ_Y + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))) :=
          Finset.sum_le_sum fun i hi => by linarith [hStepUpper i hi]
      _ = (j : ℝ) * (20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ)) +
          (∑ i ∈ Finset.range j, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z) +
          (j : ℝ) * (δ_Y + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) +
          (∑ i ∈ Finset.range j, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y i z) + 1 := by
          have hEq1 : (j : ℝ) * (20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ)) =
              20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by ring
          have hRem1 : (j : ℝ) * δ_Y ≤ 1 / 2 := by
            by_cases hδ0 : 0 ≤ δ_Y
            · nlinarith
            · nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hRem2 : (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) ≤ 1 / 2 := by
            have hLip0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
            have hId : (2 * (n : ℝ)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) =
                certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := by field_simp [hnPos.ne']
            calc (j : ℝ) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))
                ≤ (2 * (n : ℝ)) * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) :=
                  mul_le_mul_of_nonneg_right hjLe2n (by positivity)
              _ = certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) := hId
              _ ≤ 1 / 2 := hLipSmall
          rw [hEq1]; linarith
  unfold concreteQSlHatGen
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Exact `hHazTrack` discharge for `concretePaperSpecFull_band1LiveOpen_firstFailure_tail` (`E_b3 = 1`)! -/
theorem concretePaperSpecFull_hHazTrack_band1LiveOpen {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 δ_Y : ℝ}
    (hδSmall : 2 * (n : ℝ) * δ_Y ≤ 1 / 2)
    (hLipSmall : certAlphaDiscStepLip * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (hB3Pt : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))) (ω), j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_Y)
    (k : ℕ) (hk : k < Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R0) (_hcFin : c ∈ paperRefinedCellFinset R0 M_dir)
    (hcLive : paperRefinedCellIsLive R0 c) (hkEx : k ≤ paperRefinedCellExitTick n R0 c) :
    ∃ h_lo : ℕ → (Fin n × Fin n) → ℝ,
      (∀ (j : ℕ) (hj : j < k)
        (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
        j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le (lt_trans hj hk).le⟩
        ∀ v ∈ paperRefinedCellPts hn R0 M_dir c, v ∈ st.openSet →
          h_lo j v ≤ hLowLive spec j v + band3DelProb spec j st v + pSubLive spec j v) ∧
      (∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ j ∈ Finset.range k, h_lo j v)) ≤
          Real.exp (1 : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) := by
  have hn : 0 < n := by omega
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  refine ⟨fun j v => hLowLive spec j v + extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j v, ?_, ?_⟩
  · dsimp only
    intro j hj ω hjI v _ hvO
    have hExt := extHLo_le_band3_add_pSubLive hn R0 M_dir RB2 j _ v
      (hB3Pt j (lt_trans hj hk) ω hjI v hvO)
    linarith
  · intro v hv
    have hLowEq : ∀ j ∈ Finset.range k,
        hLowLive spec j v = 20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) := fun j hj => by
      have hjLt : j < k := Finset.mem_range.mp hj
      have hvLive : v ∈ spec.livePts j :=
        mem_livePts_of_live_le_exitTick hn C0 uMax eta1 hcLive (le_trans hjLt.le hkEx) hv
      unfold hLowLive; rw [if_pos hvLive]; rfl
    have hSumEq : (∑ j ∈ Finset.range k, (hLowLive spec j v + extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j v)) =
        20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) +
        ∑ j ∈ Finset.range k, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j v := by
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl hLowEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hSumEq, neg_add, Real.exp_add]
    have hC := concretePaperSpecFull_hCancel_live_of_pointwiseY hn3 R0 M_dir RB2
      (C0 := C0) (uMax := uMax) (eta1 := eta1) hδSmall hLipSmall k hk c hcLive hkEx v hv
    calc Real.exp (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
            Real.exp (-(∑ j ∈ Finset.range k, extHLo hn R0 M_dir RB2 C0 uMax eta1 δ_Y j v))
        ≤ Real.exp (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
            (Real.exp (1 : ℝ) * Real.exp (20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) :=
            mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = Real.exp (1 : ℝ) *
            (Real.exp (-(20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
              Real.exp (20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by ring
      _ = Real.exp (1 : ℝ) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-! ### 5. Conditional Bad-Step Union-Bound Helpers & Global Raw-Diff Caps -/

lemma oneStepWeight_pos_imp_pick_open {n k R0 M_dir RB2 : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (s : OneStepOutcome n (PaperBand1LineIdx n R0))
    (hPos : 0 < oneStepWeight (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st s) :
    s.1 ∈ st.openSet := by
  by_contra hNot
  have h0 : oneStepWeight (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st s = 0 := by
    unfold oneStepWeight
    have hPick0 : oneStepPickProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st s.1 = 0 := by
      unfold oneStepPickProb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg (fun h => hNot (Finset.mem_inter.mp h).1)]
    rw [hPick0, zero_mul, zero_mul]
  linarith

/-- Union-bound conditional bad-step helper for any 2-cell (`S_k / Ŝ_k`) observable event! -/
lemma condExp_badIndicator_of_cellAff_le2 {n N k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hk : k < N)
    (C0 uMax eta1 : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (c₂ c₃ : PaperRefinedCell R0) {B_aff p_cell : ℝ}
    (P_bad : FullProcessState n (PaperBand1LineIdx n R0) → Prop)
    (hGoodImp : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
      let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c
      s.1 ∈ st.openSet →
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / qSl c₂ ≤ B_aff →
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / qSl c₃ ≤ B_aff →
      ¬ P_bad st')
    (hBad2 :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂
      μ.condExp ℱ k (fun ω' => if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) ω ≤ p_cell)
    (hBad3 :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₃
      μ.condExp ℱ k (fun ω' => if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0) ω ≤ p_cell) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    μ.condExp ℱ k (badIndicator (fun ω' => P_bad (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩))) ω ≤ 2 * p_cell := by
  intro spec μ ℱ
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂
  set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₃
  unfold badIndicator
  dsimp only at hBad2 hBad3
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if P_bad s' then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if B_aff < ((cellAffectedSet st s' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0)
    ω hFib hNotAb hNonempty] at hBad2
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if B_aff < ((cellAffectedSet st s' (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0)
    ω hFib hNotAb hNonempty] at hBad3
  have hEach : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      oneStepWeight spec k st s * (if P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then (1 : ℝ) else 0) ≤
      oneStepWeight spec k st s *
        (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) +
      oneStepWeight spec k st s *
        (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0) := fun s => by
    have hwNN := oneStepWeight_nonneg spec k st s
    by_cases hw0 : oneStepWeight spec k st s = 0
    · simp [hw0]
    · have hwPos : 0 < oneStepWeight spec k st s := lt_of_le_of_ne hwNN (Ne.symm hw0)
      have hsO : s.1 ∈ st.openSet := oneStepWeight_pos_imp_pick_open hn C0 uMax eta1 st s hwPos
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hwNN
      by_cases hP : P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
      · rw [if_pos hP]
        by_cases h2 : B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2
        · rw [if_pos h2]; split_ifs <;> norm_num
        · rw [if_neg h2]
          by_cases h3 : B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
              (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3
          · rw [if_pos h3]; norm_num
          · exfalso; exact hGoodImp s hsO (not_lt.mp h2) (not_lt.mp h3) hP
      · rw [if_neg hP]; split_ifs <;> norm_num
  calc ∑ s, oneStepWeight spec k st s * (if P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then (1 : ℝ) else 0)
      ≤ ∑ s, (oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) +
          oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun s _ => hEach s
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ 2 * p_cell := by linarith

/-- Union-bound conditional bad-step helper for any 3-cell (`R_k / R̂_k`) observable event! -/
lemma condExp_badIndicator_of_cellAff_le3 {n N k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hk : k < N)
    (C0 uMax eta1 : ℝ)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (c₁ c₂ c₃ : PaperRefinedCell R0) {B_aff p_cell : ℝ}
    (P_bad : FullProcessState n (PaperBand1LineIdx n R0) → Prop)
    (hGoodImp : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
      let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c
      s.1 ∈ st.openSet →
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / qSl c₁ ≤ B_aff →
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / qSl c₂ ≤ B_aff →
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / qSl c₃ ≤ B_aff →
      ¬ P_bad st')
    (hBad1 :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁
      μ.condExp ℱ k (fun ω' => if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1 then (1 : ℝ) else 0) ω ≤ p_cell)
    (hBad2 :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂
      μ.condExp ℱ k (fun ω' => if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) ω ≤ p_cell)
    (hBad3 :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      let q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₃
      μ.condExp ℱ k (fun ω' => if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0) ω ≤ p_cell) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    μ.condExp ℱ k (badIndicator (fun ω' => P_bad (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩))) ω ≤ 3 * p_cell := by
  intro spec μ ℱ
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  set st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
  set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₁
  set q2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₂
  set q3 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c₃
  unfold badIndicator
  dsimp only at hBad1 hBad2 hBad3
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if P_bad s' then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if B_aff < ((cellAffectedSet st s' (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1 then (1 : ℝ) else 0)
    ω hFib hNotAb hNonempty] at hBad1
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if B_aff < ((cellAffectedSet st s' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0)
    ω hFib hNotAb hNonempty] at hBad2
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => if B_aff < ((cellAffectedSet st s' (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0)
    ω hFib hNotAb hNonempty] at hBad3
  have hEach : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      oneStepWeight spec k st s * (if P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then (1 : ℝ) else 0) ≤
      oneStepWeight spec k st s *
        (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1 then (1 : ℝ) else 0) +
      oneStepWeight spec k st s *
        (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) +
      oneStepWeight spec k st s *
        (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0) := fun s => by
    have hwNN := oneStepWeight_nonneg spec k st s
    by_cases hw0 : oneStepWeight spec k st s = 0
    · simp [hw0]
    · have hwPos : 0 < oneStepWeight spec k st s := lt_of_le_of_ne hwNN (Ne.symm hw0)
      have hsO : s.1 ∈ st.openSet := oneStepWeight_pos_imp_pick_open hn C0 uMax eta1 st s hwPos
      rw [← mul_add, ← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hwNN
      by_cases hP : P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
      · rw [if_pos hP]
        by_cases h1 : B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
            (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1
        · rw [if_pos h1]; split_ifs <;> norm_num
        · rw [if_neg h1]
          by_cases h2 : B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
              (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2
          · rw [if_pos h2]; split_ifs <;> norm_num
          · rw [if_neg h2]
            by_cases h3 : B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3
            · rw [if_pos h3]; norm_num
            · exfalso; exact hGoodImp s hsO (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3) hP
      · rw [if_neg hP]; split_ifs <;> norm_num
  calc ∑ s, oneStepWeight spec k st s * (if P_bad (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then (1 : ℝ) else 0)
      ≤ ∑ s, (oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1 then (1 : ℝ) else 0) +
          oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0) +
          oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun s _ => hEach s
    _ = (∑ s, oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) / q1 then (1 : ℝ) else 0)) +
          (∑ s, oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) / q2 then (1 : ℝ) else 0)) +
          (∑ s, oneStepWeight spec k st s *
            (if B_aff < ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
                (paperRefinedCellPts hn R0 M_dir c₃)).card : ℝ) / q3 then (1 : ℝ) else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * p_cell := by linarith

/-! ### 6. Symmetry & Trip-Card / `hB3Cap` Wrappers for `ConcreteGloRSTail` -/

lemma eglo_hStk1_of_hStk2 {n k R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {C0 uMax eta1 ε_X : ℝ} (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (p : Fin n × Fin n)
    (σ₂ σ₃ : Band1StateSig R0)
    (h : |(band3CollinearPairs RB2 p
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂)
            (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) : ℝ) -
          (band3CollinearPairs RB2 p
            (paperRefinedCellPts hn R0 M_dir c₂)
            (microSubCellPts hn R0 M_dir hm B₃) : ℝ) *
            (band1SigProbStep M_dir n k c₂ σ₂ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
            (band1SigProbStep M_dir n k B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
        ε_X * ((band3CollinearPairs RB2 p
            (paperRefinedCellPts hn R0 M_dir c₂)
            (microSubCellPts hn R0 M_dir hm B₃) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) :
    |(band3CollinearPairs RB2 p
        (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
      (band3CollinearPairs RB2 p
        (microSubCellPts hn R0 M_dir hm B₃)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
        (band1SigProbStep M_dir n k c₂ σ₂ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
        (band1SigProbStep M_dir n k B₃.cell σ₃ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
    ε_X * ((band3CollinearPairs RB2 p
        (microSubCellPts hn R0 M_dir hm B₃)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell := by
  simpa only [band3CollinearPairs_symm RB2 p] using h

lemma eglo_hStk1Res_of_hStk2Res {n k R0 M_dir RB2 D₀ m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {C0 uMax eta1 ε_X : ℝ} (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) (p : Fin n × Fin n)
    (σ₂ σ₃ : Band1StateSig R0) (r : Fin D₀ × Fin D₀)
    (h : |(band3CollinearPairs RB2 p
            (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂)
            (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r) : ℝ) -
          (band3CollinearPairs RB2 p
            (paperRefinedCellPts hn R0 M_dir c₂)
            (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) *
            (band1SigProbStep M_dir n k c₂ σ₂ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
            (band1SigProbStep M_dir n k B₃.cell σ₃ *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
        ε_X * ((band3CollinearPairs RB2 p
            (paperRefinedCellPts hn R0 M_dir c₂)
            (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell) :
    |(band3CollinearPairs RB2 p
        (residueSubFinset D₀ (stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B₃) σ₃) r)
        (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂) σ₂) : ℝ) -
      (band3CollinearPairs RB2 p
        (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) *
        (band1SigProbStep M_dir n k c₂ σ₂ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
        (band1SigProbStep M_dir n k B₃.cell σ₃ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell)| ≤
    ε_X * ((band3CollinearPairs RB2 p
        (residueSubFinset D₀ (microSubCellPts hn R0 M_dir hm B₃) r)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) + egloScaleB n m * Real.log (n : ℝ)) *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B₃.cell := by
  simpa only [band3CollinearPairs_symm RB2 p] using h

lemma eglo_hB3Cap_of_hStkS3 {n k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) {C0 uMax eta1 ε_Y : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c : PaperRefinedCell R0)
    (w : Fin n × Fin n)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) * ε_Y ≤ 1)
    (hStkS3 : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 w
          (st.placed ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 w
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) : ℝ) *
          (band1SigProbStep M_dir n k c σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c) :
    let hn : 0 < n := by omega
    (band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c) : ℝ) ≤
      (7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
  intro hn
  rw [band3CollinearPairs_placed_eq_sum_cells hn R0 M_dir RB2 st w]
  calc ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, _
      ≤ ∑ _c₁ ∈ paperRefinedCellFinset R0 M_dir,
          (7680001 * ((n : ℝ) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) :=
        Finset.sum_le_sum fun c₁ hc₁ =>
          eglo_Mv_S_le_of_hStkS3 hn3 hRB2 hk st c₁ c w hεSmall (hStkS3 c₁ hc₁)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma eglo_openTripCard_le_of_hStk3 {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    {C0 uMax eta1 ε_X : ℝ} (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) ^ 2 * ε_X ≤ 1)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStk3 : ∀ v ∈ st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
      ∀ σ₁ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁) σ₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) σ₂) : ℝ) -
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₁ σ₁ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_X * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₁ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := by omega
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    (∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      64 * egloRScale n m * (qSl c₁ * qSl c₂ * qSl B₃.cell) := by
  intro hn qSl
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMNN : 0 ≤ 32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂ := by
    have := Real.exp_pos (-(concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₁ * Real.log (n : ℝ)))
    have := Real.exp_pos (-(concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ * Real.log (n : ℝ)))
    dsimp only [qSl]; unfold concreteQSlHatGen; positivity
  calc ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, _
      ≤ ∑ _v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) :=
        Finset.sum_le_sum fun v hv => eglo_Mv_R_le_of_hStk3 hn3 hRB2 st c₁ c₂ v (hεSmall.trans (by norm_num)) (hStk3 v hv)
    _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
          (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * egloScaleB n m * qSl B₃.cell) * (32 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) * qSl c₁ * qSl c₂) :=
          mul_le_mul_of_nonneg_right hOpenB3 hMNN
    _ = 64 * egloRScale n m * (qSl c₁ * qSl c₂ * qSl B₃.cell) := by unfold egloRScale; ring

lemma eglo_placedTripCard_le_of_hStkS3 {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) {C0 uMax eta1 ε_Y : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) * ε_Y ≤ 1)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStkS3 : ∀ v ∈ st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
      ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := by omega
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    (∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      15360002 * egloSScale n m * (qSl c₂ * qSl B₃.cell) := by
  intro hn qSl
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMNN : 0 ≤ 7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂ := by
    have := Real.exp_pos (-(concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ * Real.log (n : ℝ)))
    dsimp only [qSl]; unfold concreteQSlHatGen; positivity
  calc ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, _
      ≤ ∑ _v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂) :=
        Finset.sum_le_sum fun v hv => eglo_Mv_S_le_of_hStkS3 hn3 hRB2 hk st c₁ c₂ v hεSmall (hStkS3 v hv)
    _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
          (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * egloScaleB n m * qSl B₃.cell) * (7680001 * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂) :=
          mul_le_mul_of_nonneg_right hOpenB3 hMNN
    _ = 15360002 * egloSScale n m * (qSl c₂ * qSl B₃.cell) := by unfold egloSScale; ring

lemma eglo_allPlacedTripCard_le_of_hStkS3 {n k R0 M_dir RB2 m : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) {C0 uMax eta1 ε_Y : ℝ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (hεSmall : (Fintype.card (Band1StateSig R0) : ℝ) * ε_Y ≤ 1)
    (hOpenB3 : ((st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃).card : ℝ) ≤
      2 * egloScaleB n m * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k B₃.cell)
    (hStkS3 : ∀ v ∈ st.openSet ∩ microSubCellPts (by omega : 0 < n) R0 M_dir hm B₃,
      ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∀ σ₂ : Band1StateSig R0,
      |(band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) σ₂) : ℝ) -
        (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n k c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 v
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₁)
          (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂) : ℝ) *
          (band1SigProbStep M_dir n k c₂ σ₂ *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)| ≤
      ε_Y * ((n : ℝ) * Real.log (n : ℝ)) *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂) :
    let hn : 0 < n := by omega
    let qSl := fun c => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    (∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      15360002 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * egloSScale n m * (qSl c₂ * qSl B₃.cell) := by
  intro hn qSl
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMNN : 0 ≤ 7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂ := by
    have := Real.exp_pos (-(concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ * Real.log (n : ℝ)))
    dsimp only [qSl]; unfold concreteQSlHatGen; positivity
  calc ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃, _
      ≤ ∑ _v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
          ((7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) * qSl c₂) :=
        Finset.sum_le_sum fun v hv => eglo_hB3Cap_of_hStkS3 hn3 hRB2 hk st c₂ v hεSmall (hStkS3 v hv)
    _ = ((st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃).card : ℝ) *
          (7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * egloScaleB n m * qSl B₃.cell) *
          (7680001 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) * qSl c₂) :=
          mul_le_mul_of_nonneg_right hOpenB3 hMNN
    _ = 15360002 * ((paperRefinedCellFinset R0 M_dir).card : ℝ) * egloSScale n m * (qSl c₂ * qSl B₃.cell) := by
          unfold egloSScale; ring

end NoThreeInLine.Closure
