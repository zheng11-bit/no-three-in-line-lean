import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkCharEnergyDrift

/-!
# Sliver-Free Character-Energy Step Bounds, Band-1 Lipschitz, & `ℓ¹·ℓ∞` Bad-Step Control (`ConcreteStkCharEnergyStep`)

Provides the modular one-step analytic & probabilistic primitives for discharging
`ruleStkCharIntActual` (`charEnergyStageInt`) directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Stage-Active Cell Lifetime (`live_and_succ_le_exitTick_of_vel_pos`)** &
   **Band-1 `O(1 / n)` Step Lipschitz (`abs_band1SigProbStep_sub_le`, `abs_charBetaTot_sub_le`)**.
2. **Pure-Geometry Band-1+2 (`card_band2Lines_through_pt_le`, `≤ 12 * n * RB2`) &
   `hStkS3` Band-3 Macro-Cell Blocking (`card_macroCell_geomBlocked_le_of_stkS3`)**.
3. **Symmetric-Difference Bad-Step Truncation (`symmDiffStateCard`, `stepFromCoins_symmDiffStateCard_le`,
   `fullThreeBandKernel_oneStep_symmDiffBad_prob_le`, `charEnergyBadStep`, `charEnergyBadStep_condProb_le`)**:
   simultaneously controls `|egloQHat next B σ a isIm - egloQHat st B σ a isIm|` for ALL `(a, isIm)`
   on BOTH micro-cells (`ℓ∞`) and macro-cells (`ℓ¹`) outside `O(K_ref * m² * 2^D * exp(-L_ch))`.
4. **Unified Weighted `L²` Step Norm `charEnergyStepL2Raw` (`S₂`)**:
   proves `charEnergyStageInt_abs_diff_le_of_l2`, `charEnergyStepL2_le_raw_add_det`,
   `charEnergyStepL2Raw_le_of_not_bad` (`ℓ¹·ℓ∞` cap), and `charEnergyStepL2Raw_condExp_le`
   (solving Itô drift, jump cap, and predictable quadratic variation from ONE lemma!).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Active-Stage Lifetime & Band-1 `O(1 / n)` Step Lipschitz -/

lemma unifiedCumMassNumNat_mono {i j : ℕ} (hij : i ≤ j) :
    unifiedCumMassNumNat i ≤ unifiedCumMassNumNat j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    unfold unifiedCumMassNumNat
    by_cases h1 : m < 10000
    · have h1le : m ≤ 10000 := by omega
      have h2le : m + 1 ≤ 10000 := by omega
      simp only [h1le, h2le, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (Nat.le_succ m)
    · by_cases hEq : m = 10000
      · subst hEq
        have h2 : ¬ (10000 + 1 ≤ 10000) := by omega
        have h2' : 10000 + 1 ≤ 10594 := by omega
        simp only [le_rfl, h2, h2', ↓reduceIte]
        exact Nat.le_add_right _ _
      · by_cases h2 : m < 10594
        · have h1n : ¬ (m ≤ 10000) := by omega
          have h1' : m ≤ 10594 := by omega
          have h2n : ¬ (m + 1 ≤ 10000) := by omega
          have h2' : m + 1 ≤ 10594 := by omega
          simp only [h1n, h1', h2n, h2', ↓reduceIte]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 1999 (certCumStageMass_mono (by omega) (by omega))) _
        · by_cases hEq2 : m = 10594
          · subst hEq2
            have h1n : ¬ (10594 ≤ 10000) := by omega
            have h2n : ¬ (10594 + 1 ≤ 10000) := by omega
            have h2n' : ¬ (10594 + 1 ≤ 10594) := by omega
            simp only [h1n, le_rfl, h2n, h2n', ↓reduceIte]
            rw [show 10594 - 10000 = 594 by rfl, certCumStageMass_final]
            unfold phase1SliceMassNum; omega
          · have h1n : ¬ (m ≤ 10000) := by omega
            have h1n' : ¬ (m ≤ 10594) := by omega
            have h2n : ¬ (m + 1 ≤ 10000) := by omega
            have h2n' : ¬ (m + 1 ≤ 10594) := by omega
            simp only [h1n, h1n', h2n, h2n', ↓reduceIte]
            exact le_rfl

lemma certTick_mono {a b n : ℕ} (hab : a ≤ b) : certTick a n ≤ certTick b n := by
  unfold certTick
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right n hab) _) _)

/-- Any refined cell `c` with `0 < u_{s'}(c)` and `0 < polyArea c` is live and satisfies
    `k + 1 ≤ paperRefinedCellExitTick n R0 c` for every `k < N` with `(certStageOfStep n k).1 ≤ s'.1`. -/
theorem live_and_succ_le_exitTick_of_vel_pos {n R0 M_dir k : ℕ}
    (hk : k < Nat.floor (certMass * (n : ℝ)))
    {s' : Fin 10594} (hsLe : (certStageOfStep n k).1 ≤ s'.1)
    {c : PaperRefinedCell R0}
    (hArea : 0 < polyArea R0 M_dir c)
    (huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c) :
    paperRefinedCellIsLive R0 c ∧ k + 1 ≤ paperRefinedCellExitTick n R0 c := by
  have hkLtS : k < certTick (unifiedCumMassNumNat ((certStageOfStep n k).1 + 1)) n := by
    have hWin := (certStageOfStep_window hk).2
    have hEq := unifiedCumMassNum_eq_nat (certStageOfStep n k).succ
    rw [Fin.val_succ] at hEq
    exact hEq ▸ hWin
  have hkLtS' : k < certTick (unifiedCumMassNumNat (s'.1 + 1)) n :=
    lt_of_lt_of_le hkLtS (certTick_mono (unifiedCumMassNumNat_mono (by omega)))
  unfold unifiedStageCellVelGen at huPos
  by_cases h1 : s'.1 < 10000
  · rw [dif_pos h1] at huPos
    have hSl : c.phase1Slice = some ⟨s'.1, h1⟩ := by
      by_contra hNe; rw [if_neg hNe] at huPos; exact lt_irrefl 0 huPos
    refine ⟨by unfold paperRefinedCellIsLive; rw [hSl]; trivial, ?_⟩
    unfold paperRefinedCellExitTick; rw [hSl]; exact hkLtS'
  · rw [dif_neg h1] at huPos
    dsimp only at huPos
    have hCond : 150 ≤ c.coarseCell.2.1 ∧ gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1 = s'.1 - 10000 + 1 := by
      by_contra hNot; rw [if_neg hNot] at huPos; exact lt_irrefl 0 huPos
    have hNone : c.phase1Slice = none := phase1Slice_eq_none_of_pos_area_and_ge150 hArea hCond.1
    have hsLt : s'.1 - 10000 < 594 := by have := s'.2; omega
    refine ⟨?_, ?_⟩
    · unfold paperRefinedCellIsLive; rw [hNone]; dsimp only; rw [hCond.2]; exact ⟨hCond.1, by omega, by omega⟩
    · unfold paperRefinedCellExitTick; rw [hNone]; dsimp only; rw [hCond.2]
      have hIdx : 10000 + (s'.1 - 10000 + 1) = s'.1 + 1 := by omega
      rw [hIdx]; exact hkLtS'

private lemma band1BlockTargetRate_pos_ce {R0 M_dir n k : ℕ} (hn : 0 < n) (c : PaperRefinedCell R0)
    (d : PaperBand1DirIdx R0) :
    0 < band1BlockTargetRate M_dir n k d.1 (c.band1Band d) := by
  unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    M_dir (certStageOfStep n k) d.1 (c.band1Band d)
  have hPos2 := betaTotOf_band1ParamOfLoad_pos
    (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      (certStageOfStep n) M_dir n k d.1 (c.band1Band d))
  positivity

/-- `O(1 / n)` step difference of `band1SigProbStep` (ZERO `ln n`!). -/
lemma abs_band1SigProbStep_sub_le {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0)
    {c_cap L R1 : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L) (hR10 : 0 ≤ R1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hRCLe : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1) :
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| ≤
      2 * D * R1 + D * e1 + (D * stepB) ^ 2 := by
  intro D e1 stepB
  let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
  have hEul := band1SigProbStep_euler_err hn c σ hcPos hLPos hCapNext hRateLe
  dsimp only at hEul
  have hMet : |metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ| ≤ 2 * D * R1 := by
    unfold metzlerOp
    have hEq : (1 - ∑ d : PaperBand1DirIdx R0, rC d) * band1SigProbStep M_dir n k c σ +
          (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0) -
          band1SigProbStep M_dir n k c σ =
        (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0) -
        (∑ d : PaperBand1DirIdx R0, rC d) * band1SigProbStep M_dir n k c σ := by ring
    rw [hEq]
    have hT1 : |∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0| ≤
        D * R1 := by
      calc _ ≤ ∑ d : PaperBand1DirIdx R0,
                |if σ d = true then rC d * band1SigProbStep M_dir n k c (Function.update σ d false) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : PaperBand1DirIdx R0, R1 := by
              refine Finset.sum_le_sum fun d _ => ?_
              split_ifs
              · have hB := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k) c (Function.update σ d false)
                have hr0 : 0 ≤ rC d := (band1BlockTargetRate_pos_ce hn c d).le
                rw [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hB.1]
                exact le_trans (mul_le_mul_of_nonneg_left hB.2 hr0) (by rw [mul_one]; exact hRCLe d)
              · rw [abs_zero]; exact hR10
        _ = D * R1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hT2 : |(∑ d : PaperBand1DirIdx R0, rC d) * band1SigProbStep M_dir n k c σ| ≤ D * R1 := by
      have hB := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := k) c σ
      have hS0 : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => (band1BlockTargetRate_pos_ce hn c d).le
      have hSLe : (∑ d : PaperBand1DirIdx R0, rC d) ≤ D * R1 := by
        calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1 := Finset.sum_le_sum fun d _ => hRCLe d
          _ = D * R1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [abs_mul, abs_of_nonneg hS0, abs_of_nonneg hB.1]
      exact le_trans (mul_le_mul_of_nonneg_left hB.2 hS0) (by rw [mul_one]; exact hSLe)
    exact le_trans (abs_sub _ _) (by linarith only [hT1, hT2])
  have hTri := abs_add_le
    (band1SigProbStep M_dir n (k + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n k c) σ)
    (metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ)
  have hRearr : band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ =
      (band1SigProbStep M_dir n (k + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n k c) σ) +
      (metzlerOp rC (band1SigProbStep M_dir n k c) σ - band1SigProbStep M_dir n k c σ) := by ring
  rw [hRearr]; linarith only [hTri, hEul, hMet]

lemma abs_charBetaTot_sub_le {R0 M_dir n k : ℕ} (hn : 0 < n)
    (c : PaperRefinedCell R0)
    {c_cap L R1 : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L) (hR10 : 0 ≤ R1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L)
    (hRCLe : ∀ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n k d.1 (c.band1Band d) ≤ R1) :
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |charBetaTot M_dir n (k + 1) c - charBetaTot M_dir n k c| ≤
      twoPowD * (2 * D * R1 + D * e1 + (D * stepB) ^ 2) := by
  intro D twoPowD e1 stepB
  unfold charBetaTot
  rw [← sum_band1SigProbStep_eq_prod (k + 1) c, ← sum_band1SigProbStep_eq_prod k c, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ σ : Band1StateSig R0, |band1SigProbStep M_dir n (k + 1) c σ - band1SigProbStep M_dir n k c σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Band1StateSig R0, (2 * D * R1 + D * e1 + (D * stepB) ^ 2) :=
        Finset.sum_le_sum fun σ _ => abs_band1SigProbStep_sub_le hn c σ hcPos hLPos hR10 hCapNext hRateLe hRCLe
    _ = twoPowD * (2 * D * R1 + D * e1 + (D * stepB) ^ 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 2. Pure-Geometry Band-1+2 & `hStkS3` Band-3 Macro-Cell Blocking Bounds -/

/-- Pure-geometry bound: for ANY `w : Fin n × Fin n` and `RB2 ≥ 1`, at most `12 * n * RB2`
    grid points `v ≠ w` have primitive direction height `rInfVec (primVec (v - w)) ≤ RB2`! -/
theorem card_band2Lines_through_pt_le {n RB2 : ℕ} (w : Fin n × Fin n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun v =>
      v ≠ w ∧ rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ RB2).card ≤
      12 * n * RB2 := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun v =>
    v ≠ w ∧ rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ RB2
  let dirOf : (Fin n × Fin n) → ℤ × ℤ := fun v =>
    primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
  have hMapR : ∀ v ∈ S, rInfVec (dirOf v) ∈ Finset.Icc 1 RB2 := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hNe, hLe⟩
    refine Finset.mem_Icc.mpr ⟨?_, hLe⟩
    have hPrim := isPrimitiveVec_primVec (toZ_sub_ne_zero hNe.symm)
    by_contra h0
    have hr0 : rInfVec (dirOf v) = 0 := by omega
    unfold rInfVec at hr0
    have h1 : (dirOf v).1.natAbs = 0 := by omega
    have h2 : (dirOf v).2.natAbs = 0 := by omega
    unfold IsPrimitiveVec at hPrim; rw [h1, h2] at hPrim; norm_num at hPrim
  have hPartR : S.card = ∑ r ∈ Finset.Icc 1 RB2, (S.filter fun v => rInfVec (dirOf v) = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hv => ⟨rInfVec (dirOf v), hMapR v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
    · intro r₁ _ r₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
      exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [hPartR]
  have hEachR : ∀ r ∈ Finset.Icc 1 RB2, (S.filter fun v => rInfVec (dirOf v) = r).card ≤ 12 * n := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    let Sr := S.filter fun v => rInfVec (dirOf v) = r
    let dirs := (intBox r).filter fun e => rInfVec e = r
    have hMapD : ∀ v ∈ Sr, dirOf v ∈ dirs := by
      intro v hv
      have hReq : rInfVec (dirOf v) = r := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨?_, hReq⟩
      unfold intBox; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      unfold rInfVec at hReq
      have h1 : (dirOf v).1.natAbs ≤ r := by omega
      have h2 : (dirOf v).2.natAbs ≤ r := by omega
      constructor <;> [rcases Int.natAbs_eq (dirOf v).1 with h | h; rcases Int.natAbs_eq (dirOf v).2 with h | h] <;> omega
    have hPartD : Sr.card = ∑ e ∈ dirs, (Sr.filter fun v => dirOf v = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hv => ⟨dirOf v, hMapD v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
      · intro e₁ _ e₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    rw [hPartD]
    have hEachD : ∀ e ∈ dirs, (Sr.filter fun v => dirOf v = e).card ≤ n / r := by
      intro e he
      have heR : rInfVec e = r := (Finset.mem_filter.mp he).2
      let f : (Fin n × Fin n) → ℕ := fun v => gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
      have hInj : Set.InjOn f ((Sr.filter fun v => dirOf v = e) : Set (Fin n × Fin n)) := by
        intro v₁ hv₁ v₂ hv₂ hEq
        have hd1 : dirOf v₁ = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
        have hd2 : dirOf v₂ = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
        have hm1 := mul_primVec_eq ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ))
        have hm2 := mul_primVec_eq ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ))
        change ((f v₁ : ℤ) * (dirOf v₁).1, (f v₁ : ℤ) * (dirOf v₁).2) = _ at hm1
        change ((f v₂ : ℤ) * (dirOf v₂).1, (f v₂ : ℤ) * (dirOf v₂).2) = _ at hm2
        rw [hd1, hEq] at hm1; rw [hd2] at hm2
        have hEqVec := hm1.symm.trans hm2
        have h1 : (v₁.1.1 : ℤ) - (w.1.1 : ℤ) = (v₂.1.1 : ℤ) - (w.1.1 : ℤ) := congrArg Prod.fst hEqVec
        have h2 : (v₁.2.1 : ℤ) - (w.2.1 : ℤ) = (v₂.2.1 : ℤ) - (w.2.1 : ℤ) := congrArg Prod.snd hEqVec
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hImg : (Sr.filter fun v => dirOf v = e).image f ⊆ Finset.Icc 1 (n / r) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        have hNe : v ≠ w := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.1
        have hd : dirOf v = e := (Finset.mem_filter.mp hv).2
        have hgPos : 1 ≤ f v := gcdVec_pos_of_ne_zero (toZ_sub_ne_zero hNe.symm)
        have hm := mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
        change ((f v : ℤ) * (dirOf v).1, (f v : ℤ) * (dirOf v).2) = _ at hm
        rw [hd] at hm
        have h1 : (f v) * e.1.natAbs = ((v.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.1.natAbs) hm; simpa [Int.natAbs_mul] using this
        have h2 : (f v) * e.2.natAbs = ((v.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs := by
          have := congrArg (fun p : ℤ × ℤ => p.2.natAbs) hm; simpa [Int.natAbs_mul] using this
        have hLt1 : ((v.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs < n := by have := v.1.2; have := w.1.2; omega
        have hLt2 : ((v.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs < n := by have := v.2.2; have := w.2.2; omega
        have hMulLt : f v * r < n := by
          unfold rInfVec at heR
          rcases max_choice e.1.natAbs e.2.natAbs with hM | hM
          · rw [← heR, hM]; omega
          · rw [← heR, hM]; omega
        exact Finset.mem_Icc.mpr ⟨hgPos, (Nat.le_div_iff_mul_le hr1).mpr hMulLt.le⟩
      calc (Sr.filter fun v => dirOf v = e).card
          = ((Sr.filter fun v => dirOf v = e).image f).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.Icc 1 (n / r)).card := Finset.card_le_card hImg
        _ = n / r := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ e ∈ dirs, (Sr.filter fun v => dirOf v = e).card
        ≤ ∑ _e ∈ dirs, (n / r) := Finset.sum_le_sum hEachD
      _ = dirs.card * (n / r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (12 * r) * (n / r) := Nat.mul_le_mul_right _ (card_rInfVec_eq_le r hr1)
      _ = 12 * (r * (n / r)) := by ring
      _ ≤ 12 * n := Nat.mul_le_mul_left 12 (Nat.mul_div_le n r)
  calc ∑ r ∈ Finset.Icc 1 RB2, (S.filter fun v => rInfVec (dirOf v) = r).card
      ≤ ∑ _r ∈ Finset.Icc 1 RB2, (12 * n) := Finset.sum_le_sum hEachR
    _ = (Finset.Icc 1 RB2).card * (12 * n) := by rw [Finset.sum_const, smul_eq_mul]
    _ = RB2 * (12 * n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ = 12 * n * RB2 := by ring

/-- Exact macro-cell geometric blocking bound on `{j < prefixStop rStop ω}` using
    `card_band2Lines_through_pt_le` + `EgloRSDepth1StkBound.hStkS3`! -/
theorem card_macroCell_geomBlocked_le_of_stkS3
    {n M_dir RB2 D₀ : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    {C_stk : ℝ} {A_stk : ℕ}
    {rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))}
    (hStk : EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir p ∈
        paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    {j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hjI : j < prefixStop rStop ω)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    {c : PaperRefinedCell certScheduleBaseActual.R0}
    (hcMem : c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
    (hcLive : paperRefinedCellIsLive certScheduleBaseActual.R0 c)
    (hjEx : j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c)
    {w : Fin n × Fin n} (hw : w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let K_ref : ℝ := ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig p.R0) : ℝ)
    let ε_j : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * egloEClock p n j
    let qSl_c := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c
    (((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st.placed w).card : ℝ) ≤
      1 + 12 * (n : ℝ) * (RB2 : ℝ) +
      (320000 * 24 + K_ref * twoPowD * ε_j) * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := by
  intro p hn st K_ref twoPowD ε_j qSl_c
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hqSlPos : 0 < qSl_c := Real.exp_pos _
  let G := (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st.placed w
  let G_low := (Finset.univ : Finset (Fin n × Fin n)).filter fun v =>
    v ≠ w ∧ rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ RB2
  let G_b3 := G.filter fun v =>
    v ≠ w ∧ RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
  have hSubSplit : G ⊆ insert w (G_low ∪ G_b3) := by
    intro v hv
    by_cases hEq : v = w
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      by_cases hLe : rInfVec (primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) ≤ RB2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq, hLe⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hEq, by omega⟩)
  -- Surject `S3` onto `G_b3` via `Prod.snd`:
  have hB3Card : (G_b3.card : ℝ) ≤
      (band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) : ℝ) := by
    have hNat : G_b3.card ≤ band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) := by
      let S3 := (st.placed ×ˢ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c)).filter fun pv =>
        w ≠ pv.1 ∧ w ≠ pv.2 ∧ pv.1 ≠ pv.2 ∧ Collinear (toZ w) (toZ pv.1) (toZ pv.2) ∧
        RB2 < rInfVec (primVec ((pv.1.1.1 : ℤ) - (w.1.1 : ℤ), (pv.1.2.1 : ℤ) - (w.2.1 : ℤ)))
      have hSurj : G_b3 ⊆ S3.image Prod.snd := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvG, hvw, hRB⟩
        rcases Finset.mem_inter.mp hvG with ⟨hvOpenC, hvGeom⟩
        have hvOpen : v ∈ st.openSet := (Finset.mem_inter.mp hvOpenC).1
        unfold geometricBlocked at hvGeom
        rcases (Finset.mem_filter.mp hvGeom).2 with rfl | ⟨p0, hp0, hCol⟩
        · exact absurd rfl hvw
        · have hwp0 : w ≠ p0 := fun h => Finset.disjoint_left.mp hDisj hw (h ▸ hp0)
          have hp0v : p0 ≠ v := fun h => Finset.disjoint_left.mp hDisj hvOpen (h ▸ hp0)
          have hCol' : Collinear (toZ w) (toZ p0) (toZ v) := by
            rw [collinear_iff_det2_eq_zero] at hCol ⊢; unfold det2 NoThreeInLine.Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
          have hDet0 : det2 ((p0.1.1 : ℤ) - (w.1.1 : ℤ), (p0.2.1 : ℤ) - (w.2.1 : ℤ))
              ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
            rw [collinear_iff_det2_eq_zero] at hCol'; exact hCol'
          have hR := rInfVec_primVec_eq_of_det2_zero (toZ_sub_ne_zero hwp0) (toZ_sub_ne_zero hvw.symm) hDet0
          exact Finset.mem_image.mpr ⟨(p0, v),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hvOpenC⟩, hwp0, hvw.symm, hp0v, hCol', by
              dsimp only; rw [hR]; exact hRB⟩, rfl⟩
      exact le_trans (Finset.card_le_card hSurj) Finset.card_image_le
    exact_mod_cast hNat
  -- Partition `st.placed` by `paperRefinedCellPts c₁` and `st.openSet ∩ cellPts c` by `σ₂`:
  have hDisjCells : ((paperRefinedCellFinset p.R0 M_dir : Finset (PaperRefinedCell p.R0)) : Set _).PairwiseDisjoint
      (fun c₁ => st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
  have hDisjCellsFull : ((paperRefinedCellFinset p.R0 M_dir : Finset (PaperRefinedCell p.R0)) : Set _).PairwiseDisjoint
      (fun c₁ => paperRefinedCellPts hn p.R0 M_dir c₁) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hDisjSig : ((Finset.univ : Finset (Band1StateSig p.R0)) : Set _).PairwiseDisjoint
      (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c) σ₂) := by
    intro σ₁ _ σ₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hPlacedEq : st.placed = (paperRefinedCellFinset p.R0 M_dir).biUnion
      (fun c₁ => st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hu => ⟨paperRefinedCellOfPt hn p.R0 M_dir u, hCover u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩,
           fun ⟨_, _, hu, _⟩ => hu⟩
  have hOpenEq : st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c =
      (Finset.univ : Finset (Band1StateSig p.R0)).biUnion
        (fun σ₂ => stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c) σ₂) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun hu => ⟨siteStateSig st u, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
  have hB3Decomp : (band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) : ℝ) =
      ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
        (band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c) σ₂) : ℝ) := by
    conv_lhs => rw [hPlacedEq, hOpenEq]
    exact band3CollinearPairs_biUnion RB2 w _ _ hDisjCells _ _ hDisjSig
  have hB3Bound : (band3CollinearPairs RB2 w st.placed (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) : ℝ) ≤
      (320000 * 24 + K_ref * twoPowD * ε_j) * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := by
    rw [hB3Decomp]
    have hEach : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∀ σ₂ : Band1StateSig p.R0,
        (band3CollinearPairs RB2 w (st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c₁)
          (stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c) σ₂) : ℝ) ≤
        ((320000 : ℝ) / (n : ℝ)) *
          (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
            (paperRefinedCellPts hn p.R0 M_dir c) : ℝ) *
          (band1SigProbStep M_dir n j c σ₂ * qSl_c) +
        ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := fun c₁ hc₁ σ₂ => by
      have hS3 := (abs_le.mp (hStk.hStkS3 j hj ω hjI c₁ c hc₁ hcMem hcLive hjEx w hw σ₂)).2
      have hRho := div_le_div_of_nonneg_right (unifiedStepCellDensity_le hn hj.le c₁) hnPos.le
      have hB1NN := (band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := j) c σ₂).1
      have hMain : (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
          (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
            (paperRefinedCellPts hn p.R0 M_dir c) : ℝ) *
          (band1SigProbStep M_dir n j c σ₂ * qSl_c) ≤
          ((320000 : ℝ) / (n : ℝ)) *
          (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
            (paperRefinedCellPts hn p.R0 M_dir c) : ℝ) *
          (band1SigProbStep M_dir n j c σ₂ * qSl_c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRho (Nat.cast_nonneg _))
          (mul_nonneg hB1NN hqSlPos.le)
      dsimp only [p, ε_j, qSl_c] at hS3 hMain ⊢
      linarith only [hS3, hMain]
    calc ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0, _
        ≤ ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, ∑ σ₂ : Band1StateSig p.R0,
            (((320000 : ℝ) / (n : ℝ)) *
              (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
                (paperRefinedCellPts hn p.R0 M_dir c) : ℝ) *
              (band1SigProbStep M_dir n j c σ₂ * qSl_c) +
             ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c) :=
          Finset.sum_le_sum fun c₁ hc₁ => Finset.sum_le_sum fun σ₂ _ => hEach c₁ hc₁ σ₂
      _ = ((320000 : ℝ) / (n : ℝ)) *
            (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
                (paperRefinedCellPts hn p.R0 M_dir c) : ℝ)) *
            (charBetaTot M_dir n j c * qSl_c) +
          K_ref * twoPowD * ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := by
          have hInner : ∀ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
              (∑ σ₂ : Band1StateSig p.R0,
                (((320000 : ℝ) / (n : ℝ)) *
                  (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
                    (paperRefinedCellPts hn p.R0 M_dir c) : ℝ) *
                  (band1SigProbStep M_dir n j c σ₂ * qSl_c) +
                 ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c)) =
              (((320000 : ℝ) / (n : ℝ)) *
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
                  (paperRefinedCellPts hn p.R0 M_dir c) : ℝ)) *
                (charBetaTot M_dir n j c * qSl_c) +
              twoPowD * (ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c) := fun c₁ _ => by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                sum_band1SigProbStep_eq_prod j c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
          rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
          dsimp only [K_ref]; ring
      _ ≤ ((320000 : ℝ) / (n : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) * (1 * qSl_c) +
          K_ref * twoPowD * ε_j * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := by
          have hSumC1 : (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
                (band3CollinearPairs RB2 w (paperRefinedCellPts hn p.R0 M_dir c₁)
                  (paperRefinedCellPts hn p.R0 M_dir c) : ℝ)) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
            have hEqBi := band3CollinearPairs_biUnion RB2 w (paperRefinedCellFinset p.R0 M_dir)
              (paperRefinedCellPts hn p.R0 M_dir) hDisjCellsFull ({c} : Finset (PaperRefinedCell p.R0))
              (paperRefinedCellPts hn p.R0 M_dir)
              (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton c _)
            simp only [Finset.biUnion_singleton, Finset.sum_singleton] at hEqBi
            rw [← hEqBi]; exact band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
          have hBetaLe1 : charBetaTot M_dir n j c ≤ 1 := by
            unfold charBetaTot
            exact Finset.prod_le_one₀ (fun d _ => (betaTotOf_band1ParamOfLoad_pos _).le)
              (fun d _ => betaTotOf_band1ParamOfLoad_le_one _)
          have hBetaPos := charBetaTot_pos M_dir n j c
          have hM1 := mul_le_mul_of_nonneg_left hSumC1 (show 0 ≤ (320000 : ℝ) / (n : ℝ) by positivity)
          have hM2 := mul_le_mul hM1 (mul_le_mul_of_nonneg_right hBetaLe1 hqSlPos.le)
            (mul_nonneg hBetaPos.le hqSlPos.le) (by positivity)
          linarith only [hM2]
      _ = (320000 * 24 + K_ref * twoPowD * ε_j) * ((n : ℝ) * Real.log (n : ℝ)) * qSl_c := by
          field_simp [hnPos.ne'] <;> ring
  have hCardNat : G.card ≤ 1 + G_low.card + G_b3.card := by
    calc G.card ≤ (insert w (G_low ∪ G_b3)).card := Finset.card_le_card hSubSplit
      _ ≤ (G_low ∪ G_b3).card + 1 := Finset.card_insert_le _ _
      _ ≤ (G_low.card + G_b3.card) + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ = 1 + G_low.card + G_b3.card := by omega
  have hCardR : (G.card : ℝ) ≤ 1 + (G_low.card : ℝ) + (G_b3.card : ℝ) := by exact_mod_cast hCardNat
  have hLowR : (G_low.card : ℝ) ≤ 12 * (n : ℝ) * (RB2 : ℝ) := by
    have hNat : G_low.card ≤ 12 * n * RB2 := card_band2Lines_through_pt_le (n := n) (RB2 := RB2) w
    have hR : (G_low.card : ℝ) ≤ ((12 * n * RB2 : ℕ) : ℝ) := Nat.cast_le.mpr hNat
    push_cast at hR; exact hR
  linarith only [hCardR, hLowR, hB3Card, hB3Bound]

/-! ### 3. Symmetric-Difference Bad-Step Truncation & `ℓ¹ · ℓ∞` Weighted `L²` Norm -/

/-- Exact symmetric-difference cardinality between `stateLabeledOpenSet` at two states. -/
noncomputable def symmDiffStateCard {n R0 : ℕ}
    (next st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) : ℕ :=
  ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
   (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card

/-- Bounds `|weightedStateOpenCount wt next A σ - weightedStateOpenCount wt st A σ|` for EVERY `|wt| ≤ 1`! -/
lemma abs_weightedStateOpenCount_sub_le_symmDiff {n R0 : ℕ}
    {wt : (Fin n × Fin n) → ℝ} (hwt : ∀ v, |wt v| ≤ 1)
    (next st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    |weightedStateOpenCount wt next A σ - weightedStateOpenCount wt st A σ| ≤
      (symmDiffStateCard next st A σ : ℝ) := by
  let S := stateLabeledOpenSet next A σ
  let T := stateLabeledOpenSet st A σ
  have hDisjST : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hDisjTS : Disjoint (S ∩ T) (T \ S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hUnionSplit : ∀ (U V : Finset (Fin n × Fin n)), U = (U ∩ V) ∪ (U \ V) := fun U V => by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : v ∈ V <;> simp [h]
  have hS : ∑ v ∈ S, wt v = (∑ v ∈ S ∩ T, wt v) + ∑ v ∈ S \ T, wt v := by
    rw [← Finset.sum_union hDisjST]; exact congrArg (fun X => ∑ v ∈ X, wt v) (hUnionSplit S T)
  have hT : ∑ v ∈ T, wt v = (∑ v ∈ S ∩ T, wt v) + ∑ v ∈ T \ S, wt v := by
    rw [← Finset.sum_union hDisjTS]; exact congrArg (fun X => ∑ v ∈ X, wt v) (by rw [Finset.inter_comm]; exact hUnionSplit T S)
  have hDisj : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  unfold weightedStateOpenCount symmDiffStateCard
  change |(∑ v ∈ S, wt v) - (∑ v ∈ T, wt v)| ≤ (((S \ T) ∪ (T \ S)).card : ℝ)
  rw [hS, hT, show (∑ v ∈ S ∩ T, wt v) + (∑ v ∈ S \ T, wt v) - ((∑ v ∈ S ∩ T, wt v) + ∑ v ∈ T \ S, wt v) =
      (∑ v ∈ S \ T, wt v) - (∑ v ∈ T \ S, wt v) by ring, Finset.card_union_of_disjoint hDisj, Nat.cast_add]
  have h1 : |∑ v ∈ S \ T, wt v| ≤ ((S \ T).card : ℝ) := by
    calc _ ≤ ∑ v ∈ S \ T, |wt v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ S \ T, (1 : ℝ) := Finset.sum_le_sum fun v _ => hwt v
      _ = ((S \ T).card : ℝ) := by simp
  have h2 : |∑ v ∈ T \ S, wt v| ≤ ((T \ S).card : ℝ) := by
    calc _ ≤ ∑ v ∈ T \ S, |wt v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hwt v
      _ = ((T \ S).card : ℝ) := by simp
  exact le_trans (abs_sub _ _) (add_le_add h1 h2)

/-- Summing `symmDiffStateCard` across pairwise-disjoint full micro-squares inside cell `c`
    is bounded by `symmDiffStateCard` on the entire macro-cell `paperRefinedCellPts c`! -/
lemma sum_fullMicroSquares_symmDiffStateCard_le {n R0 M_dir m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (next st : FullProcessState n (PaperBand1LineIdx n R0))
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ)) ≤
      (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) := by
  let sd : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) := fun A =>
    (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
    (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)
  have hDisj : Set.PairwiseDisjoint (fullMicroSquares hn R0 M_dir hm c : Set (Fin m × Fin m))
      (fun ij : Fin m × Fin m => sd (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)) := by
    intro ij₁ _ ij₂ _ hNe
    rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
    have hv1 : v ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij₁.1, ij₁.2⟩ := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).2
    have hv2 : v ∈ microSubCellPts hn R0 M_dir hm ⟨c, ij₂.1, ij₂.2⟩ := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).2
    exact Finset.disjoint_left.mp (fullMicroSquares_disjoint_pts hn R0 M_dir hm (fun h => hNe (congrArg Prod.snd h))) hv1 hv2
  have hSub : ((fullMicroSquares hn R0 M_dir hm c).biUnion
      fun ij => sd (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)) ⊆ sd (paperRefinedCellPts hn R0 M_dir c) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨ij, _, hvSD⟩
    have hSubC := microSubCellPts_subset_cell hn R0 M_dir hm ⟨c, ij.1, ij.2⟩
    rcases Finset.mem_union.mp hvSD with h1 | h2
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1 with ⟨hIn, hSig⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hSubC (Finset.mem_inter.mp hIn).2⟩, hSig⟩
      · intro hIn; apply (Finset.mem_sdiff.mp h1).2
        rcases Finset.mem_filter.mp hIn with ⟨hO, hSig⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hO).1,
          (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1).2⟩, hSig⟩
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1 with ⟨hIn, hSig⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hIn).1, hSubC (Finset.mem_inter.mp hIn).2⟩, hSig⟩
      · intro hIn; apply (Finset.mem_sdiff.mp h2).2
        rcases Finset.mem_filter.mp hIn with ⟨hO, hSig⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hO).1,
          (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2⟩, hSig⟩
  have hNat : ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (sd (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)).card ≤
      (sd (paperRefinedCellPts hn R0 M_dir c)).card := by
    rw [← Finset.card_biUnion hDisj]; exact Finset.card_le_card hSub
  exact_mod_cast hNat

/-- Exact deterministic 4-way bound on `symmDiffStateCard` under `stepFromCoins`! -/
theorem stepFromCoins_symmDiffStateCard_le {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (w : Fin n × Fin n) (virtCoins : PaperBand1LineIdx n R0 → Bool) (thinCoins : (Fin n × Fin n) → Bool)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    let linePts := fun l : PaperBand1LineIdx n R0 => latticeLinePts l.dir l.toLatticeIntercept
    let next := stepFromCoins linePts st w virtCoins thinCoins
    (symmDiffStateCard next st A σ : ℝ) ≤
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins +
      bernHitCount (st.openSet ∩ A) thinCoins := by
  intro linePts next
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ A) ∩ geometricBlocked st.placed w
  let E_realB1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d => linePts (band1LineOfPtDir d w) ∩ A
  let E_virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).biUnion fun l => linePts l ∩ A
  let E_thin : Finset (Fin n × Fin n) := (st.openSet ∩ A).filter (fun v => thinCoins v = true)
  have hSub : (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) ⊆
      E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    have hvOpenA : v ∈ st.openSet ∩ A := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1 with ⟨hvN, hvA⟩
        dsimp only [next, stepFromCoins] at hvN
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hvN).1).1, hvA⟩
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvOpenA).2
    by_cases hvGeo : v ∈ geometricBlocked st.placed w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvOpenA, hvGeo⟩)))
    · by_cases hvReal : ∃ l : PaperBand1LineIdx n R0, w ∈ linePts l ∧ st.lineState l = 1 ∧ v ∈ linePts l
      · rcases hvReal with ⟨l, hwL, _, hvL⟩
        have hlEq : l = band1LineOfPtDir l.dirIdx w := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w).mp hwL
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hlEq ▸ hvL, hvA⟩⟩)))
      · by_cases hvVirt : ∃ l : PaperBand1LineIdx n R0, ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧ v ∈ linePts l
        · rcases hvVirt with ⟨l, ⟨_, _, hvirtL⟩, hvL⟩
          have hlMeet : l ∈ band1LinesMeeting (R0 := R0) A := by
            unfold band1LinesMeeting; exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, Finset.mem_inter.mpr ⟨hvL, hvA⟩⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvirtL⟩, Finset.mem_inter.mpr ⟨hvL, hvA⟩⟩))
        · by_cases hvTh : thinCoins v = true
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvOpenA, hvTh⟩)
          · have hvNotBlocked : v ∉ geometricBlocked st.placed w ∪
                ((Finset.univ : Finset (PaperBand1LineIdx n R0)).biUnion fun l =>
                  if w ∈ linePts l ∧ st.lineState l = 1 then linePts l else ∅) ∪
                ((Finset.univ : Finset (PaperBand1LineIdx n R0)).biUnion fun l =>
                  if ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
                    (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true
                      then bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
                      else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
                  then linePts l else ∅) := by
              intro hMem
              rcases Finset.mem_union.mp hMem with hGR | hV
              · rcases Finset.mem_union.mp hGR with hG | hR
                · exact hvGeo hG
                · rcases Finset.mem_biUnion.mp hR with ⟨l, _, hIn⟩
                  by_cases hC : w ∈ linePts l ∧ st.lineState l = 1
                  · rw [if_pos hC] at hIn; exact hvReal ⟨l, hC.1, hC.2, hIn⟩
                  · rw [if_neg hC] at hIn; exact absurd hIn (Finset.notMem_empty v)
              · rcases Finset.mem_biUnion.mp hV with ⟨l, _, hIn⟩
                by_cases hC : ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
                    (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true
                      then bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
                      else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
                · rw [if_pos hC] at hIn; exact hvVirt ⟨l, hC.1, hIn⟩
                · rw [if_neg hC] at hIn; exact absurd hIn (Finset.notMem_empty v)
            have hvNextOpen : v ∈ next.openSet := by
              dsimp only [next, stepFromCoins]
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvOpenA).1, hvNotBlocked⟩, ?_⟩
              cases htc : thinCoins v <;> [rfl; exact absurd htc hvTh]
            have hSigDiff : siteStateSig next v ≠ siteStateSig st v := by
              intro hEq
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hvOpenA, hEq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2⟩)
              · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hvNextOpen, hvA⟩,
                  hEq.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2⟩)
            have hExD : ∃ d : PaperBand1DirIdx R0, siteStateSig next v d ≠ siteStateSig st v d := by
              by_contra hAll; push Not at hAll; exact hSigDiff (funext hAll)
            rcases hExD with ⟨d, hdNe⟩
            let l := band1LineOfPtDir d v
            have hvLine : v ∈ linePts l := mem_latticeLinePts_band1LineOfPtDir d v
            have hLineBump : next.lineState l ≠ st.lineState l := by
              intro hEq; apply hdNe; unfold siteStateSig; rw [hEq]
            have hRealOrVirt : w ∈ linePts l ∨ virtCoins l = true := by
              dsimp only [next, stepFromCoins] at hLineBump
              by_contra hNeither; push Not at hNeither
              exact hLineBump (by simp [hNeither.1, hNeither.2])
            rcases hRealOrVirt with hwL | hvirtL
            · have hlEq : l = band1LineOfPtDir d w := by
                have h := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w).mp hwL
                rwa [band1LineOfPtDir_dirIdx] at h
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_inter.mpr ⟨hlEq ▸ hvLine, hvA⟩⟩)))
            · have hlMeet : l ∈ band1LinesMeeting (R0 := R0) A := by
                unfold band1LinesMeeting; exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, Finset.mem_inter.mpr ⟨hvLine, hvA⟩⟩⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvirtL⟩,
                  Finset.mem_inter.mpr ⟨hvLine, hvA⟩⟩))
  have hCReal : (E_realB1.card : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ) := by
    have hNat : E_realB1.card ≤ Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by
      calc E_realB1.card ≤ ∑ d : PaperBand1DirIdx R0, (linePts (band1LineOfPtDir d w) ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _d : PaperBand1DirIdx R0, maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun d _ => card_latticeLinePts_inter_le_max A (band1LineOfPtDir d w)
        _ = Fintype.card (PaperBand1DirIdx R0) * maxBand1LineInterCard (R0 := R0) A := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hNat
  have hCVirt : (E_virt.card : ℝ) ≤ (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins := by
    rw [bernHitCount_eq_card_filter]
    have hNat : E_virt.card ≤ maxBand1LineInterCard (R0 := R0) A * ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card := by
      calc E_virt.card ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true), (linePts l ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true), maxBand1LineInterCard (R0 := R0) A :=
            Finset.sum_le_sum fun l _ => card_latticeLinePts_inter_le_max A l
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hNat
  have hCThin : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ A) thinCoins := by
    rw [bernHitCount_eq_card_filter]
  have hU : (symmDiffStateCard next st A σ : ℝ) ≤ (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by
    have hNat : symmDiffStateCard next st A σ ≤ E_geom.card + E_realB1.card + E_virt.card + E_thin.card :=
      le_trans (Finset.card_le_card hSub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast hNat
  linarith only [hU, hCReal, hCVirt, hCThin]

set_option maxHeartbeats 800000 in
/-- Path-observable Chernoff tail for `B_raw < symmDiffStateCard (ω (j+1)) (ω j) A σ`! -/
theorem fullThreeBandKernel_oneStep_symmDiffBad_prob_le
    {n N R0 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLinePts : spec.linePts = fun l => latticeLinePts l.dir l.toLatticeIntercept)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    {B_geom a_virt a_thin θ_v θ_t : ℝ}
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur j, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (hGeom : ∀ c ∈ spec.A_cur j, ∀ w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c,
      ((((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A) ∩
        geometricBlocked (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed w).card : ℝ) ≤ B_geom) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let B_raw := B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt + a_thin
    μ.condExp ℱ j (fun ω' =>
      if B_raw < (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ : ℝ)
      then (1 : ℝ) else 0) ω ≤
      Real.exp ((Real.exp θ_v - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) * (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - θ_t * a_thin) := by
  intro μ ℱ st B_raw
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
  · let badSt : FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun next =>
      B_raw < (symmDiffStateCard next st A σ : ℝ)
    have hFibEq : μ.condExp ℱ j (fun ω' =>
          if B_raw < (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ : ℝ)
          then (1 : ℝ) else 0) ω =
        μ.condExp ℱ j (fun ω' => if badSt (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      refine congrArg (· / μ.fiberProb ℱ j ω) (Finset.sum_congr rfl fun ω' _ => ?_)
      split_ifs with hH
      · have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        simp only [badSt, hAtJ]
      · rfl
    rw [hFibEq]
    refine fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAb hNonempty badSt
      (band1LinesMeeting (R0 := R0) A) (st.openSet ∩ A) hθv hθt a_virt a_thin ?_
    intro c hc w hw v t hBad
    have hDet := stepFromCoins_symmDiffStateCard_le st w v t A σ
    dsimp only [badSt] at hBad
    rw [hLinePts] at hBad
    have hG := hGeom c hc w hw
    by_contra hNeither; push Not at hNeither
    have hM : (maxBand1LineInterCard (R0 := R0) A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) v ≤
        (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_virt :=
      mul_le_mul_of_nonneg_left hNeither.1.le (Nat.cast_nonneg _)
    linarith only [hBad, hDet, hG, hM, hNeither.2]

/-! ### 4. Unified Weighted `L²` Step Norm `S₂` & Cauchy–Schwarz Energy Increment Bound -/

/-- Exact weighted `L²` step norm `S₂` of `(Δw, Δr)` across all full interior micro-squares of stage `s'`. -/
noncomputable def charEnergyStepL2 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) : ℝ :=
  ∑ c ∈ paperRefinedCellFinset R0 M_dir,
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
    ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
        ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
         ∑ σ : Band1StateSig R0,
           (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
            charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)

lemma charEnergyStepL2_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) :
    0 ≤ charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx := by
  unfold charEnergyStepL2
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

set_option maxHeartbeats 800000 in
/-- Exact Cauchy–Schwarz energy increment bound:
    `|E(j+1) - E(j)| ≤ 2 * √(E(j)) * √(S₂) + S₂`! -/
theorem charEnergyStageInt_abs_diff_le_of_l2 {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) :
    |charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next idx -
     charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx| ≤
      2 * Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx) *
          Real.sqrt (charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx) +
      charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx := by
  let E0 := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx
  let S2 := charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx
  have hE0 : 0 ≤ E0 := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx
  have hS2 : 0 ≤ S2 := charEnergyStepL2_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx
  -- Split `b² - a² = 2 a (b - a) + (b - a)²` term-by-term!
  let linPart : ℝ :=
    ∑ c ∈ paperRefinedCellFinset R0 M_dir,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
      ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
          (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
            (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
             charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) +
           ∑ σ : Band1StateSig R0,
            charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
             (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ))
  have hId : charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next idx - E0 = 2 * linPart + S2 := by
    dsimp only [E0, S2, linPart]; unfold charEnergyStageInt charEnergyStepL2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    set u_c := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c
    rw [← mul_sub, ← mul_assoc, mul_comm 2 u_c, mul_assoc, ← mul_add, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine congrArg (u_c * ·) (Finset.sum_congr rfl fun ij _ => ?_)
    set w_ij := (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
    rw [← mul_sub, ← mul_assoc, mul_comm 2 w_ij, mul_assoc, ← mul_add]
    refine congrArg (w_ij * ·) ?_
    set aW := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
    set bW := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
    have hR : (∑ σ : Band1StateSig R0,
          (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) -
        (∑ σ : Band1StateSig R0,
          (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) =
        2 * (∑ σ : Band1StateSig R0,
          charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
             charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ)) +
        (∑ σ : Band1StateSig R0,
          (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
           charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hR, show bW ^ 2 - aW ^ 2 = 2 * (aW * (bW - aW)) + (bW - aW) ^ 2 by ring]
  -- Cauchy–Schwarz on `linPart`: `|linPart| ≤ √E0 * √S2` via AM–GM `2 |a b| ≤ t a² + t⁻¹ b²` (for all `t > 0`)!
  have hLinLe : |linPart| ≤ Real.sqrt E0 * Real.sqrt S2 := by
    by_cases hE0z : E0 = 0
    · have hZero : linPart = 0 := by
        -- If `E0 = 0`, every nonnegative summand is `0`, so `w_j = 0` and `r_j = 0` whenever weight `> 0`:
        have hEachC : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
            ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
              (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                 ∑ σ : Band1StateSig R0,
                   (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).mp hE0z
        dsimp only [linPart]
        refine Finset.sum_eq_zero fun c hc => ?_
        rcases mul_eq_zero.mp (hEachC c hc) with hu0 | hSum0
        · rw [hu0, zero_mul]
        · have hEachIJ := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ => mul_nonneg (by positivity)
            (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp hSum0
          rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun ij hij => ?_
          rcases mul_eq_zero.mp (hEachIJ ij hij) with hW0 | hSq0
          · rw [hW0, zero_mul]
          · have hw0 : charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 = 0 := by
              have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
                  (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith only [hSq0, hRNN, sq_nonneg (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)]
            have hr0 : ∀ σ, charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ = 0 := by
              have hRS : ∑ σ : Band1StateSig R0,
                  (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 = 0 := by
                rw [hw0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hSq0; exact hSq0
              intro σ
              have hSq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hRS σ (Finset.mem_univ σ)
              exact sq_eq_zero_iff.mp hSq
            simp [hw0, hr0]
      rw [hZero, abs_zero, hE0z, Real.sqrt_zero, zero_mul]
    · by_cases hS2z : S2 = 0
      · have hZero : linPart = 0 := by
          have hEachC := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).mp hS2z
          dsimp only [linPart]
          refine Finset.sum_eq_zero fun c hc => ?_
          rcases mul_eq_zero.mp (hEachC c hc) with hu0 | hSum0
          · rw [hu0, zero_mul]
          · have hEachIJ := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ => mul_nonneg (by positivity)
              (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp hSum0
            rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun ij hij => ?_
            rcases mul_eq_zero.mp (hEachIJ ij hij) with hW0 | hSq0
            · rw [hW0, zero_mul]
            · have hdw0 : charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
                  charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 = 0 := by
                have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
                    (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                     charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 :=
                  Finset.sum_nonneg fun _ _ => sq_nonneg _
                nlinarith only [hSq0, hRNN, sq_nonneg (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
                  charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)]
              have hdr0 : ∀ σ, charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                  charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ = 0 := by
                have hRS : ∑ σ : Band1StateSig R0,
                    (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                     charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 = 0 := by
                  rw [hdw0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hSq0; exact hSq0
                intro σ
                exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hRS σ (Finset.mem_univ σ))
              simp [hdw0, hdr0]
        rw [hZero, abs_zero, hS2z, Real.sqrt_zero, mul_zero]
      · have hE0p : 0 < E0 := lt_of_le_of_ne hE0 (Ne.symm hE0z)
        have hS2p : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm hS2z)
        let t : ℝ := Real.sqrt S2 / Real.sqrt E0
        have htPos : 0 < t := div_pos (Real.sqrt_pos.mpr hS2p) (Real.sqrt_pos.mpr hE0p)
        have hAM : ∀ a b : ℝ, |a * b| ≤ (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := fun a b => by
          have hSq : 0 ≤ (t * |a| - |b|) ^ 2 := sq_nonneg _
          have h1 : 2 * t * |a * b| ≤ t ^ 2 * a ^ 2 + b ^ 2 := by
            rw [abs_mul, ← sq_abs a, ← sq_abs b]; nlinarith only [hSq]
          have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * t by positivity)
          have hL : 2 * t * |a * b| / (2 * t) = |a * b| := by field_simp [htPos.ne']
          have hR : (t ^ 2 * a ^ 2 + b ^ 2) / (2 * t) = (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := by
            field_simp [htPos.ne'] <;> ring
          linarith only [h2, hL, hR]
        have hBound : |linPart| ≤ (t / 2) * E0 + (1 / (2 * t)) * S2 := by
          have hPull : ∀ a b x y z : ℝ, a * (x * y) + b * (x * z) = x * (a * y + b * z) := fun _ _ _ _ _ => by ring
          dsimp only [linPart, E0, S2]; unfold charEnergyStageInt charEnergyStepL2
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          have huNN := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c
          rw [abs_mul, abs_of_nonneg huNN, hPull]
          refine mul_le_mul_of_nonneg_left ?_ huNN
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
          have hWNN : 0 ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2) := by positivity
          rw [abs_mul, abs_of_nonneg hWNN, hPull]
          refine mul_le_mul_of_nonneg_left ?_ hWNN
          have hW := hAM (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)
            (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
             charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)
          have hR : |∑ σ : Band1StateSig R0,
                charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
                 (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                  charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ)| ≤
              (t / 2) * (∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) +
              (1 / (2 * t)) * (∑ σ : Band1StateSig R0,
                (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                 charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ _ => hAM _ _)
          have hTri := abs_add_le
            (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
              (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
               charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1))
            (∑ σ : Band1StateSig R0,
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
               (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ))
          linarith only [hTri, hW, hR]
        have hSimp : (t / 2) * E0 + (1 / (2 * t)) * S2 = Real.sqrt E0 * Real.sqrt S2 := by
          dsimp only [t]
          have hSqE : Real.sqrt E0 * Real.sqrt E0 = E0 := Real.mul_self_sqrt hE0
          have hSqS : Real.sqrt S2 * Real.sqrt S2 = S2 := Real.mul_self_sqrt hS2
          have hEP : Real.sqrt E0 ≠ 0 := (Real.sqrt_pos.mpr hE0p).ne'
          have hSP : Real.sqrt S2 ≠ 0 := (Real.sqrt_pos.mpr hS2p).ne'
          field_simp [hEP, hSP] <;> nlinarith only [hSqE, hSqS]
        linarith only [hBound, hSimp]
  change |charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next idx - E0| ≤
    2 * Real.sqrt E0 * Real.sqrt S2 + S2
  rw [hId]
  have hT := abs_add_le (2 * linPart) S2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hS2] at hT
  linarith only [hT, hLinLe]

/-- Raw state-increment weighted `L²` norm `S₂_raw` (depends ONLY on `symmDiffStateCard`, independent of `a, isIm`!). -/
noncomputable def charEnergyStepL2Raw {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (s' : Fin 10594) : ℝ :=
  ∑ c ∈ paperRefinedCellFinset R0 M_dir,
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c *
    ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      if (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 then 0
      else
        let N_B := ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)
        let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
        (N_B / ((n : ℝ) ^ 2)) *
          ∑ σ : Band1StateSig R0,
            ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) / (N_B * qSl_next)) ^ 2

set_option maxHeartbeats 800000 in
/-- Pointwise comparison `charEnergyStepL2 ≤ C_wr * charEnergyStepL2Raw + C_det * charEnergyStageInt`! -/
theorem charEnergyStepL2_le_raw_add_det {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀)
    {c_beta Δ_q ε_v ε_β : ℝ} (hcBeta : 0 < c_beta) (hΔq0 : 0 ≤ Δ_q) (hεv0 : 0 ≤ ε_v) (hεβ0 : 0 ≤ ε_β)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      c_beta ≤ charBetaTot M_dir n j c ∧ c_beta ≤ charBetaTot M_dir n (j + 1) c)
    (hQRatio : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      |concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c /
       concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c - 1| ≤ Δ_q)
    (hVStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir, ∀ σ : Band1StateSig R0,
      |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ ε_v)
    (hBStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ ε_β) :
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let C_y : ℝ := 4 + 10 * twoPowD / c_beta ^ 2
    charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st next idx ≤
      (2 * C_y) * charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j st next idx.2.2 +
      (4 * C_y * Δ_q ^ 2 + 10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) *
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx := by
  intro twoPowD C_y
  have h2DPos : 0 < twoPowD := Nat.cast_pos.mpr Fintype.card_pos
  have hCyNN : 0 ≤ C_y := by dsimp only [C_y]; positivity
  -- Elementary bound per micro-cell `B`:
  -- `(Δw)² + ∑ σ, (Δr σ)² ≤ C_y * ∑ σ, (Δy σ)² + (10 * (ε_β/c_beta)² + 4 * twoPowD * ε_v²) * (w² + ∑ r²)`!
  have hPull : ∀ a b x y z : ℝ, a * (x * y) + b * (x * z) = x * (a * y + b * z) := fun _ _ _ _ _ => by ring
  unfold charEnergyStepL2 charEnergyStepL2Raw charEnergyStageInt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  have huNN := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c
  rw [hPull]
  refine mul_le_mul_of_nonneg_left ?_ huNN
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ij _ => ?_
  let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
  by_cases hN0 : (microSubCellPts hn R0 M_dir hm B).card = 0
  · simp only [B] at hN0 ⊢
    simp [hN0]
  · simp only [B] at hN0 ⊢
    rw [if_neg hN0]
    have hWNN : 0 ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2) := by positivity
    rw [hPull]
    refine mul_le_mul_of_nonneg_left ?_ hWNN
    let y0 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
    let y1 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next B idx.1 idx.2.1
    let w0 : ℝ := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
    let w1 : ℝ := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next B idx.1 idx.2.1
    let r0 : Band1StateSig R0 → ℝ := charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
    let r1 : Band1StateSig R0 → ℝ := charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) next B idx.1 idx.2.1
    let β0 : ℝ := charBetaTot M_dir n j c
    let β1 : ℝ := charBetaTot M_dir n (j + 1) c
    let v0 : Band1StateSig R0 → ℝ := band1SigProbStep M_dir n j c
    let v1 : Band1StateSig R0 → ℝ := band1SigProbStep M_dir n (j + 1) c
    have hβ0 : c_beta ≤ β0 := (hBetaLo c hc).1
    have hβ1 : c_beta ≤ β1 := (hBetaLo c hc).2
    have hβ0Pos : 0 < β0 := lt_of_lt_of_le hcBeta hβ0
    have hβ1Pos : 0 < β1 := lt_of_lt_of_le hcBeta hβ1
    -- 1. `∑ (y0 σ)² ≤ 2 * (w0² + ∑ (r0 σ)²)`:
    have hSumV0Sq : (∑ σ : Band1StateSig R0, (v0 σ) ^ 2) ≤ 1 := by
      calc _ ≤ ∑ σ : Band1StateSig R0, v0 σ := Finset.sum_le_sum fun σ _ => by
              have hB := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := j) c σ; nlinarith only [hB.1, hB.2]
        _ = β0 := sum_band1SigProbStep_eq_prod j c
        _ ≤ 1 := by
              dsimp only [β0]; unfold charBetaTot
              exact Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
    have hSumV1Sq : (∑ σ : Band1StateSig R0, (v1 σ) ^ 2) ≤ 1 := by
      calc _ ≤ ∑ σ : Band1StateSig R0, v1 σ := Finset.sum_le_sum fun σ _ => by
              have hB := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := j + 1) c σ; nlinarith only [hB.1, hB.2]
        _ = β1 := sum_band1SigProbStep_eq_prod (j + 1) c
        _ ≤ 1 := by
              dsimp only [β1]; unfold charBetaTot
              exact Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
    have hY0Sq : (∑ σ : Band1StateSig R0, (y0 σ) ^ 2) ≤ 2 * (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) := by
      have hEach : ∀ σ, (y0 σ) ^ 2 ≤ 2 * (w0 ^ 2 * (v0 σ) ^ 2) + 2 * (r0 σ) ^ 2 := fun σ => by
        have hEq : y0 σ = w0 * v0 σ + r0 σ := by dsimp only [r0, y0, w0, v0, B]; unfold charResidualR; ring
        rw [hEq]; nlinarith only [sq_nonneg (w0 * v0 σ - r0 σ)]
      calc _ ≤ ∑ σ : Band1StateSig R0, (2 * (w0 ^ 2 * (v0 σ) ^ 2) + 2 * (r0 σ) ^ 2) := Finset.sum_le_sum fun σ _ => hEach σ
        _ = 2 * w0 ^ 2 * (∑ σ : Band1StateSig R0, (v0 σ) ^ 2) + 2 * ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
        _ ≤ 2 * w0 ^ 2 * 1 + 2 * ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hSumV0Sq (by positivity)) le_rfl
        _ = 2 * (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) := by rw [mul_one, ← mul_add]
    -- 2. `(w1 - w0)² ≤ (2 * twoPowD / c_beta²) * ∑ (y1 σ - y0 σ)² + (2 * (ε_β / c_beta)²) * w0²`:
    have hDW : (w1 - w0) ^ 2 ≤
        (2 * twoPowD / c_beta ^ 2) * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) +
        (2 * (ε_β / c_beta) ^ 2) * w0 ^ 2 := by
      have hEqW : w1 - w0 = (∑ σ : Band1StateSig R0, (y1 σ - y0 σ)) / β1 + w0 * ((β0 - β1) / β1) := by
        have hw0Eq : w0 = (∑ σ : Band1StateSig R0, y0 σ) / β0 := rfl
        have hw1Eq : w1 = (∑ σ : Band1StateSig R0, y1 σ) / β1 := rfl
        rw [hw1Eq, hw0Eq, Finset.sum_sub_distrib]
        field_simp [hβ0Pos.ne', hβ1Pos.ne'] <;> ring
      have hCS : (∑ σ : Band1StateSig R0, (y1 σ - y0 σ)) ^ 2 ≤ twoPowD * ∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Band1StateSig R0)) (fun _ => (1 : ℝ)) (fun σ => y1 σ - y0 σ)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h
      have hTerm1 : ((∑ σ : Band1StateSig R0, (y1 σ - y0 σ)) / β1) ^ 2 ≤
          (twoPowD / c_beta ^ 2) * ∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) hCS (sq_pos_of_pos hcBeta) (pow_le_pow_left₀ hcBeta.le hβ1 2)
      have hTerm2 : (w0 * ((β0 - β1) / β1)) ^ 2 ≤ (ε_β / c_beta) ^ 2 * w0 ^ 2 := by
        rw [mul_pow, mul_comm (w0 ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg w0)
        rw [← sq_abs, abs_div, abs_sub_comm, abs_of_pos hβ1Pos]
        exact pow_le_pow_left₀ (by positivity) (div_le_div₀ hεβ0 (hBStep c hc) hcBeta hβ1) 2
      rw [hEqW]
      nlinarith only [sq_nonneg ((∑ σ : Band1StateSig R0, (y1 σ - y0 σ)) / β1 - w0 * ((β0 - β1) / β1)), hTerm1, hTerm2,
        show (2 * twoPowD / c_beta ^ 2) * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) =
          2 * ((twoPowD / c_beta ^ 2) * ∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) by ring]
    -- 3. `∑ (r1 σ - r0 σ)² ≤ 4 * ∑ (y1 σ - y0 σ)² + 4 * (w1 - w0)² + 4 * twoPowD * ε_v² * w0²`:
    have hDR : (∑ σ : Band1StateSig R0, (r1 σ - r0 σ) ^ 2) ≤
        4 * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) + 4 * (w1 - w0) ^ 2 + 4 * twoPowD * ε_v ^ 2 * w0 ^ 2 := by
      have hEach : ∀ σ, (r1 σ - r0 σ) ^ 2 ≤
          4 * (y1 σ - y0 σ) ^ 2 + 4 * (w1 - w0) ^ 2 * (v1 σ) ^ 2 + 4 * w0 ^ 2 * ε_v ^ 2 := fun σ => by
        have hEqR : r1 σ - r0 σ = (y1 σ - y0 σ) - (w1 - w0) * v1 σ - w0 * (v1 σ - v0 σ) := by
          dsimp only [r1, r0, y1, y0, w1, w0, v1, v0, B]; unfold charResidualR; ring
        have hSq3 : ∀ a b c' : ℝ, (a - b - c') ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c' ^ 2 := fun a b c' => by
          nlinarith only [sq_nonneg (a + b), sq_nonneg (a + c'), sq_nonneg (b - c'), sq_nonneg a, sq_nonneg b, sq_nonneg c']
        have hV : (v1 σ - v0 σ) ^ 2 ≤ ε_v ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVStep c hc σ) 2
        have hM := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4 * w0 ^ 2 by positivity)
        rw [hEqR]
        have h3 := hSq3 (y1 σ - y0 σ) ((w1 - w0) * v1 σ) (w0 * (v1 σ - v0 σ))
        linarith only [h3, hM, show 4 * ((w1 - w0) * v1 σ) ^ 2 = 4 * (w1 - w0) ^ 2 * (v1 σ) ^ 2 by ring,
          show 4 * (w0 * (v1 σ - v0 σ)) ^ 2 = 4 * w0 ^ 2 * (v1 σ - v0 σ) ^ 2 by ring]
      calc _ ≤ ∑ σ : Band1StateSig R0, (4 * (y1 σ - y0 σ) ^ 2 + 4 * (w1 - w0) ^ 2 * (v1 σ) ^ 2 + 4 * w0 ^ 2 * ε_v ^ 2) :=
            Finset.sum_le_sum fun σ _ => hEach σ
        _ = 4 * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) +
            4 * (w1 - w0) ^ 2 * (∑ σ : Band1StateSig R0, (v1 σ) ^ 2) + 4 * twoPowD * ε_v ^ 2 * w0 ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [twoPowD]; ring
        _ ≤ _ := add_le_add (add_le_add le_rfl (by have := mul_le_mul_of_nonneg_left hSumV1Sq (show 0 ≤ 4 * (w1 - w0) ^ 2 by positivity); linarith only [this])) le_rfl
    -- 4. `∑ (y1 σ - y0 σ)² ≤ 2 * ∑ (symmDiff / (N_B * qSl_next))² + 2 * Δ_q² * ∑ (y0 σ)²`:
    have hDY : (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) ≤
        2 * (∑ σ : Band1StateSig R0,
          ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm B) σ : ℝ) /
            (((microSubCellPts hn R0 M_dir hm B).card : ℝ) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)) ^ 2) +
        2 * Δ_q ^ 2 * (∑ σ : Band1StateSig R0, (y0 σ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      let NB := ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
      have hNBPos : 0 < NB := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hq0Pos : 0 < q0 := Real.exp_pos _
      have hq1Pos : 0 < q1 := Real.exp_pos _
      have hEqY : y1 σ - y0 σ =
          (egloQHat hn R0 M_dir hm D₀ next B σ idx.1 idx.2.1 - egloQHat hn R0 M_dir hm D₀ st B σ idx.1 idx.2.1) / (NB * q1) +
          (q0 / q1 - 1) * y0 σ := by
        have hy0 : y0 σ = egloQHat hn R0 M_dir hm D₀ st B σ idx.1 idx.2.1 / (NB * q0) := by
          dsimp only [y0, NB, q0]; unfold charYVec; dsimp only; exact if_neg hN0
        have hy1 : y1 σ = egloQHat hn R0 M_dir hm D₀ next B σ idx.1 idx.2.1 / (NB * q1) := by
          dsimp only [y1, NB, q1]; unfold charYVec; dsimp only; exact if_neg hN0
        rw [hy1, hy0]; field_simp [hNBPos.ne', hq0Pos.ne', hq1Pos.ne'] <;> ring
      have hA : ((egloQHat hn R0 M_dir hm D₀ next B σ idx.1 idx.2.1 - egloQHat hn R0 M_dir hm D₀ st B σ idx.1 idx.2.1) / (NB * q1)) ^ 2 ≤
          ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm B) σ : ℝ) / (NB * q1)) ^ 2 := by
        rw [← sq_abs, abs_div, abs_of_pos (mul_pos hNBPos hq1Pos)]
        refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (mul_pos hNBPos hq1Pos).le) 2
        exact abs_weightedStateOpenCount_sub_le_symmDiff (egloCharWeight_abs_le_one D₀ idx.1 idx.2.1) next st _ σ
      have hB : ((q0 / q1 - 1) * y0 σ) ^ 2 ≤ Δ_q ^ 2 * (y0 σ) ^ 2 := by
        rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQRatio c hc) 2
      rw [hEqY]; nlinarith only [sq_nonneg ((egloQHat hn R0 M_dir hm D₀ next B σ idx.1 idx.2.1 - egloQHat hn R0 M_dir hm D₀ st B σ idx.1 idx.2.1) / (NB * q1) - (q0 / q1 - 1) * y0 σ), hA, hB]
    -- 5. Combine `hDW`, `hDR`, `hDY`, `hY0Sq`!
    have hComb1 : (w1 - w0) ^ 2 + ∑ σ : Band1StateSig R0, (r1 σ - r0 σ) ^ 2 ≤
        C_y * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) +
        (10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) *
          (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) := by
      have hRNN : 0 ≤ ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hCoeffNN : 0 ≤ 10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2 := by positivity
      have hMulR : 0 ≤ (10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) *
          (∑ σ : Band1StateSig R0, (r0 σ) ^ 2) := mul_nonneg hCoeffNN hRNN
      have hCyEq : 4 + 5 * (2 * twoPowD / c_beta ^ 2) = C_y := by dsimp only [C_y]; ring
      rw [← hCyEq]
      linarith only [hDW, hDR, hMulR,
        show (4 + 5 * (2 * twoPowD / c_beta ^ 2)) * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) =
          4 * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2) +
          5 * ((2 * twoPowD / c_beta ^ 2) * (∑ σ : Band1StateSig R0, (y1 σ - y0 σ) ^ 2)) by ring,
        show (10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) * (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) =
          5 * ((2 * (ε_β / c_beta) ^ 2) * w0 ^ 2) + 4 * twoPowD * ε_v ^ 2 * w0 ^ 2 +
          (10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) * (∑ σ : Band1StateSig R0, (r0 σ) ^ 2) by ring]
    have hComb2 := mul_le_mul_of_nonneg_left hDY hCyNN
    have hComb3 := mul_le_mul_of_nonneg_left hY0Sq (show 0 ≤ 2 * C_y * Δ_q ^ 2 by positivity)
    linarith only [hComb1, hComb2, hComb3,
      show C_y * (2 * (∑ σ : Band1StateSig R0,
            ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm B) σ : ℝ) /
              (((microSubCellPts hn R0 M_dir hm B).card : ℝ) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)) ^ 2) +
          2 * Δ_q ^ 2 * (∑ σ : Band1StateSig R0, (y0 σ) ^ 2)) =
        (2 * C_y) * (∑ σ : Band1StateSig R0,
            ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm B) σ : ℝ) /
              (((microSubCellPts hn R0 M_dir hm B).card : ℝ) *
                concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)) ^ 2) +
        (2 * C_y * Δ_q ^ 2) * (∑ σ : Band1StateSig R0, (y0 σ) ^ 2) by ring,
      show (4 * C_y * Δ_q ^ 2 + 10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) *
            (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) =
          (2 * C_y * Δ_q ^ 2) * (2 * (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2)) +
          (10 * (ε_β / c_beta) ^ 2 + 4 * twoPowD * ε_v ^ 2) *
            (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) by ring]

/-! ### 5. Bad-Step Event, `ℓ¹·ℓ∞` Jump Cap, and Exact Itô Conditional Expectation `𝔼[S₂_raw | ℱ_j]` -/

lemma charEnergyStepL2Raw_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (s' : Fin 10594) :
    0 ≤ charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j st next s' := by
  unfold charEnergyStepL2Raw
  refine Finset.sum_nonneg fun c _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
    (Finset.sum_nonneg fun ij _ => ?_)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma symmDiffStateCard_le_card {n R0 : ℕ}
    (next st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    symmDiffStateCard next st A σ ≤ A.card := by
  unfold symmDiffStateCard
  refine Finset.card_le_card fun v hv => ?_
  rcases Finset.mem_union.mp hv with h1 | h2
  · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1).2
  · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2

lemma sum_paperRefinedCellPts_card_le_nsq {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) :
    (∑ c ∈ paperRefinedCellFinset R0 M_dir, ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤
      (n : ℝ) ^ 2 := by
  have hDisj : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
      (fun c => paperRefinedCellPts hn R0 M_dir c) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hNat : ∑ c ∈ paperRefinedCellFinset R0 M_dir, (paperRefinedCellPts hn R0 M_dir c).card ≤ n ^ 2 := by
    rw [← Finset.card_biUnion hDisj]
    calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n ^ 2 := by simp [sq]
  exact_mod_cast hNat

lemma sum_fullMicroSquares_card_le_cell_card {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (c : PaperRefinedCell R0) :
    (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) ≤
      ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
  have hDisj : Set.PairwiseDisjoint (fullMicroSquares hn R0 M_dir hm c : Set (Fin m × Fin m))
      (fun ij : Fin m × Fin m => microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) := fun ij₁ _ ij₂ _ hNe =>
    fullMicroSquares_disjoint_pts hn R0 M_dir hm (fun h => hNe (congrArg Prod.snd h))
  have hNat : ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≤
      (paperRefinedCellPts hn R0 M_dir c).card := by
    rw [← Finset.card_biUnion hDisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun ij _ =>
      microSubCellPts_subset_cell hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)
  exact_mod_cast hNat

/-- Worst-case deterministic cap on `charEnergyStepL2Raw` (used ONLY on the `O(exp(-L_ch))` bad-step event!):
    `charEnergyStepL2Raw ≤ 160000 * 2^D / q_min²`. -/
theorem charEnergyStepL2Raw_abs_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st next : FullProcessState n (PaperBand1LineIdx n R0))
    (s' : Fin 10594) {q_min : ℝ} (hqMin : 0 < q_min)
    (hQSlLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      q_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) :
    charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j st next s' ≤
      (160000 : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2D : (0 : ℝ) ≤ (Fintype.card (Band1StateSig R0) : ℝ) := Nat.cast_nonneg _
  unfold charEnergyStepL2Raw
  calc _ ≤ ∑ c ∈ paperRefinedCellFinset R0 M_dir,
            (160000 : ℝ) *
              ((((paperRefinedCellPts hn R0 M_dir c).card : ℝ) / ((n : ℝ) ^ 2)) *
                ((Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          by_cases huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c
          · have hqLe := hQSlLo c hc huPos
            have hqNextPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c := Real.exp_pos _
            have hIn : (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                if (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 then (0 : ℝ)
                else
                  (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                    ∑ σ : Band1StateSig R0,
                      ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) /
                        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)) ^ 2) ≤
                (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) / ((n : ℝ) ^ 2)) *
                  ((Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) := by
              calc _ ≤ ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                          ((Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) := by
                      refine Finset.sum_le_sum fun ij _ => ?_
                      by_cases hN0 : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0
                      · rw [if_pos hN0]; positivity
                      · rw [if_neg hN0]
                        have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
                          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                        calc (∑ σ : Band1StateSig R0,
                              ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) /
                                (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                                  concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                                    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)) ^ 2)
                            ≤ ∑ _σ : Band1StateSig R0, (1 / q_min ^ 2) := by
                              refine Finset.sum_le_sum fun σ _ => ?_
                              have hSDLe : (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) ≤
                                  ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
                                Nat.cast_le.mpr (symmDiffStateCard_le_card next st _ σ)
                              have hFrac : (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) /
                                  (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                                    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                                      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ≤
                                  1 / q_min := by
                                calc _ ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) /
                                        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
                                          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                                            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) :=
                                      div_le_div_of_nonneg_right hSDLe (mul_pos hNBPos hqNextPos).le
                                  _ = 1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                                        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c := by
                                      field_simp [hNBPos.ne', hqNextPos.ne']
                                  _ ≤ 1 / q_min := one_div_le_one_div_of_le hqMin hqLe
                              have hSq := pow_le_pow_left₀ (by positivity) hFrac 2
                              rwa [one_div_pow] at hSq
                          _ = (Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2 := by
                              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
                _ = ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                      ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) / ((n : ℝ) ^ 2)) *
                      ((Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) := by
                      rw [← Finset.sum_mul, ← Finset.sum_div]
                _ ≤ (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) / ((n : ℝ) ^ 2)) *
                      ((Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) :=
                      mul_le_mul_of_nonneg_right
                        (div_le_div_of_nonneg_right (sum_fullMicroSquares_card_le_cell_card hn R0 M_dir hm c) (sq_nonneg _))
                        (by positivity)
            exact mul_le_mul (stage_cell_velocity_le s' c) hIn
              (Finset.sum_nonneg fun _ _ => by split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by norm_num)
          · have hu0 : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c = 0 :=
              le_antisymm (not_lt.mp huPos) (unifiedStageCellVelGen_nonneg _ _ _ _ _)
            rw [hu0, zero_mul]; positivity
    _ = ((160000 : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) *
          ((∑ c ∈ paperRefinedCellFinset R0 M_dir, ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) / ((n : ℝ) ^ 2)) := by
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ((160000 : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) / q_min ^ 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (sq_pos_of_pos hnPos)]
          exact sum_paperRefinedCellPts_card_le_nsq hn R0 M_dir
    _ = _ := mul_one _

/-- Observable one-step bad event for `charEnergyStepL2Raw` at stage `s'` (independent of `a, isIm`!):
    either some active-stage micro-cell `(c, ij, σ)` exceeds `B_micro` or some active-stage macro-cell `(c, σ)`
    exceeds `B_macro`. -/
def charEnergyStepBad {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) {m : ℕ} (hm : 0 < m)
    (s' : Fin 10594) (B_micro B_macro : ℝ)
    (st next : FullProcessState n (PaperBand1LineIdx n R0)) : Prop :=
  ∃ c ∈ paperRefinedCellFinset R0 M_dir,
    0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c ∧
    ((∃ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∃ σ : Band1StateSig R0,
        B_micro < (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ)) ∨
     (∃ σ : Band1StateSig R0,
        B_macro < (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)))

/-- Master `ℓ¹·ℓ∞` reduction on `¬ charEnergyStepBad`: bounds `charEnergyStepL2Raw` by a linear
    weighted sum of macro-cell `symmDiffStateCard`! Drives BOTH the worst-case jump cap AND the
    Itô conditional expectation `𝔼[S₂_raw | ℱ_j]`! -/
theorem charEnergyStepL2Raw_le_weighted_macro_of_not_bad {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ) (j : ℕ)
    (st next : FullProcessState n (PaperBand1LineIdx n R0)) (s' : Fin 10594)
    {B_micro B_macro N_B_lo : ℝ} (hBmicro0 : 0 ≤ B_micro) (hNBLoPos : 0 < N_B_lo)
    (hNotBad : ¬ charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro st next)
    (hNBGe : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        N_B_lo ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) :
    charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j st next s' ≤
      ((160000 : ℝ) * B_micro / (((n : ℝ) ^ 2) * N_B_lo)) *
        ∑ c ∈ (paperRefinedCellFinset R0 M_dir).filter
            (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c),
          (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
          ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold charEnergyStepL2Raw
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun c hc => ?_
  by_cases huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c
  · rw [if_pos huPos]
    set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    have hq1Pos : 0 < q1 := Real.exp_pos _
    have hMicroLe : ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∀ σ : Band1StateSig R0,
        (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) ≤ B_micro := by
      intro ij hij σ; by_contra hGt; push Not at hGt
      exact hNotBad ⟨c, hc, huPos, Or.inl ⟨ij, hij, σ, hGt⟩⟩
    have hIn : (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        if (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 then (0 : ℝ)
        else
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ∑ σ : Band1StateSig R0,
              ((symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) /
                (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * q1)) ^ 2) ≤
        (B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (1 / q1 ^ 2) *
          ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) := by
      calc _ ≤ ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                (B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (1 / q1 ^ 2) *
                  ∑ σ : Band1StateSig R0,
                    (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) := by
              refine Finset.sum_le_sum fun ij hij => ?_
              have hNBGeIJ := hNBGe c hc huPos ij hij
              have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
                lt_of_lt_of_le hNBLoPos hNBGeIJ
              have hNBNe0 : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 := by
                intro h0; rw [h0, Nat.cast_zero] at hNBPos; exact lt_irrefl 0 hNBPos
              rw [if_neg hNBNe0, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun σ _ => ?_
              set sd := (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ)
              set NB := ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)
              have hSD0 : 0 ≤ sd := Nat.cast_nonneg _
              have hEqL : (NB / ((n : ℝ) ^ 2)) * (sd / (NB * q1)) ^ 2 =
                  (sd / (((n : ℝ) ^ 2) * NB)) * (1 / q1 ^ 2) * sd := by
                field_simp [hnPos.ne', hNBPos.ne', hq1Pos.ne'] <;> ring
              rw [hEqL]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hSD0
              exact div_le_div₀ hBmicro0 (hMicroLe ij hij σ) (by positivity)
                (mul_le_mul_of_nonneg_left hNBGeIJ (sq_nonneg _))
        _ = (B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (1 / q1 ^ 2) *
              ∑ σ : Band1StateSig R0, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                (symmDiffStateCard next st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (1 / q1 ^ 2) *
              ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun σ _ => sum_fullMicroSquares_symmDiffStateCard_le hn hm next st c σ)
                (by positivity)
    have hMul := mul_le_mul (stage_cell_velocity_le s' c) hIn
      (Finset.sum_nonneg fun _ _ => by split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (by norm_num)
    linarith only [hMul,
      show (160000 : ℝ) * ((B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (1 / q1 ^ 2) *
            ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) =
          ((160000 : ℝ) * B_micro / (((n : ℝ) ^ 2) * N_B_lo)) *
            ((1 / q1 ^ 2) * ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) by ring]
  · rw [if_neg huPos]
    have hu0 : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c = 0 :=
      le_antisymm (not_lt.mp huPos) (unifiedStageCellVelGen_nonneg _ _ _ _ _)
    rw [hu0, zero_mul]

/-- Worst-case `¬ bad` jump cap on `charEnergyStepL2Raw` (`= O(n^{-1.90 ε₀})`)! -/
theorem charEnergyStepL2Raw_le_of_not_bad {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ) (j : ℕ)
    (st next : FullProcessState n (PaperBand1LineIdx n R0)) (s' : Fin 10594)
    {B_micro B_macro N_B_lo q_min : ℝ} (hBmicro0 : 0 ≤ B_micro) (hBmacro0 : 0 ≤ B_macro)
    (hNBLoPos : 0 < N_B_lo) (hqMinPos : 0 < q_min)
    (hNotBad : ¬ charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro st next)
    (hNBGe : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        N_B_lo ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ))
    (hQSlLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      q_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) :
    let K_ref : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j st next s' ≤
      (160000 : ℝ) * K_ref * twoPowD * (B_micro * B_macro) / (((n : ℝ) ^ 2) * N_B_lo * q_min ^ 2) := by
  intro K_ref twoPowD
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hBase := charEnergyStepL2Raw_le_weighted_macro_of_not_bad hn R0 M_dir RB2 hm C0 uMax eta1 j st next s'
    hBmicro0 hNBLoPos hNotBad hNBGe
  have hSumLe : (∑ c ∈ (paperRefinedCellFinset R0 M_dir).filter
        (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c),
      (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
      ∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) ≤
      K_ref * (twoPowD * B_macro / q_min ^ 2) := by
    calc _ ≤ ∑ _c ∈ (paperRefinedCellFinset R0 M_dir).filter
            (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c),
            (twoPowD * B_macro / q_min ^ 2) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases Finset.mem_filter.mp hc with ⟨hcMem, huPos⟩
          have hqLe := hQSlLo c hcMem huPos
          have hMacLe : ∀ σ : Band1StateSig R0,
              (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) ≤ B_macro := fun σ => by
            by_contra hGt; push Not at hGt
            exact hNotBad ⟨c, hcMem, huPos, Or.inr ⟨σ, hGt⟩⟩
          have hSumSig : (∑ σ : Band1StateSig R0, (symmDiffStateCard next st (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) ≤
              twoPowD * B_macro := by
            calc _ ≤ ∑ _σ : Band1StateSig R0, B_macro := Finset.sum_le_sum fun σ _ => hMacLe σ
              _ = twoPowD * B_macro := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hInvQ : 1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2 ≤ 1 / q_min ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hqMinPos) (pow_le_pow_left₀ hqMinPos.le hqLe 2)
          have hMul := mul_le_mul hInvQ hSumSig (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          linarith only [hMul, show (1 / q_min ^ 2) * (twoPowD * B_macro) = twoPowD * B_macro / q_min ^ 2 by ring]
      _ = (((paperRefinedCellFinset R0 M_dir).filter
            (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c)).card : ℝ) *
            (twoPowD * B_macro / q_min ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K_ref * (twoPowD * B_macro / q_min ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
  have hStep := le_trans hBase (mul_le_mul_of_nonneg_left hSumLe (by positivity))
  have hEq : ((160000 : ℝ) * B_micro / (((n : ℝ) ^ 2) * N_B_lo)) * (K_ref * (twoPowD * B_macro / q_min ^ 2)) =
      (160000 : ℝ) * K_ref * twoPowD * (B_micro * B_macro) / (((n : ℝ) ^ 2) * N_B_lo * q_min ^ 2) := by
    field_simp [hnPos.ne', hNBLoPos.ne', hqMinPos.ne'] <;> ring
  linarith only [hStep, hEq]

private lemma condExp_sum_eq_charStep {Ω β : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (S : Finset β) (F : β → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ j (fun ω' => ∑ b ∈ S, F b ω') ω = ∑ b ∈ S, μ.condExp ℱ j (F b) ω := by
  induction S using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | insert a s ha ih =>
    have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') = fun ω' => F a ω' + ∑ b ∈ s, F b ω' := by
      funext ω'; exact Finset.sum_insert ha
    rw [hEq, μ.condExp_add ℱ j, ih, Finset.sum_insert ha]

private lemma condExp_mono_fiber_charStep {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (f g : Ω → ℝ) (ω : Ω)
    (hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' → f ω' ≤ g ω') :
    μ.condExp ℱ j f ω ≤ μ.condExp ℱ j g ω := by
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib, if_pos hFib]
  · unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
    have hFibPos : 0 < μ.fiberProb ℱ j ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
        (Ne.symm hFib)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
    by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
    · rw [if_pos hH, if_pos hH]
      by_cases hPos : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hPt ω' hH hPos) hPos.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω')
        simp [h0]
    · rw [if_neg hH, if_neg hH]

/-- **EXACT ONE-STEP EXPECTED SYMMETRIC-DIFFERENCE BOUND (`fullThreeBandKernel_oneStep_symmDiff_condExp_le`)**:
    Twin of `ConcreteGloDischarge.fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le` for the
    exact symmetric-difference cardinality `symmDiffStateCard`! -/
theorem fullThreeBandKernel_oneStep_symmDiff_condExp_le
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hj : j < N) (c : PaperRefinedCell R0)
    (A : Finset (Fin n × Fin n)) (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    μ.condExp ℱ j (fun ω' =>
      (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ : ℝ)) ω ≤
      ∑ v ∈ st.openSet ∩ A,
        ((∑ d : PaperBand1DirIdx R0, rC d) +
          spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v) := by
  intro spec μ ℱ st rC
  have hRC_nn : ∀ d : PaperBand1DirIdx R0, 0 ≤ rC d := fun d => by
    dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
    have hP1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      M_dir (certStageOfStep n j) d.1 (c.band1Band d)
    have hP2 := betaTotOf_band1ParamOfLoad_pos
      (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hRHS_nn : ∀ v ∈ st.openSet ∩ A,
      0 ≤ (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v := by
    intro v hv
    have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => hRC_nn d
    have h2 : 0 ≤ spec.hLowMax j :=
      le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1 (hB2Le v hv)
    have h3 : 0 ≤ band3DelProb spec j st v :=
      (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
    have h4 : 0 ≤ spec.pSub j v := concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v
    linarith
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib]; exact Finset.sum_nonneg hRHS_nn
  · have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v') :=
      fun _ _ _ h => h.2.2.2.1
    have hPSubNN : ∀ v ∈ st.openSet ∩ A, 0 ≤ spec.pSub j v := fun v _ =>
      concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v
    have hFiberPath : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st ∧
        FullBand1Invariant spec st ∧
        FullBand1Invariant spec (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ∧
        (∀ l, (st.lineState l).1 ≤ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1) ∧
        (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ⊆ st.openSet := by
      intro ω' hH hPos
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      have hInvJ : FullBand1Invariant spec st := by
        rw [← hAtJ]; exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos j hj.le
      have hInvNext : FullBand1Invariant spec (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
        fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos (j + 1) hj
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
      exact ⟨hAtJ, hInvJ, hInvNext,
        fullThreeBandTrans_lineState_mono spec j st _ hStepPos,
        fullThreeBandTrans_openSet_subset spec j st _ hStepPos⟩
    have hInvSt : FullBand1Invariant spec st := by
      have hPosFib : 0 < μ.fiberProb ℱ j ω :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
          (Ne.symm hFib)
      obtain ⟨ω', _, hTermPos⟩ : ∃ ω' ∈ (Finset.univ : Finset _),
          0 < (if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0) := by
        by_contra hAll; push Not at hAll
        have hZ : μ.fiberProb ℱ j ω ≤ 0 := (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
        exact not_lt_of_ge hZ hPosFib
      by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
      · rw [if_pos hH] at hTermPos; exact (hFiberPath ω' hH hTermPos).2.1
      · rw [if_neg hH] at hTermPos; exact (lt_irrefl 0 hTermPos).elim
    let enter : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun v ω' => if v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ then (1 : ℝ) else 0
    let leave : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun v ω' => if v ∉ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ then (1 : ℝ) else 0
    let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v ω' => v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet
    let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
        (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v d ω' => (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
        bumpLineState (st.lineState (band1LineOfPtDir d v))
    have hSDPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ : ℝ) ≤
          (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtJ, _, _, _, hSubOpen⟩
      rw [hAtJ]
      set next := ω' ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hDisj : Disjoint (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ)
          (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) :=
        Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      unfold symmDiffStateCard
      rw [Finset.card_union_of_disjoint hDisj, Nat.cast_add]
      have h1 : ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card : ℝ) =
          ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω' := by
        dsimp only [enter]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine congrArg (fun S : Finset (Fin n × Fin n) => (S.card : ℝ)) ?_
        ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, stateLabeledOpenSet, Finset.mem_inter]
        constructor
        · rintro ⟨⟨⟨hvN, hvA⟩, hSigN⟩, hNotSt⟩
          refine ⟨⟨⟨hSubOpen hvN, hvA⟩, fun hEq => hNotSt ⟨⟨hSubOpen hvN, hvA⟩, hEq⟩⟩, ⟨⟨hvN, hvA⟩, hSigN⟩⟩
        · rintro ⟨⟨_, hSigNe⟩, ⟨⟨hvN, hvA⟩, hSigN⟩⟩
          exact ⟨⟨⟨hvN, hvA⟩, hSigN⟩, fun hSt => hSigNe hSt.2⟩
      have h2 : ((stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card : ℝ) =
          ∑ v ∈ stateLabeledOpenSet st A σ, leave v ω' := by
        dsimp only [leave, next]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine congrArg (fun S : Finset (Fin n × Fin n) => (S.card : ℝ)) ?_
        ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]
      rw [h1, h2]
    have hHitProb : ∀ v ∈ st.openSet ∩ A, ∀ d : PaperBand1DirIdx R0,
        μ.condExp ℱ j (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω = rC d := by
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
      have hEqT := fullThreeBandKernel_oneStep_lineBump_eq_target spec hj (band1LineOfPtDir d v)
        ω hFib hNotAb hNonempty hlOpen hSl.1 hSl.2.1 hSl.2.2
      rwa [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 j c hvCell d] at hEqT
    have hEnterLe : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        μ.condExp ℱ j (enter v) ω ≤
          (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v := by
      intro v hv
      have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
      have hSigNe : siteStateSig st v ≠ σ := (Finset.mem_filter.mp hv).2
      have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
      have hEnterPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          enter v ω' ≤ ∑ d : PaperBand1DirIdx R0, if hit v d ω' then (1 : ℝ) else 0 := by
        intro ω' hH hPos
        rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
        dsimp only [enter]
        by_cases hE : v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ
        · rw [if_pos hE]
          have hvNext : v ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet := (Finset.mem_inter.mp (Finset.mem_filter.mp hE).1).1
          have hNextSig : siteStateSig (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) v = σ := (Finset.mem_filter.mp hE).2
          have hEx : ∃ d : PaperBand1DirIdx R0, siteStateSig st v d = false ∧ σ d = true := by
            by_contra hNo; push Not at hNo
            apply hSigNe; funext d
            have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1 hInvSt hInvNext hMono hvSt hvNext d
            cases hsd : siteStateSig st v d
            · cases hσd : σ d
              · rfl
              · exact (hNo d hsd hσd).elim
            · have := hChar.2.1 hsd; rw [hNextSig] at this; exact this.symm
          rcases hEx with ⟨d₀, hsd0, hσ0⟩
          have hHit0 : hit v d₀ ω' := ((siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
            hInvSt hInvNext hMono hvSt hvNext d₀).2.2 hsd0).mp (by rw [hNextSig, hσ0])
          calc (1 : ℝ) = if hit v d₀ ω' then (1 : ℝ) else 0 := by rw [if_pos hHit0]
            _ ≤ ∑ d : PaperBand1DirIdx R0, if hit v d ω' then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun d => if hit v d ω' then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ d₀)
        · rw [if_neg hE]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hCE := condExp_mono_fiber_charStep μ ℱ j _ _ ω hEnterPt
      rw [condExp_sum_eq_charStep] at hCE
      have hSumHit : (∑ d : PaperBand1DirIdx R0, μ.condExp ℱ j (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
          ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_congr rfl fun d _ => hHitProb v hvInter d
      rw [hSumHit] at hCE
      have h2 : 0 ≤ spec.hLowMax j :=
        le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1 (hB2Le v hvInter)
      have h3 : 0 ≤ band3DelProb spec j st v :=
        (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
      have h4 : 0 ≤ spec.pSub j v := hPSubNN v hvInter
      linarith
    have hLeaveLe : ∀ v ∈ stateLabeledOpenSet st A σ,
        μ.condExp ℱ j (leave v) ω ≤
          (∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v := by
      intro v hv
      have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
      have hSigEq : siteStateSig st v = σ := (Finset.mem_filter.mp hv).2
      have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
      have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
      have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub hvA
      have hSlackV : ∀ l ∈ band1CloseSet spec st v,
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
            spec.targetRate j l ∧
          spec.targetRate j l ≤ 1 ∧
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 :=
        fun l hl => hSlackAll l (by rw [(Finset.mem_filter.mp hl).2.1]; decide)
      have hDiedHi := fullThreeBandKernel_oneStep_siteDel_upper_exact spec hj v ω hFib hNotAb hNonempty
        hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
      set S0 : Finset (PaperBand1DirIdx R0) := Finset.univ.filter (fun d => σ d = false)
      have hLeavePt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          leave v ω' ≤ (if died v ω' then (1 : ℝ) else 0) + ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 := by
        intro ω' hH hPos
        rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
        dsimp only [leave]
        by_cases hL : v ∉ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ
        · rw [if_pos hL]
          by_cases hD : died v ω'
          · rw [if_pos hD]
            have hSNN : 0 ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
          · rw [if_neg hD, zero_add]
            have hvNext : v ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet := by by_contra hNot; exact hD hNot
            have hSigNeNext : siteStateSig (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) v ≠ σ := fun hEq =>
              hL (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hvNext, hvA⟩, hEq⟩)
            have hEx : ∃ d : PaperBand1DirIdx R0, d ∈ S0 ∧ hit v d ω' := by
              by_contra hNo; push Not at hNo
              apply hSigNeNext; funext d
              have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1 hInvSt hInvNext hMono hvSt hvNext d
              cases hσd : σ d
              · have hsd0 : siteStateSig st v d = false := by rw [hSigEq, hσd]
                have hNotHit : ¬ hit v d ω' := hNo d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hσd⟩)
                cases hnd : siteStateSig (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) v d
                · rfl
                · exact (hNotHit ((hChar.2.2 hsd0).mp hnd)).elim
              · exact hChar.2.1 (by rw [hSigEq, hσd])
            rcases hEx with ⟨d₀, hd₀, hHit0⟩
            calc (1 : ℝ) = if hit v d₀ ω' then (1 : ℝ) else 0 := by rw [if_pos hHit0]
              _ ≤ ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun d => if hit v d ω' then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hd₀
        · rw [if_neg hL]
          exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hCE := condExp_mono_fiber_charStep μ ℱ j _ _ ω hLeavePt
      rw [μ.condExp_add ℱ j, condExp_sum_eq_charStep] at hCE
      have hSumS0 : (∑ d ∈ S0, μ.condExp ℱ j (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
          ∑ d ∈ S0, rC d := Finset.sum_congr rfl fun d _ => hHitProb v hvInter d
      have hCloseEq : (∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + (∑ d ∈ S0, rC d) =
          ∑ d : PaperBand1DirIdx R0, rC d := by
        rw [sum_band1CloseSet_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 j st c hvCell]
        simp_rw [hSigEq]
        have hS0' : (∑ d ∈ S0, rC d) = ∑ d : PaperBand1DirIdx R0, if σ d = false then rC d else 0 := by
          dsimp only [S0]; rw [Finset.sum_filter]
        rw [hS0', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by cases σ d <;> simp [rC]
      rw [hSumS0] at hCE; linarith
    have hMain := condExp_mono_fiber_charStep μ ℱ j _ _ ω hSDPt
    rw [μ.condExp_add ℱ j, condExp_sum_eq_charStep, condExp_sum_eq_charStep] at hMain
    calc _ ≤ (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
                ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) +
              (∑ v ∈ stateLabeledOpenSet st A σ,
                ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) :=
            le_trans hMain (add_le_add (Finset.sum_le_sum hEnterLe) (Finset.sum_le_sum hLeaveLe))
      _ = _ := by
            rw [add_comm]
            exact Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A) (fun v => siteStateSig st v = σ) _

/-- **EXACT ITÔ CONDITIONAL EXPECTATION BOUND FOR `charEnergyStepL2Raw`** (`= O((ln n / n) * n^{η₁/3 - 0.946 ε₀})`):
    Splits pointwise via `charEnergyStepL2Raw ≤ weighted_macro + 1_{bad} * M_raw_abs` (using nonnegativity
    of `weighted_macro` everywhere!), then applies `fullThreeBandKernel_oneStep_symmDiff_condExp_le`
    to every active-stage macro-cell `c`! -/
theorem charEnergyStepL2Raw_condExp_le
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) {j : ℕ} (hj : j < N) (s' : Fin 10594)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    {B_micro B_macro N_B_lo q_min q_ratio stepRate_max : ℝ}
    (hBmicro0 : 0 ≤ B_micro) (hNBLoPos : 0 < N_B_lo) (hqMinPos : 0 < q_min)
    (hqRatio0 : 0 ≤ q_ratio) (hRate0 : 0 ≤ stepRate_max)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) < 1)
    (hNBGe : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        N_B_lo ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ))
    (hQSlLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      q_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)
    (hCellGood : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let A := paperRefinedCellPts hn R0 M_dir c
      (∀ v ∈ st.openSet ∩ A, v ∈ spec.livePts j ∧
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) +
          spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v ≤ stepRate_max) ∧
      ((st.openSet ∩ A).card : ℝ) ≤
        2 * (A.card : ℝ) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c ∧
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c ≤
        q_ratio * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let M_raw_abs : ℝ := (160000 : ℝ) * twoPowD / q_min ^ 2
    μ.condExp ℱ j (fun ω' =>
      charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j
        (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) s') ω ≤
      ((320000 : ℝ) * twoPowD * q_ratio * B_micro / (N_B_lo * q_min)) * stepRate_max +
      M_raw_abs * μ.condExp ℱ j (fun ω' =>
        if charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
        then (1 : ℝ) else 0) ω := by
  intro spec μ ℱ twoPowD M_raw_abs
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let actCells := (paperRefinedCellFinset R0 M_dir).filter
    (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c)
  let coef : ℝ := (160000 : ℝ) * B_micro / (((n : ℝ) ^ 2) * N_B_lo)
  have hCoefNN : 0 ≤ coef := by dsimp only [coef]; positivity
  -- Pointwise domination everywhere on the fiber: `S₂_raw ≤ coef * ∑_c (1/q1²) ∑_σ sd + M_raw_abs * 1_{bad}`!
  have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      charEnergyStepL2Raw hn R0 M_dir RB2 hm C0 uMax eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) s' ≤
        coef * (∑ c ∈ actCells,
          (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
          ∑ σ : Band1StateSig R0,
            (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
              (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) +
        M_raw_abs * (if charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) := by
    intro ω' _ _
    set st' := ω' ⟨j, Nat.lt_succ_of_le hj.le⟩
    set nx' := ω' ⟨j + 1, Nat.succ_lt_succ hj⟩
    have hLinNN : 0 ≤ coef * (∑ c ∈ actCells,
        (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
        ∑ σ : Band1StateSig R0, (symmDiffStateCard nx' st' (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) :=
      mul_nonneg hCoefNN (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    by_cases hBad : charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro st' nx'
    · rw [if_pos hBad, mul_one]
      have hAbs := charEnergyStepL2Raw_abs_le hn R0 M_dir RB2 hm C0 uMax eta1 j st' nx' s' hqMinPos hQSlLo
      linarith only [hAbs, hLinNN]
    · rw [if_neg hBad, mul_zero, add_zero]
      exact charEnergyStepL2Raw_le_weighted_macro_of_not_bad hn R0 M_dir RB2 hm C0 uMax eta1 j st' nx' s'
        hBmicro0 hNBLoPos hBad hNBGe
  have hCE1 := condExp_mono_fiber_charStep μ ℱ j _ _ ω hPt
  rw [μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, μ.condExp_const_mul ℱ j, condExp_sum_eq_charStep] at hCE1
  have hTerm1 : coef * (∑ c ∈ actCells,
      μ.condExp ℱ j (fun ω' =>
        (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
        ∑ σ : Band1StateSig R0,
          (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
            (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) ω) ≤
      ((320000 : ℝ) * twoPowD * q_ratio * B_micro / (N_B_lo * q_min)) * stepRate_max := by
    have hPerC : ∀ c ∈ actCells,
        μ.condExp ℱ j (fun ω' =>
          (1 / (concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ^ 2) *
          ∑ σ : Band1StateSig R0,
            (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
              (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) ω ≤
          ((2 * twoPowD * q_ratio * stepRate_max) / q_min) *
            ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcMem, huPos⟩
      rcases hCellGood c hcMem huPos with ⟨hSite, hOpenU, hQR⟩
      have hqLo := hQSlLo c hcMem huPos
      set q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      have hq1Pos : 0 < q1 := Real.exp_pos _
      rw [μ.condExp_const_mul ℱ j, condExp_sum_eq_charStep]
      have hPerSig : ∀ σ : Band1StateSig R0,
          μ.condExp ℱ j (fun ω' =>
            (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
              (paperRefinedCellPts hn R0 M_dir c) σ : ℝ)) ω ≤
            (2 * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) * (q_ratio * q1)) * stepRate_max := by
        intro σ
        have hSD := fullThreeBandKernel_oneStep_symmDiff_condExp_le hn R0 M_dir RB2 C0 uMax eta1 hj c
          (paperRefinedCellPts hn R0 M_dir c) Finset.Subset.rfl σ ω hNotAb hNonempty
          (fun v hv => (hSite v hv).1) (fun v hv => (hSite v hv).2.1) (fun v hv => (hSite v hv).2.2.1) hSlackAll
        have hSumR : (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c,
              ((∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) +
                spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v + spec.pSub j v)) ≤
            (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) * stepRate_max := by
          calc _ ≤ ∑ _v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c, stepRate_max :=
                Finset.sum_le_sum fun v hv => (hSite v hv).2.2.2
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hOpenQ1 : (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
            2 * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) * (q_ratio * q1) :=
          le_trans hOpenU (mul_le_mul_of_nonneg_left hQR (by positivity))
        exact le_trans hSD (le_trans hSumR (mul_le_mul_of_nonneg_right hOpenQ1 hRate0))
      calc (1 / q1 ^ 2) * ∑ σ : Band1StateSig R0, _
          ≤ (1 / q1 ^ 2) * (twoPowD * ((2 * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) * (q_ratio * q1)) * stepRate_max)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _σ : Band1StateSig R0, ((2 * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) * (q_ratio * q1)) * stepRate_max) :=
                  Finset.sum_le_sum fun σ _ => hPerSig σ
              _ = _ := by dsimp only [twoPowD]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((2 * twoPowD * q_ratio * stepRate_max) / q1) * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
            field_simp [hq1Pos.ne'] <;> ring
        _ ≤ ((2 * twoPowD * q_ratio * stepRate_max) / q_min) * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hqMinPos hqLo) (Nat.cast_nonneg _)
    calc coef * ∑ c ∈ actCells, _
        ≤ coef * ∑ c ∈ actCells, (((2 * twoPowD * q_ratio * stepRate_max) / q_min) * ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPerC) hCoefNN
      _ = coef * ((2 * twoPowD * q_ratio * stepRate_max) / q_min) *
            ∑ c ∈ actCells, ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by rw [← Finset.mul_sum]; ring
      _ ≤ coef * ((2 * twoPowD * q_ratio * stepRate_max) / q_min) * ((n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun c => ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))
              (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
            (sum_paperRefinedCellPts_card_le_nsq hn R0 M_dir)
      _ = ((320000 : ℝ) * twoPowD * q_ratio * B_micro / (N_B_lo * q_min)) * stepRate_max := by
          dsimp only [coef]; field_simp [hnPos.ne', hNBLoPos.ne', hqMinPos.ne'] <;> ring
  linarith only [hCE1, hTerm1]

set_option maxHeartbeats 800000 in
/-- **ONE-STEP CONDITIONAL PROBABILITY BOUND FOR `charEnergyStepBad` (`≤ K_ref * (m² + 1) * 2^D * p_ch`)**:
    Union-bounds `fullThreeBandKernel_oneStep_symmDiffBad_prob_le` across all active-stage
    micro-cells `(c, ij, σ)` and macro-cells `(c, σ)`! -/
theorem charEnergyStepBad_condProb_le
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) {j : ℕ} (hj : j < N) (s' : Fin 10594)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    {B_micro B_macro B_gMic B_gMac a_vMic a_tMic a_vMac a_tMac θ_vMic θ_tMic θ_vMac θ_tMac p_mic p_mac : ℝ}
    (hθvMic : 0 ≤ θ_vMic) (hθtMic : 0 ≤ θ_tMic) (hθvMac : 0 ≤ θ_vMac) (hθtMac : 0 ≤ θ_tMac)
    (hpMic0 : 0 ≤ p_mic) (hpMac0 : 0 ≤ p_mac)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hMicroOk : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
      ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let A := microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩
        (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_gMic) ∧
        B_gMic + ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
          (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_vMic + a_tMic ≤ B_micro ∧
        Real.exp ((Real.exp θ_vMic - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_vMic * a_vMic) +
        Real.exp ((Real.exp θ_tMic - 1) * (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - θ_tMic * a_tMic) ≤ p_mic)
    (hMacroOk : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c →
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let A := paperRefinedCellPts hn R0 M_dir c
        (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_gMac) ∧
        B_gMac + ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) A : ℝ)) +
          (maxBand1LineInterCard (R0 := R0) A : ℝ) * a_vMac + a_tMac ≤ B_macro ∧
        Real.exp ((Real.exp θ_vMac - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - θ_vMac * a_vMac) +
        Real.exp ((Real.exp θ_tMac - 1) * (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - θ_tMac * a_tMac) ≤ p_mac) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let K_ref : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    μ.condExp ℱ j (fun ω' =>
      if charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro
        (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
      then (1 : ℝ) else 0) ω ≤
      K_ref * twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac) := by
  intro spec μ ℱ K_ref twoPowD
  let actCells := (paperRefinedCellFinset R0 M_dir).filter
    (fun c => 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c)
  let fMic : PaperRefinedCell R0 → (Fin m × Fin m) → Band1StateSig R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun c ij σ ω' =>
      if B_micro < (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
        (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) then (1 : ℝ) else 0
  let fMac : PaperRefinedCell R0 → Band1StateSig R0 →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun c σ ω' =>
      if B_macro < (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
        (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) then (1 : ℝ) else 0
  have hfMicNN : ∀ c ij σ ω', 0 ≤ fMic c ij σ ω' := fun _ _ _ _ => by dsimp only [fMic]; split_ifs <;> norm_num
  have hfMacNN : ∀ c σ ω', 0 ≤ fMac c σ ω' := fun _ _ _ => by dsimp only [fMac]; split_ifs <;> norm_num
  have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      (if charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ≤
        ∑ c ∈ actCells,
          ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0, fMic c ij σ ω') +
           (∑ σ : Band1StateSig R0, fMac c σ ω')) := by
    intro ω' _ _
    have hRHSNN : ∀ c ∈ actCells, 0 ≤
        ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0, fMic c ij σ ω') +
         (∑ σ : Band1StateSig R0, fMac c σ ω')) := fun c _ =>
      add_nonneg (Finset.sum_nonneg fun ij _ => Finset.sum_nonneg fun σ _ => hfMicNN c ij σ ω')
        (Finset.sum_nonneg fun σ _ => hfMacNN c σ ω')
    by_cases hBad : charEnergyStepBad hn R0 M_dir hm s' B_micro B_macro
        (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
    · rw [if_pos hBad]
      rcases hBad with ⟨c₀, hc0, hu0, hMic | hMac⟩
      · rcases hMic with ⟨ij₀, hij0, σ₀, hGt⟩
        have hc0Act : c₀ ∈ actCells := Finset.mem_filter.mpr ⟨hc0, hu0⟩
        have h0 : fMic c₀ ij₀ σ₀ ω' = 1 := if_pos hGt
        have h1 : (1 : ℝ) ≤ ∑ σ : Band1StateSig R0, fMic c₀ ij₀ σ ω' :=
          h0 ▸ Finset.single_le_sum (f := fun σ => fMic c₀ ij₀ σ ω') (fun σ _ => hfMicNN c₀ ij₀ σ ω') (Finset.mem_univ σ₀)
        have h2 : (1 : ℝ) ≤ ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₀, ∑ σ : Band1StateSig R0, fMic c₀ ij σ ω' :=
          le_trans h1 (Finset.single_le_sum (f := fun ij => ∑ σ : Band1StateSig R0, fMic c₀ ij σ ω')
            (fun ij _ => Finset.sum_nonneg fun σ _ => hfMicNN c₀ ij σ ω') hij0)
        have h3 : (1 : ℝ) ≤
            (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₀, ∑ σ : Band1StateSig R0, fMic c₀ ij σ ω') +
            (∑ σ : Band1StateSig R0, fMac c₀ σ ω') :=
          le_trans h2 (le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => hfMacNN c₀ σ ω'))
        exact le_trans h3 (Finset.single_le_sum
          (f := fun c => (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0, fMic c ij σ ω') +
            (∑ σ : Band1StateSig R0, fMac c σ ω')) hRHSNN hc0Act)
      · rcases hMac with ⟨σ₀, hGt⟩
        have hc0Act : c₀ ∈ actCells := Finset.mem_filter.mpr ⟨hc0, hu0⟩
        have h0 : fMac c₀ σ₀ ω' = 1 := if_pos hGt
        have h1 : (1 : ℝ) ≤ ∑ σ : Band1StateSig R0, fMac c₀ σ ω' :=
          h0 ▸ Finset.single_le_sum (f := fun σ => fMac c₀ σ ω') (fun σ _ => hfMacNN c₀ σ ω') (Finset.mem_univ σ₀)
        have h3 : (1 : ℝ) ≤
            (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c₀, ∑ σ : Band1StateSig R0, fMic c₀ ij σ ω') +
            (∑ σ : Band1StateSig R0, fMac c₀ σ ω') :=
          le_trans h1 (le_add_of_nonneg_left (Finset.sum_nonneg fun ij _ => Finset.sum_nonneg fun σ _ => hfMicNN c₀ ij σ ω'))
        exact le_trans h3 (Finset.single_le_sum
          (f := fun c => (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0, fMic c ij σ ω') +
            (∑ σ : Band1StateSig R0, fMac c σ ω')) hRHSNN hc0Act)
    · rw [if_neg hBad]; exact Finset.sum_nonneg hRHSNN
  have hCE := condExp_mono_fiber_charStep μ ℱ j _ _ ω hPt
  rw [condExp_sum_eq_charStep] at hCE
  have hPerC : ∀ c ∈ actCells,
      μ.condExp ℱ j (fun ω' =>
        (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0, fMic c ij σ ω') +
        (∑ σ : Band1StateSig R0, fMac c σ ω')) ω ≤
      twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcMem, huPos⟩
    rw [μ.condExp_add ℱ j, condExp_sum_eq_charStep, condExp_sum_eq_charStep]
    have hMicSum : (∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        μ.condExp ℱ j (fun ω' => ∑ σ : Band1StateSig R0, fMic c ij σ ω') ω) ≤
        twoPowD * (((m : ℝ) ^ 2) * p_mic) := by
      have hCardSq : ((fullMicroSquares hn R0 M_dir hm c).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hNat : (fullMicroSquares hn R0 M_dir hm c).card ≤ m ^ 2 := by
          calc _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m ^ 2 := by simp [sq]
        exact_mod_cast hNat
      calc _ ≤ ∑ _ij ∈ fullMicroSquares hn R0 M_dir hm c, (twoPowD * p_mic) := by
              refine Finset.sum_le_sum fun ij hij => ?_
              rw [condExp_sum_eq_charStep]
              rcases hMicroOk c hcMem huPos ij hij with ⟨hG, hBLe, hExpLe⟩
              calc _ ≤ ∑ _σ : Band1StateSig R0, p_mic := by
                      refine Finset.sum_le_sum fun σ _ => ?_
                      have hMono := condExp_mono_fiber_charStep μ ℱ j
                        (fMic c ij σ)
                        (fun ω' => if (B_gMic + ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) : ℝ)) +
                            (maxBand1LineInterCard (R0 := R0) (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) : ℝ) * a_vMic + a_tMic) <
                            (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
                              (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ : ℝ) then (1 : ℝ) else 0) ω
                        (fun ω' _ _ => by dsimp only [fMic]; split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (lt_of_le_of_lt hBLe h1) h2; exact zero_le_one; exact le_rfl])
                      exact le_trans hMono (le_trans
                        (fullThreeBandKernel_oneStep_symmDiffBad_prob_le spec rfl _ σ j hj ω hθvMic hθtMic hNotAb hNonempty hG) hExpLe)
                _ = twoPowD * p_mic := by dsimp only [twoPowD]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((fullMicroSquares hn R0 M_dir hm c).card : ℝ) * (twoPowD * p_mic) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) ^ 2) * (twoPowD * p_mic) := mul_le_mul_of_nonneg_right hCardSq (by positivity)
        _ = twoPowD * (((m : ℝ) ^ 2) * p_mic) := by ring
    have hMacSum : (∑ σ : Band1StateSig R0, μ.condExp ℱ j (fMac c σ) ω) ≤
        twoPowD * p_mac := by
      rcases hMacroOk c hcMem huPos with ⟨hG, hBLe, hExpLe⟩
      calc _ ≤ ∑ _σ : Band1StateSig R0, p_mac := by
              refine Finset.sum_le_sum fun σ _ => ?_
              have hMono := condExp_mono_fiber_charStep μ ℱ j
                (fMac c σ)
                (fun ω' => if (B_gMac + ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir c) : ℝ)) +
                    (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts hn R0 M_dir c) : ℝ) * a_vMac + a_tMac) <
                    (symmDiffStateCard (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
                      (paperRefinedCellPts hn R0 M_dir c) σ : ℝ) then (1 : ℝ) else 0) ω
                (fun ω' _ _ => by dsimp only [fMac]; split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (lt_of_le_of_lt hBLe h1) h2; exact zero_le_one; exact le_rfl])
              exact le_trans hMono (le_trans
                (fullThreeBandKernel_oneStep_symmDiffBad_prob_le spec rfl _ σ j hj ω hθvMac hθtMac hNotAb hNonempty hG) hExpLe)
        _ = twoPowD * p_mac := by dsimp only [twoPowD]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [hMicSum, hMacSum]
  calc _ ≤ ∑ _c ∈ actCells, (twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac)) :=
        le_trans hCE (Finset.sum_le_sum hPerC)
    _ = (actCells.card : ℝ) * (twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K_ref * (twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
    _ = K_ref * twoPowD * (((m : ℝ) ^ 2) * p_mic + p_mac) := by ring

end NoThreeInLine.Closure
