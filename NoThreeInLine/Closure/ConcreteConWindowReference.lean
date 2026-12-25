import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NoThreeInLine.Closure.ConcreteGloFullWiring
import NoThreeInLine.Closure.ConcreteBand1ODETracking

namespace NoThreeInLine.Closure

open scoped BigOperators
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open Filter

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem window_increment_le (f : ℕ → ℝ) (B : ℝ) (k m : ℕ)
    (h : ∀ i < m, f (k + i + 1) - f (k + i) ≤ B) :
    f (k + m) - f k ≤ (m : ℝ) * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hPrev := ih (fun i hi => h i (hi.trans m.lt_succ_self))
    have hNext := h m m.lt_succ_self
    rw [Nat.cast_succ, add_mul, one_mul]
    change f (k + m + 1) - f k ≤ (m : ℝ) * B + B
    linarith only [hPrev, hNext]

/-- The high-slope survival factor over a whole window follows from its existing
    one-step exponent bound. -/
theorem concreteQSlHat_window_lower {n : ℕ} (hn3 : 3 ≤ n) (R₀ M_dir RB2 : ℕ)
    (C₀ uMax eta1 : ℝ) (k m : ℕ) (hEnd : k + m ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R₀) :
    let hn : 0 < n := by omega
    let qSl := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R₀ M_dir RB2 C₀ uMax eta1 t c
    let B := (20 * C₀ * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
      (Real.log (n : ℝ) / (n : ℝ))
    Real.exp (-((m : ℝ) * B)) * qSl k ≤ qSl (k + m) := by
  intro hn qSl B
  let A := fun t => concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R₀ M_dir RB2 C₀ uMax eta1 t c * Real.log (n : ℝ)
  have hStep (i : ℕ) (hi : i < m) : A (k + i + 1) - A (k + i) ≤ B := by
    have h := concreteAlphaTotGen_step_le hn3 R₀ M_dir RB2 (C0 := C₀) (uMax := uMax) (eta1 := eta1)
      (j := k + i) (by omega) c
    dsimp only [A]
    rwa [← sub_mul]
  have hWindow := window_increment_le A B k m hStep
  change Real.exp (-((m : ℝ) * B)) * Real.exp (-A k) ≤ Real.exp (-A (k + m))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hWindow])

/-- While the Band-1 loads stay below capacity, the drop in total occupancy is
    at most the increase in load. -/
theorem betaTot_drop_le_load_increment {L₀ L₁ : ℝ}
    (h₀ : 0 ≤ L₀) (h01 : L₀ ≤ L₁) (h₁ : L₁ < 2) :
    betaTotOf (band1ParamOfLoad L₀) - betaTotOf (band1ParamOfLoad L₁) ≤ L₁ - L₀ := by
  let u := band1ParamOfLoad L₀
  let v := band1ParamOfLoad L₁
  obtain ⟨hu, huCap⟩ := band1ParamOfLoad_spec h₀ (h01.trans_lt h₁)
  obtain ⟨hv, hvCap⟩ := band1ParamOfLoad_spec (h₀.trans h01) h₁
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change band1Cap u = 2 - L₀ at huCap
  change band1Cap v = 2 - L₁ at hvCap
  have huv : u ≤ v := by
    by_contra! h
    have hCap := band1Cap_strictAntiOn hv hu h
    linarith only [huCap, hvCap, hCap, h01]
  have hExp := Real.exp_le_exp.mpr (neg_le_neg huv)
  have hCap (x : ℝ) : band1Cap x = betaTotOf x + Real.exp (-x) := by
    unfold band1Cap betaTotOf
    ring
  rw [hCap u] at huCap
  rw [hCap v] at hvCap
  change betaTotOf u - betaTotOf v ≤ L₁ - L₀
  linarith only [huCap, hvCap, hExp]

/-- Window-wide retention of the actual Band-1 factor, given a uniform upper
    bound on the padded placement rate and the final load below capacity. -/
theorem band1BetaTotStep_window_lower {n M_dir k m : ℕ} (hn : 0 < n)
    (stageFn valFn : ℕ → ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    (d : ℤ × ℤ) (b : ℤ) (L : ℝ)
    (hRate : ∀ i < m, band1TildeLambdaGen stageFn valFn M_dir (stageOfStep (k + i)) d b ≤ L)
    (hCap : band1CumLoadStepGen stageFn valFn stageOfStep M_dir n (k + m) d b < 2) :
    band1BetaTotStepGen stageFn valFn stageOfStep M_dir n k d b - (m : ℝ) * (L / (n : ℝ)) ≤
      band1BetaTotStepGen stageFn valFn stageOfStep M_dir n (k + m) d b := by
  let load := fun t => band1CumLoadStepGen stageFn valFn stageOfStep M_dir n t d b
  have hLoad0 : 0 ≤ load k := band1CumLoadStepGen_nonneg stageFn valFn stageOfStep M_dir n k d b
  have hMono : load k ≤ load (k + m) := by
    dsimp only [load, band1CumLoadStepGen]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right k m))
        (fun j _ _ => (band1TildeLambdaGen_pos stageFn valFn M_dir (stageOfStep j) d b).le)) (by positivity)
  have hStep (i : ℕ) (hi : i < m) : load (k + i + 1) - load (k + i) ≤ L / (n : ℝ) := by
    dsimp only [load, band1CumLoadStepGen]
    rw [Finset.sum_range_succ, mul_add, add_sub_cancel_left, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hRate i hi) (Nat.cast_nonneg n)
  have hWindow := window_increment_le load (L / (n : ℝ)) k m hStep
  have hDrop := betaTot_drop_le_load_increment hLoad0 hMono hCap
  change betaTotOf (band1ParamOfLoad (load k)) - (m : ℝ) * (L / (n : ℝ)) ≤
    betaTotOf (band1ParamOfLoad (load (k + m)))
  linarith only [hWindow, hDrop]

/-- Combining the Band-1 and high-slope factors gives a window-wide lower bound
    on the concrete open-count reference used by the frozen-window coupling. -/
theorem concreteQRef_window_lower {n : ℕ} (hn3 : 3 ≤ n) (R₀ M_dir RB2 : ℕ)
    (C₀ uMax eta1 : ℝ) (k m : ℕ) (hEnd : k + m ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R₀)
    (hCap : ∀ t ≤ k + m, ∀ d : PaperBand1DirIdx R₀,
      band1CumLoadStep M_dir n t d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir) :
    let hn : 0 < n := by omega
    let loss := (m : ℝ) * (certMaxStageRate / (n : ℝ)) / (0.225 * certEpsDir)
    let B := (20 * C₀ * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
      (Real.log (n : ℝ) / (n : ℝ))
    let qRef := fun t => concreteQRef hn R₀ M_dir RB2 C₀ uMax eta1 t c
    loss ≤ 1 →
    ((1 - loss) ^ Fintype.card (PaperBand1DirIdx R₀) * Real.exp (-((m : ℝ) * B))) * qRef k ≤ qRef (k + m) := by
  intro hn loss B qRef hLoss
  let beta := fun t (d : PaperBand1DirIdx R₀) => band1BetaTotStep M_dir n t d.1 (c.band1Band d)
  let qSl := fun t => concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R₀ M_dir RB2 C₀ uMax eta1 t c
  let total : ℝ := ((paperRefinedCellPts hn R₀ M_dir c).card : ℝ)
  let β_min := (0.225 : ℝ) * certEpsDir
  have hEps : 0 < certEpsDir := by unfold certEpsDir; norm_num
  have hMin : 0 < β_min := mul_pos (by norm_num) hEps
  have hLoss0 : 0 ≤ loss := by
    have hRate := certMaxStageRate_pos
    dsimp only [loss]
    positivity
  have hLossEq : loss * β_min = (m : ℝ) * (certMaxStageRate / (n : ℝ)) := by
    exact div_mul_cancel₀ _ hMin.ne'
  have hBetaPos (t : ℕ) (d : PaperBand1DirIdx R₀) : 0 < beta t d :=
    betaTotOf_band1ParamOfLoad_pos _
  have hBetaLo (d : PaperBand1DirIdx R₀) : β_min ≤ beta k d :=
    betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
      (hCap k (Nat.le_add_right k m) d)
  have hBetaEach (d : PaperBand1DirIdx R₀) : (1 - loss) * beta k d ≤ beta (k + m) d := by
    have hLt : band1CumLoadStep M_dir n (k + m) d.1 (c.band1Band d) < 2 := by
      have hSmall := hCap (k + m) le_rfl d
      linarith only [hSmall, hEps]
    have hLoad := band1BetaTotStep_window_lower (M_dir := M_dir) hn
      (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) d.1 (c.band1Band d)
      certMaxStageRate (fun i _ => band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n (k + i)) d.1
        (c.band1Band d)) hLt
    change beta k d - (m : ℝ) * (certMaxStageRate / (n : ℝ)) ≤ beta (k + m) d at hLoad
    have hScaled := mul_le_mul_of_nonneg_left (hBetaLo d) hLoss0
    rw [hLossEq] at hScaled
    rw [sub_mul, one_mul]
    exact (sub_le_sub_left hScaled _).trans hLoad
  have hBetaProd := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (PaperBand1DirIdx R₀)))
    (fun d _ => mul_nonneg (sub_nonneg.mpr hLoss) (hBetaPos k d).le) (fun d _ => hBetaEach d)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hBetaProd
  have hSl : Real.exp (-((m : ℝ) * B)) * qSl k ≤ qSl (k + m) :=
    concreteQSlHat_window_lower hn3 R₀ M_dir RB2 C₀ uMax eta1 k m hEnd c
  have hRef (t : ℕ) : qRef t = total * ((∏ d, beta t d) * qSl t) := rfl
  rw [hRef, hRef]
  calc
    _ = total * ((((1 - loss) ^ Fintype.card (PaperBand1DirIdx R₀)) * (∏ d, beta k d)) *
        (Real.exp (-((m : ℝ) * B)) * qSl k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hBetaProd hSl
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Finset.prod_nonneg fun d _ => (hBetaPos (k + m) d).le)) (Nat.cast_nonneg _)

/-- The exact reference bound yields a linear relative loss over the window. -/
theorem concreteQRef_window_linearLower {n : ℕ} (hn3 : 3 ≤ n) (R₀ M_dir RB2 : ℕ)
    (C₀ uMax eta1 : ℝ) (k m : ℕ) (hEnd : k + m ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell R₀)
    (hCap : ∀ t ≤ k + m, ∀ d : PaperBand1DirIdx R₀,
      band1CumLoadStep M_dir n t d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir) :
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx R₀)
    let loss := (m : ℝ) * (certMaxStageRate / (n : ℝ)) / (0.225 * certEpsDir)
    let E := (m : ℝ) * ((20 * C₀ * uMax * eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
      (Real.log (n : ℝ) / (n : ℝ)))
    let qRef := fun t => concreteQRef hn R₀ M_dir RB2 C₀ uMax eta1 t c
    loss ≤ 1 → 0 ≤ E → (D : ℝ) * loss + E ≤ 1 →
    (1 - ((D : ℝ) * loss + E)) * qRef k ≤ qRef (k + m) := by
  intro hn D loss E qRef hLoss hENonneg hBudget
  have hLoss0 : 0 ≤ loss := by
    have hRate := certMaxStageRate_pos
    have hEps : 0 < certEpsDir := by unfold certEpsDir; norm_num
    dsimp only [loss]
    positivity
  have hDloss0 : 0 ≤ (D : ℝ) * loss := mul_nonneg (Nat.cast_nonneg _) hLoss0
  have hELe : E ≤ 1 := by linarith only [hDloss0, hBudget]
  have hBernoulli : 1 - (D : ℝ) * loss ≤ (1 - loss) ^ D := by
    simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -loss) (by linarith) D
  have hExp : 1 - E ≤ Real.exp (-E) := by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-E)
  have hFactor : 1 - ((D : ℝ) * loss + E) ≤ (1 - loss) ^ D * Real.exp (-E) := by
    calc
      _ ≤ (1 - (D : ℝ) * loss) * (1 - E) := by nlinarith only [mul_nonneg hDloss0 hENonneg]
      _ ≤ _ := mul_le_mul hBernoulli hExp (sub_nonneg.mpr hELe) (pow_nonneg (sub_nonneg.mpr hLoss) _)
  have hRef0 : 0 ≤ qRef k := by
    dsimp only [qRef, concreteQRef, concreteQRefGen, concreteQHatGen, concreteQSlHatGen]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hFactor hRef0).trans
    (concreteQRef_window_lower hn3 R₀ M_dir RB2 C₀ uMax eta1 k m hEnd c hCap hLoss)

/-- The concrete loss terms are bounded by a constant times `(m / n) * log n`,
    uniformly in the window and cell. -/
theorem concreteQRef_window_loss_le {n : ℕ} (hn3 : 3 ≤ n) (R₀ m : ℕ)
    {C₀ uMax eta1 : ℝ} (hC : 0 ≤ C₀) (hU : 0 ≤ uMax) (hEta : 0 ≤ eta1) :
    let D := (Fintype.card (PaperBand1DirIdx R₀) : ℝ)
    let β_min := 0.225 * certEpsDir
    let A := 20 * C₀ * uMax * eta1 + certAlphaDiscDerivMax
    let C := (D + 1) * certMaxStageRate / β_min + A + certAlphaDiscStepLip / 2
    let loss := (m : ℝ) * (certMaxStageRate / (n : ℝ)) / β_min
    let E := (m : ℝ) * ((A + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
    0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ loss ∧
      (D + 1) * loss + E ≤ C * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
  intro D β_min A C loss E
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos := zero_lt_one.trans_le hn1
  have hLogOne : 1 ≤ Real.log (n : ℝ) := by
    have hExpThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) (hExpThree.trans (by exact_mod_cast hn3))
  have hLog0 : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hLogOne
  have hRate := certMaxStageRate_pos
  have hβ : 0 < β_min := by dsimp only [β_min]; unfold certEpsDir; norm_num
  have hLip : 0 ≤ certAlphaDiscStepLip := by norm_num [certAlphaDiscStepLip]
  have hA : 0 ≤ A := by dsimp only [A, certAlphaDiscDerivMax]; positivity
  have hLoss0 : 0 ≤ loss := by dsimp only [loss]; positivity
  refine ⟨by dsimp only [C]; positivity, by dsimp only [E]; positivity, hLoss0, ?_⟩
  have hLipLe : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip / 2 :=
    div_le_div_of_nonneg_left hLip (by norm_num) (by linarith only [hn1])
  have hE : E ≤ (A + certAlphaDiscStepLip / 2) * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
    dsimp only [E]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add_left hLipLe A) (div_nonneg hLog0 hnPos.le))
      (Nat.cast_nonneg m)
    convert h using 1 <;> ring
  have hL : (D + 1) * loss ≤ ((D + 1) * certMaxStageRate / β_min) * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hLogOne (show 0 ≤ (D + 1) * loss by positivity)
    calc
      _ ≤ ((D + 1) * loss) * Real.log (n : ℝ) := by rwa [mul_one] at h
      _ = _ := by dsimp only [loss]; ring
  dsimp only [C]
  linarith only [hE, hL, show ((D + 1) * certMaxStageRate / β_min + A + certAlphaDiscStepLip / 2) *
    ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) =
    ((D + 1) * certMaxStageRate / β_min) * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) +
    (A + certAlphaDiscStepLip / 2) * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) by ring]

/-- Relative open-count tracking at the two endpoints and limited reference
    loss imply the retention ratio required by sequential rejection sampling. -/
theorem seqGridRetention_of_reference_window {openStart openNow : ℕ} {qStart qNow tol loss ε : ℝ}
    (hOpen : 0 < openStart) (hq : 0 ≤ qStart) (hTol0 : 0 ≤ tol) (hTol1 : tol ≤ 1)
    (hLoss0 : 0 ≤ loss) (hε0 : 0 ≤ ε) (hε8 : ε < 8) (hBudget : 2 * tol + loss ≤ ε / 8)
    (hRef : (1 - loss) * qStart ≤ qNow)
    (hStart : |(openStart : ℝ) - qStart| ≤ tol * qStart)
    (hNow : |(openNow : ℝ) - qNow| ≤ tol * qNow) :
    openNow ≠ 0 ∧ (1 - ε / 8) * (openStart : ℝ) ≤ (openNow : ℝ) := by
  have hStartLe : (openStart : ℝ) ≤ (1 + tol) * qStart := by
    rw [add_mul, one_mul]
    linarith only [(abs_le.mp hStart).2]
  have hNowGe : (1 - tol) * qNow ≤ (openNow : ℝ) := by
    rw [sub_mul, one_mul]
    linarith only [(abs_le.mp hNow).1]
  have hρ : 0 < 1 - ε / 8 := by linarith only [hε8]
  have hCoeff : (1 - ε / 8) * (1 + tol) ≤ (1 - tol) * (1 - loss) := by
    nlinarith only [hBudget, mul_nonneg hTol0 hLoss0,
      mul_nonneg (div_nonneg hε0 (by norm_num : (0 : ℝ) ≤ 8)) hTol0]
  have hKeep : (1 - ε / 8) * (openStart : ℝ) ≤ (openNow : ℝ) := calc
    _ ≤ (1 - ε / 8) * ((1 + tol) * qStart) := mul_le_mul_of_nonneg_left hStartLe hρ.le
    _ ≤ (1 - tol) * ((1 - loss) * qStart) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCoeff hq
    _ ≤ (openNow : ℝ) := (mul_le_mul_of_nonneg_left hRef (sub_nonneg.mpr hTol1)).trans hNowGe
  have hNowPos : (0 : ℝ) < (openNow : ℝ) := (mul_pos hρ (Nat.cast_pos.mpr hOpen)).trans_le hKeep
  exact ⟨(Nat.cast_pos.mp hNowPos).ne', hKeep⟩

/-- Polynomial decay of the tracking error and sublinear window length leave
    enough room to use a common power-scale rejection tolerance. -/
theorem exists_seqGridWindow_retentionBudget {C C_tol γ σ δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hγ : δ < γ) (hσ : δ < σ) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ n ≥ N, ∀ {m : ℕ} {tol loss : ℝ},
      (m : ℝ) ≤ (n : ℝ) ^ (1 - γ) → tol ≤ C_tol * (n : ℝ) ^ (-σ) →
      loss ≤ C * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) →
      let ε := (n : ℝ) ^ (-δ)
      0 < ε ∧ ε ≤ 1 / 16 ∧ 2 * tol + loss ≤ ε / 8 := by
  have hPow {s : ℝ} (hs : 0 < s) (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (n : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)
  have hLog : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ (γ - δ) / 16 := by
    have hDen : 0 < 16 * (C + 1) := by positivity
    have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hγ)).bound (one_div_pos.mpr hDen)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hSmall hx
    have hLogNN := Real.log_nonneg hx
    have hxNN := Real.rpow_nonneg (zero_le_one.trans hx) (γ - δ)
    simp only [Real.norm_eq_abs, abs_of_nonneg hLogNN, abs_of_nonneg hxNN,
      one_div_mul_eq_div] at hSmall
    have hCross := (le_div_iff₀ hDen).mp hSmall
    nlinarith only [hCross, hLogNN]
  have hLarge : ∀ᶠ n : ℕ in atTop,
      16 ≤ (n : ℝ) ^ δ ∧ 32 * C_tol ≤ (n : ℝ) ^ (σ - δ) ∧
      C * Real.log (n : ℝ) ≤ (n : ℝ) ^ (γ - δ) / 16 :=
    (hPow hδ 16).and ((hPow (sub_pos.mpr hσ) (32 * C_tol)).and
      (tendsto_natCast_atTop_atTop.eventually hLog))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLarge
  refine ⟨max N 100, le_max_right _ _, ?_⟩
  intro n hn m tol loss hm hTol hLoss ε
  obtain ⟨h16, h32, hLogN⟩ := hN n ((le_max_left N 100).trans hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 100 ≤ n := (le_max_right N 100).trans hn
    exact_mod_cast (show 1 ≤ n by omega)
  have hnPos := zero_lt_one.trans_le hn1
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hnPos _
  have hε16 : ε ≤ 1 / 16 := by
    dsimp only [ε]
    rw [Real.rpow_neg hnPos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h16
  have hTolSmall : 2 * tol ≤ ε / 16 := by
    have hScale := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hnPos.le (-σ))
    rw [mul_assoc, ← Real.rpow_add hnPos, show σ - δ + -σ = -δ by ring] at hScale
    linarith only [hScale, hTol]
  have hmDiv : (m : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 - γ) / (n : ℝ) := div_le_div_of_nonneg_right hm hnPos.le
      _ = (n : ℝ) ^ (1 - γ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hnPos, show 1 - γ - 1 = -γ by ring]
  have hLossSmall : loss ≤ ε / 16 := by
    calc
      _ ≤ C * ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := hLoss
      _ ≤ C * (n : ℝ) ^ (-γ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmDiv hC) (Real.log_nonneg hn1)
      _ = (C * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := by ring
      _ ≤ ((n : ℝ) ^ (γ - δ) / 16) * (n : ℝ) ^ (-γ) :=
        mul_le_mul_of_nonneg_right hLogN (by positivity)
      _ = ε / 16 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hnPos, show γ - δ + -γ = -δ by ring]
  exact ⟨hε0, hε16, by linarith only [hTolSmall, hLossSmall]⟩

end NoThreeInLine.Closure
