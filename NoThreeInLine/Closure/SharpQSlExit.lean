import NoThreeInLine.Closure.ConcreteConSeqHelpers
import NoThreeInLine.Closure.ConcreteExtFourCycleAndForest
import NoThreeInLine.Closure.ConcreteGloFullWiring
import NoThreeInLine.Closure.ConcreteGloSharpQSl

/-!
The final scheduled exit uses a ceiling. The number of random placements uses a floor.
The auxiliary estimate below doubles the linear drift coefficient only in the
comparison function. The resulting slack covers a possible extra exit tick.
-/

namespace NoThreeInLine.Closure
open Classical NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Geometry

lemma live_exit_le_final_succ {R0 n : ℕ} (c : PaperRefinedCell R0)
    (hc : paperRefinedCellIsLive R0 c) :
    paperRefinedCellExitTick n R0 c ≤ Nat.floor (certMass * (n : ℝ)) + 1 := by
  rw [paperRefinedCellExitTick_eq_stageTick c hc]
  have hStage := Fin.le_last (paperRefinedCellStage c hc).succ
  have hTick := certTick_monotone n (unifiedCumMassNum_strictMono.monotone hStage)
  dsimp only at hTick
  rw [unifiedCumMassNum_last] at hTick
  refine hTick.trans (le_of_not_gt fun h => ?_)
  have hNat := lt_certTick_iff.mp h
  have hDen : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  have hCast : ((Nat.floor (certMass * (n : ℝ)) : ℝ) + 1) * (certMassDen : ℝ) <
      (certMassNum : ℝ) * n := by exact_mod_cast hNat
  have hMass : certMass = (certMassNum : ℝ) / (certMassDen : ℝ) := by
    unfold certMass certMassNum certMassDen; norm_num
  have hBad := (lt_div_iff₀ hDen).mpr hCast
  rw [← div_mul_eq_mul_div, ← hMass] at hBad
  exact (Nat.lt_floor_add_one (certMass * (n : ℝ))).asymm hBad

private lemma exit_compare_linear {n N k : ℕ} {A C : ℝ}
    (F : ℕ → ℝ) (hA : 0 ≤ A) (hN : 1 ≤ n) (hk : k ≤ N + 1)
    (hSize : C ≤ A * (N : ℝ))
    (hStep : ((F (N + 1) + A * (((N + 1 : ℕ) : ℝ) / (n : ℝ))) -
              (F N + A * ((N : ℝ) / (n : ℝ)))) * Real.log (n : ℝ) ≤
               C * (Real.log (n : ℝ) / (n : ℝ))) :
    (F k + A * ((k : ℝ) / (n : ℝ))) * Real.log (n : ℝ) ≤
      (F (min k N) + (2 * A) * (((min k N : ℕ) : ℝ) / (n : ℝ))) * Real.log (n : ℝ) := by
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases h : k ≤ N
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity))) hLog
  · have he : k = N + 1 := by omega
    rw [min_eq_right (by omega : N ≤ k), he]
    have hGap := mul_le_mul_of_nonneg_right hSize (div_nonneg hLog (Nat.cast_nonneg n))
    simp only [div_eq_mul_inv] at hStep hGap ⊢
    linarith only [hStep, hGap]

set_option maxHeartbeats 1200000 in
theorem exists_params_sharp_qSl_exit
    (hPhase2 : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
        alphaRho (rhoTildeStageActual s) x y < 1 - certEps0) :
    let p := certScheduleBaseActual
    ∃ M : ℕ, 0 < M ∧ ∀ {M_dir : ℕ}, M ≤ M_dir →
      ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ (hn : 0 < n),
        let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
        ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
  intro p
  have hC0 := p.C0_pos
  have hu : 0 < p.uMax := zero_lt_one.trans_le p.huMax_ge1
  have he := p.eta1_pos
  have hAux : 20 * (2 * p.C0) * p.uMax * p.eta1 * certMass ≤ certEps0 / 100 := by
    have hSharp : 20 * p.C0 * p.uMax * p.eta1 * certMass ≤
        (1 / 100000 : ℝ) * certEps0 := certScheduleBaseActual_band2_budget_sharp
    have hE : 0 < certEps0 := by unfold certEps0; norm_num
    linarith only [hSharp, hE]
  obtain ⟨M, hM, hLower⟩ := exists_params_sharp_qSl_lower hPhase2
    (show 0 ≤ 2 * p.C0 by positivity) hu.le he.le
    (by linarith only [p.eta1_lt_one_div_seven]) hAux
  refine ⟨M, hM, fun {M_dir} hGe => ?_⟩
  obtain ⟨N, hN, hBound⟩ := hLower p.R0_pos hGe
  let A := 20 * p.C0 * p.uMax * p.eta1
  let C := A + certAlphaDiscDerivMax + certAlphaDiscStepLip
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max N (Nat.ceil (C / A)), hN.trans (le_max_left _ _), ?_⟩
  intro n hnGe hn RB2 c hc k hk
  let T := Nat.floor (certMass * (n : ℝ))
  have hnN := (le_max_left _ _).trans hnGe
  have hn3 := hN.trans hnN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnT : n ≤ T := Nat.le_floor (le_mul_of_one_le_left
    (Nat.cast_nonneg n) (by unfold certMass; norm_num))
  have hSize : C ≤ A * (T : ℝ) := by
    have h : C / A ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_right _ _).trans hnGe).trans hnT))
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp h
  have hLow := hBound n hnN hn c hc (min k T) (min_le_right _ _) ((min_le_left _ _).trans hk)
  refine hLow.trans ?_
  unfold concreteQSlHatGen
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  let F := fun j : ℕ => ∑ i ∈ Finset.range j,
    ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
      concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 i c x
  have hStep := concreteAlphaTotGen_step_le hn3 p.R0 M_dir RB2
    (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) (j := T) le_rfl c
  have hLip : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip :=
    div_le_self (by unfold certAlphaDiscStepLip; norm_num) (by linarith only [hn1])
  have hK : k ≤ T + 1 := hk.trans (live_exit_le_final_succ c hc)
  have hDbl : 20 * (2 * p.C0) * p.uMax * p.eta1 = 2 * A := by dsimp [A]; ring
  unfold concreteAlphaTotGen
  rw [hDbl]
  exact exit_compare_linear F hA.le hn hK hSize
    (hStep.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hLip)
      (div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg n))))

end NoThreeInLine.Closure
