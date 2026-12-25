import NoThreeInLine.Closure.ConcreteStoppingRules
import NoThreeInLine.Closure.ConcretePaperProcess
import NoThreeInLine.Continuum.CertM400StageBijection

/-!
# Small helper lemmas referenced by later closure files (`ConcreteMissingHelpers`)

Found by `scripts/scan_undefined_names.py`: these names were referenced by
`ConcreteExtHighSlopeRes`, `ConcreteExtPreExtCore`, `ConcreteExtPreExt`, `ConcreteConSeqWindow`,
`ConcreteGloFinalDischarge`, and `ConcreteStkCharEnergyDischarge` but never declared.
-/

namespace NoThreeInLine.Closure

open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process

/-- The first-failure time of `r₁ ∨ r₂` is at most that of `r₁`. -/
theorem prefixStop_or_le_left {S : Type*} {N : ℕ} (r₁ r₂ : FailureRule S N)
    (ω : Fin (N + 1) → S) :
    prefixStop (orFailureRule r₁ r₂) ω ≤ prefixStop r₁ ω := by
  rw [prefixStop_orFailureRule]; exact min_le_left _ _

/-- The first-failure time of `r₁ ∨ r₂` is at most that of `r₂`. -/
theorem prefixStop_or_le_right {S : Type*} {N : ℕ} (r₁ r₂ : FailureRule S N)
    (ω : Fin (N + 1) → S) :
    prefixStop (orFailureRule r₁ r₂) ω ≤ prefixStop r₂ ω := by
  rw [prefixStop_orFailureRule]; exact min_le_right _ _

/-- For every `δ > 0` and constant `C`, eventually `C ≤ n ^ δ`. -/
theorem exists_N_rpow_ge {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ N0 : ℕ, ∀ n ≥ N0, C ≤ (n : ℝ) ^ δ := by
  let C1 : ℝ := max C 1
  have hC1 : 1 ≤ C1 := le_max_right C 1
  refine ⟨Nat.ceil (C1 ^ (1 / δ)) + 1, fun n hnGe => ?_⟩
  have hCeil : C1 ^ (1 / δ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (C1 ^ (1 / δ)) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  calc C ≤ C1 := le_max_left C 1
    _ = (C1 ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hCeil hδ.le

/-- `concreteAlphaTotGen ≥ 0` whenever `C0, uMax, eta1 ≥ 0`. -/
theorem concreteAlphaTotGen_nonneg (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (k : ℕ) (c : PaperRefinedCell R0) :
    0 ≤ concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 k c := by
  unfold concreteAlphaTotGen
  have hSumNN : 0 ≤ ∑ j ∈ Finset.range k,
      ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x :=
    Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        (fun x hx => concreteAlphaDiscDerivBarStepGen_nonneg stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c hx.1)
  have hTerm : 0 ≤ 20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) := by positivity
  linarith

/-- Total scaled mass numerator of the unified schedule (`certMass = certMassNum / certMassDen`). -/
def certMassNum : ℕ := 4800096573089

theorem unifiedCumMassNum_last : unifiedCumMassNum (Fin.last 10594) = certMassNum :=
  unifiedCumMassNum_final

theorem certMassNum_div_certMassDen : (certMassNum : ℝ) / (certMassDen : ℝ) = certMass := by
  unfold certMassNum certMassDen certMass; norm_num

/-- Stage mass equals the sum of `certValGrid` over its Phase-2 cells (from `certStageGridSum_eq_certStageMass`). -/
theorem certStageMass_eq_sum : ∀ s < 594, certStageMass s =
    ∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
      if 150 ≤ u ∧ gridTreeGet certStageGrid u v = s + 1 then gridTreeGet certValGrid u v else 0 :=
  fun s hs => (certStageGridSum_eq_certStageMass s hs).symm

theorem certCumStageMass_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ 594 → certCumStageMass a ≤ certCumStageMass b := by
  intro a b hab
  induction hab with
  | refl => intro _; exact le_rfl
  | @step b' hle ih =>
      intro hb
      have hStep := certCumStageMass_step b' (by omega)
      have hPrev := ih (by omega)
      exact le_trans hPrev (by rw [hStep]; exact Nat.le_add_right _ _)

/-- Every single stage mass is at most the total Phase-2 mass `1203648911`. -/
theorem certStageMass_le_total : ∀ s < 594, certStageMass s ≤ 1203648911 := by
  intro s hs
  have hStep := certCumStageMass_step s hs
  have hMono := certCumStageMass_mono (a := s + 1) (b := 594) (by omega) le_rfl
  rw [certCumStageMass_final] at hMono
  omega

/-- Eventually `C * n ^ α * exp (-(c * (log n) ^ 2)) < ε` for `c > 0`, `ε > 0`. -/
theorem exists_N_const_mul_rpow_exp_neg_log_sq_lt {C α c ε : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n ≥ N0, C * (n : ℝ) ^ α * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) < ε := by
  let L0 : ℝ := max 1 (max ((|α| + 1) / c) (Real.log ((C + 1) / ε) + 1))
  refine ⟨max 3 (Nat.ceil (Real.exp L0)), fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hExpLe : Real.exp L0 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hL0Le : L0 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L0) hExpLe
    rwa [Real.log_exp] at this
  have hLPos : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hL0Le
  have hL1 : (|α| + 1) / c ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0Le
  have hL2 : Real.log ((C + 1) / ε) + 1 ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0Le
  have hcL : |α| + 1 ≤ c * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL1 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hAlphaLe : α ≤ |α| := le_abs_self α
  have hQuad : α * Real.log (n : ℝ) - c * (Real.log (n : ℝ)) ^ 2 ≤ -Real.log (n : ℝ) := by
    nlinarith [sq (Real.log (n : ℝ))]
  have hRpow : (n : ℝ) ^ α = Real.exp (α * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hnPos, mul_comm]
  have hExpProd : (n : ℝ) ^ α * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) ≤
      Real.exp (-Real.log (n : ℝ)) := by
    rw [hRpow, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpLt : Real.exp (-Real.log (n : ℝ)) < ε / (C + 1) := by
    have hNegLt : -Real.log (n : ℝ) < Real.log (ε / (C + 1)) := by
      have hDiv : Real.log (ε / (C + 1)) = -Real.log ((C + 1) / ε) := by
        rw [Real.log_div hε.ne' (by linarith), Real.log_div (by linarith) hε.ne']; ring
      linarith
    calc Real.exp (-Real.log (n : ℝ)) < Real.exp (Real.log (ε / (C + 1))) :=
          Real.exp_lt_exp.mpr hNegLt
      _ = ε / (C + 1) := Real.exp_log (div_pos hε (by linarith))
  have hProdLt : (n : ℝ) ^ α * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2)) < ε / (C + 1) :=
    lt_of_le_of_lt hExpProd hExpLt
  have hCLe : C * (ε / (C + 1)) < ε := by
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    nlinarith
  calc C * (n : ℝ) ^ α * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))
      = C * ((n : ℝ) ^ α * Real.exp (-(c * (Real.log (n : ℝ)) ^ 2))) := by ring
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hProdLt.le hC
    _ < ε := hCLe

/-- Eventually `C * n ^ α * exp (-(n ^ β)) < ε` for `β > 0`, `ε > 0`. -/
theorem exists_N_const_mul_rpow_exp_neg_rpow_lt {C α β ε : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n ≥ N0, C * (n : ℝ) ^ α * Real.exp (-((n : ℝ) ^ β)) < ε := by
  obtain ⟨N1, hN1⟩ := exists_N_const_mul_rpow_exp_neg_log_sq_lt (C := C) (α := α) (c := 1) (ε := ε) hC one_pos hε
  -- For `n` large enough, `(log n) ^ 2 ≤ n ^ β`, so `exp (-(n ^ β)) ≤ exp (-((log n) ^ 2))`.
  -- Use `log x ≤ x ^ (β / 3) / (β / 3)` (since `log u ≤ u` for `u = x^(β/3)`).
  let B : ℝ := (3 / β) ^ 2
  obtain ⟨N2, hN2⟩ := exists_N_rpow_ge (δ := β / 3) (by positivity : 0 < β / 3) B
  refine ⟨max 3 (max N1 N2), fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLogPos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hLogLe : Real.log (n : ℝ) ≤ (3 / β) * (n : ℝ) ^ (β / 3) := by
    have hPos3 : (0 : ℝ) < β / 3 := by positivity
    have hU := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnPos (β / 3))
    rw [Real.log_rpow hnPos] at hU
    have h1 : (β / 3) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (β / 3) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 / β)
    have hMul : (3 / β) * ((β / 3) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp [hβ.ne']
    linarith
  have hLogSqLe : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ β := by
    have hSq : (Real.log (n : ℝ)) ^ 2 ≤ ((3 / β) * (n : ℝ) ^ (β / 3)) ^ 2 :=
      pow_le_pow_left₀ hLogPos hLogLe 2
    have hBLe : B ≤ (n : ℝ) ^ (β / 3) := hN2 n hn2
    have hEq : ((3 / β) * (n : ℝ) ^ (β / 3)) ^ 2 = B * ((n : ℝ) ^ (β / 3)) ^ 2 := by
      dsimp only [B]; ring
    have hPow3 : (n : ℝ) ^ (β / 3) * ((n : ℝ) ^ (β / 3)) ^ 2 = (n : ℝ) ^ β := by
      rw [sq, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      congr 1; ring
    have hProd := mul_le_mul_of_nonneg_right hBLe (sq_nonneg ((n : ℝ) ^ (β / 3)))
    linarith
  have hExpMono : Real.exp (-((n : ℝ) ^ β)) ≤ Real.exp (-(1 * (Real.log (n : ℝ)) ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hMain := hN1 n hn1
  have hNonneg : 0 ≤ C * (n : ℝ) ^ α := mul_nonneg hC (Real.rpow_nonneg hnPos.le _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hExpMono hNonneg) hMain

/-- `pVirtOfState spec k st l ≤ spec.targetRate k l` whenever `0 ≤ spec.targetRate k l`. -/
theorem pVirtOfState_le_targetRate {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (l : L_idx)
    (hT0 : 0 ≤ spec.targetRate k l) :
    pVirtOfState spec k st l ≤ spec.targetRate k l := by
  unfold pVirtOfState
  split_ifs
  · unfold virtualHitProb
    set h := realHitProb (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
    have hh0 : 0 ≤ h := (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
    have hh1 : h ≤ 1 := (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).2
    split_ifs with hEq1
    · exact hT0
    · have hLt1 : h < 1 := lt_of_le_of_ne hh1 hEq1
      by_cases hT1 : spec.targetRate k l ≤ 1
      · refine le_trans (min_le_right _ _) (max_le hT0 ?_)
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      · exact le_trans (min_le_left _ _) (by linarith)
  · exact hT0

/-- `pThinOfState spec k st v ≤ spec.hLowMax k + spec.pSub k v` whenever both terms are nonnegative. -/
theorem pThinOfState_le_hLow_add_pSub {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx) (v : Fin n × Fin n)
    (hLow0 : 0 ≤ spec.hLowMax k) (hpSub0 : 0 ≤ spec.pSub k v) :
    pThinOfState spec k st v ≤ spec.hLowMax k + spec.pSub k v := by
  unfold pThinOfState
  split_ifs
  · have hB20 : 0 ≤ band2DelProb spec k st v :=
      (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
    refine le_trans (min_le_right _ _) (max_le (add_nonneg hLow0 hpSub0) ?_)
    have hM : max 0 (spec.hLowMax k - band2DelProb spec k st v) ≤ spec.hLowMax k :=
      max_le hLow0 (by linarith)
    linarith
  · exact add_nonneg hLow0 hpSub0

/-- Nonnegativity of one step increment `(α_tot(j+1) - α_tot(j)) * log n`. -/
theorem concreteAlphaTotGen_step_nonneg (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (hEta : 0 ≤ eta1)
    (j : ℕ) (c : PaperRefinedCell R0) :
    let hn : 0 < n := by omega
    0 ≤ (concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
      concreteAlphaTotGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 C0 uMax eta1 j c) *
      Real.log (n : ℝ) := by
  intro hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine mul_nonneg ?_ hLogNN
  unfold concreteAlphaTotGen
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  have hInt : 0 ≤ ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
      concreteAlphaDiscDerivBarStepGen stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c x :=
    intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (fun x hx => concreteAlphaDiscDerivBarStepGen_nonneg stageFn valFn massFn stageOfStep hn R0 M_dir RB2 j c hx.1)
  have hLin : 0 ≤ 20 * C0 * uMax * eta1 * (1 / (n : ℝ)) := by positivity
  have hDiff : 20 * C0 * uMax * eta1 * (((j : ℝ) + 1) / (n : ℝ)) -
      20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) = 20 * C0 * uMax * eta1 * (1 / (n : ℝ)) := by ring
  linarith

end NoThreeInLine.Closure
