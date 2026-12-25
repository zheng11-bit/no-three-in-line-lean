import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NoThreeInLine.Closure.ConcreteConStageWindow

namespace NoThreeInLine.Closure

open Filter
open scoped BigOperators
open Classical NoThreeInLine.Continuum NoThreeInLine.Process

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- A polynomially long activation window and a superlinear open-set lower bound
    give the quantitative inputs for the single-stage coupling. The bound on
    `ε ^ 2 * μ_min` also controls the exponential term in its failure probability. -/
theorem exists_seqGridPowerWindow_budgets {p_min c a b δ : ℝ}
    (hp : 0 < p_min) (hc : 0 < c) (hδ : 0 < δ) (hδ50 : δ ≤ 50)
    (ha : 2 * δ < a) (hb : δ < b) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ n ≥ N, ∀ {m : ℕ} {ε : ℝ},
      (n : ℝ) ^ a ≤ (m : ℝ) → m ≤ n → (n : ℝ) ^ (-δ) ≤ ε →
        let μ_min := (m : ℝ) * p_min
        0 < μ_min ∧ 8 ≤ ε * μ_min ∧ m ≤ n ^ 2 ∧ (n : ℝ) ^ (-50 : ℝ) ≤ ε ∧
        p_min * (n : ℝ) ^ (a - 2 * δ) ≤ ε ^ 2 * μ_min ∧
        (∀ openCount : ℕ, c * (n : ℝ) ^ (1 + b) ≤ (openCount : ℝ) →
          (m : ℝ) ≤ (ε / 4) * (openCount : ℝ)) := by
  have eventually_ge_power {s : ℝ} (hs : 0 < s) (C : ℝ) :
      ∃ N : ℕ, ∀ n ≥ N, C ≤ (n : ℝ) ^ s := by
    exact (tendsto_atTop_atTop.mp
      ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop)) C
  obtain ⟨N_mean, hNMean⟩ := eventually_ge_power (s := a - δ) (by linarith) (8 / p_min)
  obtain ⟨N_open, hNOpen⟩ := eventually_ge_power (s := b - δ) (sub_pos.mpr hb) (4 / c)
  refine ⟨max 100 (max N_mean N_open), le_max_left _ _, ?_⟩
  intro n hn m ε hmLower hmUpper hε μ_min
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hεPos : 0 < ε := (Real.rpow_pos_of_pos hnPos _).trans_le hε
  have hmPos : 0 < (m : ℝ) := (Real.rpow_pos_of_pos hnPos _).trans_le hmLower
  have hμPos : 0 < μ_min := mul_pos hmPos hp
  have hNMean' : 8 / p_min ≤ (n : ℝ) ^ (a - δ) :=
    hNMean n ((le_max_left N_mean N_open).trans ((le_max_right 100 _).trans hn))
  have hNOpen' : 4 / c ≤ (n : ℝ) ^ (b - δ) :=
    hNOpen n ((le_max_right N_mean N_open).trans ((le_max_right 100 _).trans hn))
  have hμ : (n : ℝ) ^ a * p_min ≤ μ_min := mul_le_mul_of_nonneg_right hmLower hp.le
  have hBase : 8 ≤ ε * μ_min := calc
    8 ≤ (n : ℝ) ^ (a - δ) * p_min := (div_le_iff₀ hp).mp hNMean'
    _ = (n : ℝ) ^ (-δ) * ((n : ℝ) ^ a * p_min) := by
      rw [← mul_assoc, ← Real.rpow_add hnPos, show -δ + a = a - δ by ring]
    _ ≤ ε * μ_min := mul_le_mul hε hμ (by positivity) hεPos.le
  have hSq : p_min * (n : ℝ) ^ (a - 2 * δ) ≤ ε ^ 2 * μ_min := calc
    p_min * (n : ℝ) ^ (a - 2 * δ) = ((n : ℝ) ^ (-δ)) ^ (2 : ℕ) * ((n : ℝ) ^ a * p_min) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le, ← mul_assoc, ← Real.rpow_add hnPos]
      push_cast
      rw [show -δ * 2 + a = a - 2 * δ by ring, mul_comm]
    _ ≤ ε ^ 2 * μ_min :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hε 2) hμ (by positivity) (by positivity)
  refine ⟨hμPos, hBase, hmUpper.trans ?_, ?_, hSq, ?_⟩
  · simpa only [pow_two] using Nat.le_mul_of_pos_right n (by omega : 0 < n)
  · exact (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hδ50)).trans hε
  · intro openCount hOpen
    have hConst : 1 ≤ (n : ℝ) ^ (b - δ) * (c / 4) := by
      have := (div_le_iff₀ hc).mp hNOpen'
      linarith only [show (n : ℝ) ^ (b - δ) * (c / 4) = ((n : ℝ) ^ (b - δ) * c) / 4 by ring, this]
    calc
      (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmUpper
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (b - δ) * (c / 4)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hConst hnPos.le
      _ = ((n : ℝ) ^ (-δ) / 4) * (c * (n : ℝ) ^ (1 + b)) := by
        rw [show (n : ℝ) * ((n : ℝ) ^ (b - δ) * (c / 4)) =
          ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (b - δ)) * (c / 4) by rw [Real.rpow_one, mul_assoc]]
        rw [show (n : ℝ) ^ (-δ) / 4 * (c * (n : ℝ) ^ (1 + b)) =
          ((n : ℝ) ^ (-δ) * (n : ℝ) ^ (1 + b)) * (c / 4) by ring]
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, show 1 + (b - δ) = -δ + (1 + b) by ring]
      _ ≤ (ε / 4) * (openCount : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hε (by norm_num)) hOpen (by positivity) (by positivity)

/-- At an actual stage entry, power bounds on the activation window and the
    tracked open set discharge the scalar inputs to the single-stage coupling. -/
theorem exists_concretePaperSpecFull_powerWindow_seqGridParameters (R₀ M_dir : ℕ)
    {cOpen a b δ : ℝ} (hc : 0 < cOpen) (hδ : 0 < δ) (hδ50 : δ ≤ 50)
    (ha : 2 * δ < a) (hb : δ < b) :
    ∃ p_min : ℝ, 0 < p_min ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ n ≥ N,
      ∀ {m : ℕ} {ε : ℝ} (hn : 0 < n) (RB2 : ℕ) (C₀ uMax eta1 : ℝ) (stage : Fin 10594),
        (n : ℝ) ^ a ≤ (m : ℝ) → m + 1 ≤ n / certMassDen →
        (n : ℝ) ^ (-δ) ≤ ε →
        ∀ (st₀ : FullProcessState n (PaperBand1LineIdx n R₀)),
          let k₀ := certTick (unifiedCumMassNum stage.castSucc) n
          let spec := concretePaperSpecFull hn R₀ M_dir RB2 C₀ uMax eta1
          let A := unifiedStageActiveCells R₀ M_dir stage
          let μ_min := (m : ℝ) * p_min
          let μ := fun c => ∑ t : Fin m,
            if c ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c else 0
          let F := fun c => st₀.openSet ∩ spec.cellPts c
          (∀ c ∈ A, cOpen * (n : ℝ) ^ (1 + b) ≤ ((F c).card : ℝ)) →
          (∀ t : Fin m, spec.A_cur (k₀ + t.1) ⊆ A) ∧
          (∀ c ∈ A, (F c).Nonempty) ∧
          (∀ c : {c // c ∈ A}, μ_min ≤ μ c.1) ∧
          (∀ c : {c // c ∈ A}, μ c.1 ≤ (m : ℝ)) ∧
          (∀ c : {c // c ∈ A}, μ c.1 / ((F c.1).card : ℝ) ≤ ε / 4) ∧
          0 < μ_min ∧ 8 ≤ ε * μ_min ∧ m ≤ n ^ 2 ∧ (n : ℝ) ^ (-50 : ℝ) ≤ ε ∧
          p_min * (n : ℝ) ^ (a - 2 * δ) ≤ ε ^ 2 * μ_min := by
  obtain ⟨p_min, hp, hParameters⟩ := exists_concretePaperSpecFull_shortWindow_seqGridParameters R₀ M_dir
  obtain ⟨N, hN, hBudgets⟩ := exists_seqGridPowerWindow_budgets hp hc hδ hδ50 ha hb
  refine ⟨p_min, hp, N, hN, ?_⟩
  intro n hNn m ε hn RB2 C₀ uMax eta1 stage hLength hRoom hε st₀ k₀ spec A μ_min μ F hOpen
  have hShort : m ≤ n / certMassDen := (Nat.le_succ m).trans hRoom
  have hmUpper : m ≤ n := hShort.trans (Nat.div_le_self n certMassDen)
  obtain ⟨hμPos, hεμ, hmSq, hεFloor, hExp, hOpenBudget⟩ := hBudgets n hNn hLength hmUpper hε
  have hmPos : 0 < m := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a).trans_le hLength)
  have hEnd := certStage_shortWindow_end_le_horizon stage hRoom
  obtain ⟨hA, hNe, hLower, hUpper, hRatio⟩ :=
    hParameters hn RB2 C₀ uMax eta1 stage hmPos hShort hEnd st₀ ε
      (fun cell hCell => hOpenBudget (F cell).card (hOpen cell hCell))
  exact ⟨hA, hNe, hLower, hUpper, hRatio, hμPos, hεμ, hmSq, hεFloor, hExp⟩

/-- A relative tracking error at most one half preserves half of the reference lower bound. -/
theorem seqGridOpen_powerLower_of_relativeTracking {n openCount : ℕ} {c b qRef tol : ℝ}
    (hTol : tol ≤ 1 / 2) (hLower : c * (n : ℝ) ^ (1 + b) ≤ qRef)
    (hq : 0 ≤ qRef) (hTrack : |(openCount : ℝ) - qRef| ≤ tol * qRef) :
    (c / 2) * (n : ℝ) ^ (1 + b) ≤ (openCount : ℝ) := by
  have hErr : (qRef - (openCount : ℝ)) ≤ tol * qRef := by linarith only [(abs_le.mp hTrack).1]
  have hHalf : tol * qRef ≤ qRef / 2 := by
    simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right hTol hq
  have hMul := mul_le_mul_of_nonneg_right hLower (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  calc
    (c / 2) * (n : ℝ) ^ (1 + b) = (c * (n : ℝ) ^ (1 + b)) * (1 / 2) := by ring
    _ ≤ qRef * (1 / 2) := hMul
    _ ≤ (openCount : ℝ) := by linarith only [hErr, hHalf]

/-- With rejection cap `n`, the closed-form coupling failure bound is at most
    `1 / n ^ K` for large `n`, for any `K < 98` and a bounded active-cell count. -/
theorem exists_seqGridPowerWindow_failBound {p ζ : ℝ} (hp : 0 < p) (hζ : 0 < ζ)
    (cap K : ℕ) (hK : K < 98) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ n ≥ N, ∀ {m cells : ℕ} {ε μ_min : ℝ},
      m ≤ n ^ 2 → cells ≤ cap → 0 ≤ ε → ε ≤ 1 / 16 →
      p * (n : ℝ) ^ ζ ≤ ε ^ 2 * μ_min →
      (m : ℝ) * (ε / 8) ^ n + 4 * (cells : ℝ) * Real.exp (-(ε ^ 2 / 32) * μ_min) +
        (cells : ℝ) * (m : ℝ) / (n : ℝ) ^ (100 : ℕ) ≤ 1 / (n : ℝ) ^ K := by
  let g₁ := fun n : ℕ => (n : ℝ) ^ (K + 2) * Real.exp (-(n : ℝ))
  let g₂ := fun n : ℕ => 4 * (cap : ℝ) * ((n : ℝ) ^ K * Real.exp (-(p / 32) * (n : ℝ) ^ ζ))
  let g₃ := fun n : ℕ => (cap : ℝ) * (n : ℝ) ^ ((K : ℝ) - 98)
  have h₁ : Tendsto g₁ atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K : ℝ) + 2) 1 one_pos).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hCast : (K : ℝ) + 2 = ((K + 2 : ℕ) : ℝ) := by push_cast; rfl
    simpa only [g₁, Function.comp_def, hCast, Real.rpow_natCast, neg_mul, one_mul] using h
  have h₂' : Tendsto (fun n : ℕ => (n : ℝ) ^ K * Real.exp (-(p / 32) * (n : ℝ) ^ ζ)) atTop (nhds 0) := by
    have hPow : Tendsto (fun n : ℕ => (n : ℝ) ^ ζ) atTop atTop :=
      (tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K : ℝ) / ζ) (p / 32)
      (by positivity)).comp hPow).congr' ?_
    filter_upwards with n
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hζ.ne', Real.rpow_natCast]
  have h₂ : Tendsto g₂ atTop (nhds 0) := by
    simpa only [g₂, mul_zero] using (tendsto_const_nhds (x := 4 * (cap : ℝ))).mul h₂'
  have hKneg : (K : ℝ) - 98 < 0 := by exact sub_neg.mpr (by exact_mod_cast hK)
  have h₃ : Tendsto g₃ atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hKneg)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [g₃, Function.comp_def, neg_neg, mul_zero] using (tendsto_const_nhds (x := (cap : ℝ))).mul h
  have hSum : Tendsto (fun n => g₁ n + g₂ n + g₃ n) atTop (nhds 0) := by
    simpa only [zero_add] using (h₁.add h₂).add h₃
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hSum.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max N 100, le_max_right _ _, ?_⟩
  intro n hn m cells ε μ_min hm hCells hε0 hε1 hExp
  have hnPos : 0 < (n : ℝ) := by
    have : 100 ≤ n := (le_max_right N 100).trans hn
    exact_mod_cast (show 0 < n by omega)
  have hScalePos : 0 < (n : ℝ) ^ K := pow_pos hnPos K
  have hm' : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by exact_mod_cast hm
  have hCells' : (cells : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hCells
  have hBase : ε / 8 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hExpOne : Real.exp 1 ≤ 128 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (show ε / 8 ≤ 1 / 128 by linarith).trans
      (one_div_le_one_div_of_le (Real.exp_pos _) hExpOne)
  have hGeom : (ε / 8) ^ n ≤ Real.exp (-(n : ℝ)) := by
    calc
      (ε / 8) ^ n ≤ Real.exp (-1) ^ n := pow_le_pow_left₀ (by positivity) hBase n
      _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hTerm₁ : (n : ℝ) ^ K * ((m : ℝ) * (ε / 8) ^ n) ≤ g₁ n := by
    calc
      _ ≤ (n : ℝ) ^ K * ((n : ℝ) ^ (2 : ℕ) * Real.exp (-(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hm' hGeom (by positivity) (by positivity)) hScalePos.le
      _ = g₁ n := by dsimp only [g₁]; rw [← mul_assoc, ← pow_add]
  have hExp' : Real.exp (-(ε ^ 2 / 32) * μ_min) ≤ Real.exp (-(p / 32) * (n : ℝ) ^ ζ) := by
    apply Real.exp_le_exp.mpr
    linarith only [show -(ε ^ 2 / 32) * μ_min = -(ε ^ 2 * μ_min) / 32 by ring,
      show -(p / 32) * (n : ℝ) ^ ζ = -(p * (n : ℝ) ^ ζ) / 32 by ring, hExp]
  have hTerm₂ : (n : ℝ) ^ K * (4 * (cells : ℝ) * Real.exp (-(ε ^ 2 / 32) * μ_min)) ≤ g₂ n := by
    calc
      _ ≤ (n : ℝ) ^ K * (4 * (cap : ℝ) * Real.exp (-(p / 32) * (n : ℝ) ^ ζ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hCells' (by norm_num)) hExp' (by positivity) (by positivity))
          hScalePos.le
      _ = g₂ n := by dsimp only [g₂]; ring
  have hTerm₃ : (n : ℝ) ^ K * ((cells : ℝ) * (m : ℝ) / (n : ℝ) ^ (100 : ℕ)) ≤ g₃ n := by
    calc
      _ ≤ (n : ℝ) ^ K * ((cap : ℝ) * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ (100 : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul hCells' hm' (by positivity) (by positivity)) (by positivity))
          hScalePos.le
      _ = g₃ n := by
        dsimp only [g₃]
        rw [show (n : ℝ) ^ K * ((cap : ℝ) * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ (100 : ℕ)) =
          (cap : ℝ) * (((n : ℝ) ^ K * (n : ℝ) ^ (2 : ℕ)) / (n : ℝ) ^ (100 : ℕ)) by ring]
        rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast (n : ℝ) 100, ← Real.rpow_sub hnPos]
        push_cast
        congr 2
        ring
  have hSumLe : g₁ n + g₂ n + g₃ n ≤ 1 := (hN n ((le_max_left N 100).trans hn)).le
  apply (le_div_iff₀ hScalePos).mpr
  rw [mul_comm _ ((n : ℝ) ^ K), mul_add, mul_add]
  exact (add_le_add (add_le_add hTerm₁ hTerm₂) hTerm₃).trans hSumLe

/-- The late-window split `k₀ + ⌈(k_act - k₀) / log n⌉` loses an arbitrarily
    small positive power from the full activation-window lower bound. -/
theorem exists_seqGridLateWindow_length {aLate a : ℝ} (hExp : aLate < a) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ {k₀ k_act : ℕ},
      (n : ℝ) ^ a ≤ (↑(k_act - k₀) : ℝ) →
      let k₁ := k₀ + Nat.ceil ((↑(k_act - k₀) : ℝ) / Real.log n)
      k₁ ≤ k_act ∧ ∀ k, k₁ ≤ k → (n : ℝ) ^ aLate ≤ (↑(k - k₀) : ℝ) := by
  have hLog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (a - aLate) := by
    have hLittle := (isLittleO_log_rpow_atTop (sub_pos.mpr hExp)).bound (show 0 < (1 : ℝ) by norm_num)
    filter_upwards [hLittle, eventually_ge_atTop (1 : ℝ)] with x hSmall hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _), one_mul] using hSmall
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hLog)
  refine ⟨max 3 N, le_max_left _ _, ?_⟩
  intro n hn k₀ k_act hLen k₁
  have hn3 : 3 ≤ n := (le_max_left 3 N).trans hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLogOne : 1 ≤ Real.log (n : ℝ) := by
    have hExpThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hExpOne : Real.exp 1 ≤ (n : ℝ) := hExpThree.trans (by exact_mod_cast hn3)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExpOne
  have hLogPos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hLogOne
  have hK : k₀ ≤ k_act := by
    by_contra! hBad
    rw [Nat.sub_eq_zero_of_le hBad.le, Nat.cast_zero] at hLen
    exact (not_le_of_gt (Real.rpow_pos_of_pos hnPos _)) hLen
  have hCeil : Nat.ceil ((↑(k_act - k₀) : ℝ) / Real.log n) ≤ k_act - k₀ :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) hLogOne)
  refine ⟨by dsimp only [k₁]; omega, ?_⟩
  intro k hk
  have hSteps : Nat.ceil ((↑(k_act - k₀) : ℝ) / Real.log n) ≤ k - k₀ := by
    dsimp only [k₁] at hk
    omega
  have hScaled : (n : ℝ) ^ aLate * Real.log (n : ℝ) ≤ (n : ℝ) ^ a := by
    calc
      _ ≤ (n : ℝ) ^ aLate * (n : ℝ) ^ (a - aLate) :=
        mul_le_mul_of_nonneg_left (hN n ((le_max_right 3 N).trans hn)) (by positivity)
      _ = (n : ℝ) ^ a := by rw [← Real.rpow_add hnPos, show aLate + (a - aLate) = a by ring]
  exact ((le_div_iff₀ hLogPos).mpr (hScaled.trans hLen)).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast hSteps))

end NoThreeInLine.Closure
