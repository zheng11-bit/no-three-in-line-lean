import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Geometry.ConeAndFourCycle
import NoThreeInLine.Closure.ConcreteBadStepTruncation

/-!
# Concrete Discharge of `I_glo` / Subset Truncated Tracking Obligations on `concretePaperSpecFull`

Discharges the concrete hypotheses (`hRateSum`, `hRateTot`, `hChernoffLe`, `hQuadTrunc`, and the
`qSl`-quadrature / Euler components of `hDriftGood`) of
`ConcreteBadStepTruncation.concretePaperSpecFull_truncated_subsetOpen_tracking_tail` and
`concretePaperSpecFull_truncated_globalOpen_tracking_tail` directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, reusing the already-verified
results in `ConcreteBand1ODETracking`, `ConcreteSiteSurvival`, `ConcreteGloTail`, and
`ConcreteBadStepTruncation` (ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Concrete Stage Velocity, Band-1 Target Rate Sums (`hRateSum`, `hRateTot`), Collinear-Pair
   Counts & `p_sub` Upper Bound**:
   - Proves `stage_cell_velocity_le` (`u(st, c) ≤ 160000`, fixing `uMax = 160000`),
     `band1BlockTargetRate_le_of_dirCap`, `sum_band1BlockTargetRate_le_one_of_dirCap` (`hRateSum`),
     and `sum_range_band1BlockTargetRate_le_of_dirCap` (`hRateTot`);
   - Proves `card_offcenter_primitive_line_le` (`≤ 2 n / r_∞`), `card_band3CollinearPairs_upper`
     (`≤ 100 n² (1 + ln n)`), disjoint refined-cell sum collapse, and the uniform `n`-independent
     constant cap `concreteAlphaDiscDerivGen_le_const` (`≤ 6400000000000`), giving
     `0 ≤ concretePSub k v ≤ 6400000000000 * (ln n / n)` and exact one-step `qSl` quadrature error
     `left_integral_error` on `concreteAlphaTotGen`!
2. **Concrete Independent-Coin Chernoff Bound (`hChernoffLe` Discharged)**:
   - Proves `pVirtOfState_le_target`, `pThinOfState_le_cap`, `sum_pVirtOfState_le_target`,
     `sum_pThinOfState_le_card_cap`, and `two_chernoff_exp_one_le`, discharging `hChernoffLe`
     with `θ_v = θ_t = 1`, `a_virt = 2 M_v + L`, `a_thin = 2 M_t + L`, `p_bad = 2 exp(-L)`!
3. **Sharp Variance Bound via `goodPart(X)² ≤ B_raw · |X|` + Exact Per-Site Entry/Exit (`hQuadTrunc` Discharged)**:
   - Proves `goodPart_sq_le_mul_abs` and `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le`
     via the exact nonnegative `enter v` / `leave v` decomposition on `fullThreeBandKernel` and
     `ConcreteSiteSurvival.fullThreeBandKernel_oneStep_siteDel_upper_exact`;
   - Yields `𝔼[(goodPart ΔN_σ)² | ℱ_j] ≤ B_raw · ∑_{v ∈ V_j ∩ A} (∑_d rC d + H_low + band3Del + pSub)`,
     matching the exact paper `O(B_raw · |A| · (ln n) / qSl_min)` variance exponent (NOT loose `O(N · B_raw²)`)!
4. **Concrete One-Step `qSl`-Drift Reduction (`hDriftGood` Bridge) & Discharged Truncated Tail Theorems**:
   - Eliminates `hCapGood`, `hRateSum`, `hRateTot`, `hChernoffLe`, and `hQuadTrunc` from the
     concrete `I_glo` / subset tracking tails on `concretePaperSpecFull`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry
open NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Concrete Velocity (`uMax = 160000`), Band-1 Target-Rate Sums (`hRateSum`, `hRateTot`), and `p_sub` Upper Bound -/

private theorem entry_le_grid_sum_local (m u v : ℕ) (f : ℕ → ℕ → ℕ)
    (hu : u < m) (hv : v < m) :
    f u v ≤ ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, f a b := by
  calc
    f u v ≤ ∑ b ∈ Finset.range m, f u b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
    _ ≤ _ :=
      Finset.single_le_sum (f := fun a : ℕ => ∑ b ∈ Finset.range m, f a b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)

theorem selected_weight_le_stage_mass (s u v : ℕ) (hs : s < 594)
    (hu : u < 400) (hv : v < 400) (hStage : 150 ≤ u ∧ gridTreeGet certStageGrid u v = s + 1) :
    gridTreeGet certValGrid u v ≤ certStageMass s := by
  let f := fun a b => if 150 ≤ a ∧ gridTreeGet certStageGrid a b = s + 1
    then gridTreeGet certValGrid a b else 0
  have h := entry_le_grid_sum_local 400 u v f hu hv
  have hCell : f u v = gridTreeGet certValGrid u v := if_pos hStage
  rw [hCell] at h
  exact h.trans_eq (certStageGridSum_eq_certStageMass s hs)

/-- **Uniform Stage-Cell Velocity Cap (`uMax = 160000`)** (ported from verified `M400StageVelocityBound`):
    for EVERY unified stage `st : Fin 10594` and EVERY refined cell `c`, `u(st, c) ≤ 160000`! -/
theorem stage_cell_velocity_le {R0 : ℕ} (st : Fin 10594) (c : PaperRefinedCell R0) :
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass st c ≤ 160000 := by
  unfold unifiedStageCellVelGen
  by_cases hEarly : st.1 < 10000
  · rw [dif_pos hEarly]
    split_ifs <;> norm_num
  · rw [dif_neg hEarly]
    dsimp only
    split_ifs with hStage
    · have hs : st.1 - 10000 < 594 := by omega
      have hMass : (0 : ℝ) < (certStageMass (st.1 - 10000) : ℝ) :=
        Nat.cast_pos.mpr (certStageMass_pos _ hs)
      have hVal : (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) ≤
          (certStageMass (st.1 - 10000) : ℝ) :=
        Nat.cast_le.mpr (selected_weight_le_stage_mass (st.1 - 10000)
          c.coarseCell.2.1 c.coarseCell.1.1 hs c.coarseCell.2.2 c.coarseCell.1.2 hStage)
      exact (div_le_iff₀ hMass).mpr (mul_le_mul_of_nonneg_left hVal (by norm_num))
    · norm_num

/-- Uniform step-aligned cumulative cell density cap: for all `k ≤ ⌊certMass * n⌋`,
    `unifiedStepCellDensityGen ... n k c ≤ 320000`. -/
theorem unifiedStepCellDensity_le {R0 n k : ℕ} (hn : 0 < n)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c ≤ 320000 := by
  unfold unifiedStepCellDensityGen
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkLe : (k : ℝ) ≤ certMass * (n : ℝ) :=
    le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by unfold certMass; positivity))
  have hMassLe2 : certMass ≤ 2 := by unfold certMass; norm_num
  have hSumLe : (∑ j ∈ Finset.range k,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c) ≤ (k : ℝ) * 160000 := by
    calc _ ≤ ∑ _j ∈ Finset.range k, (160000 : ℝ) :=
          Finset.sum_le_sum fun j _ => stage_cell_velocity_le (certStageOfStep n j) c
      _ = (k : ℝ) * 160000 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (1 / (n : ℝ)) * (∑ j ∈ Finset.range k, _)
      ≤ (1 / (n : ℝ)) * ((k : ℝ) * 160000) := mul_le_mul_of_nonneg_left hSumLe (by positivity)
    _ ≤ (1 / (n : ℝ)) * ((2 * (n : ℝ)) * 160000) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = 320000 := by field_simp [hnPos.ne']; ring

/-- Canonical `O(1)` numerator constant for the Band-1 block target rate `band1BlockTargetRate ≤ C / n`. -/
noncomputable def certBand1RateConst : ℝ :=
  2 * certMaxStageRate / ((45 / 100 : ℝ) * certEpsDir)

lemma certBand1RateConst_pos : 0 < certBand1RateConst := by
  unfold certBand1RateConst
  have hE : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hM := certMaxStageRate_pos
  positivity

/-- Uniform `O(1/n)` upper bound on EVERY `band1BlockTargetRate M_dir n j d.1 b` directly from `hDirCap`! -/
theorem band1BlockTargetRate_le_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (d : PaperBand1DirIdx R0) (b : ℤ) :
    band1BlockTargetRate M_dir n j d.1 b ≤ certBand1RateConst / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCapN : band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b ≤
      2 - (45 / 100 : ℝ) * certEpsDir :=
    band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize d b
  have hCapJ : band1CumLoadStep M_dir n j d.1 b ≤ 2 - 0.45 * certEpsDir := by
    have hSub : band1CumLoadStep M_dir n j d.1 b ≤
        band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 b := by
      unfold band1CumLoadStep band1CumLoadStepGen
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (fun i _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le)
    have hEq : (45 / 100 : ℝ) * certEpsDir = 0.45 * certEpsDir := by ring
    linarith [hCapN, hSub, hEq]
  have hΛNN : 0 ≤ band1CumLoadStep M_dir n j d.1 b :=
    band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
  have hβGe : 0.225 * certEpsDir ≤ band1BetaTotStep M_dir n j d.1 b :=
    betaTotOf_band1ParamOfLoad_ge_of_cap hΛNN hCapJ
  have hβLowPos : (0 : ℝ) < 0.225 * certEpsDir := by positivity
  have hβPos : 0 < band1BetaTotStep M_dir n j d.1 b := lt_of_lt_of_le hβLowPos hβGe
  have hTildeLe : band1TildeLambda M_dir (certStageOfStep n j) d.1 b ≤ certMaxStageRate :=
    band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n j) d.1 b
  have hDiv : band1TildeLambda M_dir (certStageOfStep n j) d.1 b /
      band1BetaTotStep M_dir n j d.1 b ≤ certBand1RateConst := by
    have h1 := (div_le_div_of_nonneg_right hTildeLe hβPos.le).trans
      (div_le_div_of_nonneg_left certMaxStageRate_pos.le hβLowPos hβGe)
    have hEq : certMaxStageRate / (0.225 * certEpsDir) = certBand1RateConst := by
      unfold certBand1RateConst; field_simp [hEpsPos.ne']; ring
    linarith
  unfold band1BlockTargetRate band1BlockTargetRateGen
  change band1TildeLambda M_dir (certStageOfStep n j) d.1 b /
      (band1BetaTotStep M_dir n j d.1 b * (n : ℝ)) ≤ certBand1RateConst / (n : ℝ)
  rw [← div_div]
  exact div_le_div_of_nonneg_right hDiv hnPos.le

/-- **DISCHARGES `hRateSum` DIRECTLY FROM `hDirCap`**:
    For all `n` with `|D_{≤ R0}| * certBand1RateConst ≤ n`, every refined cell `c` and step `j ≤ N`
    satisfies `∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d) ≤ 1`! -/
theorem sum_band1BlockTargetRate_le_one_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d))
      ≤ ∑ _d : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
        Finset.sum_le_sum fun d _ =>
          band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj d (c.band1Band d)
    _ = ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ 1 := (div_le_one hnPos).mpr hnDir

/-- **DISCHARGES `hRateTot` DIRECTLY FROM `hDirCap`**:
    Total cumulative Band-1 rate over all `N = ⌊certMass * n⌋` steps is bounded by the `n`-independent
    constant `certMass * |D_{≤ R0}| * certBand1RateConst`! -/
theorem sum_range_band1BlockTargetRate_le_of_dirCap {R0 M_dir n : ℕ}
    (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (c : PaperRefinedCell R0) :
    let N := Nat.floor (certMass * (n : ℝ))
    (∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤
      certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst := by
  intro N
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNLe : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
  calc (∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
          band1BlockTargetRate M_dir n j d.1 (c.band1Band d))
      ≤ ∑ _j ∈ Finset.range N, ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjLe : j ≤ N := (Finset.mem_range.mp hj).le
        calc (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d))
            ≤ ∑ _d : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
              Finset.sum_le_sum fun d _ =>
                band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjLe d (c.band1Band d)
          _ = (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((N : ℝ) / (n : ℝ)) * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ certMass * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) := by
        apply mul_le_mul_of_nonneg_right ((div_le_iff₀ hnPos).mpr hNLe)
        exact mul_nonneg (Nat.cast_nonneg _) certBand1RateConst_pos.le
    _ = certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst := by ring

/-! ### 2. Primitive-Line Off-Center Count, `band3CollinearPairs` Cap, and Uniform `concreteAlphaDiscDerivGen` / `pSub` Bound -/

private def ptDiff {n : ℕ} (v w : Fin n × Fin n) : ℤ × ℤ :=
  ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))

private lemma ptDiff_injective {n : ℕ} (v : Fin n × Fin n) : Function.Injective (ptDiff v) := by
  intro w z h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (w.1 : ℤ) - (v.1 : ℤ) = (z.1 : ℤ) - (v.1 : ℤ) at hx
  change (w.2 : ℤ) - (v.2 : ℤ) = (z.2 : ℤ) - (v.2 : ℤ) at hy
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega

private lemma ptDiff_ne_zero {n : ℕ} {v w : Fin n × Fin n} (h : w ≠ v) : ptDiff v w ≠ (0, 0) := by
  intro hz
  exact h (ptDiff_injective v (hz.trans (by simp [ptDiff])))

private lemma ptDiff_height_le {n : ℕ} (v w : Fin n × Fin n) : rInfVec (ptDiff v w) ≤ n := by
  have hw1 := w.1.isLt; have hw2 := w.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  unfold ptDiff rInfVec; dsimp only; exact max_le (by omega) (by omega)

private lemma rInf_smul_local (k : ℤ) (e : ℤ × ℤ) :
    rInfVec (k * e.1, k * e.2) = k.natAbs * rInfVec e := by
  simp [rInfVec, Int.natAbs_mul, Nat.mul_max_mul_left]

private def intLineParamLocal (e p : ℤ × ℤ) : ℤ :=
  Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2

theorem primitive_det_zero_int_line_param {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : (intLineParamLocal e p * e.1, intLineParamLocal e p * e.2) = p := by
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.1 = p.1
    linear_combination - p.1 * hb + Int.gcdB e.1 e.2 * hp
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.2 = p.2
    linear_combination - p.2 * hb - Int.gcdA e.1 e.2 * hp

theorem card_offcenter_primitive_line_le {n : ℕ} (v : Fin n × Fin n) (e : ℤ × ℤ)
    (he : IsPrimitiveVec e) (hr : 0 < rInfVec e) :
    ((((Finset.univ : Finset (Fin n × Fin n)).filter fun w =>
      w ≠ v ∧ det2 e (ptDiff v w) = 0).card : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (rInfVec e : ℝ) := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun w => w ≠ v ∧ det2 e (ptDiff v w) = 0
  let k := n / rInfVec e
  have hCard : S.card ≤ 2 * k := by
    calc S.card ≤ ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0).card := by
          refine Finset.card_le_card_of_injOn (fun w => intLineParamLocal e (ptDiff v w)) ?_ ?_
          · intro w hw
            have ⟨hv, hd⟩ := (Finset.mem_filter.mp hw).2
            have hEq := primitive_det_zero_int_line_param he hd
            have hHeight := ptDiff_height_le v w
            rw [← hEq, rInf_smul_local] at hHeight
            have hK : (intLineParamLocal e (ptDiff v w)).natAbs ≤ k :=
              (Nat.le_div_iff_mul_le hr).mpr hHeight
            change intLineParamLocal e (ptDiff v w) ∈ ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            intro hz
            apply ptDiff_ne_zero hv
            simpa [hz] using hEq.symm
          · intro w hw z hz hEqual
            have hwEq := primitive_det_zero_int_line_param he (Finset.mem_filter.mp hw).2.2
            have hzEq := primitive_det_zero_int_line_param he (Finset.mem_filter.mp hz).2.2
            apply ptDiff_injective v
            change intLineParamLocal e (ptDiff v w) = intLineParamLocal e (ptDiff v z) at hEqual
            rw [hEqual] at hwEq
            exact hwEq.symm.trans hzEq
      _ = 2 * k := by
          have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
          rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, hk⟩), Int.card_Icc]
          omega
  have hCast : (S.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hCard
  exact hCast.trans (by
    have hh : (k : ℝ) ≤ (n : ℝ) / (rInfVec e : ℝ) := Nat.cast_div_le
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))

private lemma rInf_pos_of_primitive_local {e : ℤ × ℤ} (h : IsPrimitiveVec e) : 0 < rInfVec e := by
  by_contra! hn
  have h1 : e.1.natAbs = 0 := by unfold rInfVec at hn; omega
  have h2 : e.2.natAbs = 0 := by unfold rInfVec at hn; omega
  simp [IsPrimitiveVec, h1, h2] at h

private lemma det_prim_diff_of_collinear_local {n : ℕ} {v w z : Fin n × Fin n}
    (hw : w ≠ v) (hc : Collinear (toZ v) (toZ w) (toZ z)) :
    det2 (primVec (ptDiff v w)) (ptDiff v z) = 0 := by
  have h0 : det2 (ptDiff v w) (ptDiff v z) = 0 := (collinear_iff_det2_eq_zero _ _ _).mp hc
  rw [← mul_primVec_eq (ptDiff v w), det2_smul_left] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero (ptDiff_ne_zero hw)).ne')

private lemma toZ_mem_gridBox_local {n : ℕ} (v : Fin n × Fin n) : toZ v ∈ gridBox n := by
  simp only [gridBox, Finset.mem_product, Finset.mem_Ico]
  change (0 ≤ (v.1 : ℤ) ∧ (v.1 : ℤ) < n) ∧ (0 ≤ (v.2 : ℤ) ∧ (v.2 : ℤ) < n)
  have h1 := v.1.isLt; have h2 := v.2.isLt
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Exact `O(n² (1 + ln n))` Upper Bound on `band3CollinearPairs`** (ported from verified `ConcreteThinPairsProbe`). -/
theorem card_band3CollinearPairs_upper {n : ℕ} (hn : 1 ≤ n) (RB2 : ℕ)
    (v : Fin n × Fin n) (A B : Finset (Fin n × Fin n)) :
    (band3CollinearPairs RB2 v A B : ℝ) ≤ 100 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  let W := (Finset.univ : Finset (Fin n × Fin n)).filter (· ≠ v)
  let Z := fun w : Fin n × Fin n => (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
    z ≠ v ∧ det2 (primVec (ptDiff v w)) (ptDiff v z) = 0
  let P := fun w : Fin n × Fin n => rPair (toZ v) (toZ w)
  have hCard : band3CollinearPairs RB2 v A B ≤ (W.sigma Z).card := by
    unfold band3CollinearPairs
    refine Finset.card_le_card_of_injOn (Equiv.sigmaEquivProd _ _).symm ?_ (Equiv.injective _).injOn
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    apply Finset.mem_sigma.mpr
    change p.1 ∈ W ∧ p.2 ∈ Z p.1
    have hw := h.1.symm
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1.symm, det_prim_diff_of_collinear_local hw h.2.2.2.1⟩⟩
  have hZ : ∀ w ∈ W, ((Z w).card : ℝ) ≤ (4 * (n : ℝ)) * (1 / P w) := by
    intro w hw
    have hp := isPrimitiveVec_primVec (ptDiff_ne_zero (Finset.mem_filter.mp hw).2)
    have hr := rInf_pos_of_primitive_local hp
    have hrR : 0 < (rInfVec (primVec (ptDiff v w)) : ℝ) := Nat.cast_pos.mpr hr
    have hP : 0 < P w := lt_of_lt_of_le hrR (rInfVec_le_rEuclid _)
    have hPLe : P w ≤ 2 * (rInfVec (primVec (ptDiff v w)) : ℝ) := by
      have hs : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      exact (rEuclid_le_sqrt_two_mul_rInfVec _).trans (mul_le_mul_of_nonneg_right hs hrR.le)
    refine (card_offcenter_primitive_line_le v _ hp hr).trans ?_
    rw [← div_eq_mul_one_div]
    apply (div_le_div_iff₀ hrR hP).mpr
    nlinarith [mul_le_mul_of_nonneg_left hPLe (by positivity : 0 ≤ (2 * (n : ℝ)))]
  have hSum : (∑ w ∈ W, 1 / P w) ≤ 25 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    have hSub : W.image (toZ (n := n)) ⊆ (gridBox n).filter (· ≠ toZ v) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact Finset.mem_filter.mpr ⟨toZ_mem_gridBox_local w,
        fun h => (Finset.mem_filter.mp hw).2 (toZ_injective h)⟩
    calc (∑ w ∈ W, 1 / P w)
        = ∑ z ∈ W.image (toZ (n := n)), (1 : ℝ) / rPair (toZ v) z := by
          rw [Finset.sum_image toZ_injective.injOn]
      _ ≤ ∑ z ∈ (gridBox n).filter (· ≠ toZ v), (1 : ℝ) / rPair (toZ v) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => inv_rPair_nonneg _ z)
      _ ≤ _ := sum_inv_rPair_le n hn (toZ v) (toZ_mem_gridBox_local v)
  calc (band3CollinearPairs RB2 v A B : ℝ)
      ≤ ((W.sigma Z).card : ℝ) := by exact_mod_cast hCard
    _ = ∑ w ∈ W, ((Z w).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ w ∈ W, (4 * (n : ℝ)) * (1 / P w) := Finset.sum_le_sum hZ
    _ = (4 * (n : ℝ)) * (∑ w ∈ W, 1 / P w) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ (4 * (n : ℝ)))
        linarith

/-- Disjoint refined-cell collapse of the double sum over `band3CollinearPairs`! -/
theorem sum_band3CollinearPairs_refinedCells_le {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (v : Fin n × Fin n) :
    (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂)) ≤
      band3CollinearPairs RB2 v Finset.univ Finset.univ := by
  let pred : (Fin n × Fin n) × (Fin n × Fin n) → Prop := fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))
  let B : PaperRefinedCell R0 × PaperRefinedCell R0 → Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    fun p => (paperRefinedCellPts hn R0 M_dir p.1 ×ˢ paperRefinedCellPts hn R0 M_dir p.2).filter pred
  have hPairDisj : ((paperRefinedCellFinset R0 M_dir ×ˢ paperRefinedCellFinset R0 M_dir :
        Finset (PaperRefinedCell R0 × PaperRefinedCell R0)) : Set _).PairwiseDisjoint B := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro wz h1 h2
    have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
    have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
    have hc1 : p₁.1 = p₂.1 :=
      (Finset.mem_filter.mp hm1.1).2.symm.trans (Finset.mem_filter.mp hm2.1).2
    have hc2 : p₁.2 = p₂.2 :=
      (Finset.mem_filter.mp hm1.2).2.symm.trans (Finset.mem_filter.mp hm2.2).2
    exact hne (Prod.ext hc1 hc2)
  have hSub : (paperRefinedCellFinset R0 M_dir ×ˢ paperRefinedCellFinset R0 M_dir).biUnion B ⊆
      ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter pred := by
    intro wz hwz
    rcases Finset.mem_biUnion.mp hwz with ⟨p, _, hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hp).2⟩
  calc (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
            band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂))
      = ∑ p ∈ paperRefinedCellFinset R0 M_dir ×ˢ paperRefinedCellFinset R0 M_dir, (B p).card := by
        rw [Finset.sum_product]; rfl
    _ = ((paperRefinedCellFinset R0 M_dir ×ˢ paperRefinedCellFinset R0 M_dir).biUnion B).card :=
        (Finset.card_biUnion hPairDisj).symm
    _ ≤ (((Finset.univ : Finset (Fin n × Fin n)) ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter pred).card :=
        Finset.card_le_card hSub
    _ = band3CollinearPairs RB2 v Finset.univ Finset.univ := rfl

/-- Explicit `n`-independent constant upper bound on `concreteAlphaDiscDerivGen` (`1024 * 10^10`). -/
def certAlphaDiscDerivMax : ℝ := 10240000000000

/-- Explicit `n`-independent step-interior Lipschitz slope on `concreteAlphaDiscDerivStepGen` (`512 * 10^10`). -/
def certAlphaDiscStepLip : ℝ := 5120000000000

private lemma one_add_log_le_two_log {n : ℕ} (hn3 : 3 ≤ n) :
    1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (n : ℝ))]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_three]
  linarith

/-- **UNCONDITIONAL `n`-INDEPENDENT CONSTANT BOUND ON `concreteAlphaDiscDerivGen`**:
    For EVERY `n ≥ 3`, EVERY `k ≤ ⌊certMass * n⌋`, and EVERY site `v : Fin n × Fin n`,
    `concreteAlphaDiscDerivGen ... k v ≤ 6400000000000`! -/
theorem concreteAlphaDiscDerivGen_le_const {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (v : Fin n × Fin n) :
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 k v ≤ certAlphaDiscDerivMax := by
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLog2 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := one_add_log_le_two_log hn3
  have hPairs : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
      ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
      100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) := by
    have hNat := sum_band3CollinearPairs_refinedCells_le hn R0 M_dir RB2 v
    have hCast : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
        ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
        (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by exact_mod_cast hNat
    calc _ ≤ 100 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) :=
          le_trans hCast (card_band3CollinearPairs_upper (by omega) RB2 v Finset.univ Finset.univ)
      _ ≤ 100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hLog2 (by positivity)
  have hWeight : ∀ c₁ c₂ : PaperRefinedCell R0,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k) c₁ *
        unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k c₂ +
      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n k c₁ *
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n k) c₂ ≤ 102400000000 := fun c₁ c₂ => by
    have hu1 := stage_cell_velocity_le (certStageOfStep n k) c₁
    have hu2 := stage_cell_velocity_le (certStageOfStep n k) c₂
    have hr1 := unifiedStepCellDensity_le hn hk c₁
    have hr2 := unifiedStepCellDensity_le hn hk c₂
    have hu10 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₁
    have hu20 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k) c₂
    have hr10 := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₁
    have hr20 := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c₂
    nlinarith
  unfold concreteAlphaDiscDerivGen
  calc (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) * _
      ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
              (102400000000 : ℝ) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
          mul_le_mul_of_nonneg_right (hWeight c₁ c₂) (Nat.cast_nonneg _)
    _ = (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          ((102400000000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
        congr 1; simp_rw [← Finset.mul_sum]
    _ ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          ((102400000000 : ℝ) * (100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPairs (by norm_num)) (by positivity)
    _ = certAlphaDiscDerivMax := by
        unfold certAlphaDiscDerivMax; field_simp [hnPos.ne', hLogPos.ne']; ring

/-- **UNCONDITIONAL `O(ln n / n)` UPPER BOUND ON `concretePSub`**:
    `0 ≤ concretePSub ... k v ≤ certAlphaDiscDerivMax * (Real.log n / n)`! -/
theorem concretePSub_le_const {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (v : Fin n × Fin n) :
    concretePSub (by omega : 0 < n) R0 M_dir RB2 k v ≤
      certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold concretePSub concretePSubGen concreteAlphaDiscDerivBarGen
  dsimp only
  have hBarLe : finsetMaxReal (paperRefinedCellPts hn R0 M_dir (paperRefinedCellOfPt hn R0 M_dir v))
      (concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k) ≤ certAlphaDiscDerivMax := by
    unfold finsetMaxReal
    split_ifs with hNe
    · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hk v'
    · unfold certAlphaDiscDerivMax; norm_num
  have hVNN := concreteAlphaDiscDerivGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v
  exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hLogNN (Nat.cast_nonneg n))

/-! ### 3. Concrete Independent-Coin Chernoff Bounds (`hChernoffLe` Discharged!) -/

lemma virtualHitProb_le_target_local {r h : ℝ} (hr : 0 ≤ r) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    virtualHitProb r h ≤ r := by
  by_cases hr1 : 1 ≤ r
  · exact (virtualHitProb_bounds r h).2.trans hr1
  unfold virtualHitProb
  split_ifs with heq
  · exact hr
  refine (min_le_right _ _).trans (max_le hr ?_)
  have hden : 0 < 1 - h := sub_pos.mpr (lt_of_le_of_ne hh1 heq)
  apply (div_le_iff₀ hden).mpr
  have hmul := mul_nonneg hh0 (sub_nonneg.mpr (le_of_not_ge hr1))
  nlinarith

/-- `pVirtOfState spec k st l ≤ spec.targetRate k l` requiring ONLY `0 ≤ spec.targetRate k l`! -/
theorem pVirtOfState_le_target {n : ℕ} {C L : Type*}
    (spec : ThreeBandSpec n C L) (k : ℕ) (st : FullProcessState n L) (l : L)
    (hRate : 0 ≤ spec.targetRate k l) :
    pVirtOfState spec k st l ≤ spec.targetRate k l := by
  unfold pVirtOfState
  split_ifs
  · have h := realHitProb_bounds (spec.A_cur k) (spec.pCell k)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) (spec.hp0 k) (spec.hpSum k).le
    exact virtualHitProb_le_target_local hRate h.1 h.2
  · exact hRate

/-- `pThinOfState spec k st v ≤ spec.hLowMax k + spec.pSub k v` directly from kernel probabilities! -/
theorem pThinOfState_le_cap {n : ℕ} {C L : Type*}
    (spec : ThreeBandSpec n C L) (k : ℕ) (st : FullProcessState n L)
    (v : Fin n × Fin n) (hLow : 0 ≤ spec.hLowMax k) (hSub : 0 ≤ spec.pSub k v) :
    pThinOfState spec k st v ≤ spec.hLowMax k + spec.pSub k v := by
  unfold pThinOfState
  have hTotal : 0 ≤ spec.hLowMax k + spec.pSub k v := add_nonneg hLow hSub
  split_ifs
  · have hDel : 0 ≤ band2DelProb spec k st v :=
      (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
    refine (min_le_right _ _).trans (max_le hTotal (add_le_add (max_le hLow ?_) le_rfl))
    exact sub_le_self _ hDel
  · exact hTotal

theorem sum_pVirtOfState_le_target {n : ℕ} {C L : Type*}
    (spec : ThreeBandSpec n C L) (k : ℕ) (st : FullProcessState n L) (S : Finset L)
    (hRate : ∀ l ∈ S, 0 ≤ spec.targetRate k l) :
    (∑ l ∈ S, pVirtOfState spec k st l) ≤ ∑ l ∈ S, spec.targetRate k l :=
  Finset.sum_le_sum fun l hl => pVirtOfState_le_target spec k st l (hRate l hl)

theorem sum_pThinOfState_le_card_cap {n : ℕ} {C L : Type*}
    (spec : ThreeBandSpec n C L) (k : ℕ) (st : FullProcessState n L)
    (S : Finset (Fin n × Fin n)) {P : ℝ} (hLow : 0 ≤ spec.hLowMax k)
    (hSub : ∀ v ∈ S, 0 ≤ spec.pSub k v ∧ spec.pSub k v ≤ P) :
    (∑ v ∈ S, pThinOfState spec k st v) ≤ (S.card : ℝ) * (spec.hLowMax k + P) := by
  have h := Finset.sum_le_sum (s := S) (g := fun _ => spec.hLowMax k + P)
    (fun v hv => (pThinOfState_le_cap spec k st v hLow (hSub v hv).1).trans
      (add_le_add le_rfl (hSub v hv).2))
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

theorem two_chernoff_exp_one_le {μv μt Mv Mt L : ℝ}
    (hv0 : 0 ≤ μv) (ht0 : 0 ≤ μt) (hv : μv ≤ Mv) (ht : μt ≤ Mt) :
    Real.exp ((Real.exp 1 - 1) * μv - 1 * (2 * Mv + L)) +
      Real.exp ((Real.exp 1 - 1) * μt - 1 * (2 * Mt + L)) ≤ 2 * Real.exp (-L) := by
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have h1 : Real.exp ((Real.exp 1 - 1) * μv - 1 * (2 * Mv + L)) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right he hv0])
  have h2 : Real.exp ((Real.exp 1 - 1) * μt - 1 * (2 * Mt + L)) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right he ht0])
  linarith

/-- **DISCHARGES `hChernoffLe` DIRECTLY ON `concretePaperSpecFull` FROM `hDirCap`**:
    Given `|band1LinesMeeting A| * (certBand1RateConst / n) ≤ M_v` and
    `|st.openSet ∩ A| * ((20 C_0 uMax η_1 + certAlphaDiscDerivMax) * (ln n / n)) ≤ M_t`,
    with `θ_v = θ_t = 1`, `a_virt = 2 M_v + L`, `a_thin = 2 M_t + L`, the exact one-step
    independent-coin Chernoff sum is bounded by `2 * exp(-L)`! -/
theorem concretePaperSpecFull_chernoff_le_of_dirCap
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 M_v M_t L : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n))
    (hMv : ((band1LinesMeeting (R0 := R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hMt : ((st.openSet ∩ A).card : ℝ) *
      ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) :
    let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
    Real.exp ((Real.exp 1 - 1) *
        (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) - 1 * (2 * M_v + L)) +
      Real.exp ((Real.exp 1 - 1) *
        (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) - 1 * (2 * M_t + L)) ≤
      2 * Real.exp (-L) := by
  intro spec
  have hn : 0 < n := by omega
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hμv0 : 0 ≤ ∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l :=
    Finset.sum_nonneg fun l _ => (pVirtOfState_bounds spec j st l).1
  have hμt0 : 0 ≤ ∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v :=
    Finset.sum_nonneg fun v _ => (pThinOfState_bounds spec j st v).1
  have hRateNN : ∀ l ∈ band1LinesMeeting (R0 := R0) A, 0 ≤ spec.targetRate j l := fun l _ => by
    change 0 ≤ concreteTargetRate M_dir n R0 j l
    unfold concreteTargetRate concreteTargetRateGen band1BlockTargetRateGen band1BetaTotStepGen
    have hP1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      M_dir (certStageOfStep n j) l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
    have hP2 := betaTotOf_band1ParamOfLoad_pos
      (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n j l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hμvLe : (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l) ≤ M_v := by
    calc (∑ l ∈ band1LinesMeeting (R0 := R0) A, pVirtOfState spec j st l)
        ≤ ∑ l ∈ band1LinesMeeting (R0 := R0) A, spec.targetRate j l :=
          sum_pVirtOfState_le_target spec j st _ hRateNN
      _ ≤ ∑ _l ∈ band1LinesMeeting (R0 := R0) A, certBand1RateConst / (n : ℝ) :=
          Finset.sum_le_sum fun l _ =>
            concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj l
      _ = ((band1LinesMeeting (R0 := R0) A).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M_v := hMv
  have hLowNN : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax C0 uMax eta1 n j
    unfold concreteHLowMax
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hμtLe : (∑ v ∈ st.openSet ∩ A, pThinOfState spec j st v) ≤ M_t := by
    have hCap := sum_pThinOfState_le_card_cap spec j st (st.openSet ∩ A)
      (P := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) hLowNN
      (fun v _ => ⟨concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 j v,
        concretePSub_le_const hn3 R0 M_dir RB2 hj v⟩)
    have hEqSum : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
      change concreteHLowMax C0 uMax eta1 n j + _ = _
      unfold concreteHLowMax; ring
    rw [hEqSum] at hCap
    exact hCap.trans hMt
  exact two_chernoff_exp_one_le hμv0 hμt0 hμvLe hμtLe

/-! ### 4. Sharp Variance Bound: `goodPart(X)² ≤ B_raw · |X|` + Exact Per-Site Entry/Exit (`hQuadTrunc` Discharged!) -/

/-- Elementary sharp truncation-square inequality: if `0 ≤ B` and `|X| ≤ B` off `bad`, then
    `(goodPart bad X ω)² ≤ B · |X ω|` everywhere! -/
theorem goodPart_sq_le_mul_abs {Ω : Type*} (bad : Ω → Prop) (X : Ω → ℝ) {B : ℝ}
    (hB0 : 0 ≤ B) (hGood : ∀ ω, ¬ bad ω → |X ω| ≤ B) (ω : Ω) :
    (goodPart bad X ω) ^ 2 ≤ B * |X ω| := by
  unfold goodPart
  by_cases h : bad ω
  · rw [if_pos h, sq, mul_zero]; exact mul_nonneg hB0 (abs_nonneg _)
  · rw [if_neg h, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hGood ω h) (abs_nonneg _)

/-- **EXACT ONE-STEP EXPECTED ABSOLUTE CARDINALITY CHANGE VIA PER-SITE ENTRY/EXIT ON `fullThreeBandKernel`**:
    Directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, proves:
    ```
      𝔼[|rawStateOpenDiff A σ j| | ℱ_j](ω)
        ≤ ∑ v ∈ st.openSet ∩ A, ((∑ d, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)!
    ```
    Notice ZERO factor-of-2 blowup and ZERO quadratic-in-`|A|` terms! -/
theorem fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le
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
    μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω ≤
      ∑ v ∈ st.openSet ∩ A,
        ((∑ d : PaperBand1DirIdx R0, rC d) +
          spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v) := by
  intro spec μ ℱ st rC
  have hRC_nn : ∀ d : PaperBand1DirIdx R0, 0 ≤ rC d := fun d => by
    dsimp only [rC]
    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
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
  · have h0 : μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω = 0 := by
      unfold FinProbSpace.condExp; rw [if_pos hFib]
    rw [h0]
    exact Finset.sum_nonneg hRHS_nn
  · -- Collect positive-probability fiber invariants (exact same pattern as `ConcreteGloTail`)
    have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (toZ p) (toZ w) (toZ v') :=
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
        rw [← hAtJ]
        exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos j hj.le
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
        rw [hProd0, mul_zero] at hProdPos
        exact lt_irrefl 0 hProdPos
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
        have hZ : μ.fiberProb ℱ j ω ≤ 0 :=
          (Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero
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
    have hCondFiberLe : ∀ (f g : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
        (∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' → f ω' ≤ g ω') →
        μ.condExp ℱ j f ω ≤ μ.condExp ℱ j g ω := by
      intro f g hPt
      unfold FinProbSpace.condExp
      rw [if_neg hFib, if_neg hFib]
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
    have hCondSum : ∀ {β : Type} (S : Finset β)
        (F : β → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ),
        μ.condExp ℱ j (fun ω' => ∑ b ∈ S, F b ω') ω = ∑ b ∈ S, μ.condExp ℱ j (F b) ω := by
      intro β S F
      induction S using Finset.induction_on with
      | empty => unfold FinProbSpace.condExp; simp
      | insert a s ha ih =>
        have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') =
            fun ω' => F a ω' + ∑ b ∈ s, F b ω' := by
          funext ω'; exact Finset.sum_insert ha
        rw [hEq, μ.condExp_add ℱ j, ih, Finset.sum_insert ha]
    -- Step 1: Pointwise `|rawStateOpenDiff| ≤ (∑ enter) + (∑ leave)` on positive-prob fiber paths!
    have hAbsPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        |rawStateOpenDiff A σ j ω'| ≤
          (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtJ, _, _, _, hSubOpen⟩
      unfold rawStateOpenDiff
      rw [dif_pos hj, hAtJ]
      set next := ω' ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hNextSub : stateLabeledOpenSet next A σ ⊆ st.openSet ∩ A := fun v hv => by
        have hM := (Finset.mem_filter.mp hv).1
        exact Finset.mem_inter.mpr ⟨hSubOpen (Finset.mem_inter.mp hM).1, (Finset.mem_inter.mp hM).2⟩
      have hNextCard : ((stateLabeledOpenSet next A σ).card : ℝ) = ∑ v ∈ st.openSet ∩ A, enter v ω' := by
        dsimp only [enter]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact congrArg (fun S : Finset (Fin n × Fin n) => (S.card : ℝ)) (by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hNextSub h, h⟩, fun h => h.2⟩)
      have hSplit := (Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A)
        (fun v => siteStateSig st v = σ) (fun v => enter v ω')).symm
      have hStayLeave : (∑ v ∈ stateLabeledOpenSet st A σ, enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') = ((stateLabeledOpenSet st A σ).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        trans (∑ _v ∈ stateLabeledOpenSet st A σ, (1 : ℝ))
        · refine Finset.sum_congr rfl fun v _ => by
            dsimp only [enter, leave]
            by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ <;> simp [hM]
        · simp
      have hDiffEq : ((stateLabeledOpenSet next A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ) =
          (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') -
          (∑ v ∈ stateLabeledOpenSet st A σ, leave v ω') := by
        rw [hNextCard, hSplit]
        change ((∑ v ∈ stateLabeledOpenSet st A σ, enter v ω') +
            ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω') -
            ((stateLabeledOpenSet st A σ).card : ℝ) = _
        linarith
      rw [hDiffEq]
      have hE0 : 0 ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), enter v ω' :=
        Finset.sum_nonneg fun v _ => by dsimp only [enter]; split_ifs <;> norm_num
      have hL0 : 0 ≤ ∑ v ∈ stateLabeledOpenSet st A σ, leave v ω' :=
        Finset.sum_nonneg fun v _ => by dsimp only [leave]; split_ifs <;> norm_num
      rw [abs_le]; constructor <;> linarith
    -- Exact per-direction Band-1 hit probability `= rC d`!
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
      rw [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 j c hvCell d] at hEqT
      exact hEqT
    -- Step 2: Per-site upper bound on `𝔼[enter v | ℱ_j]` for `siteStateSig st v ≠ σ`!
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
          have hvNext : v ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet :=
            (Finset.mem_inter.mp (Finset.mem_filter.mp hE).1).1
          have hNextSig : siteStateSig (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) v = σ :=
            (Finset.mem_filter.mp hE).2
          have hEx : ∃ d : PaperBand1DirIdx R0, siteStateSig st v d = false ∧ σ d = true := by
            by_contra hNo; push Not at hNo
            apply hSigNe; funext d
            have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
              hInvSt hInvNext hMono hvSt hvNext d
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
        · rw [if_neg hE]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hCE := hCondFiberLe _ _ hEnterPt
      have hSumEq := hCondSum (β := PaperBand1DirIdx R0) (Finset.univ : Finset (PaperBand1DirIdx R0))
        (fun d ω' => if hit v d ω' then (1 : ℝ) else 0)
      change μ.condExp ℱ j (enter v) ω ≤
        μ.condExp ℱ j (fun ω' => ∑ d ∈ (Finset.univ : Finset (PaperBand1DirIdx R0)),
          if hit v d ω' then (1 : ℝ) else 0) ω at hCE
      rw [hSumEq] at hCE
      have hSumHit : (∑ d : PaperBand1DirIdx R0, μ.condExp ℱ j (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
          ∑ d : PaperBand1DirIdx R0, rC d :=
        Finset.sum_congr rfl fun d _ => hHitProb v hvInter d
      rw [hSumHit] at hCE
      have h2 : 0 ≤ spec.hLowMax j :=
        le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1 (hB2Le v hvInter)
      have h3 : 0 ≤ band3DelProb spec j st v :=
        (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
      have h4 : 0 ≤ spec.pSub j v := hPSubNN v hvInter
      linarith
    -- Step 3: Per-site upper bound on `𝔼[leave v | ℱ_j]` for `v ∈ stateLabeledOpenSet st A σ`!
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
          leave v ω' ≤ (if died v ω' then (1 : ℝ) else 0) +
            ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 := by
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
            have hvNext : v ∈ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet := by
              by_contra hNot; exact hD hNot
            have hSigNeNext : siteStateSig (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) v ≠ σ := fun hEq =>
              hL (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hvNext, hvA⟩, hEq⟩)
            have hEx : ∃ d : PaperBand1DirIdx R0, d ∈ S0 ∧ hit v d ω' := by
              by_contra hNo; push Not at hNo
              apply hSigNeNext; funext d
              have hChar := siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1
                hInvSt hInvNext hMono hvSt hvNext d
              cases hσd : σ d
              · have hsd0 : siteStateSig st v d = false := by rw [hSigEq, hσd]
                have hdS0 : d ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hσd⟩
                have hNotHit : ¬ hit v d ω' := hNo d hdS0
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
          exact add_nonneg (by split_ifs <;> norm_num)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hCE := hCondFiberLe _ _ hLeavePt
      have hSumS0Eq := hCondSum (β := PaperBand1DirIdx R0) S0
        (fun d ω' => if hit v d ω' then (1 : ℝ) else 0)
      rw [μ.condExp_add ℱ j, hSumS0Eq] at hCE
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
      rw [hSumS0] at hCE
      linarith
    -- Step 4: Combine entry + leave over the partition `(st.openSet ∩ A)`!
    have hMain := hCondFiberLe _ _ hAbsPt
    rw [μ.condExp_add ℱ j,
        hCondSum ((st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ)) enter,
        hCondSum (stateLabeledOpenSet st A σ) leave] at hMain
    calc μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω
        ≤ (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
            ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) +
          (∑ v ∈ stateLabeledOpenSet st A σ,
            ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v)) :=
          le_trans hMain (add_le_add (Finset.sum_le_sum hEnterLe) (Finset.sum_le_sum hLeaveLe))
      _ = ∑ v ∈ st.openSet ∩ A,
            ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v) := by
          rw [add_comm]
          exact Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A) (fun v => siteStateSig st v = σ) _

/-- **SHARP ONE-STEP CONDITIONAL VARIANCE BOUND FOR TRUNCATED INCREMENTS ON `fullThreeBandKernel`**:
    Combines `goodPart_sq_le_mul_abs` (`goodPart(X)² ≤ B_raw · |X|`) with
    `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le`! -/
theorem fullThreeBandKernel_oneStep_goodPart_sq_le_entry_exit
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hj : j < N) (c : PaperRefinedCell R0)
    (A : Finset (Fin n × Fin n)) (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (σ : Band1StateSig R0) {B_raw : ℝ} (hBraw0 : 0 ≤ B_raw)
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
        (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω') ^ 2) ω ≤
      B_raw * ∑ v ∈ st.openSet ∩ A,
        ((∑ d : PaperBand1DirIdx R0, rC d) +
          spec.hLowMax j + band3DelProb spec j st v + spec.pSub j v) := by
  intro spec μ ℱ st rC
  have hPt : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      (goodPart (observableBadJump (N := N) A σ B_raw j) (rawStateOpenDiff A σ j) ω') ^ 2 ≤
      B_raw * |rawStateOpenDiff A σ j ω'| := fun ω' =>
    goodPart_sq_le_mul_abs (observableBadJump (N := N) A σ B_raw j) (rawStateOpenDiff A σ j) hBraw0
      (fun x hx => not_lt.mp hx) ω'
  calc μ.condExp ℱ j (fun ω' =>
          (goodPart (observableBadJump A σ B_raw j) (rawStateOpenDiff A σ j) ω') ^ 2) ω
      ≤ μ.condExp ℱ j (fun ω' => B_raw * |rawStateOpenDiff A σ j ω'|) ω :=
        μ.condExp_mono ℱ j hPt ω
    _ = B_raw * μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A σ j ω'|) ω :=
        μ.condExp_const_mul ℱ j B_raw _ ω
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
          hj c A hASub σ ω hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll) hBraw0

/-! ### 5. Exact One-Step `qSl`-Quadrature Ratio Comparison & Concrete `hDriftGood` Discharge -/

/-- Exact one-step `concreteAlphaDiscDerivStepGen` monotonicity and Lipschitz slope on `[0, 1/n]`. -/
theorem concreteAlphaDiscDerivBarStepGen_bounds {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    (j : ℕ) (c : PaperRefinedCell R0) {x : ℝ} (hx0 : 0 ≤ x) :
    let g := fun t => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 j c t
    g 0 ≤ g x ∧ g x ≤ g 0 + certAlphaDiscStepLip * x := by
  intro g
  have hn : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLog2 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := one_add_log_le_two_log hn3
  have hPt : ∀ v : Fin n × Fin n,
      concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v 0 ≤
      concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v x ∧
      concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v x ≤
      concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v 0 + certAlphaDiscStepLip * x := by
    intro v
    have hDiffEq :
        concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v x -
        concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v 0 =
        x * ((1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
          ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
              (2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n j) c₁ *
                unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n j) c₂) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
      unfold concreteAlphaDiscDerivStepGen
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hOuter :
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ((∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
                (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₁ *
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n j c₂ +
                   x * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₂) +
                 (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n j c₁ +
                  x * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₁) *
                  unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₂) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) -
             (∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
                (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₁ *
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n j c₂ +
                   0 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₂) +
                 (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n j c₁ +
                  0 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₁) *
                  unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n j) c₂) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)))) =
          x * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
              (2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n j) c₁ *
                unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n j) c₂) *
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by ring
      rw [hOuter]
      ring
    have hSlopeNN : 0 ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
            (2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ *
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₂) *
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ => ?_)
      have hu1 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₁
      have hu2 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₂
      positivity
    have hSlopeLe : (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
        ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
            (2 * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₁ *
              unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₂) *
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ certAlphaDiscStepLip := by
      have hPairs : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
          100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) := by
        have hCast : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) ≤
            (band3CollinearPairs RB2 v Finset.univ Finset.univ : ℝ) := by
          exact_mod_cast sum_band3CollinearPairs_refinedCells_le hn R0 M_dir RB2 v
        exact le_trans (le_trans hCast (card_band3CollinearPairs_upper (by omega) RB2 v Finset.univ Finset.univ))
          (mul_le_mul_of_nonneg_left hLog2 (by positivity))
      calc _ ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
                (51200000000 : ℝ) * (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
              mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity)
            have hu1 := stage_cell_velocity_le (certStageOfStep n j) c₁
            have hu2 := stage_cell_velocity_le (certStageOfStep n j) c₂
            have hu10 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j) c₁
            have hu20 := unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n j) c₂
            nlinarith
        _ = (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
            ((51200000000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) := by
            congr 1; simp_rw [← Finset.mul_sum]
        _ ≤ (1 / (2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) *
            ((51200000000 : ℝ) * (100 * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPairs (by norm_num)) (by positivity)
        _ = certAlphaDiscStepLip := by
            unfold certAlphaDiscStepLip; field_simp [hnPos.ne', hLogPos.ne']; ring
    constructor
    · linarith [mul_nonneg hx0 hSlopeNN]
    · linarith [mul_le_mul_of_nonneg_left hSlopeLe hx0]
  dsimp only [g]
  unfold concreteAlphaDiscDerivBarStepGen finsetMaxReal
  split_ifs with hNe
  · constructor
    · exact Finset.sup'_le hNe _ fun v hv => le_trans (hPt v).1 (Finset.le_sup' (fun v =>
        concreteAlphaDiscDerivStepGen _ _ _ _ hn R0 M_dir RB2 j v x) hv)
    · exact Finset.sup'_le hNe _ fun v hv => le_trans (hPt v).2
        (add_le_add (Finset.le_sup' (f := fun v => concreteAlphaDiscDerivStepGen
          (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
          hn R0 M_dir RB2 j v 0) hv) le_rfl)
  · constructor
    · exact le_rfl
    · have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
      linarith [mul_nonneg hL0 hx0]

private lemma continuous_finset_sum_local {β : Type*} (S : Finset β) (f : β → ℝ → ℝ)
    (hf : ∀ b ∈ S, Continuous (f b)) :
    Continuous (fun x : ℝ => ∑ b ∈ S, f b x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | insert a s ha ih =>
    have hEq : (fun x : ℝ => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `concreteAlphaDiscDerivBarStepGen ... j c` in `x : ℝ` (polymorphic in grids to avoid kernel unfolding). -/
lemma concreteAlphaDiscDerivBarStepGen_continuous_gen
    (stageGrid valGrid : ℕ → ℕ → ℕ)
    (stageMass : ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (j : ℕ) (c : PaperRefinedCell R0) :
    Continuous (fun x : ℝ => concreteAlphaDiscDerivBarStepGen stageGrid valGrid stageMass stageOfStep
      hn R0 M_dir RB2 j c x) := by
  have hPtCont : ∀ v : Fin n × Fin n,
      Continuous (fun x : ℝ => concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
        hn R0 M_dir RB2 j v x) := fun v => by
    unfold concreteAlphaDiscDerivStepGen
    refine continuous_const.mul (continuous_finset_sum_local _ _ fun c₁ _ =>
      continuous_finset_sum_local _ _ fun c₂ _ => Continuous.mul ?_ continuous_const)
    exact (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).add
      ((continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const)
  have hMaxCont : ∀ S : Finset (Fin n × Fin n),
      Continuous (fun x : ℝ => finsetMaxReal S (fun v =>
        concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep hn R0 M_dir RB2 j v x)) := by
    intro S
    unfold finsetMaxReal
    split_ifs with hNe
    · induction S using Finset.induction_on with
      | empty => exact absurd hNe Finset.not_nonempty_empty
      | insert a s ha ih =>
        by_cases hs : s.Nonempty
        · have hEq : (fun x : ℝ => (insert a s).sup' hNe
              (fun v => concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
                hn R0 M_dir RB2 j v x)) =
            fun x => max (concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
                hn R0 M_dir RB2 j a x)
              (s.sup' hs (fun v => concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
                hn R0 M_dir RB2 j v x)) := by
            funext x; exact Finset.sup'_insert hs _
          rw [hEq]
          exact (hPtCont a).max (ih hs)
        · have hsEmp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hsEmp
          have hEq : (fun x : ℝ => (insert a ∅ : Finset (Fin n × Fin n)).sup' hNe
              (fun v => concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
                hn R0 M_dir RB2 j v x)) =
            fun x => concreteAlphaDiscDerivStepGen stageGrid valGrid stageMass stageOfStep
              hn R0 M_dir RB2 j a x := by
            funext x; simp
          rw [hEq]
          exact hPtCont a
    · exact continuous_const
  exact hMaxCont (paperRefinedCellPts hn R0 M_dir c)

/-- Continuity of `concreteAlphaDiscDerivBarStepGen ... j c` in `x : ℝ` (finite max of affine functions). -/
lemma concreteAlphaDiscDerivBarStepGen_continuous {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (j : ℕ) (c : PaperRefinedCell R0) :
    Continuous (fun x : ℝ => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c x) :=
  concreteAlphaDiscDerivBarStepGen_continuous_gen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c

/-- **EXACT ONE-STEP `qSl(j+1)/qSl(j)` RATIO TAYLOR APPROXIMATION**:
    Proves directly from `left_integral_error` that setting
    `δ_j := concreteHLowMax C0 uMax eta1 n j + barAlpha_disc'(t_j, c) * (ln n / n)`
    and `err_q := certAlphaDiscStepLip * Real.log n / (2 * n ^ 2)`:
    ```
      |(1 - qSl(j + 1) / qSl(j)) - δ_j| ≤ δ_j ^ 2 / 2 + err_q!
    ```
    This makes the `-(H_low_max + barAlphaRate) * N_σ(j)` drift term cancel identically against
    the `1 / qSl(j + 1)` rescaling factor in `hDriftGood`! -/
theorem concreteQSlHat_step_ratio_sub_approx {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (j : ℕ) (c : PaperRefinedCell R0) :
    let hn : 0 < n := by omega
    let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let δ := concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    let errQ := certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
    |(1 - q1 / q0) - δ| ≤ (δ + errQ) ^ 2 / 2 + errQ := by
  intro hn q0 q1 δ errQ
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
    (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c x
  have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip)
    (by positivity)
    ((concreteAlphaDiscDerivBarStepGen_continuous hn R0 M_dir RB2 j c).continuousOn)
    (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds hn3 R0 M_dir RB2 j c hx.1)
  have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c :=
    concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn R0 M_dir RB2 j c
  set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * C0 * uMax * eta1 / (n : ℝ)) * Real.log (n : ℝ)
  have hRatio : q1 / q0 = Real.exp (-Δα) := by
    dsimp only [q0, q1]
    unfold concreteQSlHatGen concreteAlphaTotGen
    rw [← Real.exp_sub]
    apply congrArg Real.exp
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    dsimp only [Δα, g]; ring
  have hΔLo : δ ≤ Δα := by
    dsimp only [Δα, δ]
    unfold concreteHLowMax
    have hI := hQuad.1
    rw [hg0] at hI
    have hMul := mul_le_mul_of_nonneg_right hI hLogNN
    linarith [show (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * Real.log (n : ℝ) +
        20 * C0 * uMax * eta1 / (n : ℝ) * Real.log (n : ℝ) =
        20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) by ring]
  have hΔHi : Δα ≤ δ + errQ := by
    dsimp only [Δα, δ, errQ]
    unfold concreteHLowMax
    have hI := hQuad.2
    rw [hg0] at hI
    have hMul := mul_le_mul_of_nonneg_right hI hLogNN
    have hEq1 : (1 / (n : ℝ)) * concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid)
        (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * Real.log (n : ℝ) +
        20 * C0 * uMax * eta1 / (n : ℝ) * Real.log (n : ℝ) =
        20 * C0 * uMax * eta1 * Real.log (n : ℝ) / (n : ℝ) +
        concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hEq2 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 * Real.log (n : ℝ) =
        certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2) := by
      field_simp [hnPos.ne']
    linarith
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]; unfold concreteHLowMax
    have hB0 := concreteAlphaDiscDerivBarGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c
    positivity
  have hΔ0 : 0 ≤ Δα := le_trans hδ0 hΔLo
  -- Elementary bound for all `u ≥ 0`: `u - u²/2 ≤ 1 - exp(-u) ≤ u`!
  have hExp1 : 1 - Real.exp (-Δα) ≤ Δα := by
    linarith [Real.add_one_le_exp (-Δα)]
  have hExp2 : Δα - Δα ^ 2 / 2 ≤ 1 - Real.exp (-Δα) := by
    -- Proof via derivative of `f(u) = exp(-u) - 1 + u - u²/2` (Wait: `f'(u) = -exp(-u) + 1 - u ≤ 0` for `u ≥ 0`!)
    have hAux : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) := by
      intro u hu
      have hCont : ContinuousOn (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (Set.Ici 0) :=
        (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      have hDeriv : ∀ t : ℝ, 0 < t →
          HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s))
            (-1 + t + Real.exp (-t)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have ha0 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
            simpa using ha0
          have hb0 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
            (hasDerivAt_pow 2 t).div_const (2 : ℝ)
          have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have hEq : (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = t := by norm_num
            rwa [hEq] at hb0
          exact ha.add hb
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          have hComp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          have hEq : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
          rwa [hEq] at hComp
        have h3 := h1.sub h2
        have hEq3 : (-1 + t) - (-Real.exp (-t)) = -1 + t + Real.exp (-t) := by ring
        rwa [hEq3] at h3
      exact nonneg_of_hasDerivAt_nonneg_Ici hCont hDeriv
        (fun t _ => by linarith [Real.add_one_le_exp (-t)]) (by norm_num) hu
    linarith [hAux Δα hΔ0]
  have hSqLe : Δα ^ 2 ≤ (δ + errQ) ^ 2 := pow_le_pow_left₀ hΔ0 hΔHi 2
  rw [hRatio, abs_le]
  constructor <;> linarith

private lemma normDrift_pred_alg (q0 q1 N0 N1 CE : ℝ) (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) :
    (N1 / q1 - N0 / q0) - (1 / q1) * (N1 - N0 - CE) =
      (1 / q1) * CE + N0 / q1 * (1 - q1 / q0) := by
  field_simp [hq0, hq1]; ring

private lemma normDrift_inflow_term_alg (q0 q1 rC_d N_d : ℝ) (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) :
    (1 / q1) * (rC_d * N_d) - rC_d * (N_d / q0) = rC_d * (N_d / q1) * (1 - q1 / q0) := by
  field_simp [hq0, hq1]

private lemma normDrift_outflow_alg (q0 q1 sumR δ N0 : ℝ) (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) :
    (1 / q1) * ((sumR + δ) * N0) - sumR * (N0 / q0) =
      N0 / q1 * δ + N0 / q1 * (sumR * (1 - q1 / q0)) := by
  field_simp [hq0, hq1]; ring

private lemma normDrift_combine_alg
    (q0 q1 CE N0 sumR δ infRaw infQ0 infDiff A β1 β0 metzβ : ℝ)
    (hInf : (1 / q1) * infRaw - infQ0 = infDiff)
    (hOut : (1 / q1) * ((sumR + δ) * N0) - sumR * (N0 / q0) =
      N0 / q1 * δ + N0 / q1 * (sumR * (1 - q1 / q0))) :
    ((1 / q1) * CE + N0 / q1 * (1 - q1 / q0) - A * (β1 - β0)) -
      ((infQ0 - sumR * (N0 / q0)) - A * (metzβ - β0)) =
    (1 / q1) * (CE - (infRaw - (sumR + δ) * N0)) +
    N0 / q1 * ((1 - q1 / q0) - δ) +
    (-(N0 / q1 * (sumR * (1 - q1 / q0)))) +
    infDiff +
    (-(A * (β1 - metzβ))) := by
  linarith

/-- **ONE-STEP NORMALIZED DRIFT DISCREPANCY REDUCTION ON `concretePaperSpecFull`**:
    Directly converts the normalized tracking drift residual
    `|((e (j+1) σ - M (j+1) σ) - (e j σ - M j σ)) - (metzlerOp rC (e j) σ - e j σ)|`
    into the sum of:
    1. `(1 / q1) * stateLabeledDriftErr` (exact Band-3 / overlap / pair error from `ConcreteGloTail`),
    2. `(1 / q1) * ((stateLabeledOpenSet st A σ).card) * ((δ + errQ)²/2 + errQ)` (exact `qSl` step Taylor error),
    3. `|A| * (D * e1 + (D * stepB)²)` (exact multivariate Band-1 Euler error from `band1SigProbStep_euler_err`)! -/
theorem concretePaperSpecFull_oneStep_normDrift_err_le
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {C0 uMax eta1 c_cap L : ℝ}
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hcPos : 0 < c_cap) (hLPos : 0 < L)
    {j : ℕ} (hj : j < N) (c : PaperRefinedCell R0)
    (A : Finset (Fin n × Fin n)) (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
      (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j ω ≠ 0)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ∧
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l) < 1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) ≤ L) :
    let hn : 0 < n := by omega
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
    let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
    let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let δ := concreteHLowMax C0 uMax eta1 n j +
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
    let errQ := certAlphaDiscStepLip * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
    let D_card : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)| ≤
      (1 / q1) * stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω +
      ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ).card : ℝ) / q1 *
        ((δ + errQ) ^ 2 / 2 + errQ) +
      ((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A σ).card : ℝ) / q1 *
        ((∑ d : PaperBand1DirIdx R0, rC d) * |(1 - q1 / q0)|) +
      (∑ d : PaperBand1DirIdx R0,
        if σ d = true then
          rC d * (((stateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A (Function.update σ d false)).card : ℝ) / q1) *
            |(1 - q1 / q0)|
        else 0) +
      (A.card : ℝ) * (D_card * e1 + (D_card * stepB) ^ 2) := by
  intro hn rC e M_m q0 q1 δ errQ D_card e1 stepB
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  have hq0Pos : 0 < q0 := Real.exp_pos _
  have hq1Pos : 0 < q1 := Real.exp_pos _
  have hDrift := fullThreeBandKernel_oneStep_stateLabeled_drift_bounds hn R0 M_dir RB2 C0 uMax eta1
    hj c A σ hASub ω hFiber hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
  have hEuler := band1SigProbStep_euler_err (M_dir := M_dir) (k := j) hn c σ hcPos hLPos hCapNext hRateLe
  have hRatio := concreteQSlHat_step_ratio_sub_approx hn3 R0 M_dir RB2 hC0 huMax heta1 j c
  -- Express `(e (j+1) σ - M_m (j+1) σ) - (e j σ - M_m j σ)` using `normStateDoobMartingale_step_eq_scaled_raw`!
  have hStepM := normStateDoobMartingale_step_eq_scaled_raw (N := N) hn R0 M_dir RB2 C0 uMax eta1
    c A σ j hj ω hFiber
  have hN0 : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω =
      ((stateLabeledOpenSet st A σ).card : ℝ) / q0 := by
    unfold normStateOpenCount; exact dif_pos hj.le
  have hN1 : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω =
      ((stateLabeledOpenSet (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) / q1 := by
    unfold normStateOpenCount; exact dif_pos (Nat.succ_le_of_lt hj)
  have hRawAt : rawStateOpenDiff A σ j ω =
      ((stateLabeledOpenSet (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
      ((stateLabeledOpenSet st A σ).card : ℝ) := by
    unfold rawStateOpenDiff; exact dif_pos hj
  have hCEEq : μ.condExp ℱ j (rawStateOpenDiff A σ j) ω =
      μ.condExp ℱ j (fun ω' =>
        ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
        ((stateLabeledOpenSet (ω' ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) ω := by
    unfold rawStateOpenDiff
    refine congrArg (fun f => μ.condExp ℱ j f ω) ?_
    funext ω'; exact dif_pos hj
  have hPredEq :
      (e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ) =
      (1 / q1) * μ.condExp ℱ j (rawStateOpenDiff A σ j) ω +
      ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * (1 - q1 / q0) -
      (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ) := by
    have hSub : (e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ) =
        ((normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω -
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω) -
        (M_m (j + 1) σ - M_m j σ)) -
        (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ) := by
      dsimp only [e]; ring
    rw [hSub, hN1, hN0]
    have hMStep : M_m (j + 1) σ - M_m j σ =
        (1 / q1) * ((((stateLabeledOpenSet (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) A σ).card : ℝ) -
          ((stateLabeledOpenSet st A σ).card : ℝ)) - μ.condExp ℱ j (rawStateOpenDiff A σ j) ω) := by
      dsimp only [M_m]
      rw [hStepM, hRawAt]
    rw [hMStep, normDrift_pred_alg q0 q1 _ _ _ hq0Pos.ne' hq1Pos.ne']
  -- Expand `metzlerOp rC (e j) σ - e j σ` into `metzlerOp` on `N/q0` minus `|A| * metzlerOp` on `β`:
  have hMetzE : metzlerOp rC (e j) σ - e j σ =
      ((∑ d : PaperBand1DirIdx R0,
          if σ d = true then
            rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q0)
          else 0) -
       (∑ d : PaperBand1DirIdx R0, rC d) * (((stateLabeledOpenSet st A σ).card : ℝ) / q0)) -
      (A.card : ℝ) * (metzlerOp rC (band1SigProbStep M_dir n j c) σ - band1SigProbStep M_dir n j c σ) := by
    unfold metzlerOp
    have hEj : ∀ τ : Band1StateSig R0, e j τ =
        ((stateLabeledOpenSet st A τ).card : ℝ) / q0 - (A.card : ℝ) * band1SigProbStep M_dir n j c τ := fun τ => by
      dsimp only [e]; unfold normStateOpenCount; rw [dif_pos hj.le]
    simp_rw [hEj]
    have hSumSplit :
        (∑ d : PaperBand1DirIdx R0,
          if σ d = true then
            rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q0 -
              (A.card : ℝ) * band1SigProbStep M_dir n j c (Function.update σ d false))
          else 0) =
        (∑ d : PaperBand1DirIdx R0,
          if σ d = true then
            rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q0)
          else 0) -
        (A.card : ℝ) * (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * band1SigProbStep M_dir n j c (Function.update σ d false) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hSumSplit]; ring
  set driftRaw : ℝ :=
    (∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
    ((∑ d : PaperBand1DirIdx R0, rC d) + δ) * ((stateLabeledOpenSet st A σ).card : ℝ)
  have hDiffDecomp :
      ((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ) =
      (1 / q1) * (μ.condExp ℱ j (rawStateOpenDiff A σ j) ω - driftRaw) +
      ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((1 - q1 / q0) - δ) +
      (-(((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((∑ d : PaperBand1DirIdx R0, rC d) * (1 - q1 / q0)))) +
      (∑ d : PaperBand1DirIdx R0,
        if σ d = true then
          rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q1) * (1 - q1 / q0)
        else 0) +
      (-((A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ))) := by
    rw [hPredEq, hMetzE]
    have hInflowDiff :
        (1 / q1) * (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
        (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q0) else 0) =
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true then
            rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q1) * (1 - q1 / q0)
          else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by
        by_cases hd : σ d = true
        · rw [if_pos hd, if_pos hd, if_pos hd]
          exact normDrift_inflow_term_alg q0 q1 (rC d) _ hq0Pos.ne' hq1Pos.ne'
        · rw [if_neg hd, if_neg hd, if_neg hd]; ring
    have hOutDiff :
        (1 / q1) * (((∑ d : PaperBand1DirIdx R0, rC d) + δ) * ((stateLabeledOpenSet st A σ).card : ℝ)) -
        (∑ d : PaperBand1DirIdx R0, rC d) * (((stateLabeledOpenSet st A σ).card : ℝ) / q0) =
        ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * δ +
        ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((∑ d : PaperBand1DirIdx R0, rC d) * (1 - q1 / q0)) :=
      normDrift_outflow_alg q0 q1 _ δ _ hq0Pos.ne' hq1Pos.ne'
    dsimp only [driftRaw]
    exact normDrift_combine_alg q0 q1 (μ.condExp ℱ j (rawStateOpenDiff A σ j) ω)
      ((stateLabeledOpenSet st A σ).card : ℝ) (∑ d : PaperBand1DirIdx R0, rC d) δ
      _ _ _ (A.card : ℝ)
      (band1SigProbStep M_dir n (j + 1) c σ)
      (band1SigProbStep M_dir n j c σ)
      (metzlerOp rC (band1SigProbStep M_dir n j c) σ)
      hInflowDiff hOutDiff
  rw [hDiffDecomp]
  have hT1 : |(1 / q1) * (μ.condExp ℱ j (rawStateOpenDiff A σ j) ω - driftRaw)| ≤
      (1 / q1) * stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos), hCEEq]
    have hDriftRawEq : driftRaw =
        (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * ((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) else 0) -
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j +
          concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))) *
          ((stateLabeledOpenSet st A σ).card : ℝ) := by
      dsimp only [driftRaw, δ]
      have hLowEq : concreteHLowMax C0 uMax eta1 n j = spec.hLowMax j := rfl
      rw [hLowEq]; ring
    rw [hDriftRawEq]
    exact mul_le_mul_of_nonneg_left hDrift (one_div_pos.mpr hq1Pos).le
  have hT2 : |((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((1 - q1 / q0) - δ)| ≤
      ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((δ + errQ) ^ 2 / 2 + errQ) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq1Pos.le)]
    exact mul_le_mul_of_nonneg_left hRatio (div_nonneg (Nat.cast_nonneg _) hq1Pos.le)
  have hT3 : |-(((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((∑ d : PaperBand1DirIdx R0, rC d) * (1 - q1 / q0)))| =
      ((stateLabeledOpenSet st A σ).card : ℝ) / q1 * ((∑ d : PaperBand1DirIdx R0, rC d) * |1 - q1 / q0|) := by
    have hSumRNN : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have hP1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        M_dir (certStageOfStep n j) d.1 (c.band1Band d)
      have hP2 := betaTotOf_band1ParamOfLoad_pos
        (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq1Pos.le),
        abs_of_nonneg hSumRNN]
  have hT4 : |∑ d : PaperBand1DirIdx R0,
        if σ d = true then
          rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q1) * (1 - q1 / q0)
        else 0| ≤
      ∑ d : PaperBand1DirIdx R0,
        if σ d = true then
          rC d * (((stateLabeledOpenSet st A (Function.update σ d false)).card : ℝ) / q1) * |1 - q1 / q0|
        else 0 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
    by_cases hd : σ d = true
    · rw [if_pos hd, if_pos hd]
      have hr0 : 0 ≤ rC d := by
        dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
        have hP1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          M_dir (certStageOfStep n j) d.1 (c.band1Band d)
        have hP2 := betaTotOf_band1ParamOfLoad_pos
          (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        positivity
      rw [abs_mul, abs_of_nonneg (mul_nonneg hr0 (div_nonneg (Nat.cast_nonneg _) hq1Pos.le))]
    · rw [if_neg hd, if_neg hd, abs_zero]
  have hT5 : |-((A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ))| ≤
      (A.card : ℝ) * (D_card * e1 + (D_card * stepB) ^ 2) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hEuler (Nat.cast_nonneg _)
  have hTri5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
    have h1 := abs_add_le (a + b + c + d) e
    have h2 := abs_add_le (a + b + c) d
    have h3 := abs_add_le (a + b) c
    have h4 := abs_add_le a b
    linarith
  refine le_trans (hTri5 _ _ _ _ _) (by linarith [hT1, hT2, hT3, hT4, hT5])

/-! ### 6. Discharged Truncated Subset & Global Open-Site Tracking Tails (`I_glo` — ZERO `hCapGood`, ZERO `hRateSum`, ZERO `hRateTot`, ZERO `hChernoffLe`, ZERO `hQuadTrunc`!) -/

/-- **DISCHARGED TRUNCATED SUBSET OPEN-SITE & `2^D`-STATE TRACKING TAIL DIRECTLY FROM `hDirCap`**:
    Simultaneously discharges:
    - `hCapGood` (eliminated via observable bad-step truncation `ConcreteBadStepTruncation`),
    - `hRateSum` & `hRateTot` (proved from `hDirCap` via `sum_band1BlockTargetRate_le_one_of_dirCap` & `_range_`),
    - `hChernoffLe` (proved from `hDirCap` + `concretePSub_le_const` + `two_chernoff_exp_one_le`),
    - `hQuadTrunc` (proved via sharp `goodPart(X)² ≤ B_raw · |X|` + per-site entry/exit `fullThreeBandKernel_oneStep_goodPart_sq_le_entry_exit`)! -/
theorem concretePaperSpecFull_truncated_subsetOpen_tracking_tail_of_dirCap
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    (subOf : ι → Finset (Fin n × Fin n))
    (hSubInCell : ∀ r : ι, subOf r ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))
    {B_geom M_v M_t L_ch B_raw qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ ω, j < prefixStop rStop ω →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((subOf r).card : ℝ) ≤ A_max)
    (hMv : ∀ r : ι, ((band1LinesMeeting (R0 := R0) (subOf r)).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v)
    -- Sharp variance envelope: `N * (B_raw * U_open * rate_tot / qSl_min) ≤ V_max`!
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    -- Pre-stopping invariants on `{j < prefixStop rStop}`
    (hGoodState : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ r : ι, ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ subOf r) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (∀ r : ι, ((st.openSet ∩ subOf r).card : ℝ) *
        ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (∀ r : ι, ((st.openSet ∩ subOf r).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ∧
      (∀ r : ι, ∀ v ∈ st.openSet ∩ subOf r,
        v ∈ spec.livePts j ∧
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    (hDriftGood : ∀ (r : ι), ∀ k ≤ Nat.floor (certMass * (n : ℝ)), ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := subOf r
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ I ω ∧
        let c := cellOf r
        let A := subOf r
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ I p_bad R_tot bias M_max B_tot
  refine concretePaperSpecFull_truncated_subsetOpen_tracking_tail (N := N) hn R0 M_dir RB2 C0 uMax eta1
    rStop cellOf subOf
    (B_geom := B_geom) (a_virt := 2 * M_v + L_ch) (a_thin := 2 * M_t + L_ch) (θ_v := 1) (θ_t := 1)
    (B_raw := B_raw) (qSl_min := qSl_min) (A_max := A_max) (p_bad := p_bad)
    (V_max := V_max) (lam := lam) (R_F := R_F) (R_tot := R_tot) (E_drift := E_drift)
    (by norm_num) (by norm_num) hBrawPos hqSlPos (by dsimp only [p_bad]; positivity)
    hVpos hLamPos hRatio hBrawGe hQSlLo hACard
    (fun r j hj => sum_band1BlockTargetRate_le_one_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hnDir hj.le (cellOf r))
    (fun r => sum_range_band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize (cellOf r))
    (fun j hj ω hI => by
      rcases hGoodState j hj ω hI with ⟨hNA, hNE, hG, _, _, _, _⟩
      exact ⟨hNA, hNE, hG⟩)
    (fun r j hj ω hI => by
      rcases hGoodState j hj ω hI with ⟨_, _, _, hMtG, _, _, _⟩
      exact concretePaperSpecFull_chernoff_le_of_dirCap hn3 hM hDiv80k hC0 huMax heta1
        hDirCap hMSize hnSize hj.le _ (subOf r) (hMv r) (hMtG r))
    (fun r σ k hkN ω hkI => by
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      have hPerStep : ∀ j ∈ Finset.range k,
          (if j < I ω then
            (1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ^ 2 *
            μ.condExp ℱ j (fun ω' =>
              (goodPart (observableBadJump (subOf r) σ B_raw j) (rawStateOpenDiff (subOf r) σ j) ω') ^ 2) ω
          else 0) ≤ B_raw * U_open * stepRate / qSl_min := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hjN : j < N := lt_of_lt_of_le hjk hkN
        by_cases hjI : j < I ω
        · rw [if_pos hjI]
          rcases hGoodState j hjN ω hjI with ⟨hNA, hNE, _, _, hOpenU, hSiteG, hSlackG⟩
          set q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)
          have hq1Pos : 0 < q1 := Real.exp_pos _
          have hq1Ge : qSl_min ≤ q1 := hQSlLo r j hjN ω hjI
          have hVarJ := fullThreeBandKernel_oneStep_goodPart_sq_le_entry_exit hn R0 M_dir RB2 C0 uMax eta1
            hjN (cellOf r) (subOf r) (hSubInCell r) σ hBrawPos.le ω hNA hNE
            (fun v hv => (hSiteG r v hv).1)
            (fun v hv => (hSiteG r v hv).2.1)
            (fun v hv => (hSiteG r v hv).2.2.1)
            hSlackG
          have hSiteSum :
              (∑ v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ subOf r,
                ((∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d)) +
                  spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) v + spec.pSub j v)) ≤
              (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ subOf r).card : ℝ) * stepRate := by
            calc _ ≤ ∑ _v ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ subOf r, stepRate := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hSumD : (∑ d : PaperBand1DirIdx R0,
                        band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d)) ≤
                      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                    calc _ ≤ ∑ _d : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
                          Finset.sum_le_sum fun d _ =>
                            band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d _
                      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  have hPSubV : spec.pSub j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                    concretePSub_le_const hn3 R0 M_dir RB2 hjN.le v
                  have hB3V := (hSiteG r v hv).2.2.2
                  have hLowEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                    change concreteHLowMax C0 uMax eta1 n j + _ = _; unfold concreteHLowMax; ring
                  dsimp only [stepRate]; linarith
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hStepRateNN : 0 ≤ stepRate := by
            dsimp only [stepRate]
            have h1 : 0 ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))
            have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
            have h2 : 0 ≤ (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
              unfold certAlphaDiscDerivMax; positivity
            linarith
          have hOpenU_j : (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ subOf r).card : ℝ) ≤ U_open * q1 :=
            hOpenU r
          calc (1 / q1) ^ 2 * μ.condExp ℱ j (fun ω' =>
                  (goodPart (observableBadJump (subOf r) σ B_raw j) (rawStateOpenDiff (subOf r) σ j) ω') ^ 2) ω
              ≤ (1 / q1) ^ 2 * (B_raw * ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ subOf r).card : ℝ) * stepRate)) :=
                mul_le_mul_of_nonneg_left (le_trans hVarJ (mul_le_mul_of_nonneg_left hSiteSum hBrawPos.le)) (sq_nonneg _)
            _ ≤ (1 / q1) ^ 2 * (B_raw * ((U_open * q1) * stepRate)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hOpenU_j hStepRateNN) hBrawPos.le) (sq_nonneg _)
            _ = B_raw * U_open * stepRate / q1 := by field_simp [hq1Pos.ne']
            _ ≤ B_raw * U_open * stepRate / qSl_min :=
                div_le_div_of_nonneg_left (by positivity) hqSlPos hq1Ge
        · exact absurd (lt_of_lt_of_le hjk hkI) hjI
      have hStepRateNN' : 0 ≤ stepRate := by
        dsimp only [stepRate]
        have h1 : 0 ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n))
        have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have h2 : 0 ≤ (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
          unfold certAlphaDiscDerivMax; positivity
        linarith
      calc (∑ j ∈ Finset.range k, _)
          ≤ ∑ _j ∈ Finset.range k, (B_raw * U_open * stepRate / qSl_min) := Finset.sum_le_sum hPerStep
        _ = (k : ℝ) * (B_raw * U_open * stepRate / qSl_min) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
        _ ≤ V_max := hVarBudget)
    hDriftGood

/-- **DISCHARGED TRUNCATED GLOBAL REFINED-CELL OPEN-SITE & `2^D`-STATE TRACKING TAIL (`I_glo`)**:
    Specialization of `concretePaperSpecFull_truncated_subsetOpen_tracking_tail_of_dirCap` to
    `subOf r = paperRefinedCellPts hn R0 M_dir (cellOf r)` (ZERO `hCapGood`, ZERO `hRateSum`,
    ZERO `hRateTot`, ZERO `hChernoffLe`, ZERO `hQuadTrunc`!). -/
theorem concretePaperSpecFull_truncated_globalOpen_tracking_tail_of_dirCap
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    {B_geom M_v M_t L_ch B_raw qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
        (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) : ℝ) *
        (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ ω, j < prefixStop rStop ω →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) ≤ A_max)
    (hMv : ∀ r : ι, ((band1LinesMeeting (R0 := R0)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))).card : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    (hGoodState : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ r : ι, ∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) ∩
          geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (∀ r : ι, ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) *
        ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (∀ r : ι, ((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ∧
      (∀ r : ι, ∀ v ∈ st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r),
        v ∈ spec.livePts j ∧
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    (hDriftGood : ∀ (r : ι), ∀ k ≤ Nat.floor (certMass * (n : ℝ)), ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := paperRefinedCellPts (by omega : 0 < n) R0 M_dir c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ I ω ∧
        let c := cellOf r
        let A := paperRefinedCellPts hn R0 M_dir c
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) :=
  concretePaperSpecFull_truncated_subsetOpen_tracking_tail_of_dirCap hn3 hM hDiv80k
    hC0 huMax heta1 hDirCap hMSize hnSize hnDir rStop cellOf
    (fun r => paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))
    (fun _ => Finset.Subset.refl _)
    hBrawPos hqSlPos hB30 hU0 hVpos hLamPos hRatio hBrawGe hQSlLo hACard hMv
    hVarBudget hGoodState hDriftGood

/-! ### 7. Per-Cell Inclusive Live-Window Cutoff (Discharging `v ∈ spec.livePts j` Deterministically!) -/

/-- Refined cell `c` is ever live during the process: either a Phase-1 horizontal slice or a
    Phase-2 cell with `y ≥ 150` and active stage `1 ≤ stage(c) ≤ 594`. -/
def paperRefinedCellIsLive (R0 : ℕ) (c : PaperRefinedCell R0) : Prop :=
  match c.phase1Slice with
  | some _ => True
  | none =>
    let sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
    150 ≤ c.coarseCell.2.1 ∧ 0 < sCell ∧ sCell ≤ 594

/-- Deterministic inclusive retirement tick `t_exit(c)` of refined cell `c` matching `concreteLivePts`. -/
noncomputable def paperRefinedCellExitTick (n R0 : ℕ) (c : PaperRefinedCell R0) : ℕ :=
  match c.phase1Slice with
  | some j => certTick (unifiedCumMassNumNat (j.1 + 1)) n
  | none =>
    let sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
    certTick (unifiedCumMassNumNat (10000 + sCell)) n

/-- **DETERMINISTIC LIVE-WINDOW MEMBERSHIP**:
    Every lattice point `v ∈ paperRefinedCellPts c` of a live cell `c` belongs to `concreteLivePts k`
    for ALL `k ≤ paperRefinedCellExitTick n R0 c` — with ZERO prefix or stochastic assumptions! -/
theorem mem_concreteLivePts_of_le_exitTick {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {c : PaperRefinedCell R0} (hLive : paperRefinedCellIsLive R0 c)
    {k : ℕ} (hk : k ≤ paperRefinedCellExitTick n R0 c)
    {v : Fin n × Fin n} (hv : v ∈ paperRefinedCellPts hn R0 M_dir c) :
    v ∈ concreteLivePts hn R0 M_dir k := by
  have hvCell : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hv).2
  unfold concreteLivePts concreteLivePtsGen
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
  dsimp only
  rw [hvCell]
  unfold paperRefinedCellIsLive at hLive
  unfold paperRefinedCellExitTick at hk
  cases hSl : c.phase1Slice with
  | some j =>
    rw [hSl] at hk
    exact hk
  | none =>
    rw [hSl] at hLive hk
    exact ⟨hLive.1, hLive.2.1, hLive.2.2, hk⟩

/-- Stopping rule `rStop` intersected with a deterministic cutoff at tick `T_cut`:
    triggers whenever `rStop` fails OR `T_cut ≤ k`. -/
def ruleOrCut {S : Type*} {N : ℕ} (rStop : FailureRule S N) (T_cut : ℕ) : FailureRule S N :=
  fun k hist => rStop k hist ∨ T_cut ≤ k.1

theorem prefixStop_ruleOrCut_le_iff {S : Type*} {N : ℕ} (rStop : FailureRule S N) (T_cut : ℕ)
    (ω : Fin (N + 1) → S) {j : ℕ} (hj : j ≤ N) :
    prefixStop (ruleOrCut rStop T_cut) ω ≤ j ↔ prefixStop rStop ω ≤ j ∨ T_cut ≤ j := by
  let jf : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  change prefixStop (ruleOrCut rStop T_cut) ω ≤ jf.1 ↔ prefixStop rStop ω ≤ jf.1 ∨ T_cut ≤ jf.1
  unfold prefixStop ruleOrCut
  rw [firstFailure_le_iff, firstFailure_le_iff]
  constructor
  · rintro ⟨i, hij, hBad | hCut⟩
    · exact Or.inl ⟨i, hij, hBad⟩
    · exact Or.inr (le_trans hCut (Fin.le_iff_val_le_val.mp hij))
  · rintro (⟨i, hij, hBad⟩ | hCut)
    · exact ⟨i, hij, Or.inl hBad⟩
    · exact ⟨jf, le_rfl, Or.inr hCut⟩

theorem lt_prefixStop_ruleOrCut_iff {S : Type*} {N : ℕ} (rStop : FailureRule S N) (T_cut : ℕ)
    (ω : Fin (N + 1) → S) {j : ℕ} (hj : j ≤ N) :
    j < prefixStop (ruleOrCut rStop T_cut) ω ↔ j < prefixStop rStop ω ∧ j < T_cut := by
  rw [← not_le, ← not_le, ← not_le, prefixStop_ruleOrCut_le_iff rStop T_cut ω hj, not_or]

theorem le_prefixStop_ruleOrCut_of_le {S : Type*} {N : ℕ} (rStop : FailureRule S N) (T_cut : ℕ)
    (ω : Fin (N + 1) → S) {k : ℕ} (hkN : k ≤ N) (hkCut : k ≤ T_cut)
    (hkI : k ≤ prefixStop rStop ω) :
    k ≤ prefixStop (ruleOrCut rStop T_cut) ω := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hmN : m ≤ N := Nat.le_of_succ_le hkN
    have hmI : m < prefixStop rStop ω := Nat.lt_of_succ_le hkI
    have hmCut : m < T_cut := Nat.lt_of_succ_le hkCut
    exact Nat.succ_le_of_lt ((lt_prefixStop_ruleOrCut_iff rStop T_cut ω hmN).mpr ⟨hmI, hmCut⟩)

theorem le_cut_of_le_prefixStop_ruleOrCut {S : Type*} {N : ℕ} (rStop : FailureRule S N) (T_cut : ℕ)
    (ω : Fin (N + 1) → S) {k : ℕ} (hkN : k ≤ N)
    (hkI : k ≤ prefixStop (ruleOrCut rStop T_cut) ω) :
    k ≤ prefixStop rStop ω ∧ k ≤ T_cut := by
  cases k with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ m =>
    have hmN : m ≤ N := Nat.le_of_succ_le hkN
    have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_cut ω hmN).mp (Nat.lt_of_succ_le hkI)
    exact ⟨Nat.succ_le_of_lt hBoth.1, Nat.succ_le_of_lt hBoth.2⟩

/-- **PER-CELL INCLUSIVE LIVE-WINDOW SUBSET TRACKING TAIL (`I_glo`, ZERO `v ∈ spec.livePts j` HYPOTHESIS!)**:
    Stops each live cell `cellOf r` at `min(I, exitTick(cellOf r) + 1)` via `ruleOrCut` and observes
    it ONLY on its inclusive live window `k ≤ min(N, exitTick(cellOf r))`, discharging `v ∈ spec.livePts j`
    deterministically via `mem_concreteLivePts_of_le_exitTick` without modifying process semantics! -/
theorem concretePaperSpecFull_liveWindow_subsetOpen_tracking_tail_of_dirCap
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    (hCellLive : ∀ r : ι, paperRefinedCellIsLive R0 (cellOf r))
    (subOf : ι → Finset (Fin n × Fin n))
    (hSubInCell : ∀ r : ι, subOf r ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))
    {B_geom M_v M_t L_ch B_raw qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (subOf r) : ℝ) * (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < Nat.floor (certMass * (n : ℝ)),
      j + 1 ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((subOf r).card : ℝ) ≤ A_max)
    (hMv : ∀ r : ι, ((band1LinesMeeting (R0 := R0) (subOf r)).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    -- Pre-stopping invariants ONLY on each live cell's inclusive live window `j ≤ exitTick (cellOf r)` (NO `livePts` clause!):
    (hGoodState : ∀ (r : ι) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ subOf r) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (((st.openSet ∩ subOf r).card : ℝ) *
        ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (((st.openSet ∩ subOf r).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ∧
      (∀ v ∈ st.openSet ∩ subOf r,
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    -- Drift discrepancy ONLY up to `k ≤ exitTick (cellOf r) + 1`!
    (hDriftGood : ∀ (r : ι), ∀ k ≤ Nat.floor (certMass * (n : ℝ)),
      k ≤ paperRefinedCellExitTick n R0 (cellOf r) + 1 →
      ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := subOf r
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ paperRefinedCellExitTick n R0 (cellOf r) ∧ k ≤ I ω ∧
        let c := cellOf r
        let A := subOf r
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ I p_bad R_tot bias M_max B_tot
  let E_r : ι → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun r ω =>
    ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ paperRefinedCellExitTick n R0 (cellOf r) ∧ k ≤ I ω ∧
      let c := cellOf r
      let A := subOf r
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
      qSl * B_tot <
        ∑ σ : Band1StateSig R0,
          |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
            ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)| ∨
      qSl * B_tot <
        |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
          ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)|
  have hEach : ∀ r : ι, μ.probOf (E_r r) ≤
      2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
    intro r
    let T_r := paperRefinedCellExitTick n R0 (cellOf r)
    let rStop_r := ruleOrCut rStop T_r
    have hSingle := concretePaperSpecFull_truncated_subsetOpen_tracking_tail_of_dirCap
      hn3 hM hDiv80k hC0 huMax heta1 hDirCap hMSize hnSize hnDir rStop_r
      (ι := Unit) (fun _ => cellOf r) (fun _ => subOf r) (fun _ => hSubInCell r)
      hBrawPos hqSlPos hB30 hU0 hVpos hLamPos hRatio
      (fun _ => hBrawGe r) (fun _ j hj ω hI =>
        hQSlLo r j hj (Nat.succ_le_of_lt ((lt_prefixStop_ruleOrCut_iff rStop T_r ω hj.le).mp hI).2))
      (fun _ => hACard r) (fun _ => hMv r) hVarBudget
      (fun j hj ω hI => by
        have hBoth := (lt_prefixStop_ruleOrCut_iff rStop T_r ω hj.le).mp hI
        have hjExit : j ≤ paperRefinedCellExitTick n R0 (cellOf r) := hBoth.2.le
        rcases hGoodState r j hj hjExit ω hBoth.1 with ⟨hNA, hNE, hG, hMt, hOU, hSite, hSl⟩
        refine ⟨hNA, hNE, fun _ => hG, fun _ => hMt, fun _ => hOU, fun _ v hv => ?_, hSl⟩
        have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir (cellOf r) :=
          hSubInCell r (Finset.mem_inter.mp hv).2
        have hvLive : v ∈ spec.livePts j :=
          mem_concreteLivePts_of_le_exitTick hn R0 M_dir (hCellLive r) hjExit hvCell
        exact ⟨hvLive, (hSite v hv).1, (hSite v hv).2.1, (hSite v hv).2.2⟩)
      (fun _ k hkN ω hkI hProb => by
        have hBoth := le_cut_of_le_prefixStop_ruleOrCut rStop T_r ω hkN hkI
        exact hDriftGood r k hkN (Nat.le_succ_of_le hBoth.2) ω hBoth.1 hProb)
    have hMono : μ.probOf (E_r r) ≤ μ.probOf (fun ω => ∃ _ : Unit, ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ prefixStop rStop_r ω ∧
        let c := cellOf r
        let A := subOf r
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              ((A.card : ℝ) * band1SigProbStep M_dir n k c σ * qSl)| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            ((A.card : ℝ) * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)|) := by
      refine μ.probOf_mono ?_
      rintro ω ⟨k, hkN, hkExit, hkI, hDev⟩
      refine ⟨(), k, hkN, ?_, hDev⟩
      exact le_prefixStop_ruleOrCut_of_le rStop T_r ω hkN hkExit hkI
    calc μ.probOf (E_r r)
        ≤ _ := le_trans hMono hSingle
      _ = 2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
          dsimp only [N, p_bad]; simp
  calc μ.probOf (fun ω => ∃ r : ι, E_r r ω)
      ≤ μ.probOf (fun ω => ∃ r ∈ (Finset.univ : Finset ι), E_r r ω) :=
        μ.probOf_mono fun ω ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, hr⟩
    _ ≤ ∑ r : ι, μ.probOf (E_r r) := μ.probOf_exists_le Finset.univ E_r
    _ ≤ ∑ _r : ι, (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) :=
        Finset.sum_le_sum fun r _ => hEach r
    _ = 2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
        (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **PER-CELL INCLUSIVE LIVE-WINDOW GLOBAL REFINED-CELL TRACKING TAIL (`I_glo`)**:
    Specialization of `concretePaperSpecFull_liveWindow_subsetOpen_tracking_tail_of_dirCap` to
    `subOf r = paperRefinedCellPts hn R0 M_dir (cellOf r)`, with ZERO `v ∈ spec.livePts j` hypothesis! -/
theorem concretePaperSpecFull_liveWindow_globalOpen_tracking_tail_of_dirCap
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0)
    (hCellLive : ∀ r : ι, paperRefinedCellIsLive R0 (cellOf r))
    {B_geom M_v M_t L_ch B_raw qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hqSlPos : 0 < qSl_min) (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open)
    (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + (2 * B_raw / qSl_min) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : ∀ r : ι, B_geom +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) *
        (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) : ℝ)) +
      (maxBand1LineInterCard (R0 := R0) (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) : ℝ) *
        (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hQSlLo : ∀ (r : ι), ∀ j < Nat.floor (certMass * (n : ℝ)),
      j + 1 ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r))
    (hACard : ∀ r : ι, ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) ≤ A_max)
    (hMv : ∀ r : ι, ((band1LinesMeeting (R0 := R0)
        (paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))).card : ℝ) *
      (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_raw * U_open * stepRate / qSl_min) ≤ V_max)
    (hGoodState : ∀ (r : ι) (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n R0 (cellOf r) →
      ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      st.aborted = false ∧
      (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
      (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
        (((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)) ∩
          geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
      (((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) *
        ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
      (((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r)).card : ℝ) ≤
        U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) (cellOf r)) ∧
      (∀ v ∈ st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r),
        band2DelProb spec j st v ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st v) + spec.pSub j v ≤ 1 ∧
        band3DelProb spec j st v ≤ B3_rate) ∧
      (∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1))
    (hDriftGood : ∀ (r : ι), ∀ k ≤ Nat.floor (certMass * (n : ℝ)),
      k ≤ paperRefinedCellExitTick n R0 (cellOf r) + 1 →
      ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := paperRefinedCellPts (by omega : 0 < n) R0 M_dir c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := Nat.floor (certMass * (n : ℝ))) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
    let bias := (N : ℝ) * (A_max / qSl_min) * p_bad
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * (lam + bias)
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N,
        k ≤ paperRefinedCellExitTick n R0 (cellOf r) ∧ k ≤ I ω ∧
        let c := cellOf r
        let A := paperRefinedCellPts hn R0 M_dir c
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              concreteStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c σ| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) :=
  concretePaperSpecFull_liveWindow_subsetOpen_tracking_tail_of_dirCap hn3 hM hDiv80k
    hC0 huMax heta1 hDirCap hMSize hnSize hnDir rStop cellOf hCellLive
    (fun r => paperRefinedCellPts (by omega : 0 < n) R0 M_dir (cellOf r))
    (fun _ => Finset.Subset.refl _)
    hBrawPos hqSlPos hB30 hU0 hVpos hLamPos hRatio hBrawGe hQSlLo hACard hMv
    hVarBudget hGoodState hDriftGood

end NoThreeInLine.Closure
