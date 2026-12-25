import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.Band3DiscreteEnergy
import NoThreeInLine.Continuum.Phase1Analytic
import NoThreeInLine.Continuum.CanonicalPhase2Grid
import NoThreeInLine.Closure.ConcreteGloAsymptoticInst

/-!
# Corollary 4.3: Sharp Live-Window Open-Site Exponent `q̂_sl(t_k, C) ≥ n^{-(1 - 0.96 ε₀)}`

Proves **Corollary 4.3** (`exists_params_sharp_qSl_lower`) directly on the actual concrete process
(`concretePaperSpecFull` / `concreteQSlHatGen`) from:
1. `NoThreeInLine.Analytic.band3OrderedPairs_normalized_approx` (uniform `286 / ln n` Band-3
   pair comparison on arbitrary measurable convex cells in `[0, 1)²`),
2. `NoThreeInLine.Analytic.pH_rect_L1_modulus` & `pV_rect_L1_modulus` (`M_dir`-independent
   `10 √δ` angular `L¹` continuity on axis-aligned rectangles),
3. `Phase1Analytic.phase1_M400_complete` (all `10,000` Phase-1 thin slices `< 1 - certEps0`),
4. The all-594-stage Phase-2 continuum subcriticality certificate `hPhase2Cert` on
   `CanonicalPhase2Grid.stageGrid s` (`alphaRho (rhoTildeStageActual s) < 1 - certEps0`),
5. Exact schedule clock snapping (`certTick_eq_ceil`, `certStageOfStep_duration_error`,
   `concrete_step_density_clock_error`) and `M_dir`-independent fixed-macro amalgamation.

**ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`!**
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical MeasureTheory intervalIntegral
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Analytic

/-! ### 1. Power-Cutoff Pair Comparison & Weighted Discrete-to-Continuum Transfer -/

/-- Exact convexity of `paperRefinedPoly R0 M_dir c` (ported from verified `ActualPolygonBridgeProbe`). -/
theorem paperRefinedPoly_convex (R0 M_dir : ℕ) (c : PaperRefinedCell R0) :
    Convex ℝ (paperRefinedPoly R0 M_dir c) := by
  have hEq : paperRefinedPoly R0 M_dir c =
      ({ p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 } ∩
       { p : ℝ × ℝ | (c.coarseCell.1.1 : ℝ) ≤ 400 * p.1 ∧ 400 * p.1 < (c.coarseCell.1.1 : ℝ) + 1 } ∩
       { p : ℝ × ℝ | (c.coarseCell.2.1 : ℝ) ≤ 400 * p.2 ∧ 400 * p.2 < (c.coarseCell.2.1 : ℝ) + 1 } ∩
       (match c.phase1Slice with
        | some j => { p : ℝ × ℝ | p.2 < 3 / 8 ∧ (j.1 : ℝ) ≤ 80000 * p.2 / 3 ∧ 80000 * p.2 / 3 < (j.1 : ℝ) + 1 }
        | none => { p : ℝ × ℝ | 3 / 8 ≤ p.2 }) ∩
       ⋂ d : PaperBand1DirIdx R0,
         { p : ℝ × ℝ | (c.band1Band d : ℝ) ≤ (M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2 ∧
                       (M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2 < (c.band1Band d : ℝ) + 1 }) := by
    ext p
    simp only [paperRefinedPoly, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx0, hx1, hy0, hy1, hCell⟩
      have hCoarse := congrArg PaperRefinedCell.coarseCell hCell
      have hSlice := congrArg PaperRefinedCell.phase1Slice hCell
      have hBand := congrArg PaperRefinedCell.band1Band hCell
      unfold paperRefinedCellOfReal at hCoarse hSlice hBand
      dsimp only at hCoarse hSlice hBand
      simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte] at hCoarse
      have hxI := (Nat.floor_eq_iff (by linarith)).mp (congrArg (fun q : M400Cell => q.1.1) hCoarse)
      have hyI := (Nat.floor_eq_iff (by linarith)).mp (congrArg (fun q : M400Cell => q.2.1) hCoarse)
      refine ⟨⟨⟨⟨⟨hx0, hx1, hy0, hy1⟩, hxI⟩, hyI⟩, ?_⟩, ?_⟩
      · cases hS : c.phase1Slice with
        | none =>
          rw [hS] at hSlice
          unfold phase1HorizSliceReal at hSlice
          simp only [Set.mem_setOf_eq]
          by_contra hLt; push Not at hLt
          simp only [hy0, hLt, and_self, ↓reduceDIte] at hSlice
          simp at hSlice
        | some j =>
          rw [hS] at hSlice
          unfold phase1HorizSliceReal at hSlice
          simp only [Set.mem_setOf_eq]
          by_cases hy38 : p.2 < 3 / 8
          · simp only [hy0, hy38, and_self, ↓reduceDIte, Option.some.injEq] at hSlice
            exact ⟨hy38, (Nat.floor_eq_iff (by linarith)).mp (congrArg Fin.val hSlice)⟩
          · simp only [hy0, hy38, and_false, ↓reduceDIte] at hSlice
            simp at hSlice
      · intro d
        exact Int.floor_eq_iff.mp (congrFun hBand d)
    · rintro ⟨⟨⟨⟨⟨hx0, hx1, hy0, hy1⟩, hxI⟩, hyI⟩, hSl⟩, hBd⟩
      refine ⟨hx0, hx1, hy0, hy1, ?_⟩
      cases c with
      | mk cc sl bd =>
        unfold paperRefinedCellOfReal
        dsimp only at hxI hyI hSl hBd ⊢
        congr 1
        · ext
          · simp only [hx0, hx1, and_self, ↓reduceDIte]
            exact (Nat.floor_eq_iff (by linarith)).mpr hxI
          · simp only [hy0, hy1, and_self, ↓reduceDIte]
            exact (Nat.floor_eq_iff (by linarith)).mpr hyI
        · unfold phase1HorizSliceReal
          cases sl with
          | none =>
            simp only [Set.mem_setOf_eq] at hSl
            have hNot : ¬ (0 ≤ p.2 ∧ p.2 < 3 / 8) := fun h => by linarith [h.2, hSl]
            simp only [hNot, ↓reduceDIte]
          | some j =>
            simp only [Set.mem_setOf_eq] at hSl
            rcases hSl with ⟨hy38, hjI⟩
            simp only [hy0, hy38, and_self, ↓reduceDIte, Option.some.injEq]
            ext; exact (Nat.floor_eq_iff (by linarith)).mpr hjI
        · ext d; exact Int.floor_eq_iff.mpr (hBd d)
  rw [hEq]
  have hBaseEq : { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 } =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    ext p; change (0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1) ↔ ((0 ≤ p.1 ∧ p.1 < 1) ∧ (0 ≤ p.2 ∧ p.2 < 1)); tauto
  have hBase : Convex ℝ { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 } :=
    hBaseEq ▸ (convex_Ico (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Ico (0 : ℝ) 1)
  have hLX : IsLinearMap ℝ (fun p : ℝ × ℝ => 400 * p.1) := by
    constructor <;> intros <;> simp [smul_eq_mul] <;> ring
  have hLY : IsLinearMap ℝ (fun p : ℝ × ℝ => 400 * p.2) := by
    constructor <;> intros <;> simp [smul_eq_mul] <;> ring
  have hX : Convex ℝ { p : ℝ × ℝ | (c.coarseCell.1.1 : ℝ) ≤ 400 * p.1 ∧
      400 * p.1 < (c.coarseCell.1.1 : ℝ) + 1 } := (convex_Ico _ _).is_linear_preimage hLX
  have hY : Convex ℝ { p : ℝ × ℝ | (c.coarseCell.2.1 : ℝ) ≤ 400 * p.2 ∧
      400 * p.2 < (c.coarseCell.2.1 : ℝ) + 1 } := (convex_Ico _ _).is_linear_preimage hLY
  apply Convex.inter
  · apply Convex.inter ((hBase.inter hX).inter hY)
    have hLP : IsLinearMap ℝ (fun p : ℝ × ℝ => 80000 * p.2 / 3) := by
      constructor <;> intros <;> simp [smul_eq_mul] <;> ring
    let Y := LinearMap.snd ℝ ℝ ℝ
    cases c.phase1Slice with
    | none => exact (convex_Ici (3 / 8 : ℝ)).linear_preimage Y
    | some j =>
      exact ((convex_Iio (3 / 8 : ℝ)).linear_preimage Y).inter ((convex_Ico _ _).is_linear_preimage hLP)
  · apply convex_iInter
    intro d
    have hL : IsLinearMap ℝ (fun p : ℝ × ℝ => (M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2) := by
      unfold paperBand1InterceptReal
      split_ifs <;> constructor <;> intros <;> simp [smul_eq_mul] <;> ring
    exact (convex_Ico _ _).is_linear_preimage hL

/-- Power-cutoff rounding error `|(ln n - ln ⌊n^η⌋)/ln n - (1 - η)| ≤ ln 2 / ln n`. -/
theorem floor_power_log_fraction_error {n : ℕ} (hn : 1 < n) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    let R := Nat.floor ((n : ℝ) ^ η)
    1 ≤ R ∧ R ≤ n ∧
      |(Real.log (n : ℝ) - Real.log (R : ℝ)) / Real.log (n : ℝ) - (1 - η)| ≤
        Real.log 2 / Real.log (n : ℝ) := by
  intro R
  let x := (n : ℝ) ^ η
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := (by norm_num : (0 : ℝ) < 1).trans hnR
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hx1 : 1 ≤ x := Real.one_le_rpow hnR.le hη₀
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans_le hx1
  have hxN : x ≤ (n : ℝ) := by
    dsimp only [x]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR.le hη₁
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hx1)
  have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < (R : ℝ) := (by norm_num : (0 : ℝ) < 1).trans_le hR1R
  have hRle : (R : ℝ) ≤ x := Nat.floor_le hx0.le
  have hRN : R ≤ n := by exact_mod_cast hRle.trans hxN
  have hTwo : x ≤ 2 * (R : ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (R : ℝ) + 1 at h
    linarith
  have hxlog : Real.log x = η * Real.log (n : ℝ) := Real.log_rpow hn0 _
  have hLogLow : 0 ≤ Real.log x - Real.log (R : ℝ) := sub_nonneg.mpr (Real.log_le_log hR0 hRle)
  have hLogHigh : Real.log x - Real.log (R : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_log hx0 hTwo
    rw [Real.log_mul (by norm_num) hR0.ne'] at h
    linarith
  refine ⟨hR1, hRN, ?_⟩
  have hEq : (Real.log (n : ℝ) - Real.log (R : ℝ)) / Real.log (n : ℝ) - (1 - η) =
      (Real.log x - Real.log (R : ℝ)) / Real.log (n : ℝ) := by
    rw [hxlog]; field_simp [hlogn.ne']; ring
  rw [hEq, abs_of_nonneg (div_nonneg hLogLow hlogn.le)]
  exact div_le_div_of_nonneg_right hLogHigh hlogn.le

/-- Exact two-sector continuum Band-3 pair kernel `K(C, D; x, y)`. -/
noncomputable def band3ContinuumPairKernel (C D : Set (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  (3 / Real.pi ^ 2) *
    ∫ s in (-1 : ℝ)..1,
      (NoThreeInLine.pH (C.indicator fun _ => 1) x y s * NoThreeInLine.pH (D.indicator fun _ => 1) x y s +
       NoThreeInLine.pV (C.indicator fun _ => 1) x y s * NoThreeInLine.pV (D.indicator fun _ => 1) x y s)

lemma paperRefinedCellPts_eq_latticeCellPts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (c : PaperRefinedCell R0) :
    paperRefinedCellPts hn R0 M_dir c = latticeCellPts n (paperRefinedPoly R0 M_dir c) := by
  ext w
  simp only [paperRefinedCellPts, latticeCellPts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx0 : 0 ≤ (w.1.1 : ℝ) / (n : ℝ) := by positivity
  have hy0 : 0 ≤ (w.2.1 : ℝ) / (n : ℝ) := by positivity
  have hx1 : (w.1.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnR).mpr (Nat.cast_lt.mpr w.1.2)
  have hy1 : (w.2.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnR).mpr (Nat.cast_lt.mpr w.2.2)
  simp [paperRefinedPoly, paperRefinedCellOfReal_eq_ofPt hn R0 M_dir w, hx0, hx1, hy0, hy1]

lemma band3CollinearPairs_eq_band3OrderedPairs {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n)
    (S₁ S₂ : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v S₁ S₂ = band3OrderedPairs RB2 v S₁ S₂ := rfl

lemma band3ContinuumPairKernel_abs_le (C D : Set (ℝ × ℝ))
    (hC : Convex ℝ C) (hD : Convex ℝ D) (hmC : MeasurableSet C) (hmD : MeasurableSet D)
    (hbC : ∀ z ∈ C, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (hbD : ∀ z ∈ D, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y : ℝ) :
    |band3ContinuumPairKernel C D x y| ≤ 4 := by
  have hH := sector_indicator_product_bv false C D hC hD hmC hmD hbC hbD x y (Set.Icc (-1 : ℝ) 1)
  have hV := sector_indicator_product_bv true C D hC hD hmC hmD hbC hbD x y (Set.Icc (-1 : ℝ) 1)
  simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
  have hInt : IntervalIntegrable (fun s =>
      NoThreeInLine.pH (C.indicator fun _ => 1) x y s * NoThreeInLine.pH (D.indicator fun _ => 1) x y s +
      NoThreeInLine.pV (C.indicator fun _ => 1) x y s * NoThreeInLine.pV (D.indicator fun _ => 1) x y s)
      volume (-1) 1 := (hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)
  have hPt : ∀ s, |NoThreeInLine.pH (C.indicator fun _ => 1) x y s * NoThreeInLine.pH (D.indicator fun _ => 1) x y s +
      NoThreeInLine.pV (C.indicator fun _ => 1) x y s * NoThreeInLine.pV (D.indicator fun _ => 1) x y s| ≤ 2 := fun s =>
    (abs_add_le _ _).trans (by linarith [hH.2.1 s, hV.2.1 s])
  have hI : |∫ s in (-1 : ℝ)..1,
      (NoThreeInLine.pH (C.indicator fun _ => 1) x y s * NoThreeInLine.pH (D.indicator fun _ => 1) x y s +
       NoThreeInLine.pV (C.indicator fun _ => 1) x y s * NoThreeInLine.pV (D.indicator fun _ => 1) x y s)| ≤ 4 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc _ ≤ ∫ _s in (-1 : ℝ)..1, (2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) hInt.abs intervalIntegrable_const fun s _ => hPt s
      _ = 4 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hPiLe : 3 / Real.pi ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    (by nlinarith [Real.pi_gt_three, Real.pi_pos])
  unfold band3ContinuumPairKernel
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2)]
  calc (3 / Real.pi ^ 2) * |∫ s in (-1 : ℝ)..1, _|
      ≤ 1 * 4 := mul_le_mul hPiLe hI (abs_nonneg _) zero_le_one
    _ = 4 := one_mul 4

/-- Uniform `290 / log n` power-cutoff Band-3 pair comparison on actual refined polygons. -/
theorem actual_band3_refined_pair_comparison_power_cutoff {n : ℕ} (hn : 1 < n) (R0 M_dir : ℕ)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (v : Fin n × Fin n) (c₁ c₂ : PaperRefinedCell R0) :
    let hn0 : 0 < n := by omega
    let R := Nat.floor ((n : ℝ) ^ η)
    |(band3CollinearPairs R v (paperRefinedCellPts hn0 R0 M_dir c₁)
        (paperRefinedCellPts hn0 R0 M_dir c₂) : ℝ) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) -
      (1 - η) * band3ContinuumPairKernel (paperRefinedPoly R0 M_dir c₁) (paperRefinedPoly R0 M_dir c₂)
        ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))| ≤
      290 / Real.log (n : ℝ) := by
  intro hn0 R
  obtain ⟨hR1, hRn, hFloor⟩ := floor_power_log_fraction_error hn hη₀ hη₁
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hCl (c : PaperRefinedCell R0) (z : ℝ × ℝ) (hz : z ∈ paperRefinedPoly R0 M_dir c) :
      0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := paperRefinedPoly_subset_unitSquare R0 M_dir c hz
    exact ⟨h1, h2.le, h3, h4.le⟩
  have hBase := band3OrderedPairs_normalized_approx hR1 hRn hn v
    (paperRefinedPoly R0 M_dir c₁) (paperRefinedPoly R0 M_dir c₂)
    (paperRefinedPoly_convex R0 M_dir c₁) (paperRefinedPoly_convex R0 M_dir c₂)
    (paperRefinedPoly_measurableSet R0 M_dir c₁) (paperRefinedPoly_measurableSet R0 M_dir c₂)
    (paperRefinedPoly_subset_unitSquare R0 M_dir c₁) (paperRefinedPoly_subset_unitSquare R0 M_dir c₂)
  rw [← paperRefinedCellPts_eq_latticeCellPts hn0, ← paperRefinedCellPts_eq_latticeCellPts hn0,
      ← band3CollinearPairs_eq_band3OrderedPairs] at hBase
  set K := band3ContinuumPairKernel (paperRefinedPoly R0 M_dir c₁) (paperRefinedPoly R0 M_dir c₂)
      ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
  set L := (Real.log (n : ℝ) - Real.log (R : ℝ)) / Real.log (n : ℝ)
  set T := (band3CollinearPairs R v (paperRefinedCellPts hn0 R0 M_dir c₁)
      (paperRefinedCellPts hn0 R0 M_dir c₂) : ℝ) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))
  have hKLe : |K| ≤ 4 := band3ContinuumPairKernel_abs_le _ _
    (paperRefinedPoly_convex R0 M_dir c₁) (paperRefinedPoly_convex R0 M_dir c₂)
    (paperRefinedPoly_measurableSet R0 M_dir c₁) (paperRefinedPoly_measurableSet R0 M_dir c₂)
    (hCl c₁) (hCl c₂) _ _
  have hLog2Le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hFL : |L - (1 - η)| ≤ 1 / Real.log (n : ℝ) :=
    hFloor.trans (div_le_div_of_nonneg_right hLog2Le hLogPos.le)
  have hDiff : |K * (L - (1 - η))| ≤ 4 / Real.log (n : ℝ) := by
    rw [abs_mul]
    calc |K| * |L - (1 - η)| ≤ 4 * (1 / Real.log (n : ℝ)) :=
          mul_le_mul hKLe hFL (abs_nonneg _) (by norm_num)
      _ = 4 / Real.log (n : ℝ) := by ring
  change |T - (1 - η) * K| ≤ _
  have hBase' : |T - K * L| ≤ 286 / Real.log (n : ℝ) := hBase
  rw [show T - (1 - η) * K = (T - K * L) + K * (L - (1 - η)) by ring]
  refine (abs_add_le _ _).trans ?_
  have hSum : 286 / Real.log (n : ℝ) + 4 / Real.log (n : ℝ) = 290 / Real.log (n : ℝ) := by ring
  linarith

/-- Weighted discrete-to-continuum transfer for arbitrary bilinear refined-cell weights `w i j`. -/
theorem weightedBand3_refined_transfer {n : ℕ} (hn : 1 < n) (R0 M_dir : ℕ)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (v : Fin n × Fin n)
    (A : Finset (PaperRefinedCell R0)) (w : PaperRefinedCell R0 → PaperRefinedCell R0 → ℝ) :
    let hn0 : 0 < n := by omega
    let R := Nat.floor ((n : ℝ) ^ η)
    let C := paperRefinedPoly R0 M_dir
    let K := fun i j => band3ContinuumPairKernel (C i) (C j) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
    |(1 / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) * ∑ i ∈ A, ∑ j ∈ A, w i j *
        (band3CollinearPairs R v (paperRefinedCellPts hn0 R0 M_dir i) (paperRefinedCellPts hn0 R0 M_dir j) : ℝ) -
      (1 - η) * ∑ i ∈ A, ∑ j ∈ A, w i j * K i j| ≤
      (290 / Real.log (n : ℝ)) * ∑ i ∈ A, ∑ j ∈ A, |w i j| := by
  intro hn0 R C K
  let P := fun i j => (band3CollinearPairs R v (paperRefinedCellPts hn0 R0 M_dir i)
      (paperRefinedCellPts hn0 R0 M_dir j) : ℝ) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))
  have hS : (1 / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) * ∑ i ∈ A, ∑ j ∈ A, w i j *
        (band3CollinearPairs R v (paperRefinedCellPts hn0 R0 M_dir i) (paperRefinedCellPts hn0 R0 M_dir j) : ℝ) -
        (1 - η) * ∑ i ∈ A, ∑ j ∈ A, w i j * K i j =
      ∑ i ∈ A, ∑ j ∈ A, w i j * (P i j - (1 - η) * K i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [P]; ring
  rw [hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_comm (290 / Real.log (n : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (actual_band3_refined_pair_comparison_power_cutoff hn R0 M_dir hη₀ hη₁ v i j) (abs_nonneg _)

/-! ### 2. Finite Cell Densities, Continuum `alphaRho` Identities, Monotonicity & Lipschitz Stability -/

/-- Piecewise-constant density on a finite family of cells `C : ι → Set (ℝ × ℝ)`. -/
noncomputable def finiteCellDensity {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a : ι → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i ∈ A, a i * (C i).indicator (fun _ => 1) z

private lemma extendZero_finiteCellDensity {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a : ι → ℝ) (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) :
    extendZero (finiteCellDensity A C a) = finiteCellDensity A C a := by
  funext z
  by_cases hz : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1
  · simp [extendZero, hz]
  · have hm (i) : z ∉ C i := fun hi => hz (hB i z hi)
    simp [extendZero, hz, finiteCellDensity, hm]

private lemma finiteCellDensity_horizontal_chord {ι : Type*} (A : Finset ι)
    (C : ι → Set (ℝ × ℝ)) (a : ι → ℝ) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y s : ℝ) :
    pH (finiteCellDensity A C a) x y s = ∑ i ∈ A, a i * pH ((C i).indicator fun _ => 1) x y s := by
  let L : ℝ → ℝ × ℝ := fun t => (t, y + s * (t - x))
  have hL : Continuous L := by unfold L; fun_prop
  have hInt (i : ι) : IntervalIntegrable (fun t => (C i).indicator (fun _ => (1 : ℝ)) (L t)) volume 0 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hpre : MeasurableSet (L ⁻¹' C i) := (hm i).preimage hL.measurable
    have hEq : (fun t => (C i).indicator (fun _ => (1 : ℝ)) (L t)) = (L ⁻¹' C i).indicator (fun _ => 1) := by
      funext t; by_cases ht : L t ∈ C i <;> simp [Set.indicator, ht]
    rw [hEq]; exact ⟨hc.1.indicator hpre, hc.2.indicator hpre⟩
  have hExt (i : ι) : extendZero ((C i).indicator fun _ => (1 : ℝ)) = (C i).indicator (fun _ => 1) := by
    funext z; by_cases hz : z ∈ C i
    · simp [extendZero, hB i z hz]
    · simp [extendZero, hz]
  unfold pH
  simp only [extendZero_finiteCellDensity A C a hB, hExt, finiteCellDensity]
  change (∫ t in (0 : ℝ)..1, ∑ i ∈ A, a i * (C i).indicator (fun _ => (1 : ℝ)) (L t)) = _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hInt i).const_mul (a i))]
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul (a i) _

private lemma finiteCellDensity_vertical_chord {ι : Type*} (A : Finset ι)
    (C : ι → Set (ℝ × ℝ)) (a : ι → ℝ) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y s : ℝ) :
    pV (finiteCellDensity A C a) x y s = ∑ i ∈ A, a i * pV ((C i).indicator fun _ => 1) x y s := by
  let D := fun i => Prod.swap ⁻¹' C i
  have hSwap (i : ι) : (D i).indicator (fun _ => (1 : ℝ)) = fun z => (C i).indicator (fun _ => 1) z.swap := by
    funext z; by_cases hz : z.swap ∈ C i <;> simp [D, Set.indicator, hz]
  have hR : finiteCellDensity A D a = fun z => finiteCellDensity A C a z.swap := by
    funext z; simp only [finiteCellDensity, hSwap]
  have hBD (i : ι) (z : ℝ × ℝ) (hz : z ∈ D i) : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := hB i z.swap hz; exact ⟨h3, h4, h1, h2⟩
  have hA := finiteCellDensity_horizontal_chord A D a (fun i => (hm i).preimage measurable_swap) hBD y x s
  have hH : pH (finiteCellDensity A D a) y x s = pV (finiteCellDensity A C a) x y s := by
    rw [hR]; exact pH_swap (finiteCellDensity A C a) y x s
  have hI (i : ι) : pH ((D i).indicator fun _ => 1) y x s = pV ((C i).indicator fun _ => 1) x y s := by
    rw [hSwap i]; exact pH_swap ((C i).indicator fun _ => 1) y x s
  simpa only [hH, hI] using hA

private lemma finiteCellDensity_pH_integrable {ι : Type*} (A : Finset ι)
    (C : ι → Set (ℝ × ℝ)) (a : ι → ℝ) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (finiteCellDensity A C a) (t, y + s * (t - x))) volume 0 1 := by
  rw [extendZero_finiteCellDensity A C a hB]
  let L : ℝ → ℝ × ℝ := fun t => (t, y + s * (t - x))
  have hL : Continuous L := by unfold L; fun_prop
  have hEq : (fun t => finiteCellDensity A C a (L t)) =
      ∑ i ∈ A, fun t => a i * (C i).indicator (fun _ => (1 : ℝ)) (L t) := by
    funext t; simp [finiteCellDensity, Finset.sum_apply]
  change IntervalIntegrable (fun t => finiteCellDensity A C a (L t)) volume 0 1
  rw [hEq]
  refine IntervalIntegrable.sum A fun i _ => ?_
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hpre : MeasurableSet (L ⁻¹' C i) := (hm i).preimage hL.measurable
  have hInd : (fun t => a i * (C i).indicator (fun _ => (1 : ℝ)) (L t)) =
      fun t => a i * (L ⁻¹' C i).indicator (fun _ => 1) t := by
    funext t; by_cases ht : L t ∈ C i <;> simp [Set.indicator, ht]
  rw [hInd]
  have hBase : IntervalIntegrable ((L ⁻¹' C i).indicator fun _ => (1 : ℝ)) volume 0 1 :=
    ⟨hc.1.indicator hpre, hc.2.indicator hpre⟩
  exact hBase.const_mul (a i)

private lemma finiteCellDensity_pV_integrable {ι : Type*} (A : Finset ι)
    (C : ι → Set (ℝ × ℝ)) (a : ι → ℝ) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y s : ℝ) :
    IntervalIntegrable (fun t => extendZero (finiteCellDensity A C a) (x + s * (t - y), t)) volume 0 1 := by
  let D := fun i => Prod.swap ⁻¹' C i
  have hSwap (i : ι) : (D i).indicator (fun _ => (1 : ℝ)) = fun z => (C i).indicator (fun _ => 1) z.swap := by
    funext z; by_cases hz : z.swap ∈ C i <;> simp [D, Set.indicator, hz]
  have hR : finiteCellDensity A D a = fun z => finiteCellDensity A C a z.swap := by
    funext z; simp only [finiteCellDensity, hSwap]
  have hBD (i : ι) (z : ℝ × ℝ) (hz : z ∈ D i) : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := hB i z.swap hz; exact ⟨h3, h4, h1, h2⟩
  have hH := finiteCellDensity_pH_integrable A D a (fun i => (hm i).preimage measurable_swap) hBD y x s
  have hEq : (fun t => extendZero (finiteCellDensity A D a) (t, x + s * (t - y))) =
      (fun t => extendZero (finiteCellDensity A C a) (x + s * (t - y), t)) := by
    funext t
    rw [extendZero_finiteCellDensity A D a hBD, extendZero_finiteCellDensity A C a hB, hR]; rfl
  rwa [← hEq]

/-- Exact quadratic expansion of `alphaRho (finiteCellDensity A C a)` in terms of `band3ContinuumPairKernel`. -/
theorem alphaRho_finiteCellDensity {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a : ι → ℝ) (hC : ∀ i, Convex ℝ (C i)) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y : ℝ) :
    alphaRho (finiteCellDensity A C a) x y =
      ∑ i ∈ A, ∑ j ∈ A, a i * a j * band3ContinuumPairKernel (C i) (C j) x y := by
  let gH := fun i j s => pH ((C i).indicator fun _ => 1) x y s * pH ((C j).indicator fun _ => 1) x y s
  let gV := fun i j s => pV ((C i).indicator fun _ => 1) x y s * pV ((C j).indicator fun _ => 1) x y s
  let g := fun i j s => a i * a j * (gH i j s + gV i j s)
  have hgInt (i j : ι) : IntervalIntegrable (g i j) volume (-1) 1 := by
    have hH := sector_indicator_product_bv false (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    have hV := sector_indicator_product_bv true (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
    exact ((hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)).const_mul _
  have hgInner (i : ι) : IntervalIntegrable (fun s => ∑ j ∈ A, g i j s) volume (-1) 1 := by
    have hEq : (fun s => ∑ j ∈ A, g i j s) = ∑ j ∈ A, g i j := by funext s; rw [Finset.sum_apply]
    rw [hEq]; exact IntervalIntegrable.sum _ fun j _ => hgInt i j
  have hPt (s : ℝ) : pH (finiteCellDensity A C a) x y s ^ 2 + pV (finiteCellDensity A C a) x y s ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, g i j s := by
    rw [finiteCellDensity_horizontal_chord A C a hm hB, finiteCellDensity_vertical_chord A C a hm hB,
        pow_two, pow_two, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g, gH, gV]; ring
  unfold alphaRho
  simp_rw [hPt]
  rw [intervalIntegral.integral_finsetSum fun i _ => hgInner i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => hgInt i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  unfold band3ContinuumPairKernel; dsimp only [gH, gV]; ring

/-- Direct discrete-energy-to-continuum `alphaRho` transfer at `R = ⌊n^η⌋`. -/
theorem snapped_discrete_energy_continuum_transfer {n : ℕ} (hn : 1 < n) (R0 M_dir : ℕ)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (v : Fin n × Fin n) (k : ℕ) :
    let hn0 : 0 < n := by omega
    let R := Nat.floor ((n : ℝ) ^ η)
    let A := paperRefinedCellFinset R0 M_dir
    let C := paperRefinedPoly R0 M_dir
    let a := unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n k (R0 := R0)
    |discreteAlphaStepEnergy stageFn valFn massFn stageOfStep hn0 R0 M_dir R k v -
      (1 - η) * alphaRho (finiteCellDensity A C a) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))| ≤
      (290 / Real.log (n : ℝ)) * (∑ i ∈ A, a i) ^ 2 := by
  intro hn0 R A C a
  have hCl (i : PaperRefinedCell R0) (z : ℝ × ℝ) (hz : z ∈ C i) :
      0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := paperRefinedPoly_subset_unitSquare R0 M_dir i hz
    exact ⟨h1, h2.le, h3, h4.le⟩
  rw [alphaRho_finiteCellDensity A C a (paperRefinedPoly_convex R0 M_dir)
    (paperRefinedPoly_measurableSet R0 M_dir) hCl]
  have ha (i : PaperRefinedCell R0) : 0 ≤ a i :=
    unifiedStepCellDensityGen_nonneg stageFn valFn massFn stageOfStep n k i
  have hSq : (∑ i ∈ A, a i) ^ 2 = ∑ i ∈ A, ∑ j ∈ A, |a i * a j| := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (mul_nonneg (ha i) (ha j))).symm
  rw [hSq]
  exact weightedBand3_refined_transfer hn R0 M_dir hη₀ hη₁ v A (fun i j => a i * a j)

/-- Pointwise monotonicity of `alphaRho` on finite-cell densities vs any upper density `g`. -/
lemma alphaRho_finiteCell_le_of_pointwise {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a : ι → ℝ) (hC : ∀ i, Convex ℝ (C i)) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (g : ℝ × ℝ → ℝ) (x y : ℝ)
    (hFNN : ∀ z, 0 ≤ finiteCellDensity A C a z)
    (hLe : ∀ z, finiteCellDensity A C a z ≤ g z)
    (hgHInt : ∀ s, IntervalIntegrable (fun t => extendZero g (t, y + s * (t - x))) volume 0 1)
    (hgVInt : ∀ s, IntervalIntegrable (fun t => extendZero g (x + s * (t - y), t)) volume 0 1)
    (hgSInt : IntervalIntegrable (fun s => pH g x y s ^ 2 + pV g x y s ^ 2) volume (-1) 1) :
    alphaRho (finiteCellDensity A C a) x y ≤ alphaRho g x y := by
  let f := finiteCellDensity A C a
  have hfSInt : IntervalIntegrable (fun s => pH f x y s ^ 2 + pV f x y s ^ 2) volume (-1) 1 := by
    have hEq : (fun s => pH f x y s ^ 2 + pV f x y s ^ 2) =
        ∑ i ∈ A, ∑ j ∈ A, fun s => a i * a j *
          (pH ((C i).indicator fun _ => 1) x y s * pH ((C j).indicator fun _ => 1) x y s +
           pV ((C i).indicator fun _ => 1) x y s * pV ((C j).indicator fun _ => 1) x y s) := by
      funext s
      simp only [Finset.sum_apply, f, finiteCellDensity_horizontal_chord A C a hm hB,
        finiteCellDensity_vertical_chord A C a hm hB, pow_two, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    refine IntervalIntegrable.sum A fun i _ => IntervalIntegrable.sum A fun j _ => ?_
    have hH := sector_indicator_product_bv false (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    have hV := sector_indicator_product_bv true (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
    exact ((hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)).const_mul _
  have hpHLe (s : ℝ) : 0 ≤ pH f x y s ∧ pH f x y s ≤ pH g x y s := by
    refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_,
            intervalIntegral.integral_mono_on (by norm_num)
              (finiteCellDensity_pH_integrable A C a hm hB x y s) (hgHInt s) fun t _ => ?_⟩
    · unfold extendZero; split_ifs
      · exact hFNN _
      · exact le_rfl
    · unfold extendZero; split_ifs
      · exact hLe _
      · exact le_rfl
  have hpVLe (s : ℝ) : 0 ≤ pV f x y s ∧ pV f x y s ≤ pV g x y s := by
    refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_,
            intervalIntegral.integral_mono_on (by norm_num)
              (finiteCellDensity_pV_integrable A C a hm hB x y s) (hgVInt s) fun t _ => ?_⟩
    · unfold extendZero; split_ifs
      · exact hFNN _
      · exact le_rfl
    · unfold extendZero; split_ifs
      · exact hLe _
      · exact le_rfl
  unfold alphaRho
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine intervalIntegral.integral_mono_on (by norm_num) hfSInt hgSInt fun s _ => ?_
  have h1 := hpHLe s; have h2 := hpVLe s
  nlinarith

/-- Uniform `8 M D` Lipschitz stability of `alphaRho` on finite-cell densities (NO `(card A)²` loss!). -/
lemma alphaRho_finiteCell_diff_le {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a b : ι → ℝ) (hC : ∀ i, Convex ℝ (C i)) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (haBd : ∀ z, |finiteCellDensity A C a z| ≤ M)
    (hbBd : ∀ z, |finiteCellDensity A C b z| ≤ M)
    (hDiff : ∀ z, |finiteCellDensity A C a z - finiteCellDensity A C b z| ≤ D) (x y : ℝ) :
    |alphaRho (finiteCellDensity A C a) x y - alphaRho (finiteCellDensity A C b) x y| ≤ 8 * M * D := by
  let f := finiteCellDensity A C a
  let g := finiteCellDensity A C b
  have hSInt (w : ι → ℝ) :
      IntervalIntegrable (fun s => pH (finiteCellDensity A C w) x y s ^ 2 +
        pV (finiteCellDensity A C w) x y s ^ 2) volume (-1) 1 := by
    have hEq : (fun s => pH (finiteCellDensity A C w) x y s ^ 2 +
        pV (finiteCellDensity A C w) x y s ^ 2) =
        ∑ i ∈ A, ∑ j ∈ A, fun s => w i * w j *
          (pH ((C i).indicator fun _ => 1) x y s * pH ((C j).indicator fun _ => 1) x y s +
           pV ((C i).indicator fun _ => 1) x y s * pV ((C j).indicator fun _ => 1) x y s) := by
      funext s
      simp only [Finset.sum_apply, finiteCellDensity_horizontal_chord A C w hm hB,
        finiteCellDensity_vertical_chord A C w hm hB, pow_two, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    refine IntervalIntegrable.sum A fun i _ => IntervalIntegrable.sum A fun j _ => ?_
    have hH := sector_indicator_product_bv false (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    have hV := sector_indicator_product_bv true (C i) (C j) (hC i) (hC j) (hm i) (hm j) (hB i) (hB j) x y Set.univ
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
    exact ((hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)).const_mul _
  have hChordBound (w : ι → ℝ) (hw : ∀ z, |finiteCellDensity A C w z| ≤ M) (s : ℝ) :
      |pH (finiteCellDensity A C w) x y s| ≤ M ∧ |pV (finiteCellDensity A C w) x y s| ≤ M := by
    constructor
    · refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc _ ≤ ∫ _t in (0 : ℝ)..1, M :=
            intervalIntegral.integral_mono_on (by norm_num)
              (finiteCellDensity_pH_integrable A C w hm hB x y s).abs intervalIntegrable_const fun t _ => by
                rw [extendZero_finiteCellDensity A C w hB]; exact hw _
        _ = M := by simp [intervalIntegral.integral_const]
    · refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc _ ≤ ∫ _t in (0 : ℝ)..1, M :=
            intervalIntegral.integral_mono_on (by norm_num)
              (finiteCellDensity_pV_integrable A C w hm hB x y s).abs intervalIntegrable_const fun t _ => by
                rw [extendZero_finiteCellDensity A C w hB]; exact hw _
        _ = M := by simp [intervalIntegral.integral_const]
  have hChordDiff (s : ℝ) : |pH f x y s - pH g x y s| ≤ D ∧ |pV f x y s - pV g x y s| ≤ D := by
    constructor
    · unfold pH
      rw [← intervalIntegral.integral_sub (finiteCellDensity_pH_integrable A C a hm hB x y s)
            (finiteCellDensity_pH_integrable A C b hm hB x y s)]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc _ ≤ ∫ _t in (0 : ℝ)..1, D :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((finiteCellDensity_pH_integrable A C a hm hB x y s).sub
                (finiteCellDensity_pH_integrable A C b hm hB x y s)).abs intervalIntegrable_const fun t _ => by
                rw [extendZero_finiteCellDensity A C a hB, extendZero_finiteCellDensity A C b hB]; exact hDiff _
        _ = D := by simp [intervalIntegral.integral_const]
    · unfold pV
      rw [← intervalIntegral.integral_sub (finiteCellDensity_pV_integrable A C a hm hB x y s)
            (finiteCellDensity_pV_integrable A C b hm hB x y s)]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc _ ≤ ∫ _t in (0 : ℝ)..1, D :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((finiteCellDensity_pV_integrable A C a hm hB x y s).sub
                (finiteCellDensity_pV_integrable A C b hm hB x y s)).abs intervalIntegrable_const fun t _ => by
                rw [extendZero_finiteCellDensity A C a hB, extendZero_finiteCellDensity A C b hB]; exact hDiff _
        _ = D := by simp [intervalIntegral.integral_const]
  have hPt (s : ℝ) : |(pH f x y s ^ 2 + pV f x y s ^ 2) - (pH g x y s ^ 2 + pV g x y s ^ 2)| ≤ 4 * M * D := by
    have ha1 := hChordBound a haBd s; have hb1 := hChordBound b hbBd s; have hd := hChordDiff s
    rw [show (pH f x y s ^ 2 + pV f x y s ^ 2) - (pH g x y s ^ 2 + pV g x y s ^ 2) =
      (pH f x y s + pH g x y s) * (pH f x y s - pH g x y s) +
      (pV f x y s + pV g x y s) * (pV f x y s - pV g x y s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hH1 : |pH f x y s + pH g x y s| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [ha1.1, hb1.1])
    have hV1 : |pV f x y s + pV g x y s| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [ha1.2, hb1.2])
    nlinarith [mul_le_mul hH1 hd.1 (abs_nonneg _) (by positivity : 0 ≤ 2 * M),
               mul_le_mul hV1 hd.2 (abs_nonneg _) (by positivity : 0 ≤ 2 * M)]
  unfold alphaRho
  rw [← mul_sub, ← intervalIntegral.integral_sub (hSInt a) (hSInt b), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2)]
  have hPiLe : 3 / Real.pi ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    (by nlinarith [Real.pi_gt_three, Real.pi_pos])
  have hIntLe : |∫ s in (-1 : ℝ)..1,
      ((pH f x y s ^ 2 + pV f x y s ^ 2) - (pH g x y s ^ 2 + pV g x y s ^ 2))| ≤ 8 * M * D := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc _ ≤ ∫ _s in (-1 : ℝ)..1, (4 * M * D) :=
          intervalIntegral.integral_mono_on (by norm_num) ((hSInt a).sub (hSInt b)).abs
            intervalIntegrable_const fun s _ => hPt s
      _ = 8 * M * D := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (3 / Real.pi ^ 2) * |∫ s in (-1 : ℝ)..1, _|
      ≤ 1 * (8 * M * D) := mul_le_mul hPiLe hIntLe (abs_nonneg _) zero_le_one
    _ = 8 * M * D := one_mul _

/-! ### 3. `M_dir`-Independent Fixed Macro Partition & Explicit `O(√(1/M_dir))` Derivative Oscillation -/

abbrev FixedMacroKey := M400Cell × Option (Fin 10000)

def refinedMacroKey {R0 : ℕ} (c : PaperRefinedCell R0) : FixedMacroKey := (c.coarseCell, c.phase1Slice)

noncomputable def fixedMacroKeyOfReal (z : ℝ × ℝ) : FixedMacroKey :=
  refinedMacroKey (paperRefinedCellOfReal 0 1 z)

def fixedMacroPoly (i : FixedMacroKey) : Set (ℝ × ℝ) :=
  {z | (0 ≤ z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2 ∧ z.2 < 1) ∧ fixedMacroKeyOfReal z = i}

private lemma refinedMacroKey_ofReal (R0 M_dir : ℕ) (z : ℝ × ℝ) :
    refinedMacroKey (paperRefinedCellOfReal R0 M_dir z) = fixedMacroKeyOfReal z := rfl

/-- Refining a fixed-macro density along Band-1 directions does not change the continuum density! -/
theorem refinedCellDensity_eq_fixedMacro (R0 M_dir : ℕ) (a : FixedMacroKey → ℝ) :
    finiteCellDensity (paperRefinedCellFinset R0 M_dir) (paperRefinedPoly R0 M_dir) (a ∘ refinedMacroKey) =
      finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly a := by
  funext z
  by_cases hz : 0 ≤ z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2 ∧ z.2 < 1
  · let c := paperRefinedCellOfReal R0 M_dir z
    let i := fixedMacroKeyOfReal z
    have hcm : c ∈ paperRefinedCellFinset R0 M_dir :=
      paperRefinedCellOfReal_mem_finset R0 M_dir hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    have hzc : z ∈ paperRefinedPoly R0 M_dir c := ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, rfl⟩
    have hzi : z ∈ fixedMacroPoly i := ⟨hz, rfl⟩
    have hL : finiteCellDensity (paperRefinedCellFinset R0 M_dir) (paperRefinedPoly R0 M_dir)
        (a ∘ refinedMacroKey) z = a (refinedMacroKey c) := by
      unfold finiteCellDensity
      rw [Finset.sum_eq_single c]
      · simp [hzc]
      · intro b _ hNe
        have hNot : z ∉ paperRefinedPoly R0 M_dir b := fun hh => hNe hh.2.2.2.2.symm
        simp [hNot]
      · exact fun h => (h hcm).elim
    have hR : finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly a z = a i := by
      unfold finiteCellDensity
      rw [Finset.sum_eq_single i]
      · simp [hzi]
      · intro j _ hNe
        have hNot : z ∉ fixedMacroPoly j := fun hh => hNe hh.2.symm
        simp [hNot]
      · simp
    rw [hL, hR]
    exact congrArg a (refinedMacroKey_ofReal R0 M_dir z)
  · have hRef (c : PaperRefinedCell R0) : z ∉ paperRefinedPoly R0 M_dir c :=
      fun h => hz ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hMacro (i : FixedMacroKey) : z ∉ fixedMacroPoly i := fun h => hz h.1
    simp [finiteCellDensity, hRef, hMacro]

noncomputable def fixedMacroVelocity (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (st : Fin 10594) (i : FixedMacroKey) : ℝ :=
  if h : st.1 < 10000 then
    if i.2 = some ⟨st.1, h⟩ then (80000 : ℝ) / 3 else 0
  else
    let s := st.1 - 10000
    if 150 ≤ i.1.2.1 ∧ stageFn i.1.2.1 i.1.1.1 = s + 1 then
      (160000 : ℝ) * (valFn i.1.2.1 i.1.1.1 : ℝ) / (massFn s : ℝ)
    else 0

lemma unifiedStageCellVelGen_eq_fixedMacro (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (st : Fin 10594) {R0 : ℕ} (c : PaperRefinedCell R0) :
    unifiedStageCellVelGen stageFn valFn massFn st c =
      fixedMacroVelocity stageFn valFn massFn st (refinedMacroKey c) := rfl

noncomputable def fixedMacroStepDensity (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (n k : ℕ) (m : FixedMacroKey) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.range k, fixedMacroVelocity stageFn valFn massFn (stageOfStep j) m

lemma unifiedStepCellDensityGen_eq_fixedMacro (stageFn valFn : ℕ → ℕ → ℕ) (massFn : ℕ → ℕ)
    (stageOfStep : ℕ → Fin 10594) (n k : ℕ) {R0 : ℕ} (c : PaperRefinedCell R0) :
    unifiedStepCellDensityGen stageFn valFn massFn stageOfStep n k c =
      fixedMacroStepDensity stageFn valFn massFn stageOfStep n k (refinedMacroKey c) := rfl

private noncomputable def macroPhaseYInterval (phase : Option (Fin 10000)) : ℝ × ℝ :=
  match phase with
  | none => (3 / 8, 1)
  | some j => (3 * (j.1 : ℝ) / 80000, 3 * ((j.1 : ℝ) + 1) / 80000)

private lemma coarse_grid_interval_iff (i : Fin 400) {x : ℝ} (hx : 0 ≤ x) :
    Nat.floor (400 * x) = i.1 ↔ x ∈ Set.Ico ((i.1 : ℝ) / 400) (((i.1 : ℝ) + 1) / 400) := by
  rw [Nat.floor_eq_iff (by positivity)]
  change ((i.1 : ℝ) ≤ 400 * x ∧ 400 * x < (i.1 : ℝ) + 1) ↔ _
  simp only [Set.mem_Ico, div_le_iff₀ (by norm_num : (0 : ℝ) < 400),
    lt_div_iff₀ (by norm_num : (0 : ℝ) < 400)]
  simp only [mul_comm x (400 : ℝ)]

private lemma phase1_slice_interval_iff (p : Option (Fin 10000)) {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    phase1HorizSliceReal y = p ↔ y ∈ Set.Ico (macroPhaseYInterval p).1 (macroPhaseYInterval p).2 := by
  cases p with
  | none =>
      unfold phase1HorizSliceReal macroPhaseYInterval
      by_cases h : y < 3 / 8
      · simp [hy, h, not_le_of_gt h]
      · simp [hy, h, hy1, le_of_not_gt h]
  | some j =>
      have hj : (j.1 : ℝ) + 1 ≤ 10000 := by exact_mod_cast (Nat.succ_le_of_lt j.2)
      have hUpper : 3 * ((j.1 : ℝ) + 1) / 80000 ≤ (3 / 8 : ℝ) := by linarith
      have hFloor : Nat.floor (80000 * y / 3) = j.1 ↔
          y ∈ Set.Ico (3 * (j.1 : ℝ) / 80000) (3 * ((j.1 : ℝ) + 1) / 80000) := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor <;> (rintro ⟨hL, hR⟩; exact ⟨by linarith, by linarith⟩)
      by_cases h : y < 3 / 8
      · unfold phase1HorizSliceReal macroPhaseYInterval
        simp only [hy, h, and_self, ↓reduceDIte, Option.some.injEq]
        exact (Fin.ext_iff).trans hFloor
      · have hNot : ¬ y ∈ Set.Ico (3 * (j.1 : ℝ) / 80000) (3 * ((j.1 : ℝ) + 1) / 80000) :=
          fun hh => h (hh.2.trans_le hUpper)
        unfold phase1HorizSliceReal macroPhaseYInterval
        simp [hy, h, hNot]

/-- Every fixed macro cell `fixedMacroPoly i` is literally an axis-aligned half-open rectangle in `[0, 1)²`. -/
theorem fixedMacroPoly_eq_rectangle (i : FixedMacroKey) :
    fixedMacroPoly i = Set.Ico ((i.1.1.1 : ℝ) / 400) (((i.1.1.1 : ℝ) + 1) / 400) ×ˢ
      Set.Ico (max ((i.1.2.1 : ℝ) / 400) (macroPhaseYInterval i.2).1)
        (min (((i.1.2.1 : ℝ) + 1) / 400) (macroPhaseYInterval i.2).2) := by
  ext ⟨x, y⟩
  let Ix := Set.Ico ((i.1.1.1 : ℝ) / 400) (((i.1.1.1 : ℝ) + 1) / 400)
  let Iy := Set.Ico ((i.1.2.1 : ℝ) / 400) (((i.1.2.1 : ℝ) + 1) / 400)
  let Js := Set.Ico (macroPhaseYInterval i.2).1 (macroPhaseYInterval i.2).2
  have hReg : (x, y) ∈ fixedMacroPoly i ↔ x ∈ Ix ∧ y ∈ Iy ∧ y ∈ Js := by
    constructor
    · rintro ⟨⟨hx0, hx1, hy0, hy1⟩, hKey⟩
      have hCoarse := congrArg Prod.fst hKey
      have hPhase := congrArg Prod.snd hKey
      unfold fixedMacroKeyOfReal refinedMacroKey paperRefinedCellOfReal at hCoarse hPhase
      dsimp only at hCoarse hPhase
      simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte] at hCoarse
      exact ⟨(coarse_grid_interval_iff _ hx0).mp (congrArg (fun p : M400Cell => p.1.1) hCoarse),
             (coarse_grid_interval_iff _ hy0).mp (congrArg (fun p : M400Cell => p.2.1) hCoarse),
             (phase1_slice_interval_iff _ hy0 hy1).mp hPhase⟩
    · rintro ⟨hx, hy, hs⟩
      have hI (j : Fin 400) : Set.Ico ((j.1 : ℝ) / 400) (((j.1 : ℝ) + 1) / 400) ⊆ Set.Ico 0 1 := by
        intro w hw
        have hJ : (j.1 : ℝ) + 1 ≤ 400 := by exact_mod_cast Nat.succ_le_of_lt j.2
        exact ⟨(by positivity : 0 ≤ (j.1 : ℝ) / 400).trans hw.1, hw.2.trans_le (by linarith)⟩
      obtain ⟨hx0, hx1⟩ := hI i.1.1 hx
      obtain ⟨hy0, hy1⟩ := hI i.1.2 hy
      refine ⟨⟨hx0, hx1, hy0, hy1⟩, ?_⟩
      unfold fixedMacroKeyOfReal refinedMacroKey paperRefinedCellOfReal
      dsimp only
      simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceDIte]
      exact Prod.ext (Prod.ext (Fin.ext ((coarse_grid_interval_iff _ hx0).mpr hx))
        (Fin.ext ((coarse_grid_interval_iff _ hy0).mpr hy))) ((phase1_slice_interval_iff _ hy0 hy1).mpr hs)
  rw [hReg]
  change (x ∈ Ix ∧ y ∈ Iy ∧ y ∈ Js) ↔ x ∈ Ix ∧ (max _ _ ≤ y ∧ y < min _ _)
  simp only [Iy, Js, Set.mem_Ico, max_le_iff, lt_min_iff]; tauto

lemma fixedMacroPoly_convex (i : FixedMacroKey) : Convex ℝ (fixedMacroPoly i) := by
  rw [fixedMacroPoly_eq_rectangle]; exact (convex_Ico _ _).prod (convex_Ico _ _)

lemma fixedMacroPoly_measurable (i : FixedMacroKey) : MeasurableSet (fixedMacroPoly i) := by
  rw [fixedMacroPoly_eq_rectangle]; exact measurableSet_Ico.prod measurableSet_Ico

lemma fixedMacroPoly_box (i : FixedMacroKey) (z : ℝ × ℝ) (h : z ∈ fixedMacroPoly i) :
    0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  rcases h.1 with ⟨h0, h1, h2, h3⟩; exact ⟨h0, h1.le, h2, h3.le⟩

lemma fixedMacroPoly_rect_bounds (i : FixedMacroKey) :
    0 ≤ ((i.1.1.1 : ℝ) / 400) ∧ (((i.1.1.1 : ℝ) + 1) / 400) ≤ 1 ∧
    0 ≤ max ((i.1.2.1 : ℝ) / 400) (macroPhaseYInterval i.2).1 ∧
    min (((i.1.2.1 : ℝ) + 1) / 400) (macroPhaseYInterval i.2).2 ≤ 1 := by
  have h1 : (i.1.1.1 : ℝ) + 1 ≤ 400 := by exact_mod_cast Nat.succ_le_of_lt i.1.1.2
  have h2 : (i.1.2.1 : ℝ) + 1 ≤ 400 := by exact_mod_cast Nat.succ_le_of_lt i.1.2.2
  refine ⟨by positivity, by linarith, le_max_of_le_left (by positivity),
          min_le_of_left_le (by linarith)⟩

private lemma alpha_pair_polarize {ι : Type*} (A : Finset ι) (C : ι → Set (ℝ × ℝ))
    (a b : ι → ℝ) (hC : ∀ i, Convex ℝ (C i)) (hm : ∀ i, MeasurableSet (C i))
    (hB : ∀ i, ∀ z ∈ C i, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (x y : ℝ) :
    alphaRho (finiteCellDensity A C (fun i => a i + b i)) x y -
      alphaRho (finiteCellDensity A C a) x y - alphaRho (finiteCellDensity A C b) x y =
      ∑ i ∈ A, ∑ j ∈ A, (a i * b j + b i * a j) * band3ContinuumPairKernel (C i) (C j) x y := by
  rw [alphaRho_finiteCellDensity A C (fun i => a i + b i) hC hm hB,
      alphaRho_finiteCellDensity A C a hC hm hB, alphaRho_finiteCellDensity A C b hC hm hB,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact bilinear Radon-rate amalgamation onto the `M_dir`-independent fixed macro partition. -/
theorem refined_bilinear_eq_fixed_macro (R0 M_dir : ℕ) (a b : FixedMacroKey → ℝ) (x y : ℝ) :
    (∑ i ∈ paperRefinedCellFinset R0 M_dir, ∑ j ∈ paperRefinedCellFinset R0 M_dir,
      (a (refinedMacroKey i) * b (refinedMacroKey j) + b (refinedMacroKey i) * a (refinedMacroKey j)) *
        band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir j) x y) =
      ∑ i : FixedMacroKey, ∑ j : FixedMacroKey,
        (a i * b j + b i * a j) * band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly j) x y := by
  let A := paperRefinedCellFinset R0 M_dir
  let C := paperRefinedPoly R0 M_dir
  have hB (i : PaperRefinedCell R0) (z : ℝ × ℝ) (hz : z ∈ C i) :
      0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := paperRefinedPoly_subset_unitSquare R0 M_dir i hz
    exact ⟨h1, h2.le, h3, h4.le⟩
  change (∑ i ∈ A, ∑ j ∈ A,
    ((a ∘ refinedMacroKey) i * (b ∘ refinedMacroKey) j + (b ∘ refinedMacroKey) i * (a ∘ refinedMacroKey) j) *
      band3ContinuumPairKernel (C i) (C j) x y) = _
  rw [← alpha_pair_polarize A C (a ∘ refinedMacroKey) (b ∘ refinedMacroKey)
        (paperRefinedPoly_convex R0 M_dir) (paperRefinedPoly_measurableSet R0 M_dir) hB x y,
      ← alpha_pair_polarize Finset.univ fixedMacroPoly a b
        fixedMacroPoly_convex fixedMacroPoly_measurable fixedMacroPoly_box x y]
  rw [show (fun i : PaperRefinedCell R0 => (a ∘ refinedMacroKey) i + (b ∘ refinedMacroKey) i) =
        (fun l => a l + b l) ∘ refinedMacroKey from rfl,
      refinedCellDensity_eq_fixedMacro R0 M_dir (fun l => a l + b l),
      refinedCellDensity_eq_fixedMacro R0 M_dir a, refinedCellDensity_eq_fixedMacro R0 M_dir b]

/-- **Explicit `40 √δ` Pair-Kernel Modulus of Continuity on Fixed Macro Rectangles**:
    Directly combines `Analytic.pH_rect_L1_modulus` and `Analytic.pV_rect_L1_modulus`! -/
theorem fixedMacro_pairKernel_modulus (i j : FixedMacroKey) {x y x' y' δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hdx : |x' - x| ≤ δ) (hdy : |y' - y| ≤ δ) :
    |band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly j) x' y' -
     band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly j) x y| ≤ 40 * Real.sqrt δ := by
  have hPiLe : 3 / Real.pi ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    (by nlinarith [Real.pi_gt_three, Real.pi_pos])
  have hModSector (vert : Bool) :
      let f := if vert then NoThreeInLine.pV else NoThreeInLine.pH
      let g' := fun s => f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s *
                         f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s
      let g  := fun s => f ((fixedMacroPoly i).indicator fun _ => 1) x y s *
                         f ((fixedMacroPoly j).indicator fun _ => 1) x y s
      |∫ s in (-1 : ℝ)..1, (g' s - g s)| ≤ 20 * Real.sqrt δ := by
    intro f g' g
    have hI' := sector_indicator_product_bv vert (fixedMacroPoly i) (fixedMacroPoly j)
      (fixedMacroPoly_convex i) (fixedMacroPoly_convex j)
      (fixedMacroPoly_measurable i) (fixedMacroPoly_measurable j)
      (fixedMacroPoly_box i) (fixedMacroPoly_box j) x' y' Set.univ
    have hI := sector_indicator_product_bv vert (fixedMacroPoly i) (fixedMacroPoly j)
      (fixedMacroPoly_convex i) (fixedMacroPoly_convex j)
      (fixedMacroPoly_measurable i) (fixedMacroPoly_measurable j)
      (fixedMacroPoly_box i) (fixedMacroPoly_box j) x y Set.univ
    have hDInt : IntervalIntegrable (fun s => |g' s - g s|) volume (-1) 1 :=
      ((hI'.2.2 (-1) 1).sub (hI.2.2 (-1) 1)).abs
    have hSingle (k : FixedMacroKey) :
        (∫ s in (-1 : ℝ)..1,
          |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s -
           f ((fixedMacroPoly k).indicator fun _ => 1) x y s|) ≤ 10 * Real.sqrt δ ∧
        IntervalIntegrable (fun s =>
          |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s -
           f ((fixedMacroPoly k).indicator fun _ => 1) x y s|) volume (-1) 1 ∧
        ∀ s, |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s| ≤ 1 ∧
             |f ((fixedMacroPoly k).indicator fun _ => 1) x y s| ≤ 1 := by
      rcases fixedMacroPoly_rect_bounds k with ⟨hx1, hx2, hy1, hy2⟩
      have hSq' := sector_indicator_product_bv vert (fixedMacroPoly k) (fixedMacroPoly k)
        (fixedMacroPoly_convex k) (fixedMacroPoly_convex k)
        (fixedMacroPoly_measurable k) (fixedMacroPoly_measurable k)
        (fixedMacroPoly_box k) (fixedMacroPoly_box k) x' y' Set.univ
      have hSq := sector_indicator_product_bv vert (fixedMacroPoly k) (fixedMacroPoly k)
        (fixedMacroPoly_convex k) (fixedMacroPoly_convex k)
        (fixedMacroPoly_measurable k) (fixedMacroPoly_measurable k)
        (fixedMacroPoly_box k) (fixedMacroPoly_box k) x y Set.univ
      have hUnit : ∀ s, |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s| ≤ 1 ∧
          |f ((fixedMacroPoly k).indicator fun _ => 1) x y s| ≤ 1 := fun s => by
        have h1 : |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s| ^ 2 ≤ 1 := by
          simpa [pow_two, abs_mul] using hSq'.2.1 s
        have h2 : |f ((fixedMacroPoly k).indicator fun _ => 1) x y s| ^ 2 ≤ 1 := by
          simpa [pow_two, abs_mul] using hSq.2.1 s
        exact ⟨by nlinarith [abs_nonneg (f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s)],
               by nlinarith [abs_nonneg (f ((fixedMacroPoly k).indicator fun _ => 1) x y s)]⟩
      have hIntK : IntervalIntegrable (fun s =>
          |f ((fixedMacroPoly k).indicator fun _ => 1) x' y' s -
           f ((fixedMacroPoly k).indicator fun _ => 1) x y s|) volume (-1) 1 := by
        have hMeas (u v : ℝ) : Measurable (fun s => f ((fixedMacroPoly k).indicator fun _ => 1) u v s) := by
          cases vert
          · exact (pH_indicator_measurable_and_unit (fixedMacroPoly k) (fixedMacroPoly_measurable k)
              (fixedMacroPoly_box k) u v).1
          · dsimp only [f]; simp only [↓reduceIte]
            have hEqS : (fun s => pV ((fixedMacroPoly k).indicator fun _ => 1) u v s) =
                fun s => pH ((Prod.swap ⁻¹' fixedMacroPoly k).indicator fun _ => 1) v u s := by
              funext s
              have hSw : (Prod.swap ⁻¹' fixedMacroPoly k).indicator (fun _ => (1 : ℝ)) =
                  fun z => (fixedMacroPoly k).indicator (fun _ => 1) z.swap := by
                funext z; by_cases hz : z.swap ∈ fixedMacroPoly k <;> simp [Set.indicator, hz]
              rw [hSw]; exact (pH_swap _ v u s).symm
            rw [hEqS]
            exact (pH_indicator_measurable_and_unit (Prod.swap ⁻¹' fixedMacroPoly k)
              ((fixedMacroPoly_measurable k).preimage measurable_swap)
              (fun z hz => by obtain ⟨a, b, c, d⟩ := fixedMacroPoly_box k z.swap hz; exact ⟨c, d, a, b⟩) v u).1
        have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume (-1) 1 := intervalIntegrable_const
        rw [intervalIntegrable_iff] at hc ⊢
        exact hc.integrable.mono (continuous_abs.measurable.comp ((hMeas x' y').sub (hMeas x y))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact (abs_sub _ _).trans (by linarith [(hUnit s).1, (hUnit s).2]))
      refine ⟨?_, hIntK, hUnit⟩
      rw [fixedMacroPoly_eq_rectangle k]
      cases vert
      · exact pH_rect_L1_modulus hx1 hx2 hy1 hy2 hδ0 hδ1 hdx hdy
      · exact pV_rect_L1_modulus hx1 hx2 hy1 hy2 hδ0 hδ1 hdx hdy
    obtain ⟨hMi, hInti, hUi⟩ := hSingle i
    obtain ⟨hMj, hIntj, hUj⟩ := hSingle j
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    have hPt : ∀ s, |g' s - g s| ≤
        |f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly i).indicator fun _ => 1) x y s| +
        |f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly j).indicator fun _ => 1) x y s| := fun s => by
      dsimp only [g', g]
      rw [show f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s * f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s -
               f ((fixedMacroPoly i).indicator fun _ => 1) x y s * f ((fixedMacroPoly j).indicator fun _ => 1) x y s =
               (f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly i).indicator fun _ => 1) x y s) *
                 f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s +
               f ((fixedMacroPoly i).indicator fun _ => 1) x y s *
                 (f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly j).indicator fun _ => 1) x y s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [(hUj s).1, (hUi s).2,
        abs_nonneg (f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly i).indicator fun _ => 1) x y s),
        abs_nonneg (f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly j).indicator fun _ => 1) x y s)]
    calc (∫ s in (-1 : ℝ)..1, |g' s - g s|)
        ≤ ∫ s in (-1 : ℝ)..1,
            (|f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly i).indicator fun _ => 1) x y s| +
             |f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly j).indicator fun _ => 1) x y s|) :=
          intervalIntegral.integral_mono_on (by norm_num) hDInt (hInti.add hIntj) fun s _ => hPt s
      _ = (∫ s in (-1 : ℝ)..1, |f ((fixedMacroPoly i).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly i).indicator fun _ => 1) x y s|) +
          (∫ s in (-1 : ℝ)..1, |f ((fixedMacroPoly j).indicator fun _ => 1) x' y' s - f ((fixedMacroPoly j).indicator fun _ => 1) x y s|) :=
          intervalIntegral.integral_add hInti hIntj
      _ ≤ 10 * Real.sqrt δ + 10 * Real.sqrt δ := add_le_add hMi hMj
      _ = 20 * Real.sqrt δ := by ring
  have hH := hModSector false; have hV := hModSector true
  simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
  have hHI' := (sector_indicator_product_bv false (fixedMacroPoly i) (fixedMacroPoly j)
    (fixedMacroPoly_convex i) (fixedMacroPoly_convex j) (fixedMacroPoly_measurable i)
    (fixedMacroPoly_measurable j) (fixedMacroPoly_box i) (fixedMacroPoly_box j) x' y' Set.univ).2.2 (-1) 1
  have hVI' := (sector_indicator_product_bv true (fixedMacroPoly i) (fixedMacroPoly j)
    (fixedMacroPoly_convex i) (fixedMacroPoly_convex j) (fixedMacroPoly_measurable i)
    (fixedMacroPoly_measurable j) (fixedMacroPoly_box i) (fixedMacroPoly_box j) x' y' Set.univ).2.2 (-1) 1
  have hHI := (sector_indicator_product_bv false (fixedMacroPoly i) (fixedMacroPoly j)
    (fixedMacroPoly_convex i) (fixedMacroPoly_convex j) (fixedMacroPoly_measurable i)
    (fixedMacroPoly_measurable j) (fixedMacroPoly_box i) (fixedMacroPoly_box j) x y Set.univ).2.2 (-1) 1
  have hVI := (sector_indicator_product_bv true (fixedMacroPoly i) (fixedMacroPoly j)
    (fixedMacroPoly_convex i) (fixedMacroPoly_convex j) (fixedMacroPoly_measurable i)
    (fixedMacroPoly_measurable j) (fixedMacroPoly_box i) (fixedMacroPoly_box j) x y Set.univ).2.2 (-1) 1
  simp only [Bool.false_eq_true, ↓reduceIte] at hHI' hVI' hHI hVI
  unfold band3ContinuumPairKernel
  rw [← mul_sub, ← intervalIntegral.integral_sub (hHI'.add hVI') (hHI.add hVI)]
  have hSplit : (fun s =>
      (pH ((fixedMacroPoly i).indicator fun _ => 1) x' y' s * pH ((fixedMacroPoly j).indicator fun _ => 1) x' y' s +
       pV ((fixedMacroPoly i).indicator fun _ => 1) x' y' s * pV ((fixedMacroPoly j).indicator fun _ => 1) x' y' s) -
      (pH ((fixedMacroPoly i).indicator fun _ => 1) x y s * pH ((fixedMacroPoly j).indicator fun _ => 1) x y s +
       pV ((fixedMacroPoly i).indicator fun _ => 1) x y s * pV ((fixedMacroPoly j).indicator fun _ => 1) x y s)) =
      fun s =>
        (pH ((fixedMacroPoly i).indicator fun _ => 1) x' y' s * pH ((fixedMacroPoly j).indicator fun _ => 1) x' y' s -
         pH ((fixedMacroPoly i).indicator fun _ => 1) x y s * pH ((fixedMacroPoly j).indicator fun _ => 1) x y s) +
        (pV ((fixedMacroPoly i).indicator fun _ => 1) x' y' s * pV ((fixedMacroPoly j).indicator fun _ => 1) x' y' s -
         pV ((fixedMacroPoly i).indicator fun _ => 1) x y s * pV ((fixedMacroPoly j).indicator fun _ => 1) x y s) := by
    funext s; ring
  rw [hSplit, intervalIntegral.integral_add (hHI'.sub hHI) (hVI'.sub hVI), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2)]
  have hAdd := (abs_add_le _ _).trans (add_le_add hH hV)
  calc (3 / Real.pi ^ 2) * |_ + _|
      ≤ 1 * (20 * Real.sqrt δ + 20 * Real.sqrt δ) := mul_le_mul hPiLe hAdd (abs_nonneg _) zero_le_one
    _ = 40 * Real.sqrt δ := by ring

/-- Any two points inside the same refined cell `c` (`R0 ≥ 1, M_dir ≥ 1`) differ by at most `1 / M_dir`
    in BOTH coordinates! -/
lemma paperRefinedPoly_coord_diff_le {R0 M_dir : ℕ} (hR0 : 1 ≤ R0) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) {p q : ℝ × ℝ}
    (hp : p ∈ paperRefinedPoly R0 M_dir c) (hq : q ∈ paperRefinedPoly R0 M_dir c) :
    |p.1 - q.1| ≤ 1 / (M_dir : ℝ) ∧ |p.2 - q.2| ≤ 1 / (M_dir : ℝ) := by
  have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hDir (d : ℤ × ℤ) (hd : d = (1, 0) ∨ d = (0, 1)) : d ∈ paperBand1DirFinset R0 := by
    unfold paperBand1DirFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩,
      Or.inl ⟨hR0, hd⟩⟩
    · rcases hd with rfl | rfl <;> (dsimp only; omega)
    · rcases hd with rfl | rfl <;> (dsimp only; omega)
  have hBound (d : PaperBand1DirIdx R0) :
      |(M_dir : ℝ) * paperBand1InterceptReal d.1 p.1 p.2 -
       (M_dir : ℝ) * paperBand1InterceptReal d.1 q.1 q.2| ≤ 1 := by
    have hpB := Int.floor_eq_iff.mp (congrFun (congrArg PaperRefinedCell.band1Band hp.2.2.2.2) d)
    have hqB := Int.floor_eq_iff.mp (congrFun (congrArg PaperRefinedCell.band1Band hq.2.2.2.2) d)
    rw [abs_le]; constructor <;> linarith
  have hx := hBound ⟨(0, 1), hDir (0, 1) (Or.inr rfl)⟩
  have hy := hBound ⟨(1, 0), hDir (1, 0) (Or.inl rfl)⟩
  unfold paperBand1InterceptReal at hx hy
  simp only [show ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) by decide, ↓reduceIte] at hx
  simp only [↓reduceIte] at hy
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos hMPos] at hx
    exact (le_div_iff₀' hMPos).mpr hx
  · rw [← mul_sub, abs_mul, abs_of_pos hMPos] at hy
    exact (le_div_iff₀' hMPos).mpr hy

/-! ### 4. Exact Clock Snapping & Clipped Continuum Density Domination -/

noncomputable def continuousStageDuration (l r t : ℝ) : ℝ := max 0 (min r t - l)

private lemma continuousStageDuration_shift {l r l' r' t e : ℝ} (he : 0 ≤ e)
    (hl : |l - l'| ≤ e) (hr : |r - r'| ≤ e) :
    |continuousStageDuration l r t - continuousStageDuration l' r' t| ≤ 2 * e := by
  have hMin : |min r t - min r' t| ≤ e :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le hr (by simpa using he))
  unfold continuousStageDuration
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using mul_nonneg zero_le_two he) ?_)
  rw [show min r t - l - (min r' t - l') = (min r t - min r' t) + -(l - l') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]; linarith

private lemma continuousStageDuration_time_lip (l r t₁ t₂ : ℝ) :
    |continuousStageDuration l r t₁ - continuousStageDuration l r t₂| ≤ |t₁ - t₂| := by
  unfold continuousStageDuration
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using abs_nonneg (t₁ - t₂)) ?_)
  rw [show min r t₁ - l - (min r t₂ - l) = min r t₁ - min r t₂ by ring]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using abs_nonneg (t₁ - t₂)) le_rfl)

private lemma continuousStageDuration_mono_time (l r : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    continuousStageDuration l r t₁ ≤ continuousStageDuration l r t₂ := by
  unfold continuousStageDuration
  exact max_le_max_left 0 (sub_le_sub_right (min_le_min_left r h) l)

theorem certTick_eq_ceil (a n : ℕ) :
    certTick a n = Nat.ceil (((a : ℝ) / (certMassDen : ℝ)) * (n : ℝ)) := by
  let x := ((a : ℝ) / (certMassDen : ℝ)) * (n : ℝ)
  have hd : (0 : ℝ) < certMassDen := by norm_num [certMassDen]
  have hc (k : ℕ) : k < certTick a n ↔ (k : ℝ) < x := by
    rw [lt_certTick_iff]; dsimp only [x]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd]; exact_mod_cast Iff.rfl
  apply le_antisymm
  · by_contra! h; exact (not_lt_of_ge (Nat.le_ceil x)) ((hc _).mp h)
  · apply Nat.ceil_le.mpr; by_contra! h; exact (Nat.lt_irrefl _) ((hc _).mpr h)

theorem certTick_time_error {n : ℕ} (hn : 0 < n) (a : ℕ) :
    |(certTick a n : ℝ) / (n : ℝ) - (a : ℝ) / (certMassDen : ℝ)| ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let t := (a : ℝ) / (certMassDen : ℝ)
  rw [certTick_eq_ceil]
  change |(Nat.ceil (t * (n : ℝ)) : ℝ) / (n : ℝ) - t| ≤ 1 / (n : ℝ)
  have hLo : t ≤ (Nat.ceil (t * (n : ℝ)) : ℝ) / (n : ℝ) := (le_div_iff₀ hnR).mpr (Nat.le_ceil _)
  have hHi : (Nat.ceil (t * (n : ℝ)) : ℝ) / (n : ℝ) ≤ t + 1 / (n : ℝ) := by
    apply (div_le_iff₀ hnR).mpr
    rw [add_mul, div_mul_cancel₀ _ hnR.ne']
    exact (Nat.ceil_lt_add_one (by dsimp only [t]; positivity)).le
  rw [abs_of_nonneg (sub_nonneg.mpr hLo)]; linarith

private lemma certTick_monotone (n : ℕ) : Monotone fun a => certTick a n := by
  intro a b h; unfold certTick
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right n h) _) _)

private lemma certStage_tick_unique {n j : ℕ} {s₁ s₂ : Fin 10594}
    (h₁ : certTick (unifiedCumMassNum s₁.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum s₁.succ) n)
    (h₂ : certTick (unifiedCumMassNum s₂.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum s₂.succ) n) : s₁ = s₂ := by
  have disj {s t : Fin 10594} (h : s < t)
      (a : j < certTick (unifiedCumMassNum s.succ) n) (b : certTick (unifiedCumMassNum t.castSucc) n ≤ j) : False := by
    have hm : s.succ ≤ t.castSucc := Fin.le_iff_val_le_val.mpr (by
      have := Fin.lt_iff_val_lt_val.mp h; change s.1 + 1 ≤ t.1; omega)
    exact (Nat.not_lt_of_ge ((certTick_monotone n (unifiedCumMassNum_strictMono.monotone hm)).trans b)) a
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact (disj h h₁.2 h₂.1).elim
  · exact h
  · exact (disj h h₂.2 h₁.1).elim

theorem certStageOfStep_eq_iff_window {n j : ℕ} (hj : j < Nat.floor (certMass * (n : ℝ)))
    (st : Fin 10594) : certStageOfStep n j = st ↔
      certTick (unifiedCumMassNum st.castSucc) n ≤ j ∧ j < certTick (unifiedCumMassNum st.succ) n := by
  have h := certStageOfStep_window hj
  exact ⟨fun hEq => hEq ▸ h, fun hSt => certStage_tick_unique h hSt⟩

theorem certStageOfStep_count {n k : ℕ} (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (st : Fin 10594) :
    ((Finset.range k).filter (fun j => certStageOfStep n j = st)).card =
      min k (certTick (unifiedCumMassNum st.succ) n) - certTick (unifiedCumMassNum st.castSucc) n := by
  let a := certTick (unifiedCumMassNum st.castSucc) n
  let b := certTick (unifiedCumMassNum st.succ) n
  have hS : (Finset.range k).filter (fun j => certStageOfStep n j = st) = Finset.Ico a (min k b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨hj, he⟩
      exact ⟨((certStageOfStep_eq_iff_window (hj.trans_le hk) st).mp he).1,
             hj, ((certStageOfStep_eq_iff_window (hj.trans_le hk) st).mp he).2⟩
    · rintro ⟨ha, hj, hb⟩
      exact ⟨hj, (certStageOfStep_eq_iff_window (hj.trans_le hk) st).mpr ⟨ha, hb⟩⟩
  rw [hS, Nat.card_Ico]

private lemma cast_truncated_duration {n : ℕ} (hn : 0 < n) (a b k : ℕ) :
    ((min k b - a : ℕ) : ℝ) / (n : ℝ) =
      continuousStageDuration ((a : ℝ) / (n : ℝ)) ((b : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMin : ((min k b : ℕ) : ℝ) / (n : ℝ) = min ((b : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) := by
    rcases le_total k b with h | h
    · rw [min_eq_left h, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hnR.le)]
    · rw [min_eq_right h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hnR.le)]
  unfold continuousStageDuration
  rw [← hMin]
  by_cases hl : a ≤ min k b
  · have hr : (a : ℝ) ≤ ((min k b : ℕ) : ℝ) := by exact_mod_cast hl
    rw [Nat.cast_sub hl, max_eq_right (sub_nonneg.2 (div_le_div_of_nonneg_right hr hnR.le)), sub_div]
  · have hr : ((min k b : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_of_not_ge hl
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl), Nat.cast_zero, zero_div,
        max_eq_left (sub_nonpos.2 (div_le_div_of_nonneg_right hr hnR.le))]

theorem certStageOfStep_duration_error {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (st : Fin 10594) :
    |(((Finset.range k).filter fun j => certStageOfStep n j = st).card : ℝ) / (n : ℝ) -
      continuousStageDuration ((unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ))
        ((unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ)) ((k : ℝ) / (n : ℝ))| ≤ 2 / (n : ℝ) := by
  rw [certStageOfStep_count hk st, cast_truncated_duration hn, show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  exact continuousStageDuration_shift (by positivity) (certTick_time_error hn _) (certTick_time_error hn _)

/-- Continuous-clock macro-cell density at real time `t`. -/
noncomputable def certClockContinuumMacroDensity (t : ℝ) (i : FixedMacroKey) : ℝ :=
  ∑ st : Fin 10594, continuousStageDuration
      ((unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ))
      ((unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ)) t *
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i

lemma fixedMacroVelocity_nonneg (st : Fin 10594) (i : FixedMacroKey) :
    0 ≤ fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i := by
  unfold fixedMacroVelocity; split_ifs <;> positivity

lemma fixedMacroVelocity_le (st : Fin 10594) (i : FixedMacroKey) :
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i ≤ 160000 := by
  let c : PaperRefinedCell 0 := ⟨i.1, i.2, fun _ => 0⟩
  exact stage_cell_velocity_le (R0 := 0) st c

/-- Each fixed macro cell is active in at most one Phase-1 stage and at most one Phase-2 stage,
    so `∑_st u(st, i) ≤ 320000` uniformly over all `i : FixedMacroKey`. -/
lemma sum_fixedMacroVelocity_le_320000 (i : FixedMacroKey) :
    (∑ st : Fin 10594,
      fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i) ≤
      320000 := by
  let u := fun st : Fin 10594 =>
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 10594)))
    (p := fun st : Fin 10594 => st.1 < 10000)]
  have hP1 : (∑ st ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => st.1 < 10000), u st) ≤ 160000 := by
    cases hSl : i.2 with
    | none =>
      have hZ : ∀ st ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => st.1 < 10000), u st = 0 := by
        intro st hst
        have hLt : st.1 < 10000 := (Finset.mem_filter.mp hst).2
        dsimp only [u]; unfold fixedMacroVelocity; rw [dif_pos hLt, hSl]; simp
      rw [Finset.sum_eq_zero hZ]; norm_num
    | some j =>
      let st₀ : Fin 10594 := ⟨j.1, by omega⟩
      have hMem : st₀ ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => st.1 < 10000) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      rw [Finset.sum_eq_single st₀]
      · exact fixedMacroVelocity_le st₀ i
      · intro st hst hNe
        have hLt : st.1 < 10000 := (Finset.mem_filter.mp hst).2
        dsimp only [u]; unfold fixedMacroVelocity; rw [dif_pos hLt, hSl, if_neg]
        intro hEq; rw [Option.some.injEq] at hEq
        exact hNe (Fin.ext (by simpa [st₀] using congrArg Fin.val hEq.symm))
      · exact fun h => (h hMem).elim
  have hP2 : (∑ st ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => ¬ st.1 < 10000), u st) ≤ 160000 := by
    set b := gridTreeGet certStageGrid i.1.2.1 i.1.1.1
    by_cases hAct : 150 ≤ i.1.2.1 ∧ 0 < b ∧ b ≤ 594
    · let st₀ : Fin 10594 := ⟨10000 + (b - 1), by omega⟩
      have hMem : st₀ ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => ¬ st.1 < 10000) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [st₀]; omega⟩
      rw [Finset.sum_eq_single st₀]
      · exact fixedMacroVelocity_le st₀ i
      · intro st hst hNe
        have hGe : ¬ st.1 < 10000 := (Finset.mem_filter.mp hst).2
        dsimp only [u]; unfold fixedMacroVelocity; rw [dif_neg hGe]; dsimp only
        rw [if_neg]
        rintro ⟨_, hbEq⟩
        exact hNe (Fin.ext (by dsimp only [st₀]; change st.1 = 10000 + (b - 1); omega))
      · exact fun h => (h hMem).elim
    · have hZ : ∀ st ∈ (Finset.univ : Finset (Fin 10594)).filter (fun st => ¬ st.1 < 10000), u st = 0 := by
        intro st hst
        have hGe : ¬ st.1 < 10000 := (Finset.mem_filter.mp hst).2
        dsimp only [u]; unfold fixedMacroVelocity; rw [dif_neg hGe]; dsimp only
        rw [if_neg]
        rintro ⟨h150, hbEq⟩
        have hbPos : 0 < b := by omega
        have hbLe : b ≤ 594 := by omega
        exact hAct ⟨h150, hbPos, hbLe⟩
      rw [Finset.sum_eq_zero hZ]; norm_num
  linarith

lemma concrete_macro_step_density_clock_error {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (i : FixedMacroKey) :
    |fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k i -
      certClockContinuumMacroDensity ((k : ℝ) / (n : ℝ)) i| ≤ 640000 / (n : ℝ) := by
  let U := fun st : Fin 10594 =>
    fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i
  let C := fun st : Fin 10594 => ((Finset.range k).filter fun j => certStageOfStep n j = st).card
  let T := fun st : Fin 10594 => continuousStageDuration
      ((unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ))
      ((unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ)) ((k : ℝ) / (n : ℝ))
  have hMap : (Finset.range k : Set ℕ).MapsTo (certStageOfStep n) (Finset.univ : Finset (Fin 10594)) :=
    fun _ _ => Finset.mem_univ _
  have hCard : (∑ j ∈ Finset.range k, U (certStageOfStep n j)) = ∑ st : Fin 10594, (C st : ℝ) * U st := by
    rw [← Finset.sum_fiberwise_of_maps_to hMap]
    refine Finset.sum_congr rfl fun st _ => ?_
    have hEq (j) (hj : j ∈ (Finset.range k).filter fun j => certStageOfStep n j = st) :
        U (certStageOfStep n j) = U st := congrArg U (Finset.mem_filter.mp hj).2
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul]
  change |(1 / (n : ℝ)) * (∑ j ∈ Finset.range k, U (certStageOfStep n j)) - ∑ st : Fin 10594, T st * U st| ≤ _
  rw [hCard, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ st : Fin 10594, |(1 / (n : ℝ)) * ((C st : ℝ) * U st) - T st * U st|)
      ≤ ∑ st : Fin 10594, (2 / (n : ℝ)) * U st := by
        refine Finset.sum_le_sum fun st _ => ?_
        rw [show (1 / (n : ℝ)) * ((C st : ℝ) * U st) - T st * U st =
              ((C st : ℝ) / (n : ℝ) - T st) * U st by ring,
            abs_mul, abs_of_nonneg (fixedMacroVelocity_nonneg st i)]
        exact mul_le_mul_of_nonneg_right (certStageOfStep_duration_error hn hk st) (fixedMacroVelocity_nonneg st i)
    _ = (2 / (n : ℝ)) * (∑ st : Fin 10594, U st) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / (n : ℝ)) * 320000 :=
        mul_le_mul_of_nonneg_left (sum_fixedMacroVelocity_le_320000 i) (by positivity)
    _ = 640000 / (n : ℝ) := by ring

lemma certClockContinuumMacroDensity_time_lip (t₁ t₂ : ℝ) (i : FixedMacroKey) :
    |certClockContinuumMacroDensity t₁ i - certClockContinuumMacroDensity t₂ i| ≤
      320000 * |t₁ - t₂| := by
  unfold certClockContinuumMacroDensity
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ st : Fin 10594, _)
      ≤ ∑ st : Fin 10594, |t₁ - t₂| *
          fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i := by
        refine Finset.sum_le_sum fun st _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (fixedMacroVelocity_nonneg st i)]
        exact mul_le_mul_of_nonneg_right (continuousStageDuration_time_lip _ _ t₁ t₂)
          (fixedMacroVelocity_nonneg st i)
    _ = |t₁ - t₂| * (∑ st : Fin 10594,
          fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass st i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ |t₁ - t₂| * 320000 :=
        mul_le_mul_of_nonneg_left (sum_fixedMacroVelocity_le_320000 i) (abs_nonneg _)
    _ = 320000 * |t₁ - t₂| := mul_comm _ _

lemma certClockContinuumMacroDensity_nonneg (t : ℝ) (i : FixedMacroKey) :
    0 ≤ certClockContinuumMacroDensity t i :=
  Finset.sum_nonneg fun st _ =>
    mul_nonneg (le_max_left 0 _) (fixedMacroVelocity_nonneg st i)

lemma certClockContinuumMacroDensity_mono_time {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (i : FixedMacroKey) :
    certClockContinuumMacroDensity t₁ i ≤ certClockContinuumMacroDensity t₂ i :=
  Finset.sum_le_sum fun st _ =>
    mul_le_mul_of_nonneg_right (continuousStageDuration_mono_time _ _ h) (fixedMacroVelocity_nonneg st i)

lemma clipped_clock_macro_density_error {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ))) (exitNum : ℕ)
    (hkEx : k ≤ certTick exitNum n) (i : FixedMacroKey) :
    let t_exit : ℝ := (exitNum : ℝ) / (certMassDen : ℝ)
    let t_clip : ℝ := min ((k : ℝ) / (n : ℝ)) t_exit
    |fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k i -
      certClockContinuumMacroDensity t_clip i| ≤ 960000 / (n : ℝ) := by
  intro t_exit t_clip
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTick := certTick_time_error hn exitNum
  have hkLe : (k : ℝ) / (n : ℝ) ≤ (certTick exitNum n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hkEx) hnPos.le
  have hOvershoot : (k : ℝ) / (n : ℝ) ≤ t_exit + 1 / (n : ℝ) := by
    have := (abs_le.mp hTick).2; dsimp only [t_exit]; linarith
  have hDiffT : |(k : ℝ) / (n : ℝ) - t_clip| ≤ 1 / (n : ℝ) := by
    dsimp only [t_clip]
    rcases le_total ((k : ℝ) / (n : ℝ)) t_exit with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; positivity
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have h1 := concrete_macro_step_density_clock_error hn hk i
  have h2 := (certClockContinuumMacroDensity_time_lip ((k : ℝ) / (n : ℝ)) t_clip i).trans
    (mul_le_mul_of_nonneg_left hDiffT (by norm_num : (0 : ℝ) ≤ 320000))
  rw [show fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k i - certClockContinuumMacroDensity t_clip i =
      (fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) n k i - certClockContinuumMacroDensity ((k : ℝ) / (n : ℝ)) i) +
      (certClockContinuumMacroDensity ((k : ℝ) / (n : ℝ)) i - certClockContinuumMacroDensity t_clip i) by ring]
  refine (abs_add_le _ _).trans ?_
  have hSum : 640000 / (n : ℝ) + 320000 * (1 / (n : ℝ)) = 960000 / (n : ℝ) := by ring
  linarith

/-! ### 5. Exact Phase-1 and Phase-2 Continuum Density Identification at `t_exit` -/

/-- Canonical scaled continuum density at the end of Phase-2 stage `s < 594` (in certificate coordinates). -/
noncomputable def rhoTildeStageActual (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    gridDensity 400 10000 (gridTreeToArray 400 (CanonicalPhase2Grid.stageGrid s)) p

/-- Exact evaluation of `finiteCellDensity Finset.univ fixedMacroPoly a` at any `z ∈ [0, 1)²`. -/
private lemma finiteCellDensity_fixedMacro_eval (a : FixedMacroKey → ℝ) (z : ℝ × ℝ) :
    finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly a z =
      if 0 ≤ z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2 ∧ z.2 < 1 then a (fixedMacroKeyOfReal z) else 0 := by
  by_cases hz : 0 ≤ z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2 ∧ z.2 < 1
  · rw [if_pos hz]
    unfold finiteCellDensity
    rw [Finset.sum_eq_single (fixedMacroKeyOfReal z)]
    · simp [fixedMacroPoly, hz]
    · intro j _ hNe
      have hNot : z ∉ fixedMacroPoly j := fun hh => hNe hh.2.symm
      simp [hNot]
    · simp
  · rw [if_neg hz]
    unfold finiteCellDensity
    refine Finset.sum_eq_zero fun j _ => ?_
    have hNot : z ∉ fixedMacroPoly j := fun hh => hz hh.1
    simp [hNot]

private lemma phase1_slice_prod_eq :
    ((phase1SliceMassNum : ℝ) / (certMassDen : ℝ)) * ((80000 : ℝ) / 3) =
      ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) := by
  unfold phase1SliceMassNum certMassDen certScaleNum certScaleDen; norm_num

private lemma phase2_stage_prod_eq {s : ℕ} (hs : s < 594) (val : ℕ) :
    ((1999 * certStageMass s : ℕ) : ℝ) / (certMassDen : ℝ) *
      ((160000 : ℝ) * (val : ℝ) / (certStageMass s : ℝ)) =
      ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((val : ℝ) / 10000) := by
  have hm : (certStageMass s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (certStageMass_pos s hs).ne'
  unfold certMassDen certScaleNum certScaleDen
  push_cast
  field_simp [hm]
  ring

private lemma continuousStageDuration_of_le_left {l r t : ℝ} (h : t ≤ l) :
    continuousStageDuration l r t = 0 := by
  unfold continuousStageDuration
  rw [max_eq_left]
  exact sub_nonpos.mpr (le_trans (min_le_right r t) h)

private lemma continuousStageDuration_of_right_le {l r t : ℝ} (hlr : l ≤ r) (hrt : r ≤ t) :
    continuousStageDuration l r t = r - l := by
  unfold continuousStageDuration
  rw [min_eq_left hrt, max_eq_right (sub_nonneg.mpr hlr)]

/-- At Phase-1 exit time `t_exit(j₀)`, the continuous macro density is bounded pointwise by the
    exact scaled `phase1Density` certified in `Phase1Analytic.phase1_M400_complete`! -/
lemma certClock_phase1_le_phase1Density (j₀ : Fin 10000) (z : ℝ × ℝ) :
    let t_exit : ℝ := (unifiedCumMassNumNat (j₀.1 + 1) : ℝ) / (certMassDen : ℝ)
    let h : ℝ := ((j₀.1 + 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000)
    let ρ₁ : ℝ × ℝ → ℝ := fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
      phase1Density ((19960 : ℝ) / 10000) h p
    finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly
      (certClockContinuumMacroDensity t_exit) z ≤ ρ₁ z := by
  intro t_exit h ρ₁
  have hρ₁NN : 0 ≤ ρ₁ z := by
    dsimp only [ρ₁]; unfold certScaleNum certScaleDen phase1Density
    split_ifs <;> norm_num
  rw [finiteCellDensity_fixedMacro_eval]
  by_cases hz : 0 ≤ z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2 ∧ z.2 < 1
  · rw [if_pos hz]
    let i := fixedMacroKeyOfReal z
    have hExitEq : unifiedCumMassNumNat (j₀.1 + 1) = unifiedCumMassNum ⟨j₀.1 + 1, by omega⟩ :=
      (unifiedCumMassNum_eq_nat ⟨j₀.1 + 1, by omega⟩).symm
    have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
    have hTermZero : ∀ st : Fin 10594, j₀.1 < st.1 →
        continuousStageDuration ((unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ))
          ((unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ)) t_exit = 0 := by
      intro st hGt
      apply continuousStageDuration_of_le_left
      dsimp only [t_exit]; rw [hExitEq]
      apply div_le_div_of_nonneg_right _ hDenPos.le
      exact_mod_cast unifiedCumMassNum_strictMono.monotone
        (Fin.le_iff_val_le_val.mpr (by change j₀.1 + 1 ≤ st.1; omega))
    cases hSl : i.2 with
    | none =>
      have hVal0 : certClockContinuumMacroDensity t_exit i = 0 := by
        unfold certClockContinuumMacroDensity
        refine Finset.sum_eq_zero fun st _ => ?_
        by_cases hEarly : st.1 < 10000
        · unfold fixedMacroVelocity; rw [dif_pos hEarly, hSl]; simp
        · rw [hTermZero st (by omega), zero_mul]
      rw [hVal0]; exact hρ₁NN
    | some j' =>
      by_cases hjLe : j'.1 ≤ j₀.1
      · let st₀ : Fin 10594 := ⟨j'.1, by omega⟩
        have hEqSum : certClockContinuumMacroDensity t_exit i =
            ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000) := by
          unfold certClockContinuumMacroDensity
          rw [Finset.sum_eq_single st₀]
          · have hL : (unifiedCumMassNum st₀.castSucc : ℝ) / (certMassDen : ℝ) ≤
                (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast (unifiedCumMassNum_strictMono (Fin.castSucc_lt_succ (i := st₀))).le)
                hDenPos.le
            have hR : (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) ≤ t_exit := by
              dsimp only [t_exit]; rw [hExitEq]
              apply div_le_div_of_nonneg_right _ hDenPos.le
              exact_mod_cast unifiedCumMassNum_strictMono.monotone
                (Fin.le_iff_val_le_val.mpr (by change j'.1 + 1 ≤ j₀.1 + 1; omega))
            rw [continuousStageDuration_of_right_le hL hR, ← sub_div, unifiedCumMassNum_succ st₀]
            have hDiff : ((unifiedCumMassNum st₀.castSucc + unifiedStageMassNum st₀ : ℕ) : ℝ) -
                (unifiedCumMassNum st₀.castSucc : ℝ) = (phase1SliceMassNum : ℝ) := by
              push_cast; unfold unifiedStageMassNum
              have hLt : st₀.1 < 10000 := j'.2
              simp [hLt]
            rw [hDiff]
            have hVel : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass st₀ i = (80000 : ℝ) / 3 := by
              unfold fixedMacroVelocity; rw [dif_pos j'.2, hSl]; simp [st₀]
            rw [hVel, phase1_slice_prod_eq]
          · intro st _ hNe
            by_cases hEarly : st.1 < 10000
            · have hV0 : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass st i = 0 := by
                unfold fixedMacroVelocity; rw [dif_pos hEarly, hSl, if_neg]
                intro hEq; rw [Option.some.injEq] at hEq
                exact hNe (Fin.ext (by simpa [st₀] using congrArg Fin.val hEq.symm))
              rw [hV0, mul_zero]
            · rw [hTermZero st (by omega), zero_mul]
          · intro hAbs; exact (hAbs (Finset.mem_univ _)).elim
        rw [hEqSum]
        have hInRect : z ∈ fixedMacroPoly i := ⟨hz, rfl⟩
        rw [fixedMacroPoly_eq_rectangle] at hInRect
        have hyLt : z.2 < (macroPhaseYInterval i.2).2 := lt_of_lt_of_le hInRect.2.2 (min_le_right _ _)
        rw [hSl] at hyLt; unfold macroPhaseYInterval at hyLt; dsimp only at hyLt
        have hyLeH : z.2 ≤ h := by
          have hj1 : ((j'.1 : ℝ) + 1) ≤ ((j₀.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hjLe)
          dsimp only [h]; linarith
        dsimp only [ρ₁]; unfold phase1Density
        rw [if_pos hyLeH]
      · have hVal0 : certClockContinuumMacroDensity t_exit i = 0 := by
          unfold certClockContinuumMacroDensity
          refine Finset.sum_eq_zero fun st _ => ?_
          by_cases hEarly : st.1 < 10000
          · by_cases hEq : st.1 = j'.1
            · rw [hTermZero st (by omega), zero_mul]
            · have hV0 : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass st i = 0 := by
                unfold fixedMacroVelocity; rw [dif_pos hEarly, hSl, if_neg]
                intro hOpt; rw [Option.some.injEq] at hOpt
                exact hEq (congrArg Fin.val hOpt.symm)
              rw [hV0, mul_zero]
          · rw [hTermZero st (by omega), zero_mul]
        rw [hVal0]; exact hρ₁NN
  · rw [if_neg hz]; exact hρ₁NN

/-- Exact `alphaRho` bound for `t_exit` of ANY Phase-1 cell, directly via `phase1_M400_complete`! -/
lemma certClock_phase1_alphaRho_lt (j₀ : Fin 10000) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hyLo : (j₀.1 : ℝ) * (((150 : ℝ) / 400) / 10000) ≤ y)
    (hyHi : y ≤ ((j₀.1 + 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000)) :
    let t_exit : ℝ := (unifiedCumMassNumNat (j₀.1 + 1) : ℝ) / (certMassDen : ℝ)
    alphaRho (finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly
      (certClockContinuumMacroDensity t_exit)) x y < 1 - certEps0 := by
  intro t_exit
  let h : ℝ := ((j₀.1 + 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000)
  let c₁ : ℝ := ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((19960 : ℝ) / 10000)
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) h
  let ρ₁ : ℝ × ℝ → ℝ := fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) *
    phase1Density ((19960 : ℝ) / 10000) h p
  have hh0 : 0 ≤ h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by
    have hj : ((j₀.1 + 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast Nat.succ_le_of_lt j₀.2
    dsimp only [h]; linarith
  have hρ₁Ext : extendZero ρ₁ = extendZero (finiteCellDensity ({()} : Finset Unit) (fun _ => R) (fun _ => c₁)) := by
    funext ⟨u, v⟩
    unfold extendZero
    simp only [ρ₁, finiteCellDensity, Finset.sum_singleton, R, Set.indicator, Set.mem_prod, Set.mem_Icc,
      phase1Density, c₁]
    by_cases hSq : 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1
    · rw [if_pos hSq, if_pos hSq]
      by_cases hvh : v ≤ h
      · rw [if_pos hvh, if_pos ⟨⟨hSq.1, hSq.2.1⟩, ⟨hSq.2.2.1, hvh⟩⟩, mul_one]
      · rw [if_neg hvh, if_neg (fun hh => hvh hh.2.2), mul_zero, mul_zero]
    · rw [if_neg hSq, if_neg hSq]
  have hRBox : ∀ _ : Unit, ∀ z ∈ R, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun _ z hz =>
    ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2.trans hh1⟩
  have hRConv : ∀ _ : Unit, Convex ℝ R := fun _ => (convex_Icc _ _).prod (convex_Icc _ _)
  have hRMeas : ∀ _ : Unit, MeasurableSet R := fun _ => measurableSet_Icc.prod measurableSet_Icc
  have hLe : alphaRho (finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly
      (certClockContinuumMacroDensity t_exit)) x y ≤ alphaRho ρ₁ x y := by
    apply alphaRho_finiteCell_le_of_pointwise Finset.univ fixedMacroPoly _ fixedMacroPoly_convex
      fixedMacroPoly_measurable fixedMacroPoly_box ρ₁ x y
    · intro z
      rw [finiteCellDensity_fixedMacro_eval]
      split_ifs
      · exact certClockContinuumMacroDensity_nonneg _ _
      · exact le_rfl
    · exact certClock_phase1_le_phase1Density j₀
    · intro s; rw [hρ₁Ext]; exact finiteCellDensity_pH_integrable _ _ _ hRMeas hRBox x y s
    · intro s; rw [hρ₁Ext]; exact finiteCellDensity_pV_integrable _ _ _ hRMeas hRBox x y s
    · have hpHEq : ∀ s, pH ρ₁ x y s = pH (finiteCellDensity ({()} : Finset Unit) (fun _ => R) (fun _ => c₁)) x y s :=
        fun s => by unfold pH; rw [hρ₁Ext]
      have hpVEq : ∀ s, pV ρ₁ x y s = pV (finiteCellDensity ({()} : Finset Unit) (fun _ => R) (fun _ => c₁)) x y s :=
        fun s => by unfold pV; rw [hρ₁Ext]
      simp_rw [hpHEq, hpVEq]
      have hH := sector_indicator_product_bv false R R (hRConv ()) (hRConv ()) (hRMeas ()) (hRMeas ())
        (hRBox ()) (hRBox ()) x y Set.univ
      have hV := sector_indicator_product_bv true R R (hRConv ()) (hRConv ()) (hRMeas ()) (hRMeas ())
        (hRBox ()) (hRBox ()) x y Set.univ
      simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
      have hEqS : (fun s => pH (finiteCellDensity ({()} : Finset Unit) (fun _ => R) (fun _ => c₁)) x y s ^ 2 +
          pV (finiteCellDensity ({()} : Finset Unit) (fun _ => R) (fun _ => c₁)) x y s ^ 2) =
          fun s => (c₁ * c₁) * (pH (R.indicator fun _ => 1) x y s * pH (R.indicator fun _ => 1) x y s +
                                pV (R.indicator fun _ => 1) x y s * pV (R.indicator fun _ => 1) x y s) := by
        funext s
        rw [finiteCellDensity_horizontal_chord _ _ _ hRMeas hRBox,
            finiteCellDensity_vertical_chord _ _ _ hRMeas hRBox]
        simp; ring
      rw [hEqS]; exact ((hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)).const_mul _
  have hP1 := (phase1_M400_complete (j := j₀.1 + 1) (by omega) j₀.2 hx0 hx1
    (by simpa [Nat.add_sub_cancel] using hyLo) hyHi).2
  exact lt_of_le_of_lt hLe hP1

/-- At Phase-2 exit time `t_exit(s)` (`s < 594`), the continuous macro density EQUALS the exact
    transposed stage-`s` grid density `rhoTildeStageActual s (z.2, z.1)` pointwise everywhere! -/
lemma certClock_phase2_eq_stageActual {s : ℕ} (hs : s < 594) :
    let t_exit : ℝ := (unifiedCumMassNumNat (10000 + (s + 1)) : ℝ) / (certMassDen : ℝ)
    finiteCellDensity (Finset.univ : Finset FixedMacroKey) fixedMacroPoly
      (certClockContinuumMacroDensity t_exit) = fun z => rhoTildeStageActual s (z.2, z.1) := by
  intro t_exit
  funext ⟨x, y⟩
  have hExitEq : unifiedCumMassNumNat (10000 + (s + 1)) = unifiedCumMassNum ⟨10000 + (s + 1), by omega⟩ :=
    (unifiedCumMassNum_eq_nat ⟨10000 + (s + 1), by omega⟩).symm
  have hDenPos : (0 : ℝ) < (certMassDen : ℝ) := by unfold certMassDen; norm_num
  rw [finiteCellDensity_fixedMacro_eval]
  unfold rhoTildeStageActual gridDensity
  by_cases hz : 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1
  · have hzSwap : 0 ≤ y ∧ y < 1 ∧ 0 ≤ x ∧ x < 1 := ⟨hz.2.2.1, hz.2.2.2, hz.1, hz.2.1⟩
    rw [if_pos hz, if_pos hzSwap]
    let i := fixedMacroKeyOfReal (x, y)
    have hIn : (x, y) ∈ fixedMacroPoly i := ⟨hz, rfl⟩
    have hEqX : Nat.floor (x * ((400 : ℕ) : ℝ)) = i.1.1.1 := by
      have hR := hIn; rw [fixedMacroPoly_eq_rectangle] at hR
      have := (coarse_grid_interval_iff i.1.1 hz.1).mpr hR.1
      rwa [mul_comm] at this
    have hEqY : Nat.floor (y * ((400 : ℕ) : ℝ)) = i.1.2.1 := by
      have hR := hIn; rw [fixedMacroPoly_eq_rectangle] at hR
      have hIy : y ∈ Set.Ico ((i.1.2.1 : ℝ) / 400) (((i.1.2.1 : ℝ) + 1) / 400) :=
        ⟨(le_max_left _ _).trans hR.2.1, lt_of_lt_of_le hR.2.2 (min_le_left _ _)⟩
      have := (coarse_grid_interval_iff i.1.2 hz.2.2.1).mpr hIy
      rwa [mul_comm] at this
    rw [hEqX, hEqY, gridTreeToArray_get _ i.1.2.2 i.1.1.2,
        CanonicalPhase2Grid.stageGrid_get s i.1.2.1 i.1.1.1 (by omega) (by omega)]
    unfold CanonicalPhase2Grid.stageCell
    simp only [i.1.2.2, i.1.1.2, and_self, ↓reduceIte]
    by_cases hy150 : i.1.2.1 < 150
    · rw [if_pos hy150]
      have hyLt38 : y < 3 / 8 := by
        have hR := hIn; rw [fixedMacroPoly_eq_rectangle] at hR
        have hyHi : y < ((i.1.2.1 : ℝ) + 1) / 400 := lt_of_lt_of_le hR.2.2 (min_le_left _ _)
        have h150 : (i.1.2.1 : ℝ) + 1 ≤ 150 := by exact_mod_cast hy150
        linarith
      have hSl : ∃ j' : Fin 10000, i.2 = some j' := by
        have hP : i.2 = phase1HorizSliceReal y := rfl
        rw [hP]; unfold phase1HorizSliceReal
        rw [dif_pos ⟨hz.2.2.1, hyLt38⟩]; exact ⟨_, rfl⟩
      rcases hSl with ⟨j', hj'⟩
      let st₀ : Fin 10594 := ⟨j'.1, by omega⟩
      unfold certClockContinuumMacroDensity
      rw [Finset.sum_eq_single st₀]
      · have hL : (unifiedCumMassNum st₀.castSucc : ℝ) / (certMassDen : ℝ) ≤
            (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (unifiedCumMassNum_strictMono (Fin.castSucc_lt_succ (i := st₀))).le)
            hDenPos.le
        have hR : (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) ≤ t_exit := by
          dsimp only [t_exit]; rw [hExitEq]
          apply div_le_div_of_nonneg_right _ hDenPos.le
          exact_mod_cast unifiedCumMassNum_strictMono.monotone
            (Fin.le_iff_val_le_val.mpr (by change j'.1 + 1 ≤ 10000 + (s + 1); omega))
        rw [continuousStageDuration_of_right_le hL hR, ← sub_div, unifiedCumMassNum_succ st₀]
        have hDiff : ((unifiedCumMassNum st₀.castSucc + unifiedStageMassNum st₀ : ℕ) : ℝ) -
            (unifiedCumMassNum st₀.castSucc : ℝ) = (phase1SliceMassNum : ℝ) := by
          push_cast; unfold unifiedStageMassNum; simp [st₀, j'.2]
        rw [hDiff]
        have hVel : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass st₀ i = (80000 : ℝ) / 3 := by
          unfold fixedMacroVelocity; rw [dif_pos j'.2, hj']; simp [st₀]
        rw [hVel, phase1_slice_prod_eq]; norm_num
      · intro st _ hNe
        have hV0 : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass st i = 0 := by
          unfold fixedMacroVelocity
          by_cases hEarly : st.1 < 10000
          · rw [dif_pos hEarly, hj', if_neg]
            intro hOpt; rw [Option.some.injEq] at hOpt
            exact hNe (Fin.ext (by simpa [st₀] using congrArg Fin.val hOpt.symm))
          · rw [dif_neg hEarly]; dsimp only
            rw [if_neg]; rintro ⟨h150, _⟩; omega
        rw [hV0, mul_zero]
      · intro hAbs; exact (hAbs (Finset.mem_univ _)).elim
    · rw [if_neg hy150]
      have hyGe38 : 3 / 8 ≤ y := by
        have hR := hIn; rw [fixedMacroPoly_eq_rectangle] at hR
        have hyLo : (i.1.2.1 : ℝ) / 400 ≤ y := (le_max_left _ _).trans hR.2.1
        have h150 : (150 : ℝ) ≤ (i.1.2.1 : ℝ) := by exact_mod_cast Nat.le_of_not_lt hy150
        linarith
      have hSlNone : i.2 = none := by
        have hP : i.2 = phase1HorizSliceReal y := rfl
        rw [hP]; unfold phase1HorizSliceReal
        rw [dif_neg (fun hh => not_lt_of_ge hyGe38 hh.2)]
      set batch := gridTreeGet certStageGrid i.1.2.1 i.1.1.1
      by_cases hB : 0 < batch ∧ batch ≤ s + 1
      · rw [if_pos hB]
        let st₀ : Fin 10594 := ⟨10000 + (batch - 1), by omega⟩
        unfold certClockContinuumMacroDensity
        rw [Finset.sum_eq_single st₀]
        · have hL : (unifiedCumMassNum st₀.castSucc : ℝ) / (certMassDen : ℝ) ≤
              (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast (unifiedCumMassNum_strictMono (Fin.castSucc_lt_succ (i := st₀))).le)
              hDenPos.le
          have hR : (unifiedCumMassNum st₀.succ : ℝ) / (certMassDen : ℝ) ≤ t_exit := by
            dsimp only [t_exit]; rw [hExitEq]
            apply div_le_div_of_nonneg_right _ hDenPos.le
            exact_mod_cast unifiedCumMassNum_strictMono.monotone
              (Fin.le_iff_val_le_val.mpr (by change 10000 + (batch - 1) + 1 ≤ 10000 + (s + 1); omega))
          rw [continuousStageDuration_of_right_le hL hR, ← sub_div, unifiedCumMassNum_succ st₀]
          have hNotEarly : ¬ st₀.1 < 10000 := by dsimp only [st₀]; omega
          have hSubEq : st₀.1 - 10000 = batch - 1 := by dsimp only [st₀]; omega
          have hDiff : ((unifiedCumMassNum st₀.castSucc + unifiedStageMassNum st₀ : ℕ) : ℝ) -
              (unifiedCumMassNum st₀.castSucc : ℝ) = ((1999 * certStageMass (batch - 1) : ℕ) : ℝ) := by
            unfold unifiedStageMassNum; rw [if_neg hNotEarly, hSubEq]; push_cast; ring
          rw [hDiff]
          have hVel : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass st₀ i =
              (160000 : ℝ) * (gridTreeGet certValGrid i.1.2.1 i.1.1.1 : ℝ) /
                (certStageMass (batch - 1) : ℝ) := by
            unfold fixedMacroVelocity; rw [dif_neg hNotEarly]; dsimp only
            rw [hSubEq, if_pos ⟨by omega, by change batch = batch - 1 + 1; omega⟩]
          rw [hVel, phase2_stage_prod_eq (by omega)]; norm_num
        · intro st _ hNe
          have hV0 : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass st i = 0 := by
            unfold fixedMacroVelocity
            by_cases hEarly : st.1 < 10000
            · rw [dif_pos hEarly, hSlNone]; simp
            · rw [dif_neg hEarly]; dsimp only; rw [if_neg]
              rintro ⟨_, hbEq⟩
              exact hNe (Fin.ext (by dsimp only [st₀]; change st.1 = 10000 + (batch - 1); omega))
          rw [hV0, mul_zero]
        · intro hAbs; exact (hAbs (Finset.mem_univ _)).elim
      · rw [if_neg hB]; norm_num
        unfold certClockContinuumMacroDensity
        refine Finset.sum_eq_zero fun st _ => ?_
        by_cases hEarly : st.1 < 10000
        · unfold fixedMacroVelocity; rw [dif_pos hEarly, hSlNone]; simp
        · by_cases hMatch : 150 ≤ i.1.2.1 ∧ gridTreeGet certStageGrid i.1.2.1 i.1.1.1 = st.1 - 10000 + 1
          · have hGt : 10000 + (s + 1) ≤ st.1 := by
              have hPos : 0 < batch := by change 0 < gridTreeGet certStageGrid i.1.2.1 i.1.1.1; omega
              have hGtS : s + 1 < batch := by omega
              change 10000 + (s + 1) ≤ st.1; omega
            have hZeroD : continuousStageDuration ((unifiedCumMassNum st.castSucc : ℝ) / (certMassDen : ℝ))
                ((unifiedCumMassNum st.succ : ℝ) / (certMassDen : ℝ)) t_exit = 0 := by
              apply continuousStageDuration_of_le_left
              dsimp only [t_exit]; rw [hExitEq]
              apply div_le_div_of_nonneg_right _ hDenPos.le
              exact_mod_cast unifiedCumMassNum_strictMono.monotone (Fin.le_iff_val_le_val.mpr hGt)
            rw [hZeroD, zero_mul]
          · have hV0 : fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass st i = 0 := by
              unfold fixedMacroVelocity; rw [dif_neg hEarly]; dsimp only; rw [if_neg hMatch]
            rw [hV0, mul_zero]
  · have hNotSwap : ¬ (0 ≤ y ∧ y < 1 ∧ 0 ≤ x ∧ x < 1) := fun hh => hz ⟨hh.2.2.1, hh.2.2.2, hh.1, hh.2.1⟩
    rw [if_neg hz, if_neg hNotSwap, mul_zero]

/-! ### 6. Corollary 4.3: Sharp Live-Window `q̂_sl` Lower Bound (`n^{-(1 - 0.96 ε₀)}`) -/

/-- Uniform macro-level step-derivative oscillation constant (strictly independent of `R0, M_dir, n`). -/
noncomputable def certMacroOscConst : ℝ :=
  40 * ((Fintype.card FixedMacroKey : ℝ) ^ 2) * (2 * 160000 * 480000)

/-- **Corollary 4.3 (`exists_params_sharp_qSl_lower`)**:
    Given ONLY the all-594-stage Phase-2 continuum subcriticality certificate `hPhase2Cert` on
    `CanonicalPhase2Grid.stageGrid s`, for any `R0 ≥ 1`, `C0 ≥ 0`, `uMax ≥ 0`, and any `η` obeying
    `0 < η ≤ min 1 (certEps0 / (100 * (20 * C0 * uMax * certMass + 1)))`:
    there exists an explicit `M_osc` (independent of `R0` and `n`) such that for EVERY `M_dir ≥ M_osc`,
    there exists `N_qSl` such that for EVERY `n ≥ N_qSl`, letting `RB2 = ⌊n^η⌋`, EVERY live cell
    `c : PaperRefinedCell R0` and EVERY live step `j + 1 ≤ paperRefinedCellExitTick n R0 c`
    (with `j + 1 ≤ ⌊certMass * n⌋`) satisfies:
    ```
      Real.exp (-((1 - 0.96 * certEps0) * Real.log n)) ≤ concreteQSlHatGen ... (j + 1) c
    ```
    discharging `hQSlLo` at the exact sharp exponent `1 - 0.96 * certEps0`! -/
theorem exists_params_sharp_qSl_lower
    (hPhase2Cert : ∀ s < 594, ∀ u < 400, ∀ v < 400,
      150 ≤ u → gridTreeGet certStageGrid u v = s + 1 →
      ∀ x y : ℝ, (u : ℝ) / 400 ≤ x → x < ((u : ℝ) + 1) / 400 →
                 (v : ℝ) / 400 ≤ y → y < ((v : ℝ) + 1) / 400 →
        alphaRho (rhoTildeStageActual s) x y < 1 - certEps0)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax)
    (heta0 : 0 ≤ eta1) (heta1 : eta1 ≤ 1)
    (hLowBudget : 20 * C0 * uMax * eta1 * certMass ≤ certEps0 / 100) :
    ∃ M_osc : ℕ, 0 < M_osc ∧ ∀ {R0 M_dir : ℕ}, 1 ≤ R0 → M_osc ≤ M_dir →
      ∃ N_qSl : ℕ, 3 ≤ N_qSl ∧ ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
        let RB2 : ℕ := Nat.floor ((n : ℝ) ^ eta1)
        ∀ c : PaperRefinedCell R0, paperRefinedCellIsLive R0 c →
          ∀ k : ℕ, k ≤ Nat.floor (certMass * (n : ℝ)) →
            k ≤ paperRefinedCellExitTick n R0 c →
            Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEpsLe1 : certEps0 ≤ 1 := by unfold certEps0; norm_num
  have hMassPos : (0 : ℝ) < certMass := by unfold certMass; norm_num
  let C_osc : ℝ := certMacroOscConst * certMass
  have hCoscNN : 0 ≤ C_osc := by dsimp only [C_osc]; unfold certMacroOscConst certMass; positivity
  let M_osc : ℕ := max 1 (Nat.ceil ((200 * C_osc / certEps0) ^ 2) + 1)
  refine ⟨M_osc, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun {R0 M_dir} hR0 hMGe => ?_⟩
  have hM : 0 < M_dir := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hMGe
  have hMPos : (0 : ℝ) < (M_dir : ℝ) := Nat.cast_pos.mpr hM
  have hOscM : certMass * (certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ))) ≤ certEps0 / 200 := by
    have hGe : ((200 * C_osc / certEps0) ^ 2) ≤ (M_dir : ℝ) := by
      have h1 : Nat.ceil ((200 * C_osc / certEps0) ^ 2) ≤ M_dir :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hMGe)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hSqrt : 200 * C_osc / certEps0 ≤ Real.sqrt (M_dir : ℝ) := by
      calc 200 * C_osc / certEps0 = Real.sqrt ((200 * C_osc / certEps0) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (M_dir : ℝ) := Real.sqrt_le_sqrt hGe
    have hSqPos : 0 < Real.sqrt (M_dir : ℝ) := Real.sqrt_pos.mpr hMPos
    have hRec : Real.sqrt (1 / (M_dir : ℝ)) = 1 / Real.sqrt (M_dir : ℝ) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hRec, show certMass * (certMacroOscConst * (1 / Real.sqrt (M_dir : ℝ))) =
          C_osc / Real.sqrt (M_dir : ℝ) by dsimp only [C_osc]; ring]
    rw [div_le_div_iff₀ hSqPos (by norm_num : (0 : ℝ) < 200)]
    have hMul := (div_le_iff₀ hEpsPos).mp hSqrt
    linarith
  -- Choose `N_qSl` large enough for: (1) clock Lipschitz `≤ ε/100`, (2) energy counting `≤ ε/100`,
  -- and (3) derivative counting oscillation `≤ ε/200`!
  let K_ref : ℝ := ((paperRefinedCellFinset R0 M_dir).card : ℝ)
  let C_clock : ℝ := 8 * 1280000 * 960000
  let C_cntE : ℝ := 290 * (K_ref * 320000) ^ 2
  let C_cntO : ℝ := certMass * (2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000)))
  let N_clk : ℕ := Nat.ceil (100 * C_clock / certEps0) + 1
  let L_log : ℝ := 200 * (C_cntE + C_cntO) / certEps0
  let N_log : ℕ := Nat.ceil (Real.exp L_log) + 3
  let N_qSl : ℕ := max 3 (max N_clk N_log)
  refine ⟨N_qSl, le_max_left _ _, fun n hnGe hn => ?_⟩
  intro RB2 c hLive k hkN hkEx
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
  have hn1 : 1 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hLogGe : L_log ≤ Real.log (n : ℝ) := by
    have hExpLe : Real.exp L_log ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_log) ≤ n := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnGe)
        dsimp only [N_log] at this; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    calc L_log = Real.log (Real.exp L_log) := (Real.log_exp L_log).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hExpLe
  have hkDivLeMass : (k : ℝ) / (n : ℝ) ≤ certMass :=
    (div_le_iff₀ hnPos).mpr (le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by positivity)))
  have hLowK : 20 * C0 * uMax * eta1 * ((k : ℝ) / (n : ℝ)) ≤ certEps0 / 100 :=
    le_trans (mul_le_mul_of_nonneg_left hkDivLeMass (by positivity)) hLowBudget
  -- Case split on whether cell `c` has any lattice points in `[n]²`
  by_cases hEmpty : (paperRefinedCellPts hn R0 M_dir c).Nonempty
  · rcases hEmpty with ⟨v, hvMem⟩
    have hvPoly : ((v.1.1 : ℝ) / (n : ℝ), (v.2.1 : ℝ) / (n : ℝ)) ∈ paperRefinedPoly R0 M_dir c := by
      have hEq : paperRefinedCellPts hn R0 M_dir c = latticeCellPts n (paperRefinedPoly R0 M_dir c) :=
        paperRefinedCellPts_eq_latticeCellPts hn R0 M_dir c
      rw [hEq] at hvMem; exact (Finset.mem_filter.mp hvMem).2
    -- 1. Uniform step-derivative oscillation bound `oscConst`
    let oscConst : ℝ := certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ)) +
      (2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000))) / Real.log (n : ℝ)
    have hOscPt : ∀ j < k, ∀ x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)),
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c x ≤
        concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v x + oscConst := by
      intro j hjk x hx
      have hjN : j ≤ Nat.floor (certMass * (n : ℝ)) := (lt_of_lt_of_le hjk hkN).le
      unfold concreteAlphaDiscDerivBarStepGen finsetMaxReal
      split_ifs with hNE
      swap
      · exact (hNE ⟨v, hvMem⟩).elim
      rw [Finset.sup'_le_iff]
      intro w hwMem
      have hwPoly : ((w.1.1 : ℝ) / (n : ℝ), (w.2.1 : ℝ) / (n : ℝ)) ∈ paperRefinedPoly R0 M_dir c := by
        rw [paperRefinedCellPts_eq_latticeCellPts hn R0 M_dir c] at hwMem
        exact (Finset.mem_filter.mp hwMem).2
      have hDiffCoord := paperRefinedPoly_coord_diff_le hR0 hM c hwPoly hvPoly
      let A := paperRefinedCellFinset R0 M_dir
      let uM : FixedMacroKey → ℝ :=
        fixedMacroVelocity (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j)
      let bM : FixedMacroKey → ℝ := fun m =>
        fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) n j m + x * uM m
      let wRef : PaperRefinedCell R0 → PaperRefinedCell R0 → ℝ := fun i l =>
        uM (refinedMacroKey i) * bM (refinedMacroKey l) + bM (refinedMacroKey i) * uM (refinedMacroKey l)
      have huBd (m : FixedMacroKey) : 0 ≤ uM m ∧ uM m ≤ 160000 :=
        ⟨fixedMacroVelocity_nonneg _ m, fixedMacroVelocity_le _ m⟩
      have hbBd (m : FixedMacroKey) : 0 ≤ bM m ∧ bM m ≤ 480000 := by
        let c0 : PaperRefinedCell 0 := ⟨m.1, m.2, fun _ => 0⟩
        have hr0 : 0 ≤ fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j m :=
          unifiedStepCellDensityGen_nonneg _ _ _ _ n j c0
        have hrLe : fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) n j m ≤ 320000 :=
          unifiedStepCellDensity_le hn hjN c0
        have hxLe1 : x ≤ 1 := hx.2.trans ((div_le_one hnPos).mpr (by exact_mod_cast hn))
        have hu1 := huBd m
        exact ⟨by dsimp only [bM]; nlinarith [hx.1], by dsimp only [bM]; nlinarith⟩
      have hSumRef : (∑ i ∈ A, ∑ l ∈ A, |wRef i l|) ≤ K_ref ^ 2 * (2 * 160000 * 480000) := by
        calc (∑ i ∈ A, ∑ l ∈ A, |wRef i l|)
            ≤ ∑ _i ∈ A, ∑ _l ∈ A, (2 * 160000 * 480000 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
              have h1 := huBd (refinedMacroKey i); have h2 := hbBd (refinedMacroKey l)
              have h3 := hbBd (refinedMacroKey i); have h4 := huBd (refinedMacroKey l)
              rw [abs_of_nonneg (by dsimp only [wRef]; exact add_nonneg (mul_nonneg h1.1 h2.1) (mul_nonneg h3.1 h4.1))]
              dsimp only [wRef]; nlinarith
          _ = K_ref ^ 2 * (2 * 160000 * 480000) := by
              simp [Finset.sum_const, nsmul_eq_mul, K_ref, A, pow_two]; ring
      have hTw := weightedBand3_refined_transfer hn1 R0 M_dir heta0 heta1 w A wRef
      have hTv := weightedBand3_refined_transfer hn1 R0 M_dir heta0 heta1 v A wRef
      have hMacroDiff :
          |∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
              (band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ)) -
               band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)))| ≤
            certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _i : FixedMacroKey, ∑ _l : FixedMacroKey,
              (2 * 160000 * 480000 : ℝ) * (40 * Real.sqrt (1 / (M_dir : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              have h1 := huBd i; have h2 := hbBd l; have h3 := hbBd i; have h4 := huBd l
              have hCoef : |uM i * bM l + bM i * uM l| ≤ 2 * 160000 * 480000 := by
                rw [abs_of_nonneg (add_nonneg (mul_nonneg h1.1 h2.1) (mul_nonneg h3.1 h4.1))]; nlinarith
              have hMod := fixedMacro_pairKernel_modulus i l (by positivity)
                ((div_le_one hMPos).mpr (by exact_mod_cast hM)) hDiffCoord.1 hDiffCoord.2
              exact mul_le_mul hCoef hMod (abs_nonneg _) (by positivity)
          _ = certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ)) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, certMacroOscConst, pow_two]; ring
      have hEqW : (∑ i ∈ A, ∑ l ∈ A, wRef i l *
          band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
            ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ))) =
          ∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
            band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l)
              ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ)) :=
        refined_bilinear_eq_fixed_macro R0 M_dir uM bM _ _
      have hEqV : (∑ i ∈ A, ∑ l ∈ A, wRef i l *
          band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))) =
          ∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
            band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l)
              ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) :=
        refined_bilinear_eq_fixed_macro R0 M_dir uM bM _ _
      have hDiffCont :
          |(1 - eta1) * (∑ i ∈ A, ∑ l ∈ A, wRef i l *
              band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
                ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ))) -
           (1 - eta1) * (∑ i ∈ A, ∑ l ∈ A, wRef i l *
              band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
                ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)))| ≤
          certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ)) := by
        rw [hEqW, hEqV, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr heta1)]
        have hSub : (∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
              band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ))) -
            (∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
              band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))) =
            ∑ i : FixedMacroKey, ∑ l : FixedMacroKey, (uM i * bM l + bM i * uM l) *
              (band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ)) -
               band3ContinuumPairKernel (fixedMacroPoly i) (fixedMacroPoly l) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [hSub]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hMacroDiff
      set SW : ℝ := (1 - eta1) * (∑ i ∈ A, ∑ l ∈ A, wRef i l *
          band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
            ((w.1.1 : ℝ) / (n : ℝ)) ((w.2.1 : ℝ) / (n : ℝ)))
      set SV : ℝ := (1 - eta1) * (∑ i ∈ A, ∑ l ∈ A, wRef i l *
          band3ContinuumPairKernel (paperRefinedPoly R0 M_dir i) (paperRefinedPoly R0 M_dir l)
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)))
      have hErrW := hTw.trans (mul_le_mul_of_nonneg_left hSumRef (by positivity))
      have hErrV := hTv.trans (mul_le_mul_of_nonneg_left hSumRef (by positivity))
      have hErrW' : concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 j w x - SW ≤
            (290 / Real.log (n : ℝ)) * (K_ref ^ 2 * (2 * 160000 * 480000)) := (abs_le.mp hErrW).2
      have hErrV' : -((290 / Real.log (n : ℝ)) * (K_ref ^ 2 * (2 * 160000 * 480000))) ≤
            concreteAlphaDiscDerivStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v x - SV := (abs_le.mp hErrV).1
      have hDiffC' : SW - SV ≤ certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ)) := (abs_le.mp hDiffCont).2
      have hAlgErr : 2 * ((290 / Real.log (n : ℝ)) * (K_ref ^ 2 * (2 * 160000 * 480000))) =
          (2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000))) / Real.log (n : ℝ) := by ring
      dsimp only [oscConst]
      linarith
    have hOscSum : (∑ _j ∈ Finset.range k, (1 / (n : ℝ)) * oscConst) ≤ certEps0 / 100 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (k : ℝ) * ((1 / (n : ℝ)) * oscConst) = ((k : ℝ) / (n : ℝ)) * oscConst by ring]
      have hOscNN : 0 ≤ oscConst := by dsimp only [oscConst]; unfold certMacroOscConst; positivity
      have hCntO : certMass * ((2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000))) / Real.log (n : ℝ)) ≤
          certEps0 / 200 := by
        rw [show certMass * ((2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000))) / Real.log (n : ℝ)) =
              C_cntO / Real.log (n : ℝ) by dsimp only [C_cntO]; ring]
        rw [div_le_div_iff₀ hLogPos (by norm_num : (0 : ℝ) < 200)]
        have h1 : 200 * C_cntO / certEps0 ≤ Real.log (n : ℝ) :=
          le_trans (div_le_div_of_nonneg_right (by dsimp only [C_cntE, C_cntO]; nlinarith [sq_nonneg (K_ref * 320000)]) hEpsPos.le) hLogGe
        have h2 := (div_le_iff₀ hEpsPos).mp h1
        linarith
      calc ((k : ℝ) / (n : ℝ)) * oscConst ≤ certMass * oscConst := mul_le_mul_of_nonneg_right hkDivLeMass hOscNN
        _ = certMass * (certMacroOscConst * Real.sqrt (1 / (M_dir : ℝ))) +
            certMass * ((2 * 290 * (K_ref ^ 2 * (2 * 160000 * 480000))) / Real.log (n : ℝ)) := by
              dsimp only [oscConst]; ring
        _ ≤ certEps0 / 200 + certEps0 / 200 := add_le_add hOscM hCntO
        _ = certEps0 / 100 := by ring
    -- 2. Discrete-energy-to-continuum transfer
    let A := paperRefinedCellFinset R0 M_dir
    let aRef := unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k (R0 := R0)
    let aMac := fixedMacroStepDensity (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k
    have hSumASq : (∑ i ∈ A, aRef i) ^ 2 ≤ (K_ref * 320000) ^ 2 := by
      have hSumA : (∑ i ∈ A, aRef i) ≤ K_ref * 320000 := by
        calc (∑ i ∈ A, aRef i) ≤ ∑ _i ∈ A, (320000 : ℝ) :=
              Finset.sum_le_sum fun i _ => unifiedStepCellDensity_le hn hkN i
          _ = K_ref * 320000 := by rw [Finset.sum_const, nsmul_eq_mul]
      have hNN : 0 ≤ ∑ i ∈ A, aRef i := Finset.sum_nonneg fun i _ => unifiedStepCellDensityGen_nonneg _ _ _ _ n k i
      nlinarith
    have hCounting : (290 / Real.log (n : ℝ)) * (∑ i ∈ A, aRef i) ^ 2 ≤ certEps0 / 100 := by
      calc (290 / Real.log (n : ℝ)) * (∑ i ∈ A, aRef i) ^ 2
          ≤ (290 / Real.log (n : ℝ)) * (K_ref * 320000) ^ 2 := mul_le_mul_of_nonneg_left hSumASq (by positivity)
        _ = C_cntE / Real.log (n : ℝ) := by dsimp only [C_cntE]; ring
        _ ≤ certEps0 / 100 := by
            rw [div_le_div_iff₀ hLogPos (by norm_num : (0 : ℝ) < 100)]
            have h1 : 200 * C_cntE / certEps0 ≤ Real.log (n : ℝ) :=
              le_trans (div_le_div_of_nonneg_right (by dsimp only [C_cntE, C_cntO]; nlinarith [hMassPos]) hEpsPos.le) hLogGe
            have h2 := (div_le_iff₀ hEpsPos).mp h1
            have hCENN : 0 ≤ C_cntE := by dsimp only [C_cntE]; positivity
            linarith
    have hTransfer := snapped_discrete_energy_continuum_transfer hn1 R0 M_dir heta0 heta1
      (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) v k
    have hDiscLe : discreteAlphaStepEnergy (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v ≤
        (1 - eta1) * alphaRho (finiteCellDensity Finset.univ fixedMacroPoly aMac)
          ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) + certEps0 / 100 := by
      have hRefEq : finiteCellDensity A (paperRefinedPoly R0 M_dir) aRef =
          finiteCellDensity Finset.univ fixedMacroPoly aMac :=
        refinedCellDensity_eq_fixedMacro R0 M_dir aMac
      have h := (abs_le.mp hTransfer).2.trans hCounting
      change discreteAlphaStepEnergy (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v -
        (1 - eta1) * alphaRho (finiteCellDensity A (paperRefinedPoly R0 M_dir) aRef)
          ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤ certEps0 / 100 at h
      rw [hRefEq] at h
      linarith
    -- 3. Clock snapping + exact Phase-1 / Phase-2 continuum certificate bound `≤ 1 - certEps0 + certEps0 / 100`
    have hClockLip : ∀ exitNum : ℕ, k ≤ certTick exitNum n →
        let t_exit : ℝ := (exitNum : ℝ) / (certMassDen : ℝ)
        alphaRho (finiteCellDensity Finset.univ fixedMacroPoly aMac)
          ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤
        alphaRho (finiteCellDensity Finset.univ fixedMacroPoly (certClockContinuumMacroDensity t_exit))
          ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) + certEps0 / 100 := by
      intro exitNum hkTick t_exit
      let t_clip : ℝ := min ((k : ℝ) / (n : ℝ)) t_exit
      have hErr (i : FixedMacroKey) : |aMac i - certClockContinuumMacroDensity t_clip i| ≤ 960000 / (n : ℝ) :=
        clipped_clock_macro_density_error hn hkN exitNum hkTick i
      have haMacLe (i : FixedMacroKey) : 0 ≤ aMac i ∧ aMac i ≤ 320000 := by
        let c0 : PaperRefinedCell 0 := ⟨i.1, i.2, fun _ => 0⟩
        exact ⟨unifiedStepCellDensityGen_nonneg _ _ _ _ n k c0, unifiedStepCellDensity_le hn hkN c0⟩
      have haMacBd (i : FixedMacroKey) : |aMac i| ≤ 1280000 := by
        rw [abs_of_nonneg (haMacLe i).1]; linarith [(haMacLe i).2]
      have hClipBd (i : FixedMacroKey) : |certClockContinuumMacroDensity t_clip i| ≤ 1280000 := by
        have h960 : 960000 / (n : ℝ) ≤ 960000 :=
          div_le_self (by norm_num) (by exact_mod_cast hn)
        have hSub := (abs_le.mp (hErr i)).1
        rw [abs_of_nonneg (certClockContinuumMacroDensity_nonneg _ _)]
        linarith [(haMacLe i).2, hSub, h960]
      have hLip := alphaRho_finiteCell_diff_le Finset.univ fixedMacroPoly aMac
        (certClockContinuumMacroDensity t_clip) fixedMacroPoly_convex fixedMacroPoly_measurable
        fixedMacroPoly_box (M := 1280000) (D := 960000 / (n : ℝ)) (by norm_num) (by positivity)
        (fun z => by
          rw [finiteCellDensity_fixedMacro_eval]
          split_ifs
          · exact haMacBd _
          · norm_num)
        (fun z => by
          rw [finiteCellDensity_fixedMacro_eval]
          split_ifs
          · exact hClipBd _
          · norm_num)
        (fun z => by
          rw [finiteCellDensity_fixedMacro_eval, finiteCellDensity_fixedMacro_eval]
          split_ifs
          · exact hErr _
          · simp; positivity)
        ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ))
      have hClkEps : 8 * 1280000 * (960000 / (n : ℝ)) ≤ certEps0 / 100 := by
        have hGe : 100 * C_clock / certEps0 ≤ (n : ℝ) := by
          have h1 : Nat.ceil (100 * C_clock / certEps0) ≤ n := by
            have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnGe)
            dsimp only [N_clk] at this; omega
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        have hMul := (div_le_iff₀ hEpsPos).mp hGe
        rw [show 8 * (1280000 : ℝ) * (960000 / (n : ℝ)) = C_clock / (n : ℝ) by dsimp only [C_clock]; ring]
        rw [div_le_div_iff₀ hnPos (by norm_num : (0 : ℝ) < 100)]
        linarith
      have hMono : alphaRho (finiteCellDensity Finset.univ fixedMacroPoly (certClockContinuumMacroDensity t_clip))
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤
          alphaRho (finiteCellDensity Finset.univ fixedMacroPoly (certClockContinuumMacroDensity t_exit))
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) := by
        apply alphaRho_finiteCell_le_of_pointwise Finset.univ fixedMacroPoly _ fixedMacroPoly_convex
          fixedMacroPoly_measurable fixedMacroPoly_box _ _ _
        · intro z
          rw [finiteCellDensity_fixedMacro_eval]
          split_ifs
          · exact certClockContinuumMacroDensity_nonneg _ _
          · exact le_rfl
        · intro z
          rw [finiteCellDensity_fixedMacro_eval, finiteCellDensity_fixedMacro_eval]
          split_ifs
          · exact certClockContinuumMacroDensity_mono_time (min_le_right _ _) _
          · exact le_rfl
        · intro s; exact finiteCellDensity_pH_integrable _ _ _ fixedMacroPoly_measurable fixedMacroPoly_box _ _ s
        · intro s; exact finiteCellDensity_pV_integrable _ _ _ fixedMacroPoly_measurable fixedMacroPoly_box _ _ s
        · have hEqS : (fun s => pH (finiteCellDensity Finset.univ fixedMacroPoly (certClockContinuumMacroDensity t_exit))
              ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s ^ 2 +
            pV (finiteCellDensity Finset.univ fixedMacroPoly (certClockContinuumMacroDensity t_exit))
              ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s ^ 2) =
            ∑ i : FixedMacroKey, ∑ l : FixedMacroKey, fun s =>
              certClockContinuumMacroDensity t_exit i * certClockContinuumMacroDensity t_exit l *
                (pH ((fixedMacroPoly i).indicator fun _ => 1) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s *
                 pH ((fixedMacroPoly l).indicator fun _ => 1) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s +
                 pV ((fixedMacroPoly i).indicator fun _ => 1) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s *
                 pV ((fixedMacroPoly l).indicator fun _ => 1) ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) s) := by
            funext s
            simp only [Finset.sum_apply,
              finiteCellDensity_horizontal_chord _ _ _ fixedMacroPoly_measurable fixedMacroPoly_box,
              finiteCellDensity_vertical_chord _ _ _ fixedMacroPoly_measurable fixedMacroPoly_box,
              pow_two, Finset.sum_mul]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => by ring
          rw [hEqS]
          refine IntervalIntegrable.sum _ fun i _ => IntervalIntegrable.sum _ fun l _ => ?_
          have hH := sector_indicator_product_bv false (fixedMacroPoly i) (fixedMacroPoly l)
            (fixedMacroPoly_convex i) (fixedMacroPoly_convex l) (fixedMacroPoly_measurable i)
            (fixedMacroPoly_measurable l) (fixedMacroPoly_box i) (fixedMacroPoly_box l)
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) Set.univ
          have hV := sector_indicator_product_bv true (fixedMacroPoly i) (fixedMacroPoly l)
            (fixedMacroPoly_convex i) (fixedMacroPoly_convex l) (fixedMacroPoly_measurable i)
            (fixedMacroPoly_measurable l) (fixedMacroPoly_box i) (fixedMacroPoly_box l)
            ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) Set.univ
          simp only [Bool.false_eq_true, ↓reduceIte] at hH hV
          exact ((hH.2.2 (-1) 1).add (hV.2.2 (-1) 1)).const_mul _
      linarith [(abs_le.mp hLip).2]
    have hCertBound : alphaRho (finiteCellDensity Finset.univ fixedMacroPoly aMac)
        ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤ 1 - certEps0 + certEps0 / 100 := by
      have hvBox := paperRefinedPoly_subset_unitSquare R0 M_dir c hvPoly
      have hvMac : ((v.1.1 : ℝ) / (n : ℝ), (v.2.1 : ℝ) / (n : ℝ)) ∈ fixedMacroPoly (refinedMacroKey c) := by
        refine ⟨⟨hvBox.1.1, hvBox.1.2, hvBox.2.1, hvBox.2.2⟩, ?_⟩
        rw [← refinedMacroKey_ofReal R0 M_dir, hvPoly.2.2.2.2]
      rw [fixedMacroPoly_eq_rectangle] at hvMac
      cases hSl : c.phase1Slice with
      | some j₀ =>
        unfold paperRefinedCellExitTick at hkEx; rw [hSl] at hkEx
        have hC := hClockLip (unifiedCumMassNumNat (j₀.1 + 1)) hkEx
        have hyLo : (j₀.1 : ℝ) * (((150 : ℝ) / 400) / 10000) ≤ (v.2.1 : ℝ) / (n : ℝ) := by
          have := (le_max_right _ _).trans hvMac.2.1
          change (macroPhaseYInterval c.phase1Slice).1 ≤ _ at this
          rw [hSl] at this; unfold macroPhaseYInterval at this; dsimp only at this; linarith
        have hyHi : (v.2.1 : ℝ) / (n : ℝ) ≤ ((j₀.1 + 1 : ℕ) : ℝ) * (((150 : ℝ) / 400) / 10000) := by
          have := lt_of_lt_of_le hvMac.2.2 (min_le_right _ _)
          change _ < (macroPhaseYInterval c.phase1Slice).2 at this
          rw [hSl] at this; unfold macroPhaseYInterval at this; dsimp only at this
          push_cast; linarith
        have hP1 := certClock_phase1_alphaRho_lt j₀ hvBox.1.1 hvBox.1.2.le hyLo hyHi
        linarith
      | none =>
        unfold paperRefinedCellIsLive at hLive; rw [hSl] at hLive
        unfold paperRefinedCellExitTick at hkEx; rw [hSl] at hkEx
        rcases hLive with ⟨h150, hsPos, hsLe⟩
        set sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
        set s := sCell - 1
        have hsLt : s < 594 := by omega
        have hSucc : s + 1 = sCell := by omega
        have hC := hClockLip (unifiedCumMassNumNat (10000 + sCell)) hkEx
        have hEqP2 := certClock_phase2_eq_stageActual hsLt
        rw [hSucc] at hEqP2
        dsimp only at hC hEqP2
        rw [hEqP2, alphaRho_swap] at hC
        have hxLo : (c.coarseCell.1.1 : ℝ) / 400 ≤ (v.1.1 : ℝ) / (n : ℝ) := hvMac.1.1
        have hxHi : (v.1.1 : ℝ) / (n : ℝ) < ((c.coarseCell.1.1 : ℝ) + 1) / 400 := hvMac.1.2
        have hyLo : (c.coarseCell.2.1 : ℝ) / 400 ≤ (v.2.1 : ℝ) / (n : ℝ) := (le_max_left _ _).trans hvMac.2.1
        have hyHi : (v.2.1 : ℝ) / (n : ℝ) < ((c.coarseCell.2.1 : ℝ) + 1) / 400 := lt_of_lt_of_le hvMac.2.2 (min_le_left _ _)
        have hP2 := hPhase2Cert s hsLt c.coarseCell.2.1 c.coarseCell.2.2 c.coarseCell.1.1 c.coarseCell.1.2
          h150 (by omega) ((v.2.1 : ℝ) / (n : ℝ)) ((v.1.1 : ℝ) / (n : ℝ)) hyLo hyHi hxLo hxHi
        linarith
    -- 4. Combine all 4 `certEps0 / 100` budgets via `concreteAlphaTotGen_le_discreteEnergy_add_osc`!
    have hScaledCert : (1 - eta1) * alphaRho (finiteCellDensity Finset.univ fixedMacroPoly aMac)
        ((v.1.1 : ℝ) / (n : ℝ)) ((v.2.1 : ℝ) / (n : ℝ)) ≤ 1 - certEps0 + certEps0 / 100 := by
      have h1 := mul_le_mul_of_nonneg_left hCertBound (sub_nonneg.mpr heta1)
      have hNN : 0 ≤ 1 - certEps0 + certEps0 / 100 := by linarith
      exact h1.trans (mul_le_of_le_one_left hNN (by linarith))
    have hTot := concreteAlphaTotGen_le_discreteEnergy_add_osc
      (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
      hn R0 M_dir RB2 k C0 uMax eta1 c v (fun _ => oscConst) hOscPt
    have hAlphaLe : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ≤
        1 - (96 / 100 : ℝ) * certEps0 := by linarith
    exact (concreteQSlHatGen_ge_of_alphaTot_le (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c hAlphaLe).2
  · -- Empty cell `c`: `concreteAlphaDiscDerivBarStepGen = 0`, so `concreteAlphaTotGen ≤ certEps0 / 100`!
    have hBarZero : ∀ j ∈ Finset.range k, ∀ x : ℝ,
        concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c x = 0 := fun j _ x => by
      unfold concreteAlphaDiscDerivBarStepGen finsetMaxReal
      rw [dif_neg hEmpty]
    have hAlphaLe : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c ≤
        1 - (96 / 100 : ℝ) * certEps0 := by
      unfold concreteAlphaTotGen
      have hSum0 : (∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
          concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c x) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp_rw [hBarZero j hj]; simp
      rw [hSum0, zero_add]
      linarith
    exact (concreteQSlHatGen_ge_of_alphaTot_le (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c hAlphaLe).2

end NoThreeInLine.Closure

