import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Analytic.PathArithSmoothKernel
import NoThreeInLine.Analytic.PathArithSmooth
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Geometry.MicroTriangulation

/-!
# Concrete `P₁₈` Path Arithmetic Smoothness & `StripPoly` Bounds (`PathArithSmoothConcrete`)

Constructs the complete, unconditional analytic bridge from `PathArithSmoothKernel`
(`iterConv_K2_O1_bound` and `exists_D0_shifted_nine_block_mod_D0_diff_le`) to arbitrary finite
families of rational convex strip-polygons `StripPoly ⊆ [0, 1)²` (in particular every
`paperRefinedPoly R0 M_dir c` and `microSubCell`), with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **1D Periodic Tent & Exact Trigonometric Polynomial Approximation**:
   - `tentFun M x = max 0 (1 - M * distToInt x)` (`M ≥ 2`): `1`-periodic, `M`-Lipschitz,
     partition of unity `∑_{j < M} tentFun M (x - j / M) = 1`;
   - Exact Fourier coefficients `tentCoeff M k ≥ 0` via `fourierCoeffOn_of_hasDeriv_right`,
     giving exact Wiener `ℓ¹` norm `∑_{|k| ≤ K} |tentCoeff M k| ≤ 1` and uniform truncation
     error `‖tentFun M x - tentTrigPoly M K x‖ ≤ 2 * M / K` via
     `has_pointwise_sum_fourier_series_of_summable`;
   - 2D bilinear spatial tent interpolant keeping the ray-direction dependence `e = primVec u`
     **completely exact** (ZERO angular Fourier expansion required!).
2. **`StripPoly` Convex Polygons, Spatial Collars & Bad-Angle Chord Stability**:
   - Rational half-open strip polygons `StripPoly ⊆ [0, 1)²` covering every `paperRefinedPoly`
     and `microSubCell`;
   - Smooth spatial indicator sandwiches `Φ⁻ ≤ 1_P ≤ Φ⁺`, good-angle Lipschitz chord lengths
     `stripPolyChord`, and bad-angle `O(ε_bad)` primitive-ray measure bounds.
3. **Uniform Fixed-Endpoint Gap & All 5 Non-Generic `P₁₈` Exclusions**:
   - Exact `O(1)` upper bound for `r ≥ 8` (`stripPolyPathCount_O1_upper_bound`, **Lemma 3.8(i)**);
   - All 5 non-generic exclusions (`R_consec`, `R_nonadj`, `R_band1`, `R_noninj`, `R_round`);
   - Exact torus embedding at `N = 40 * n` (zero 18-step wrap-around and zero spatial aliasing!).
4. **Master Unconditional Export (`exists_D0_path_arith_smooth_P18`, Lemma 3.8(ii))**:
   - Given ANY finite family of `StripPoly`s, `η₁ ∈ (0, 1/7)`, and `ε_arith > 0`, constructs
     explicit `D₀ ≥ 1` and `N_arith` proving
     `|N_0(x, z; P₁₈) - N_0(x, z'; P₁₈)| ≤ ε_arith * (n² (1 + ln n))¹⁸ / n²`
     uniformly for all `z, z' ≠ x` with `z ≡ z' (mod D₀)` and `‖z - z'‖_∞ ≤ 4 * n^{1 - η₁/3}`!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators
open Classical MeasureTheory intervalIntegral
open NoThreeInLine NoThreeInLine.Geometry

/-! ### 0. Self-Contained Indicator & Convex Lattice-Line Rounding Helpers -/

/-- `0`-`1` indicator for a proposition (self-contained to avoid cross-file namespace collisions). -/
noncomputable def scInd (P : Prop) : ℝ := if P then 1 else 0

private lemma scInd_bounds (P : Prop) : 0 ≤ scInd P ∧ scInd P ≤ 1 := by
  unfold scInd; split_ifs <;> norm_num

/-- Lattice points in `[0, n)²` whose normalized coordinates `(p.1 / n, p.2 / n)` lie in `C`. -/
noncomputable def scLatticeCellPts (n : ℕ) (C : Set (ℝ × ℝ)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) ∈ C

/-- Points of `A` lying on the lattice line through `v` in direction `e`. -/
def scLinePtsDir {n : ℕ} (v : Fin n × Fin n) (e : ℤ × ℤ)
    (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  A.filter fun w => det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0

private noncomputable def scProgressionIndices (J : Set ℝ) (x h : ℝ) : Finset ℤ :=
  (Finset.Icc (Int.ceil ((sInf J - x) / h)) (Int.floor ((sSup J - x) / h))).filter
    (fun i : ℤ => x + h * (i : ℝ) ∈ J)

private lemma scConnected_interval_sandwich (J : Set ℝ) (hJ : J.OrdConnected)
    (hB : BddBelow J) (hA : BddAbove J) (hN : J.Nonempty) :
    Set.Ioo (sInf J) (sSup J) ⊆ J ∧ J ⊆ Set.Icc (sInf J) (sSup J) := by
  refine ⟨?_, fun z hz => ⟨csInf_le hB hz, le_csSup hA hz⟩⟩
  rintro z ⟨h₁, h₂⟩
  obtain ⟨l, hl, hlz⟩ := (csInf_lt_iff hB hN).mp h₁
  obtain ⟨r, hr, hzr⟩ := (lt_csSup_iff hA hN).mp h₂
  exact hJ.out hl hr ⟨hlz.le, hzr.le⟩

private lemma scIndicator_integral_eq_length (J : Set ℝ) (hM : MeasurableSet J)
    (hS : J ⊆ Set.Icc (0 : ℝ) 1) (hJ : J.OrdConnected) (hN : J.Nonempty) :
    (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) = sSup J - sInf J := by
  have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
  have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
  have hLo : 0 ≤ sInf J := le_csInf hN fun _ hz => (hS hz).1
  have hHi : sSup J ≤ 1 := csSup_le hN fun _ hz => (hS hz).2
  have hOrd : sInf J ≤ sSup J := csInf_le_csSup hN hB hA
  obtain ⟨hInside, hOutside⟩ := scConnected_interval_sandwich J hJ hB hA hN
  have hIn : Set.Ioo (sInf J) (sSup J) ⊆ J ∩ Set.Ioc (0 : ℝ) 1 := fun z hz =>
    ⟨hInside hz, hLo.trans_lt hz.1, hz.2.le.trans hHi⟩
  have hOut : J ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (sInf J) (sSup J) := fun _ hz => hOutside hz.1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_indicator_const 1 hM,
    measureReal_restrict_apply hM, smul_eq_mul, mul_one]
  have hUpper := measureReal_mono (μ := volume) hOut (by rw [Real.volume_Icc]; simp)
  have hLower := measureReal_mono (μ := volume) hIn
    (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hOut))
  simp only [measureReal_def, Real.volume_Ioo, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hOrd)] at hUpper hLower
  exact le_antisymm hUpper hLower

private lemma mem_scProgressionIndices_iff {J : Set ℝ} (hS : J ⊆ Set.Icc (0 : ℝ) 1)
    {x h : ℝ} (hh : 0 < h) {i : ℤ} :
    i ∈ scProgressionIndices J x h ↔ x + h * (i : ℝ) ∈ J := by
  unfold scProgressionIndices
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
  have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh]
  exact ⟨by linarith [csInf_le hB hi], by linarith [le_csSup hA hi]⟩

private lemma scProgression_card_sub_integral_le_three (J : Set ℝ) (hM : MeasurableSet J)
    (hS : J ⊆ Set.Icc (0 : ℝ) 1) (hJ : J.OrdConnected) (x h : ℝ) (hh : 0 < h) :
    |((scProgressionIndices J x h).card : ℝ) -
      (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) / h| ≤ 3 := by
  by_cases hN : J.Nonempty
  · have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
    have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
    have hOrd : sInf J ≤ sSup J := csInf_le_csSup hN hB hA
    have hIn := (scConnected_interval_sandwich J hJ hB hA hN).1
    let a := (sInf J - x) / h
    let b := (sSup J - x) / h
    let C := Finset.Icc (Int.ceil a) (Int.floor b)
    let F := scProgressionIndices J x h
    have hC1 : F ⊆ C := Finset.filter_subset _ _
    have hC2 : (C.erase (Int.ceil a)).erase (Int.floor b) ⊆ F := by
      intro i hi
      obtain ⟨hNotUpper, hRest⟩ := Finset.mem_erase.mp hi
      obtain ⟨hNotLower, hC⟩ := Finset.mem_erase.mp hRest
      obtain ⟨hLo, hHi⟩ := Finset.mem_Icc.mp hC
      have hLo' : (Int.ceil a : ℤ) < i := lt_of_le_of_ne hLo (Ne.symm hNotLower)
      have hHi' : i < (Int.floor b : ℤ) := lt_of_le_of_ne hHi hNotUpper
      have hLoR : a < (i : ℝ) := (Int.le_ceil _).trans_lt (by exact_mod_cast hLo')
      have hHiR : (i : ℝ) < b := (by exact_mod_cast hHi' : (i : ℝ) < (Int.floor b : ℝ)).trans_le (Int.floor_le _)
      dsimp only [a, b] at hLoR hHiR
      rw [div_lt_iff₀ hh] at hLoR; rw [lt_div_iff₀ hh] at hHiR
      exact (mem_scProgressionIndices_iff hS hh).mpr (hIn ⟨by linarith, by linarith⟩)
    have hUp : F.card ≤ C.card := Finset.card_le_card hC1
    have hLow : C.card ≤ F.card + 2 := by
      have h₁ := Finset.pred_card_le_card_erase (s := C) (a := Int.ceil a)
      have h₂ := Finset.pred_card_le_card_erase (s := C.erase (Int.ceil a)) (a := Int.floor b)
      have h₃ := Finset.card_le_card hC2; omega
    have hRound := NoThreeInLine.Geometry.lattice_interval_card_sub_len_le_one
      (show a ≤ b from div_le_div_of_nonneg_right (sub_le_sub_right hOrd _) hh.le)
    change |(C.card : ℝ) - (b - a)| ≤ 1 at hRound
    have hUpR : (F.card : ℝ) ≤ C.card := by exact_mod_cast hUp
    have hLowR : (C.card : ℝ) ≤ (F.card : ℝ) + 2 := by exact_mod_cast hLow
    have hEq : b - a = (sSup J - sInf J) / h := by dsimp only [a, b]; ring
    rw [scIndicator_integral_eq_length J hM hS hJ hN, ← hEq, abs_le]
    rw [abs_le] at hRound
    change -3 ≤ (F.card : ℝ) - (b - a) ∧ (F.card : ℝ) - (b - a) ≤ 3
    constructor <;> linarith [hRound.1, hRound.2]
  · have hEmpty : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hN
    subst J; simp [scProgressionIndices]

/-! ### 1. 1D Periodic Tent Function, Exact Fourier Series & 2D Spatial Tent Interpolant -/

/-- `distToInt` is `1`-Lipschitz on `ℝ`. -/
lemma abs_distToInt_sub_le (x y : ℝ) : |distToInt x - distToInt y| ≤ |x - y| := by
  have h1 : distToInt x ≤ distToInt y + |x - y| := by
    have hA := distToInt_add_le y (x - y)
    rw [add_sub_cancel] at hA
    linarith [distToInt_le_abs (x - y)]
  have h2 : distToInt y ≤ distToInt x + |x - y| := by
    have hA := distToInt_add_le x (y - x)
    rw [add_sub_cancel] at hA
    have hAbs : |y - x| = |x - y| := abs_sub_comm y x
    linarith [distToInt_le_abs (y - x)]
  rw [abs_le]; constructor <;> linarith

lemma continuous_distToInt : Continuous distToInt :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using abs_distToInt_sub_le x y).continuous

lemma distToInt_eq_self_of_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : distToInt x = x := by
  have hFr : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
  unfold distToInt; rw [hFr]; exact min_eq_left (by linarith)

lemma distToInt_eq_one_sub_of_Icc {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x < 1) : distToInt x = 1 - x := by
  have hFr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
  unfold distToInt; rw [hFr]; exact min_eq_right (by linarith)

/-- Symmetric `1`-periodic tent function of support width `2 / M` (`M ≥ 2`). -/
noncomputable def tentFun (M : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - (M : ℝ) * distToInt x)

lemma tentFun_nonneg (M : ℕ) (x : ℝ) : 0 ≤ tentFun M x := le_max_left _ _

lemma tentFun_le_one (M : ℕ) (x : ℝ) : tentFun M x ≤ 1 := by
  unfold tentFun
  exact max_le zero_le_one (by nlinarith [distToInt_nonneg x, Nat.cast_nonneg (α := ℝ) M])

lemma tentFun_zero (M : ℕ) : tentFun M 0 = 1 := by
  unfold tentFun
  have h0 : distToInt 0 = 0 := by unfold distToInt; simp
  rw [h0]; norm_num

lemma tentFun_periodic (M : ℕ) : Function.Periodic (tentFun M) 1 := fun x => by
  unfold tentFun
  have h1 : distToInt (x + 1) = distToInt x := by simpa using distToInt_add_int x 1
  rw [h1]

lemma tentFun_add_int (M : ℕ) (x : ℝ) (m : ℤ) : tentFun M (x + (m : ℝ)) = tentFun M x := by
  unfold tentFun; rw [distToInt_add_int]

lemma tentFun_continuous (M : ℕ) : Continuous (tentFun M) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_distToInt))

lemma tentFun_eq_zero_of_ge {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 1 / (M : ℝ) ≤ distToInt x) :
    tentFun M x = 0 := by
  unfold tentFun
  have hMPos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : 1 ≤ (M : ℝ) * distToInt x := by
    have := mul_le_mul_of_nonneg_left hx hMPos.le
    rwa [mul_one_div_cancel hMPos.ne'] at this
  exact max_eq_left (by linarith)

/-- Exact piecewise-linear formula for `tentFun M x` on `[0, 1]` when `2 ≤ M`. -/
lemma tentFun_on_unit_interval {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    tentFun M x =
      if x ≤ 1 / (M : ℝ) then 1 - (M : ℝ) * x
      else if 1 - 1 / (M : ℝ) ≤ x then (M : ℝ) * x - ((M : ℝ) - 1)
      else 0 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < (M : ℝ) := by linarith
  have hInvLeHalf : 1 / (M : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
  split_ifs with hx1 hx2
  · have hd : distToInt x = x := distToInt_eq_self_of_Icc h0 (le_trans hx1 hInvLeHalf)
    unfold tentFun; rw [hd]
    have hMul : (M : ℝ) * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx1 hMPos.le
      rwa [mul_one_div_cancel hMPos.ne'] at this
    exact max_eq_right (by linarith)
  · by_cases hxEq1 : x = 1
    · subst hxEq1
      have h10 : tentFun M 1 = 1 := by simpa using tentFun_periodic M 0 |>.trans (tentFun_zero M)
      rw [h10]; ring
    · have hxLt1 : x < 1 := lt_of_le_of_ne h1 hxEq1
      have hd : distToInt x = 1 - x := distToInt_eq_one_sub_of_Icc (by linarith) hxLt1
      unfold tentFun; rw [hd]
      have hMul : (M : ℝ) * (1 - x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 / (M : ℝ) by linarith) hMPos.le
        rwa [mul_one_div_cancel hMPos.ne'] at this
      rw [max_eq_right (by linarith)]; ring
  · have hxGt : 1 / (M : ℝ) < x := lt_of_not_ge hx1
    have hxLt : x < 1 - 1 / (M : ℝ) := lt_of_not_ge hx2
    have hInvPos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    have hFr : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
    have hd : 1 / (M : ℝ) ≤ distToInt x := by
      unfold distToInt; rw [hFr]; exact le_min hxGt.le (by linarith)
    exact tentFun_eq_zero_of_ge (by omega) hd

/-- Exact partition of unity: `∑_{j < M} tentFun M (x - j / M) = 1` for EVERY `M ≥ 2` and `x ∈ ℝ`! -/
theorem tentFun_partition_of_unity {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    ∑ j ∈ Finset.range M, tentFun M (x - (j : ℝ) / (M : ℝ)) = 1 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < (M : ℝ) := by linarith
  set y : ℝ := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hShift : ∀ j : ℕ, tentFun M (x - (j : ℝ) / (M : ℝ)) = tentFun M (y - (j : ℝ) / (M : ℝ)) := fun j => by
    have hEq : x - (j : ℝ) / (M : ℝ) = (y - (j : ℝ) / (M : ℝ)) + (⌊x⌋ : ℝ) := by
      have hyDef : y = x - (⌊x⌋ : ℝ) := rfl
      rw [hyDef]; ring
    rw [hEq, tentFun_add_int]
  rw [Finset.sum_congr rfl fun j _ => hShift j]
  set j₀ : ℕ := Nat.floor ((M : ℝ) * y)
  have hj₀Lt : j₀ < M := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  set j₁ : ℕ := (j₀ + 1) % M
  have hj₁Lt : j₁ < M := Nat.mod_lt _ (by omega)
  have hj₀Ne : j₀ ≠ j₁ := by
    dsimp only [j₁]; intro hEq
    by_cases hWrap : j₀ + 1 < M
    · rw [Nat.mod_eq_of_lt hWrap] at hEq; omega
    · have : j₀ + 1 = M := by omega
      rw [this, Nat.mod_self] at hEq; omega
  set θ : ℝ := (M : ℝ) * y - (j₀ : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hθ1 : θ < 1 := by linarith [Nat.lt_floor_add_one ((M : ℝ) * y)]
  have hyEq : y = ((j₀ : ℝ) + θ) / (M : ℝ) := by dsimp [θ]; field_simp [hMPos.ne']; ring
  have hVal0 : tentFun M (y - (j₀ : ℝ) / (M : ℝ)) = 1 - θ := by
    have hDiff : y - (j₀ : ℝ) / (M : ℝ) = θ / (M : ℝ) := by rw [hyEq]; ring
    rw [hDiff]
    have hLeHalf : θ / (M : ℝ) ≤ 1 / 2 := by
      calc θ / (M : ℝ) ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right hθ1.le hMPos.le
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
    unfold tentFun; rw [distToInt_eq_self_of_Icc (by positivity) hLeHalf, mul_div_cancel₀ _ hMPos.ne']
    exact max_eq_right (by linarith)
  have hVal1 : tentFun M (y - (j₁ : ℝ) / (M : ℝ)) = θ := by
    have hDiffMod : distToInt (y - (j₁ : ℝ) / (M : ℝ)) = (1 - θ) / (M : ℝ) := by
      have hLeHalf : (1 - θ) / (M : ℝ) ≤ 1 / 2 := by
        calc (1 - θ) / (M : ℝ) ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hMPos.le
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
      by_cases hWrap : j₀ + 1 < M
      · have hj₁Eq : j₁ = j₀ + 1 := Nat.mod_eq_of_lt hWrap
        have hEq : y - (j₁ : ℝ) / (M : ℝ) = -((1 - θ) / (M : ℝ)) := by rw [hj₁Eq, hyEq]; push_cast; ring
        rw [hEq, distToInt_neg, distToInt_eq_self_of_Icc (by positivity) hLeHalf]
      · have hj₀M : j₀ + 1 = M := by omega
        have hj₁Eq : j₁ = 0 := by dsimp [j₁]; rw [hj₀M, Nat.mod_self]
        have hEq : y - (j₁ : ℝ) / (M : ℝ) = -((1 - θ) / (M : ℝ)) + ((1 : ℤ) : ℝ) := by
          rw [hj₁Eq, hyEq]; push_cast
          have hJM : (j₀ : ℝ) = (M : ℝ) - 1 := by
            have : (j₀ : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hj₀M
            linarith
          rw [hJM]; field_simp [hMPos.ne']; ring
        rw [hEq, distToInt_add_int, distToInt_neg, distToInt_eq_self_of_Icc (by positivity) hLeHalf]
    unfold tentFun; rw [hDiffMod, mul_div_cancel₀ _ hMPos.ne']
    rw [max_eq_right (by linarith)]; ring
  have hZero : ∀ j ∈ Finset.range M, j ≠ j₀ → j ≠ j₁ → tentFun M (y - (j : ℝ) / (M : ℝ)) = 0 := by
    intro j hj hj0 hj1
    have hjLt : j < M := Finset.mem_range.mp hj
    apply tentFun_eq_zero_of_ge (by omega)
    rcases lt_or_gt_of_ne hj0 with hLt | hGt
    · -- `j < j₀` (so `1 ≤ j₀ - j`; also not `(j = 0 ∧ j₀ = M - 1)` because then `j = j₁`!)
      have hNotWrap : ¬ (j = 0 ∧ j₀ + 1 = M) := by
        rintro ⟨rfl, hM1⟩; apply hj1; dsimp [j₁]; rw [hM1, Nat.mod_self]
      have hDiff1 : (1 : ℝ) ≤ (j₀ : ℝ) - (j : ℝ) := by
        have : j + 1 ≤ j₀ := by omega
        have : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast this
        linarith
      have hDiffHi : (j₀ : ℝ) - (j : ℝ) ≤ (M : ℝ) - 2 := by
        have : j₀ - j ≤ M - 2 := by omega
        have : (j₀ : ℝ) - (j : ℝ) ≤ ((M - 2 : ℕ) : ℝ) := by
          have hEq : ((j₀ - j : ℕ) : ℝ) = (j₀ : ℝ) - (j : ℝ) := Nat.cast_sub hLt.le
          rw [← hEq]; exact_mod_cast this
        rw [Nat.cast_sub hM] at this; push_cast at this; exact this
      set u : ℝ := y - (j : ℝ) / (M : ℝ)
      have huEq : u = ((j₀ : ℝ) - (j : ℝ) + θ) / (M : ℝ) := by dsimp [u]; rw [hyEq]; ring
      have huLo : 1 / (M : ℝ) ≤ u := by rw [huEq]; exact div_le_div_of_nonneg_right (by linarith) hMPos.le
      have huHi : u ≤ 1 - 1 / (M : ℝ) := by
        rw [huEq, show (1 : ℝ) - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) by field_simp [hMPos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hMPos.le
      have hFr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity], by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]⟩
      unfold distToInt; rw [hFr]; exact le_min huLo (by linarith)
    · -- `j > j₀` (and `j ≠ j₁`, so `j ≥ j₀ + 2` and `j - j₀ ≤ M - 1`)
      have hjGe2 : j₀ + 2 ≤ j := by
        by_contra hLe
        have hjEq : j = j₀ + 1 := by omega
        apply hj1; dsimp [j₁]; rw [← hjEq, Nat.mod_eq_of_lt hjLt]
      have hDiff2 : (2 : ℝ) ≤ (j : ℝ) - (j₀ : ℝ) := by
        have : (j₀ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hjGe2
        linarith
      have hDiffHi : (j : ℝ) - (j₀ : ℝ) ≤ (M : ℝ) - 1 := by
        have : j ≤ M - 1 := by omega
        have : (j : ℝ) ≤ (M : ℝ) - 1 := by
          have := (Nat.cast_le (α := ℝ)).mpr this; rw [Nat.cast_sub (by omega : 1 ≤ M)] at this; push_cast at this; exact this
        linarith [Nat.cast_nonneg (α := ℝ) j₀]
      set u : ℝ := (j : ℝ) / (M : ℝ) - y
      have hNeg : y - (j : ℝ) / (M : ℝ) = -u := by dsimp [u]; ring
      rw [hNeg, distToInt_neg]
      have huEq : u = ((j : ℝ) - (j₀ : ℝ) - θ) / (M : ℝ) := by dsimp [u]; rw [hyEq]; ring
      have huLo : 1 / (M : ℝ) ≤ u := by rw [huEq]; exact div_le_div_of_nonneg_right (by linarith) hMPos.le
      have huHi : u ≤ 1 - 1 / (M : ℝ) := by
        rw [huEq, show (1 : ℝ) - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) by field_simp [hMPos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hMPos.le
      have hFr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity], by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]⟩
      unfold distToInt; rw [hFr]; exact le_min huLo (by linarith)
  have hSub : ({j₀, j₁} : Finset ℕ) ⊆ Finset.range M := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr hj₀Lt
    · rw [Finset.mem_singleton.mp hj']; exact Finset.mem_range.mpr hj₁Lt
  rw [← Finset.sum_subset hSub (fun j hj hNot => hZero j hj (fun h => hNot (by simp [h])) (fun h => hNot (by simp [h])))]
  rw [Finset.sum_pair hj₀Ne, hVal0, hVal1]; ring

/-- Closed-form real Fourier coefficients of `tentFun M`:
    `c_0 = 1 / M`, and `c_k = M * (1 - cos(2 π k / M)) / (2 π² k²) ≥ 0` for `k ≠ 0`! -/
noncomputable def tentCoeff (M : ℕ) (k : ℤ) : ℝ :=
  if k = 0 then 1 / (M : ℝ)
  else (M : ℝ) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))) / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)

lemma tentCoeff_nonneg (M : ℕ) (k : ℤ) : 0 ≤ tentCoeff M k := by
  unfold tentCoeff; split_ifs
  · positivity
  · have hCos : Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) ≤ 1 := Real.cos_le_one _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)

lemma tentCoeff_le_inv_sq (M : ℕ) {k : ℤ} (hk : k ≠ 0) :
    tentCoeff M k ≤ (M : ℝ) / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
  unfold tentCoeff; rw [if_neg hk]
  have hCos : -1 ≤ Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) := Real.neg_one_le_cos _
  calc (M : ℝ) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))) / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)
      ≤ (M : ℝ) * 2 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by positivity)
    _ = (M : ℝ) / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by ring

/-- Continuous `AddCircle 1` lift of `tentFun M` as a `ℂ`-valued continuous map. -/
noncomputable def tentCircleMap (M : ℕ) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := Function.Periodic.lift (show Function.Periodic (fun x : ℝ => (tentFun M x : ℂ)) 1 from
    fun x => by dsimp only; rw [tentFun_periodic M x])
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
      (Complex.continuous_ofReal.comp (tentFun_continuous M))

lemma tentCircleMap_coe (M : ℕ) (x : ℝ) :
    tentCircleMap M (x : AddCircle (1 : ℝ)) = (tentFun M x : ℂ) := rfl

set_option maxHeartbeats 800000 in
/-- Exact computation: `fourierCoeff (tentCircleMap M) k = (tentCoeff M k : ℂ)` for ALL `M ≥ 2`, `k : ℤ`! -/
theorem fourierCoeff_tentCircleMap {M : ℕ} (hM : 2 ≤ M) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (tentCircleMap M) k = (tentCoeff M k : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < (M : ℝ) := by linarith
  have hInvPos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hInvLeHalf : 1 / (M : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
  have hEqOn : fourierCoeff (T := (1 : ℝ)) (tentCircleMap M) k =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun x : ℝ => (tentFun M x : ℂ)) k := by
    rw [fourierCoeff_eq_intervalIntegral (tentCircleMap M) k 0, fourierCoeffOn_eq_integral]
    simp only [zero_add, smul_eq_mul, tentCircleMap_coe]
    have h10 : (1 : ℝ) / ((1 : ℝ) - 0) = 1 := by norm_num
    rw [div_one, one_smul, h10, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, fourier_coe_apply]
    simp
  rw [hEqOn]
  by_cases hk0 : k = 0
  · -- Zero mode `k = 0`: `∫_0^1 tentFun M x dx = 1 / M`!
    subst hk0
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_ofReal]
    unfold tentCoeff; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    congr 1
    have hIntCont : ∀ a b : ℝ, IntervalIntegrable (tentFun M) volume a b := fun a b =>
      (tentFun_continuous M).intervalIntegrable a b
    have hIntMx : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => (M : ℝ) * x) volume a b := fun a b =>
      (continuous_const.mul continuous_id).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIntCont 0 (1 / (M : ℝ))) (hIntCont (1 / (M : ℝ)) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hIntCont (1 / (M : ℝ)) (1 - 1 / (M : ℝ))) (hIntCont (1 - 1 / (M : ℝ)) 1)]
    have hIntId : ∀ a b : ℝ, ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := fun a b => by
      have hD : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := fun x _ => by
        simpa [pow_one] using (hasDerivAt_pow 2 x).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (continuous_id.intervalIntegrable a b)]
      ring
    have hI1 : ∫ x in (0 : ℝ)..(1 / (M : ℝ)), tentFun M x = 1 / (2 * (M : ℝ)) := by
      have hCong : ∫ x in (0 : ℝ)..(1 / (M : ℝ)), tentFun M x =
          ∫ x in (0 : ℝ)..(1 / (M : ℝ)), (1 - (M : ℝ) * x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by positivity)] at hx
        rcases hx with ⟨hx1, hx2⟩
        rw [tentFun_on_unit_interval hM hx1 (by linarith), if_pos hx2]
      rw [hCong, intervalIntegral.integral_sub intervalIntegrable_const (hIntMx _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hIntId]
      simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      field_simp [hMPos.ne']; ring
    have hI2 : ∫ x in (1 / (M : ℝ))..(1 - 1 / (M : ℝ)), tentFun M x = 0 := by
      have hCong : ∫ x in (1 / (M : ℝ))..(1 - 1 / (M : ℝ)), tentFun M x =
          ∫ _x in (1 / (M : ℝ))..(1 - 1 / (M : ℝ)), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rcases hx with ⟨hx1, hx2⟩
        rw [tentFun_on_unit_interval hM (by linarith) (by linarith)]
        split_ifs with h1 h2
        · have : x = 1 / (M : ℝ) := le_antisymm h1 hx1
          rw [this, mul_one_div_cancel hMPos.ne', sub_self]
        · have : x = 1 - 1 / (M : ℝ) := le_antisymm hx2 h2
          rw [this]; field_simp [hMPos.ne']; ring
        · rfl
      rw [hCong, intervalIntegral.integral_zero]
    have hI3 : ∫ x in (1 - 1 / (M : ℝ))..(1 : ℝ), tentFun M x = 1 / (2 * (M : ℝ)) := by
      have hCong : ∫ x in (1 - 1 / (M : ℝ))..(1 : ℝ), tentFun M x =
          ∫ x in (1 - 1 / (M : ℝ))..(1 : ℝ), ((M : ℝ) * x - ((M : ℝ) - 1)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rcases hx with ⟨hx1, hx2⟩
        rw [tentFun_on_unit_interval hM (by linarith) hx2]
        split_ifs with h1
        · have : x = 1 / (M : ℝ) := by linarith
          have hM2Eq : (M : ℝ) = 2 := by
            have h12 : 1 - 1 / (M : ℝ) ≤ 1 / (M : ℝ) := by linarith
            have := mul_le_mul_of_nonneg_left h12 hMPos.le
            rw [mul_sub, mul_one, mul_one_div_cancel hMPos.ne'] at this; linarith
          rw [this, hM2Eq]; ring
        · rfl
      rw [hCong, intervalIntegral.integral_sub (hIntMx _ _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, hIntId, intervalIntegral.integral_const]
      simp only [smul_eq_mul, one_pow]
      field_simp [hMPos.ne']; ring
    rw [hI1, hI2, hI3]; field_simp [hMPos.ne']; ring
  · -- Nonzero mode `k ≠ 0`: apply `fourierCoeffOn_of_hasDeriv_right` ONCE + exact FTC on 2 subintervals!
    let f' : ℝ → ℂ := fun x =>
      if x < 1 / (M : ℝ) then (-(M : ℝ) : ℂ)
      else if 1 - 1 / (M : ℝ) ≤ x then ((M : ℝ) : ℂ)
      else 0
    have hRightDeriv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivWithinAt (fun y : ℝ => (tentFun M y : ℂ)) (f' x) (Set.Ioi x) x := by
      intro x hx
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      rcases hx with ⟨hx0, hx1⟩
      dsimp only [f']
      split_ifs with hLt hGe
      · -- `x ∈ (0, 1/M)`: on `(x, 1/M)`, `tentFun M y = 1 - M * y`
        have hBase : HasDerivAt (fun y : ℝ => ((1 - (M : ℝ) * y : ℝ) : ℂ)) (-(M : ℝ) : ℂ) x := by
          have hR : HasDerivAt (fun y : ℝ => 1 - (M : ℝ) * y) (-(M : ℝ)) x := by
            convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul (M : ℝ)) using 1; ring
          exact hR.ofReal_comp
        refine hBase.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hLt] with y hy
          rw [tentFun_on_unit_interval hM (by linarith [hy.1]) (by linarith [hy.2]), if_pos hy.2.le]
        · rw [tentFun_on_unit_interval hM hx0.le hx1.le, if_pos hLt.le]
      · -- `x ∈ [1 - 1/M, 1)`: on `(x, 1)`, `tentFun M y = M * y - (M - 1)`
        have hBase : HasDerivAt (fun y : ℝ => (((M : ℝ) * y - ((M : ℝ) - 1) : ℝ) : ℂ)) ((M : ℝ) : ℂ) x := by
          have hR : HasDerivAt (fun y : ℝ => (M : ℝ) * y - ((M : ℝ) - 1)) (M : ℝ) x := by
            convert ((hasDerivAt_id' x).const_mul (M : ℝ)).sub (hasDerivAt_const x ((M : ℝ) - 1)) using 1; ring
          exact hR.ofReal_comp
        refine hBase.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
          have hNotLt : ¬ y ≤ 1 / (M : ℝ) := by linarith [hy.1]
          rw [tentFun_on_unit_interval hM (by linarith [hy.1]) hy.2.le, if_neg hNotLt, if_pos (by linarith [hy.1])]
        · by_cases hxLe : x ≤ 1 / (M : ℝ)
          · have hEq : x = 1 / (M : ℝ) := le_antisymm hxLe (not_lt.mp hLt)
            have hM2Eq : (M : ℝ) = 2 := by
              have h12 : 1 - 1 / (M : ℝ) ≤ 1 / (M : ℝ) := by linarith
              have := mul_le_mul_of_nonneg_left h12 hMPos.le
              rw [mul_sub, mul_one, mul_one_div_cancel hMPos.ne'] at this; linarith
            rw [tentFun_on_unit_interval hM hx0.le hx1.le, if_pos hxLe, hEq, hM2Eq]; norm_num
          · rw [tentFun_on_unit_interval hM hx0.le hx1.le, if_neg hxLe, if_pos hGe]
      · -- `x ∈ [1/M, 1 - 1/M)`: on `(x, 1 - 1/M)`, `tentFun M y = 0`
        have hxLtMid : x < 1 - 1 / (M : ℝ) := lt_of_not_ge hGe
        have hBase : HasDerivAt (fun _y : ℝ => (0 : ℂ)) (0 : ℂ) x := hasDerivAt_const x (0 : ℂ)
        refine hBase.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hxLtMid] with y hy
          have hNot1 : ¬ y ≤ 1 / (M : ℝ) := by linarith [hy.1, not_lt.mp hLt]
          have hNot2 : ¬ 1 - 1 / (M : ℝ) ≤ y := not_le.mpr hy.2
          rw [tentFun_on_unit_interval hM (by linarith [hy.1]) (by linarith [hy.2]), if_neg hNot1, if_neg hNot2]; simp
        · rw [tentFun_on_unit_interval hM hx0.le hx1.le]
          split_ifs with h1
          · have : x = 1 / (M : ℝ) := le_antisymm h1 (not_lt.mp hLt)
            rw [this, mul_one_div_cancel hMPos.ne', sub_self, Complex.ofReal_zero]
          · rfl
    have hf'Int : IntervalIntegrable f' volume 0 1 := by
      have h1' : IntervalIntegrable f' volume 0 (1 / (M : ℝ)) := by
        refine (intervalIntegrable_const (c := (-(M : ℝ) : ℂ))).congr_ae ?_
        have hAE : ∀ᵐ x ∂volume, x ≠ 1 / (M : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem measurableSet_uIoc] with x hxNe hxMem
        rw [Set.uIoc_of_le (by positivity)] at hxMem
        dsimp [f']; rw [if_pos (lt_of_le_of_ne hxMem.2 hxNe)]
      have h2' : IntervalIntegrable f' volume (1 / (M : ℝ)) (1 - 1 / (M : ℝ)) := by
        refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
        have hAE : ∀ᵐ x ∂volume, x ≠ 1 - 1 / (M : ℝ) := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem measurableSet_uIoc] with x hxNe hxMem
        rw [Set.uIoc_of_le (by linarith)] at hxMem
        dsimp [f']; rw [if_neg (not_lt.mpr hxMem.1.le), if_neg (not_le.mpr (lt_of_le_of_ne hxMem.2 hxNe))]
      have h3' : IntervalIntegrable f' volume (1 - 1 / (M : ℝ)) 1 := by
        refine (intervalIntegrable_const (c := ((M : ℝ) : ℂ))).congr fun x hx => ?_
        rw [Set.uIoc_of_le (by linarith)] at hx
        dsimp [f']; rw [if_neg (by linarith [hx.1]), if_pos hx.1.le]
      exact (h1'.trans h2').trans h3'
    have hIBP := fourierCoeffOn_of_hasDeriv_right (by norm_num : (0 : ℝ) < 1) hk0
      (Complex.continuous_ofReal.comp (tentFun_continuous M)).continuousOn hRightDeriv hf'Int
    have hBdy : (tentFun M 1 : ℂ) - (tentFun M 0 : ℂ) = 0 := by
      have h10 : tentFun M 1 = tentFun M 0 := by simpa using tentFun_periodic M 0
      rw [h10, sub_self]
    change fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (Complex.ofReal ∘ tentFun M) k = (tentCoeff M k : ℂ)
    rw [hIBP]; dsimp only [Function.comp_apply]
    rw [hBdy, mul_zero, zero_sub]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul]
    rw [fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul]
    have h10 : (1 : ℝ) / ((1 : ℝ) - 0) = 1 := by norm_num
    rw [h10, one_smul]
    have hFourEq : ∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ) - 0) (-k) (x : AddCircle ((1 : ℝ) - 0)) * f' x =
        ∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-k) (x : AddCircle (1 : ℝ)) * f' x :=
      intervalIntegral.integral_congr fun x _ => by rw [fourier_coe_apply, fourier_coe_apply]; simp
    rw [hFourEq]
    -- Compute `∫_0^1 fourier (-k) x * f' x dx` on the 3 pieces using `has_antideriv_at_fourier_neg`:
    have hIntF : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => fourier (T := (1 : ℝ)) (-k) x) volume a b := fun a b =>
      ((map_continuous (fourier (T := (1 : ℝ)) (-k))).comp (AddCircle.continuous_mk' 1)).intervalIntegrable a b
    have hIntProd : ∀ a b : ℝ, (0 ≤ a ∧ a ≤ b ∧ b ≤ 1) →
        IntervalIntegrable (fun x : ℝ => fourier (T := (1 : ℝ)) (-k) x * f' x) volume a b := fun a b hab => by
      exact (hf'Int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hab.1, le_trans hab.2.1 hab.2.2⟩)
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_trans hab.1 hab.2.1, hab.2.2⟩))).continuousOn_mul
        ((map_continuous (fourier (T := (1 : ℝ)) (-k))).comp (AddCircle.continuous_mk' 1)).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIntProd 0 (1 / (M : ℝ)) ⟨le_rfl, by positivity, by linarith⟩)
          (hIntProd (1 / (M : ℝ)) 1 ⟨by positivity, by linarith, le_rfl⟩),
        ← intervalIntegral.integral_add_adjacent_intervals (hIntProd (1 / (M : ℝ)) (1 - 1 / (M : ℝ)) ⟨by positivity, by linarith, by linarith⟩)
          (hIntProd (1 - 1 / (M : ℝ)) 1 ⟨by linarith, by linarith, le_rfl⟩)]
    have hFTC : ∀ a b : ℝ, ∫ x in a..b, fourier (T := (1 : ℝ)) (-k) x =
        ((1 : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ))) *
          (fourier (T := (1 : ℝ)) (-k) (b : AddCircle (1 : ℝ)) - fourier (T := (1 : ℝ)) (-k) (a : AddCircle (1 : ℝ))) := fun a b => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => has_antideriv_at_fourier_neg (T := (1 : ℝ)) inferInstance hk0 x) (hIntF a b)]
      simp only [Complex.ofReal_one]; ring
    have hP1 : ∫ x in (0 : ℝ)..(1 / (M : ℝ)), fourier (T := (1 : ℝ)) (-k) x * f' x =
        (-(M : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(1 / (M : ℝ)), fourier (T := (1 : ℝ)) (-k) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hAE : ∀ᵐ x ∂volume, x ≠ 1 / (M : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hAE] with x hxNe hxMem
      rw [Set.uIoc_of_le (by positivity)] at hxMem
      dsimp [f']; rw [if_pos (lt_of_le_of_ne hxMem.2 hxNe), mul_comm]
    have hP2 : ∫ x in (1 / (M : ℝ))..(1 - 1 / (M : ℝ)), fourier (T := (1 : ℝ)) (-k) x * f' x = 0 := by
      rw [← intervalIntegral.integral_zero (a := 1 / (M : ℝ)) (b := 1 - 1 / (M : ℝ)) (μ := volume) (E := ℂ)]
      refine intervalIntegral.integral_congr_ae ?_
      have hAE : ∀ᵐ x ∂volume, x ≠ 1 - 1 / (M : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hAE] with x hxNe hxMem
      rw [Set.uIoc_of_le (by linarith)] at hxMem
      dsimp [f']; rw [if_neg (not_lt.mpr hxMem.1.le), if_neg (not_le.mpr (lt_of_le_of_ne hxMem.2 hxNe)), mul_zero]
    have hP3 : ∫ x in (1 - 1 / (M : ℝ))..(1 : ℝ), fourier (T := (1 : ℝ)) (-k) x * f' x =
        ((M : ℝ) : ℂ) * ∫ x in (1 - 1 / (M : ℝ))..(1 : ℝ), fourier (T := (1 : ℝ)) (-k) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hxMem
      rw [Set.uIoc_of_le (by linarith)] at hxMem
      dsimp [f']; rw [if_neg (by linarith [hxMem.1]), if_pos hxMem.1.le, mul_comm]
    rw [hP1, hP2, hP3, zero_add, hFTC, hFTC]
    -- Simplify the exponentials using `fourier_coe_apply`:
    have hf0 : fourier (T := (1 : ℝ)) (-k) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [fourier_coe_apply]; simp
    have hf1 : fourier (T := (1 : ℝ)) (-k) ((1 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      have hEq : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simpa using QuotientAddGroup.mk_add_of_mem (0 : ℝ) (AddSubgroup.mem_zmultiples (1 : ℝ))
      rw [hEq, hf0]
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (M : ℝ)
    have hfNeg : fourier (T := (1 : ℝ)) (-k) ((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [fourier_coe_apply]; congr 1; dsimp [θ]; push_cast; ring
    have hfPos : fourier (T := (1 : ℝ)) (-k) ((1 - 1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      have hArg : 2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * ((1 - 1 / (M : ℝ) : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
          (θ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [θ]; push_cast; ring
      rw [hArg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hf0, hf1, hfNeg, hfPos]
    have hCosEq : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.exp_mul_I, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    unfold tentCoeff; rw [if_neg hk0]
    have hPiNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hkNe : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hINe : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast
    have hAlg : 1 / (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
          -((-(M : ℂ)) * (1 / (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (Complex.exp (-((θ : ℂ) * Complex.I)) - 1)) +
            (M : ℂ) * (1 / (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (1 - Complex.exp ((θ : ℂ) * Complex.I)))) =
        (M : ℂ) * (2 - (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)))) /
          (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
      field_simp [hPiNe, hkNe, hINe]
      simp only [Complex.I_sq]; ring
    rw [hAlg, hCosEq]
    field_simp [hPiNe, hkNe]
    have hCosC : (Real.cos θ : ℂ) = Complex.cos ((Real.pi : ℂ) * (k : ℂ) * ((M : ℂ))⁻¹ * 2) := by
      rw [Complex.ofReal_cos]; congr 1; dsimp [θ]; push_cast; ring
    rw [hCosC]; ring

/-- `tentCoeff M` is summable over `ℤ` for EVERY `M ≥ 2`. -/
theorem summable_tentCoeff {M : ℕ} (hM : 2 ≤ M) : Summable (tentCoeff M) := by
  have hTail : Summable (fun k : ℤ => if k = 0 then (1 / (M : ℝ)) else (M : ℝ) / ((k : ℝ) ^ 2)) := by
    have hSq : Summable (fun k : ℤ => (M : ℝ) / ((k : ℝ) ^ 2)) := by
      have hN : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
        simp [one_div]
      have hZ : Summable (fun k : ℤ => (1 : ℝ) / ((k : ℝ) ^ 2)) := by
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · simp [hN]
        · simp [hN]
      simpa [div_eq_mul_inv] using hZ.mul_left (M : ℝ)
    refine hSq.congr_cofinite ?_
    have hCof : ({k : ℤ | k ≠ 0} : Set ℤ) ∈ Filter.cofinite := by
      rw [Filter.mem_cofinite]
      have hEq : ({k : ℤ | k ≠ 0}ᶜ : Set ℤ) = {0} := by ext k; simp
      rw [hEq]; exact Set.finite_singleton 0
    filter_upwards [hCof] with k hk
    have hkNe : k ≠ 0 := hk
    simp [hkNe]
  refine Summable.of_nonneg_of_le (tentCoeff_nonneg M) (fun k => ?_) hTail
  by_cases hk : k = 0
  · subst hk; unfold tentCoeff; simp
  · rw [if_neg hk]
    have hPi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc tentCoeff M k ≤ (M : ℝ) / (Real.pi ^ 2 * (k : ℝ) ^ 2) := tentCoeff_le_inv_sq M hk
      _ ≤ (M : ℝ) / (1 * (k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk; positivity)
            (mul_le_mul_of_nonneg_right hPi1 (sq_nonneg _))
      _ = (M : ℝ) / (k : ℝ) ^ 2 := by ring

/-- Exact degree-`K` trigonometric polynomial approximation of `tentFun M`. -/
noncomputable def tentTrigPoly (M K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    (tentCoeff M k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- **Master 1D Periodic Tent Trigonometric Approximation (`tentTrigPoly_approx`)**:
    For EVERY `M ≥ 2` and EVERY `K ≥ 1`:
    1. Exact Wiener `ℓ¹` norm bound `∑_{|k| ≤ K} |tentCoeff M k| ≤ 1` (INDEPENDENT of `M` and `K`!);
    2. Uniform approximation error `∀ x : ℝ, ‖(tentFun M x : ℂ) - tentTrigPoly M K x‖ ≤ (M : ℝ) / (K : ℝ)`! -/
theorem tentTrigPoly_approx {M K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |tentCoeff M k| ≤ 1) ∧
    (∀ x : ℝ, ‖(tentFun M x : ℂ) - tentTrigPoly M K x‖ ≤ (M : ℝ) / (K : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hSumC : Summable (fourierCoeff (T := (1 : ℝ)) (tentCircleMap M)) := by
    have hEq : fourierCoeff (T := (1 : ℝ)) (tentCircleMap M) = fun k => (tentCoeff M k : ℂ) :=
      funext (fourierCoeff_tentCircleMap hM)
    rw [hEq]; exact Complex.ofRealCLM.summable (summable_tentCoeff hM)
  have hPointwise : ∀ x : ℝ, HasSum (fun k : ℤ => (tentCoeff M k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))
      (tentFun M x : ℂ) := fun x => by
    have h := has_pointwise_sum_fourier_series_of_summable hSumC (x : AddCircle (1 : ℝ))
    rw [tentCircleMap_coe] at h
    refine h.congr_fun fun k => ?_
    rw [fourierCoeff_tentCircleMap hM k, smul_eq_mul, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
  -- Evaluate at `x = 0` to prove `∑' k, tentCoeff M k = 1`:
  have hTsumOne : ∑' k : ℤ, tentCoeff M k = 1 := by
    have h0 := (hPointwise 0).tsum_eq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, tentFun_zero, Complex.ofReal_one] at h0
    have hCast : (∑' k : ℤ, (tentCoeff M k : ℂ)) = ((∑' k : ℤ, tentCoeff M k : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    rw [hCast] at h0
    exact Complex.ofReal_injective h0
  constructor
  · -- (1) Wiener `ℓ¹` norm `≤ 1`:
    have hSumLe : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), tentCoeff M k ≤ ∑' k : ℤ, tentCoeff M k :=
      (summable_tentCoeff hM).sum_le_tsum (Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun k _ => tentCoeff_nonneg M k)
    rw [hTsumOne] at hSumLe
    calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |tentCoeff M k|
        = ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), tentCoeff M k :=
          Finset.sum_congr rfl fun k _ => abs_of_nonneg (tentCoeff_nonneg M k)
      _ ≤ 1 := hSumLe
  · -- (2) Uniform error `≤ M / K`:
    intro x
    set S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    set g : ℤ → ℂ := fun k => (tentCoeff M k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
    have hHasRest : HasSum (fun k : ℤ => if k ∈ S then (0 : ℂ) else g k) ((tentFun M x : ℂ) - tentTrigPoly M K x) := by
      have hSub := (hPointwise x).sub (hasSum_sum_of_ne_finset_zero (s := S) (f := fun k => if k ∈ S then g k else 0) (fun k hk => if_neg hk))
      have hSumS : ∑ k ∈ S, (if k ∈ S then g k else 0) = tentTrigPoly M K x :=
        Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
      rw [hSumS] at hSub
      refine hSub.congr_fun fun k => ?_
      by_cases hk : k ∈ S <;> simp [hk, g]
    have hNormTerm : ∀ k : ℤ, ‖if k ∈ S then (0 : ℂ) else g k‖ = if k ∈ S then 0 else tentCoeff M k := fun k => by
      split_ifs
      · simp
      · dsimp [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentCoeff_nonneg M k)]
        have hArg : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) = ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hArg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hSumRestR : Summable (fun k : ℤ => if k ∈ S then (0 : ℝ) else tentCoeff M k) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact tentCoeff_nonneg M k)
        (fun k => by split_ifs; exact tentCoeff_nonneg M k; exact le_rfl) (summable_tentCoeff hM)
    have hNormLe : ‖(tentFun M x : ℂ) - tentTrigPoly M K x‖ ≤ ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else tentCoeff M k) := by
      rw [← hHasRest.tsum_eq]
      calc ‖∑' k : ℤ, (if k ∈ S then (0 : ℂ) else g k)‖
          ≤ ∑' k : ℤ, ‖if k ∈ S then (0 : ℂ) else g k‖ :=
            norm_tsum_le_tsum_norm (by simpa only [hNormTerm] using hSumRestR)
        _ = ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else tentCoeff M k) := by simp_rw [hNormTerm]
    -- Bound tail sum `∑_{k ∉ [-K, K]} tentCoeff M k ≤ M / K`:
    have hTailBound : ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else tentCoeff M k) ≤ (M : ℝ) / (K : ℝ) := by
      refine hSumRestR.tsum_le_of_sum_le fun F => ?_
      set N_max : ℕ := max (K + 1) (F.sup (fun k : ℤ => k.natAbs) + 1)
      have hSubF : F \ S ⊆ (Finset.Icc (K + 1) N_max).image (fun m : ℕ => (m : ℤ)) ∪
          (Finset.Icc (K + 1) N_max).image (fun m : ℕ => -(m : ℤ)) := fun k hk => by
        rcases Finset.mem_sdiff.mp hk with ⟨hkF, hkNotS⟩
        have hAbsLe : k.natAbs ≤ N_max := le_trans (Nat.le_succ _) (le_trans (Nat.succ_le_succ (Finset.le_sup (f := Int.natAbs) hkF)) (le_max_right _ _))
        have hAbsGe : K + 1 ≤ k.natAbs := by
          by_contra hLt
          apply hkNotS; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rcases le_or_gt 0 k with hk0 | hk0
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hAbsGe, hAbsLe⟩, Int.natAbs_of_nonneg hk0⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hAbsGe, hAbsLe⟩, ?_⟩)
          have hZ : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0.le
          omega
      have hSumPart : ∑ k ∈ F, (if k ∈ S then (0 : ℝ) else tentCoeff M k) = ∑ k ∈ F \ S, tentCoeff M k := by
        have hNot : ∀ k : ℤ, (if k ∈ S then (0 : ℝ) else tentCoeff M k) = if k ∉ S then tentCoeff M k else 0 := fun k => by
          by_cases hk : k ∈ S <;> simp [hk]
        simp_rw [hNot]; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_filter, Finset.mem_sdiff]
      have hTele : ∑ m ∈ Finset.Icc (K + 1) N_max, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
        have hT : ∀ d : ℕ, ∑ m ∈ Finset.Icc (K + 1) (K + 1 + d), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
            1 / (K : ℝ) - 1 / ((K + 1 + d : ℕ) : ℝ) := by
          intro d; induction d with
          | zero =>
            simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
            have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
            have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [div_sub_div _ _ hK0.ne' hK1.ne', div_le_div_iff₀ (sq_pos_of_pos hK1) (mul_pos hK0 hK1)]
            push_cast; nlinarith
          | succ r ihr =>
            have hIns : Finset.Icc (K + 1) (K + 1 + (r + 1)) = insert (K + 1 + (r + 1)) (Finset.Icc (K + 1) (K + 1 + r)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIns, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have h1 : (0 : ℝ) < ((K + 1 + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have h2 : (0 : ℝ) < ((K + 1 + (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hStep : (1 : ℝ) / (((K + 1 + (r + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / ((K + 1 + r : ℕ) : ℝ) - 1 / ((K + 1 + (r + 1) : ℕ) : ℝ) := by
              rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
              push_cast; nlinarith
            linarith
        have hGe : K + 1 ≤ N_max := le_max_left _ _
        have hEq : K + 1 + (N_max - (K + 1)) = N_max := by omega
        have h1 := hT (N_max - (K + 1)); rw [hEq] at h1
        linarith [show (0 : ℝ) ≤ 1 / (N_max : ℝ) by positivity]
      have hPi2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hHalf : ∀ m ∈ Finset.Icc (K + 1) N_max,
          tentCoeff M (m : ℤ) ≤ ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2)) ∧
          tentCoeff M (-(m : ℤ)) ≤ ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := fun m hm => by
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hmNe : (m : ℤ) ≠ 0 := by omega
        have hNegNe : -(m : ℤ) ≠ 0 := by omega
        have h1 : tentCoeff M (m : ℤ) ≤ (M : ℝ) / (2 * (m : ℝ) ^ 2) :=
          le_trans (tentCoeff_le_inv_sq M hmNe)
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right hPi2 (sq_nonneg _)))
        have h2 : tentCoeff M (-(m : ℤ)) ≤ (M : ℝ) / (2 * (m : ℝ) ^ 2) := by
          have h := tentCoeff_le_inv_sq M hNegNe
          simp only [Int.cast_neg, Int.cast_natCast, neg_sq] at h
          exact le_trans h (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hPi2 (sq_nonneg _)))
        exact ⟨by linarith [show (M : ℝ) / (2 * (m : ℝ) ^ 2) = ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2)) by ring],
               by linarith [show (M : ℝ) / (2 * (m : ℝ) ^ 2) = ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2)) by ring]⟩
      rw [hSumPart]
      calc ∑ k ∈ F \ S, tentCoeff M k
          ≤ ∑ k ∈ (Finset.Icc (K + 1) N_max).image (fun m : ℕ => (m : ℤ)) ∪
                  (Finset.Icc (K + 1) N_max).image (fun m : ℕ => -(m : ℤ)), tentCoeff M k :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubF fun _ _ _ => tentCoeff_nonneg M _
        _ ≤ (∑ k ∈ (Finset.Icc (K + 1) N_max).image (fun m : ℕ => (m : ℤ)), tentCoeff M k) +
            (∑ k ∈ (Finset.Icc (K + 1) N_max).image (fun m : ℕ => -(m : ℤ)), tentCoeff M k) := by
            set A := (Finset.Icc (K + 1) N_max).image (fun m : ℕ => (m : ℤ))
            set B := (Finset.Icc (K + 1) N_max).image (fun m : ℕ => -(m : ℤ))
            have hUI := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := tentCoeff M)
            have hNN : 0 ≤ ∑ k ∈ A ∩ B, tentCoeff M k := Finset.sum_nonneg fun _ _ => tentCoeff_nonneg M _
            linarith
        _ ≤ (∑ m ∈ Finset.Icc (K + 1) N_max, tentCoeff M (m : ℤ)) +
            (∑ m ∈ Finset.Icc (K + 1) N_max, tentCoeff M (-(m : ℤ))) :=
            add_le_add (Finset.sum_image_le_of_nonneg fun _ _ => tentCoeff_nonneg M _)
              (Finset.sum_image_le_of_nonneg fun _ _ => tentCoeff_nonneg M _)
        _ ≤ (∑ m ∈ Finset.Icc (K + 1) N_max, ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2))) +
            (∑ m ∈ Finset.Icc (K + 1) N_max, ((M : ℝ) / 2) * ((1 : ℝ) / ((m : ℝ) ^ 2))) :=
            add_le_add (Finset.sum_le_sum fun m hm => (hHalf m hm).1) (Finset.sum_le_sum fun m hm => (hHalf m hm).2)
        _ = (M : ℝ) * ∑ m ∈ Finset.Icc (K + 1) N_max, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (M : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hTele (Nat.cast_nonneg _)
        _ = (M : ℝ) / (K : ℝ) := by ring
    exact le_trans hNormLe hTailBound

/-- **2D Spatial Bilinear Tent Interpolant + Exact Ray-Constant Trigonometric Truncation**:
    Given ANY bounded `1`-periodic spatial function `F : ℝ × ℝ → ℝ` (`|F(x, y)| ≤ 1`) that is
    `L`-Lipschitz in `L^∞` (`|F(x, y) - F(x', y')| ≤ L * max (distToInt (x - x')) (distToInt (y - y'))`),
    its degree-`K` 2D tent trigonometric polynomial
    `P(x, y) = ∑_{|k₁|, |k₂| ≤ K} coeff(k₁, k₂) * e(k₁ x + k₂ y)` satisfies:
    1. Exact Wiener `ℓ¹` bound `∑_{|k₁|, |k₂| ≤ K} ‖coeff(k₁, k₂)‖ ≤ (M : ℝ) ^ 2` (with each
       `‖coeff(k₁, k₂)‖ ≤ M² * tentCoeff M k₁ * tentCoeff M k₂`, completely uniform in `F`!);
    2. Uniform pointwise error `‖(F(x, y) : ℂ) - P(x, y)‖ ≤ L / M + 3 * M³ / K`! -/
noncomputable def tent2DTrigCoeff (M : ℕ) (F : ℝ × ℝ → ℝ) (k₁ k₂ : ℤ) : ℂ :=
  (tentCoeff M k₁ : ℂ) * (tentCoeff M k₂ : ℂ) *
    ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ))))

lemma norm_tent2DTrigCoeff_le {M : ℕ} (F : ℝ × ℝ → ℝ) (hF : ∀ p, |F p| ≤ 1) (k₁ k₂ : ℤ) :
    ‖tent2DTrigCoeff M F k₁ k₂‖ ≤ ((M : ℝ) ^ 2) * tentCoeff M k₁ * tentCoeff M k₂ := by
  unfold tent2DTrigCoeff
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (tentCoeff_nonneg M k₁), abs_of_nonneg (tentCoeff_nonneg M k₂)]
  have hSum : ‖∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ))))‖ ≤ (M : ℝ) ^ 2 := by
    calc _ ≤ ∑ a ∈ Finset.range M, ‖∑ b ∈ Finset.range M,
              (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ))))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hArg : -2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ))) =
                ((-(2 * Real.pi * ((k₁ : ℝ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℝ) * ((b : ℝ) / (M : ℝ)))) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hArg, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hF _
      _ = (M : ℝ) ^ 2 := by simp [sq]
  calc tentCoeff M k₁ * tentCoeff M k₂ * ‖∑ a ∈ Finset.range M, _‖
      ≤ tentCoeff M k₁ * tentCoeff M k₂ * (M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg (tentCoeff_nonneg M k₁) (tentCoeff_nonneg M k₂))
    _ = (M : ℝ) ^ 2 * tentCoeff M k₁ * tentCoeff M k₂ := by ring

theorem tent2DTrigPoly_approx {M K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K)
    (F : ℝ × ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF1 : ∀ p, |F p| ≤ 1)
    (hLip : ∀ x y x' y' : ℝ,
      |F (x, y) - F (x', y')| ≤ L * max (distToInt (x - x')) (distToInt (y - y'))) :
    let boxK := Finset.Icc (-(K : ℤ)) (K : ℤ)
    (∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK, ‖tent2DTrigCoeff M F k₁ k₂‖ ≤ (M : ℝ) ^ 2) ∧
    (∀ x y : ℝ,
      ‖(F (x, y) : ℂ) - ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK,
          tent2DTrigCoeff M F k₁ k₂ *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ)))‖ ≤
        L / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)) := by
  intro boxK
  have h1D := tentTrigPoly_approx hM hK
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < (M : ℝ) := by linarith
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hSum1 : ∑ k ∈ boxK, tentCoeff M k ≤ 1 := by
    have h := h1D.1
    rwa [Finset.sum_congr rfl fun k _ => abs_of_nonneg (tentCoeff_nonneg M k)] at h
  constructor
  · -- (1) Wiener `ℓ¹` norm `≤ M²`:
    calc ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK, ‖tent2DTrigCoeff M F k₁ k₂‖
        ≤ ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK, ((M : ℝ) ^ 2 * tentCoeff M k₁ * tentCoeff M k₂) :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => norm_tent2DTrigCoeff_le F hF1 k₁ k₂
      _ = (M : ℝ) ^ 2 * (∑ k₁ ∈ boxK, tentCoeff M k₁) * (∑ k₂ ∈ boxK, tentCoeff M k₂) := by
          symm
          rw [Finset.mul_sum (a := (M : ℝ) ^ 2), Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => by
            rw [Finset.mul_sum]
      _ ≤ (M : ℝ) ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSum1 (sq_nonneg _)) hSum1
            (Finset.sum_nonneg fun _ _ => tentCoeff_nonneg M _) (by positivity)
      _ = (M : ℝ) ^ 2 := by ring
  · -- (2) Uniform error `≤ L / M + 3 * M³ / K`:
    intro x y
    -- Intermediate exact bilinear tent interpolant `I_M(x, y)`:
    set I_M : ℝ := ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) * tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ))
    have hInterpErr : |F (x, y) - I_M| ≤ L / (M : ℝ) := by
      have hOne : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)) = 1 := by
        have hFact : ∀ a ∈ Finset.range M,
            ∑ b ∈ Finset.range M, tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)) =
            tentFun M (x - (a : ℝ) / (M : ℝ)) * ∑ b ∈ Finset.range M, tentFun M (y - (b : ℝ) / (M : ℝ)) :=
          fun a _ => (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl hFact, ← Finset.sum_mul, tentFun_partition_of_unity hM x,
            tentFun_partition_of_unity hM y, mul_one]
      have hDiffEq : F (x, y) - I_M = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F (x, y) - F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))) *
            (tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ))) := by
        have hF1eq : F (x, y) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
            F (x, y) * (tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ))) := by
          conv_lhs => rw [← mul_one (F (x, y)), ← hOne]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        conv_lhs => rw [hF1eq]
        dsimp only [I_M]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hDiffEq]
      calc |∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
              (F (x, y) - F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))) *
                (tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)))|
          ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
              |(F (x, y) - F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))) *
                (tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)))| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
              (L / (M : ℝ)) * (tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hTnn : 0 ≤ tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)) :=
              mul_nonneg (tentFun_nonneg M _) (tentFun_nonneg M _)
            rw [abs_mul, abs_of_nonneg hTnn]
            by_cases hA : 1 / (M : ℝ) ≤ distToInt (x - (a : ℝ) / (M : ℝ))
            · rw [tentFun_eq_zero_of_ge (by omega) hA, zero_mul, mul_zero, mul_zero]
            · by_cases hB : 1 / (M : ℝ) ≤ distToInt (y - (b : ℝ) / (M : ℝ))
              · rw [tentFun_eq_zero_of_ge (by omega) hB, mul_zero, mul_zero, mul_zero]
              · have hLipAB := hLip x y ((a : ℝ) / (M : ℝ)) ((b : ℝ) / (M : ℝ))
                have hMaxLe : max (distToInt (x - (a : ℝ) / (M : ℝ))) (distToInt (y - (b : ℝ) / (M : ℝ))) ≤ 1 / (M : ℝ) :=
                  max_le (le_of_not_ge hA) (le_of_not_ge hB)
                have hBd : |F (x, y) - F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))| ≤ L / (M : ℝ) :=
                  le_trans hLipAB (by rw [show L / (M : ℝ) = L * (1 / (M : ℝ)) by ring]; exact mul_le_mul_of_nonneg_left hMaxLe hL)
                exact mul_le_mul_of_nonneg_right hBd hTnn
        _ = (L / (M : ℝ)) * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
              tentFun M (x - (a : ℝ) / (M : ℝ)) * tentFun M (y - (b : ℝ) / (M : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = L / (M : ℝ) := by rw [hOne, mul_one]
    -- Algebraic identity: the 2D trigonometric sum equals `∑_{a,b} F(a/M, b/M) * tentTrigPoly(x - a/M) * tentTrigPoly(y - b/M)`!
    have hTrigId :
        ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK,
          tent2DTrigCoeff M F k₁ k₂ *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            tentTrigPoly M K (x - (a : ℝ) / (M : ℝ)) * tentTrigPoly M K (y - (b : ℝ) / (M : ℝ)) := by
      have hTerm : ∀ (k₁ k₂ : ℤ) (a b : ℕ),
          (tentCoeff M k₁ : ℂ) * (tentCoeff M k₂ : ℂ) *
            ((F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ))))) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) =
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            ((tentCoeff M k₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * ((x - (a : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
            ((tentCoeff M k₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * ((y - (b : ℝ) / (M : ℝ) : ℝ) : ℂ))) := by
        intro k₁ k₂ a b
        have hExp : Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ)))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * ((x - (a : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * ((y - (b : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc _ = (tentCoeff M k₁ : ℂ) * (tentCoeff M k₂ : ℂ) * (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * ((k₁ : ℂ) * ((a : ℝ) / (M : ℝ)) + (k₂ : ℂ) * ((b : ℝ) / (M : ℝ)))) *
                Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ)))) := by ring
          _ = _ := by rw [hExp]; ring
      -- Push sums and swap `(k₁, k₂)` with `(a, b)`:
      have hLHS : ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK,
            tent2DTrigCoeff M F k₁ k₂ * Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) =
          ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK, ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
            (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
              ((tentCoeff M k₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * ((x - (a : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
              ((tentCoeff M k₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * ((y - (b : ℝ) / (M : ℝ) : ℝ) : ℂ))) := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        unfold tent2DTrigCoeff
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => hTerm k₁ k₂ a b
      rw [hLHS]
      -- Swap sums: `k₁, k₂, a, b` → `a, b, k₁, k₂`:
      trans (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            ((tentCoeff M k₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * ((x - (a : ℝ) / (M : ℝ) : ℝ) : ℂ))) *
            ((tentCoeff M k₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * ((y - (b : ℝ) / (M : ℝ) : ℝ) : ℂ))))
      · simp_rw [Finset.sum_comm (s := boxK) (t := Finset.range M)]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold tentTrigPoly
        symm
        rw [Finset.mul_sum (a := (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
    -- Bound `‖(I_M : ℂ) - trigSum‖ ≤ 3 * M³ / K`:
    have hTrigErr : ‖(I_M : ℂ) - ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            tentTrigPoly M K (x - (a : ℝ) / (M : ℝ)) * tentTrigPoly M K (y - (b : ℝ) / (M : ℝ))‖ ≤
        3 * (M : ℝ) ^ 3 / (K : ℝ) := by
      have hPolyBd : ∀ t : ℝ, ‖tentTrigPoly M K t‖ ≤ 1 := fun t => by
        calc ‖tentTrigPoly M K t‖
            ≤ ∑ k ∈ boxK, ‖(tentCoeff M k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ := norm_sum_le _ _
          _ = ∑ k ∈ boxK, tentCoeff M k := Finset.sum_congr rfl fun k _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentCoeff_nonneg M k)]
              have hArg : 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) = ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [hArg, Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ 1 := hSum1
      have hICast : (I_M : ℂ) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            (tentFun M (x - (a : ℝ) / (M : ℝ)) : ℂ) * (tentFun M (y - (b : ℝ) / (M : ℝ)) : ℂ) := by
        dsimp only [I_M]; push_cast; rfl
      rw [hICast, ← Finset.sum_sub_distrib]
      calc ‖∑ a ∈ Finset.range M, _‖
          ≤ ∑ a ∈ Finset.range M, ‖∑ b ∈ Finset.range M,
              ((F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) * (tentFun M (x - (a : ℝ) / (M : ℝ)) : ℂ) * (tentFun M (y - (b : ℝ) / (M : ℝ)) : ℂ) -
               (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) * tentTrigPoly M K (x - (a : ℝ) / (M : ℝ)) * tentTrigPoly M K (y - (b : ℝ) / (M : ℝ)))‖ := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
            rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (2 * (M : ℝ) / (K : ℝ)) := by
            refine Finset.sum_le_sum fun a _ => le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
            set cF : ℂ := (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ)
            set u₁ : ℂ := (tentFun M (x - (a : ℝ) / (M : ℝ)) : ℂ)
            set u₂ : ℂ := tentTrigPoly M K (x - (a : ℝ) / (M : ℝ))
            set v₁ : ℂ := (tentFun M (y - (b : ℝ) / (M : ℝ)) : ℂ)
            set v₂ : ℂ := tentTrigPoly M K (y - (b : ℝ) / (M : ℝ))
            have hSplit : cF * u₁ * v₁ - cF * u₂ * v₂ = cF * ((u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)) := by ring
            have hCF1 : ‖cF‖ ≤ 1 := by dsimp [cF]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF1 _
            have hv1 : ‖v₁‖ ≤ 1 := by dsimp [v₁]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentFun_nonneg M _)]; exact tentFun_le_one M _
            rw [hSplit, norm_mul]
            calc ‖cF‖ * ‖(u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)‖
                ≤ 1 * (‖(u₁ - u₂) * v₁‖ + ‖u₂ * (v₁ - v₂)‖) :=
                  mul_le_mul hCF1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
              _ = ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by rw [one_mul, norm_mul, norm_mul]
              _ ≤ ((M : ℝ) / (K : ℝ)) * 1 + 1 * ((M : ℝ) / (K : ℝ)) :=
                  add_le_add (mul_le_mul (h1D.2 _) hv1 (norm_nonneg _) (by positivity))
                    (mul_le_mul (hPolyBd _) (h1D.2 _) (norm_nonneg _) zero_le_one)
              _ = 2 * (M : ℝ) / (K : ℝ) := by ring
        _ = 2 * (M : ℝ) ^ 3 / (K : ℝ) := by simp; ring
        _ ≤ 3 * (M : ℝ) ^ 3 / (K : ℝ) := by
            have : 0 ≤ (M : ℝ) ^ 3 / (K : ℝ) := by positivity
            linarith [show 2 * (M : ℝ) ^ 3 / (K : ℝ) = 2 * ((M : ℝ) ^ 3 / (K : ℝ)) by ring,
                      show 3 * (M : ℝ) ^ 3 / (K : ℝ) = 3 * ((M : ℝ) ^ 3 / (K : ℝ)) by ring]
    rw [hTrigId]
    have hTri : ‖(F (x, y) : ℂ) - ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            tentTrigPoly M K (x - (a : ℝ) / (M : ℝ)) * tentTrigPoly M K (y - (b : ℝ) / (M : ℝ))‖ ≤
        ‖(F (x, y) : ℂ) - (I_M : ℂ)‖ + ‖(I_M : ℂ) - ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (F ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ)) : ℂ) *
            tentTrigPoly M K (x - (a : ℝ) / (M : ℝ)) * tentTrigPoly M K (y - (b : ℝ) / (M : ℝ))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hNormI : ‖(F (x, y) : ℂ) - (I_M : ℂ)‖ = |F (x, y) - I_M| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hNormI] at hTri
    linarith

/-! ### 2. `StripPoly` Convex Polygons, Spatial Collars & Good-Angle Chord Stability -/

/-- A half-open rational/real linear strip `{ p ∈ ℝ² | lo ≤ a * p.1 + b * p.2 < hi }`
    with nonzero normal `(a, b)`. -/
structure HalfOpenStrip where
  a : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  hNorm : 0 < |a| + |b|

def HalfOpenStrip.mem (s : HalfOpenStrip) (p : ℝ × ℝ) : Prop :=
  s.lo ≤ s.a * p.1 + s.b * p.2 ∧ s.a * p.1 + s.b * p.2 < s.hi

/-- A convex half-open polygon inside `[0, 1)²` given by a finite list of `HalfOpenStrip`s
    (encompassing EVERY `paperRefinedPoly R0 M_dir c` and EVERY `microSubCell`!). -/
structure StripPoly where
  strips : List HalfOpenStrip

/-- All defining strips of `P`, prepending the unit-square strips `0 ≤ x < 1` and `0 ≤ y < 1`. -/
def StripPoly.allStrips (P : StripPoly) : List HalfOpenStrip :=
  ⟨1, 0, 0, 1, by norm_num⟩ :: ⟨0, 1, 0, 1, by norm_num⟩ :: P.strips

def StripPoly.mem (P : StripPoly) (p : ℝ × ℝ) : Prop :=
  ∀ s ∈ P.allStrips, s.mem p

def StripPoly.toSet (P : StripPoly) : Set (ℝ × ℝ) :=
  { p | P.mem p }

lemma StripPoly.mem_iff (P : StripPoly) (p : ℝ × ℝ) :
    P.mem p ↔ 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ ∀ s ∈ P.strips, s.mem p := by
  unfold StripPoly.mem StripPoly.allStrips HalfOpenStrip.mem
  simp only [List.mem_cons, forall_eq_or_imp, one_mul, zero_mul, add_zero, zero_add]
  tauto

lemma StripPoly.subset_unitSquare (P : StripPoly) :
    P.toSet ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := fun p hp => by
  have h := (P.mem_iff p).mp hp
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩

lemma StripPoly.convex (P : StripPoly) : Convex ℝ P.toSet := by
  intro p hp q hq a b ha hb hab s hs
  have hpS := hp s hs
  have hqS := hq s hs
  unfold HalfOpenStrip.mem at hpS hqS ⊢
  have hLin : s.a * (a • p + b • q).1 + s.b * (a • p + b • q).2 =
      a * (s.a * p.1 + s.b * p.2) + b * (s.a * q.1 + s.b * q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hLin]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hpS.1 ha
    have h2 := mul_le_mul_of_nonneg_left hqS.1 hb
    linarith [show a * s.lo + b * s.lo = s.lo by linear_combination s.lo * hab]
  · rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 := mul_lt_mul_of_pos_left hpS.2 haPos
      have h2 := mul_le_mul_of_nonneg_left hqS.2.le hb
      linarith [show a * s.hi + b * s.hi = s.hi by linear_combination s.hi * hab]

lemma StripPoly.measurableSet (P : StripPoly) : MeasurableSet P.toSet := by
  have hL : ∀ l : List HalfOpenStrip, MeasurableSet { p : ℝ × ℝ | ∀ s ∈ l, s.mem p } := fun l => by
    induction l with
    | nil =>
      have : { p : ℝ × ℝ | ∀ s ∈ ([] : List HalfOpenStrip), s.mem p } = Set.univ := by ext; simp
      rw [this]; exact MeasurableSet.univ
    | cons s t ih =>
      have hEq : { p : ℝ × ℝ | ∀ u ∈ s :: t, u.mem p } =
          ((fun p : ℝ × ℝ => s.a * p.1 + s.b * p.2) ⁻¹' Set.Ico s.lo s.hi) ∩
          { p : ℝ × ℝ | ∀ u ∈ t, u.mem p } := by
        ext p; simp [HalfOpenStrip.mem]
      rw [hEq]
      have hCont : Continuous (fun p : ℝ × ℝ => s.a * p.1 + s.b * p.2) :=
        (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
      exact (measurableSet_Ico.preimage hCont.measurable).inter ih
  exact hL P.allStrips

/-- Total `ℓ¹` normal-weight of a `StripPoly`. -/
noncomputable def StripPoly.normalSum (P : StripPoly) : ℝ :=
  (P.allStrips.map fun s => |s.a| + |s.b|).sum

lemma StripPoly.normalSum_ge_two (P : StripPoly) : 2 ≤ P.normalSum := by
  unfold StripPoly.normalSum StripPoly.allStrips
  simp only [List.map_cons, List.sum_cons, abs_one, abs_zero, add_zero, zero_add]
  have hNN : ∀ l : List HalfOpenStrip, 0 ≤ (l.map fun s => |s.a| + |s.b|).sum := fun l => by
    induction l with
    | nil => simp
    | cons h t ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg h.a, abs_nonneg h.b]
  linarith [hNN P.strips]

/-- Minimum normal length `min_{s ∈ P.allStrips} (|s.a| + |s.b|) > 0`. -/
noncomputable def StripPoly.minNormal (P : StripPoly) : ℝ :=
  P.allStrips.foldr (fun s acc => min (|s.a| + |s.b|) acc) 1

lemma StripPoly.minNormal_pos (P : StripPoly) : 0 < P.minNormal := by
  unfold StripPoly.minNormal
  have hPos : ∀ l : List HalfOpenStrip, 0 < l.foldr (fun s acc => min (|s.a| + |s.b|) acc) 1 := fun l => by
    induction l with
    | nil => norm_num
    | cons h t ih => exact lt_min h.hNorm ih
  exact hPos P.allStrips

lemma StripPoly.minNormal_le (P : StripPoly) {s : HalfOpenStrip} (hs : s ∈ P.allStrips) :
    P.minNormal ≤ |s.a| + |s.b| := by
  unfold StripPoly.minNormal
  have hLe : ∀ (l : List HalfOpenStrip), s ∈ l → l.foldr (fun s acc => min (|s.a| + |s.b|) acc) 1 ≤ |s.a| + |s.b| := fun l => by
    induction l with
    | nil => intro h; cases h
    | cons h t ih =>
      intro hMem; simp only [List.foldr_cons]
      rcases List.mem_cons.mp hMem with rfl | ht
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih ht)
  exact hLe P.allStrips hs

/-- Linear `1`-dimensional ramp `ramp η t = max 0 (min 1 (t / η))`. -/
noncomputable def smoothRamp (η t : ℝ) : ℝ :=
  max 0 (min 1 (t / η))

lemma smoothRamp_nonneg (η t : ℝ) : 0 ≤ smoothRamp η t := le_max_left _ _

lemma smoothRamp_le_one (η t : ℝ) : smoothRamp η t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma smoothRamp_eq_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : smoothRamp η t = 0 := by
  unfold smoothRamp
  have h1 : t / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hη.le
  exact max_eq_left (le_trans (min_le_right _ _) h1)

lemma smoothRamp_eq_one {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : smoothRamp η t = 1 := by
  unfold smoothRamp
  have h1 : 1 ≤ t / η := (one_le_div hη).mpr ht
  rw [min_eq_left h1]; exact max_eq_right zero_le_one

lemma smoothRamp_mono {η : ℝ} (hη : 0 < η) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    smoothRamp η t₁ ≤ smoothRamp η t₂ :=
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right h hη.le))

lemma abs_smoothRamp_sub_le {η : ℝ} (hη : 0 < η) (t₁ t₂ : ℝ) :
    |smoothRamp η t₁ - smoothRamp η t₂| ≤ (1 / η) * |t₁ - t₂| := by
  have hMin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      rcases min_cases 1 a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases min_cases 1 b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rw [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hMax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      rcases max_cases 0 a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases max_cases 0 b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rw [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  unfold smoothRamp
  calc |max 0 (min 1 (t₁ / η)) - max 0 (min 1 (t₂ / η))|
      ≤ |min 1 (t₁ / η) - min 1 (t₂ / η)| := hMax _ _
    _ ≤ |t₁ / η - t₂ / η| := hMin _ _
    _ = (1 / η) * |t₁ - t₂| := by
        rw [← sub_div, abs_div, abs_of_pos hη]; ring

/-- Outer/inner Lipschitz bump for a 1D half-open interval `[lo, hi)` with collar width `η > 0`. -/
noncomputable def stripBumpPlus (lo hi η t : ℝ) : ℝ :=
  smoothRamp η (t - (lo - η)) * smoothRamp η ((hi + η) - t)

noncomputable def stripBumpMinus (lo hi η t : ℝ) : ℝ :=
  smoothRamp η (t - lo) * smoothRamp η (hi - t)

lemma stripBump_bounds {lo hi η t : ℝ} (hη : 0 < η) :
    0 ≤ stripBumpMinus lo hi η t ∧
    stripBumpMinus lo hi η t ≤ scInd (lo ≤ t ∧ t < hi) ∧
    scInd (lo ≤ t ∧ t < hi) ≤ stripBumpPlus lo hi η t ∧
    stripBumpPlus lo hi η t ≤ 1 := by
  have hm0 : 0 ≤ stripBumpMinus lo hi η t := mul_nonneg (smoothRamp_nonneg _ _) (smoothRamp_nonneg _ _)
  have hp1 : stripBumpPlus lo hi η t ≤ 1 := by
    calc stripBumpPlus lo hi η t ≤ 1 * 1 :=
          mul_le_mul (smoothRamp_le_one _ _) (smoothRamp_le_one _ _) (smoothRamp_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hm1 : stripBumpMinus lo hi η t ≤ 1 := by
    calc stripBumpMinus lo hi η t ≤ 1 * 1 :=
          mul_le_mul (smoothRamp_le_one _ _) (smoothRamp_le_one _ _) (smoothRamp_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hp0 : 0 ≤ stripBumpPlus lo hi η t := mul_nonneg (smoothRamp_nonneg _ _) (smoothRamp_nonneg _ _)
  refine ⟨hm0, ?_, ?_, hp1⟩
  · unfold scInd; split_ifs with hIn
    · exact hm1
    · have hOut : t < lo ∨ hi ≤ t := by by_contra h; push Not at h; exact hIn h
      unfold stripBumpMinus
      rcases hOut with hLo | hHi
      · rw [smoothRamp_eq_zero hη (t := t - lo) (by linarith), zero_mul]
      · rw [smoothRamp_eq_zero hη (t := hi - t) (by linarith), mul_zero]
  · unfold scInd; split_ifs with hIn
    · unfold stripBumpPlus
      rw [smoothRamp_eq_one hη (by linarith [hIn.1]), smoothRamp_eq_one hη (by linarith [hIn.2]), mul_one]
    · exact hp0

lemma abs_stripBumpPlus_sub_le {lo hi η : ℝ} (hη : 0 < η) (t₁ t₂ : ℝ) :
    |stripBumpPlus lo hi η t₁ - stripBumpPlus lo hi η t₂| ≤ (2 / η) * |t₁ - t₂| := by
  unfold stripBumpPlus
  set a₁ := smoothRamp η (t₁ - (lo - η)); set a₂ := smoothRamp η (t₂ - (lo - η))
  set b₁ := smoothRamp η ((hi + η) - t₁); set b₂ := smoothRamp η ((hi + η) - t₂)
  have hSplit : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [hSplit]
  have h1 : |a₁ - a₂| ≤ (1 / η) * |t₁ - t₂| := by
    simpa [show (t₁ - (lo - η)) - (t₂ - (lo - η)) = t₁ - t₂ by ring] using
      abs_smoothRamp_sub_le hη (t₁ - (lo - η)) (t₂ - (lo - η))
  have h2 : |b₁ - b₂| ≤ (1 / η) * |t₁ - t₂| := by
    have hEq : |((hi + η) - t₁) - ((hi + η) - t₂)| = |t₁ - t₂| := by
      rw [show ((hi + η) - t₁) - ((hi + η) - t₂) = -(t₁ - t₂) by ring, abs_neg]
    simpa only [hEq] using abs_smoothRamp_sub_le hη ((hi + η) - t₁) ((hi + η) - t₂)
  calc |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)|
      ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ ((1 / η) * |t₁ - t₂|) * 1 + 1 * ((1 / η) * |t₁ - t₂|) :=
        add_le_add (mul_le_mul h1 (by rw [abs_of_nonneg (smoothRamp_nonneg _ _)]; exact smoothRamp_le_one _ _) (abs_nonneg _) (by positivity))
          (mul_le_mul (by rw [abs_of_nonneg (smoothRamp_nonneg _ _)]; exact smoothRamp_le_one _ _) h2 (abs_nonneg _) zero_le_one)
    _ = (2 / η) * |t₁ - t₂| := by ring

lemma abs_stripBumpMinus_sub_le {lo hi η : ℝ} (hη : 0 < η) (t₁ t₂ : ℝ) :
    |stripBumpMinus lo hi η t₁ - stripBumpMinus lo hi η t₂| ≤ (2 / η) * |t₁ - t₂| := by
  unfold stripBumpMinus
  set a₁ := smoothRamp η (t₁ - lo); set a₂ := smoothRamp η (t₂ - lo)
  set b₁ := smoothRamp η (hi - t₁); set b₂ := smoothRamp η (hi - t₂)
  have hSplit : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [hSplit]
  have h1 : |a₁ - a₂| ≤ (1 / η) * |t₁ - t₂| := by
    simpa [show (t₁ - lo) - (t₂ - lo) = t₁ - t₂ by ring] using
      abs_smoothRamp_sub_le hη (t₁ - lo) (t₂ - lo)
  have h2 : |b₁ - b₂| ≤ (1 / η) * |t₁ - t₂| := by
    have hEq : |(hi - t₁) - (hi - t₂)| = |t₁ - t₂| := by
      rw [show (hi - t₁) - (hi - t₂) = -(t₁ - t₂) by ring, abs_neg]
    simpa only [hEq] using abs_smoothRamp_sub_le hη (hi - t₁) (hi - t₂)
  calc |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)|
      ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ ((1 / η) * |t₁ - t₂|) * 1 + 1 * ((1 / η) * |t₁ - t₂|) :=
        add_le_add (mul_le_mul h1 (by rw [abs_of_nonneg (smoothRamp_nonneg _ _)]; exact smoothRamp_le_one _ _) (abs_nonneg _) (by positivity))
          (mul_le_mul (by rw [abs_of_nonneg (smoothRamp_nonneg _ _)]; exact smoothRamp_le_one _ _) h2 (abs_nonneg _) zero_le_one)
    _ = (2 / η) * |t₁ - t₂| := by ring

/-- Outer/inner Lipschitz polygon indicator bumps `polyBumpMinus P η ≤ 1_P ≤ polyBumpPlus P η`. -/
noncomputable def polyBumpPlus (P : StripPoly) (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  (P.allStrips.map fun s => stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2)).prod

noncomputable def polyBumpMinus (P : StripPoly) (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  (P.allStrips.map fun s => stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2)).prod

private lemma list_prod_bounds {α : Type*} (l : List α) (f : α → ℝ)
    (h0 : ∀ x ∈ l, 0 ≤ f x) (h1 : ∀ x ∈ l, f x ≤ 1) :
    0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha0 := h0 a (List.mem_cons_self)
    have ha1 := h1 a (List.mem_cons_self)
    have ht := ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    exact ⟨mul_nonneg ha0 ht.1, by calc f a * (t.map f).prod ≤ 1 * 1 := mul_le_mul ha1 ht.2 ht.1 zero_le_one
                                     _ = 1 := one_mul 1⟩

private lemma list_prod_sub_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hf0 : ∀ x ∈ l, 0 ≤ f x) (hf1 : ∀ x ∈ l, f x ≤ 1)
    (hg0 : ∀ x ∈ l, 0 ≤ g x) (hg1 : ∀ x ∈ l, g x ≤ 1) :
    |(l.map f).prod - (l.map g).prod| ≤ (l.map fun x => |f x - g x|).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hSplit : f a * (t.map f).prod - g a * (t.map g).prod =
        (f a - g a) * (t.map f).prod + g a * ((t.map f).prod - (t.map g).prod) := by ring
    rw [hSplit]
    have htf := list_prod_bounds t f (fun x hx => hf0 x (List.mem_cons_of_mem _ hx)) (fun x hx => hf1 x (List.mem_cons_of_mem _ hx))
    have hga0 := hg0 a (List.mem_cons_self)
    have hga1 := hg1 a (List.mem_cons_self)
    have hIH := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx)) (fun x hx => hf1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hg0 x (List.mem_cons_of_mem _ hx)) (fun x hx => hg1 x (List.mem_cons_of_mem _ hx))
    calc |(f a - g a) * (t.map f).prod + g a * ((t.map f).prod - (t.map g).prod)|
        ≤ |(f a - g a) * (t.map f).prod| + |g a * ((t.map f).prod - (t.map g).prod)| := abs_add_le _ _
      _ = |f a - g a| * |(t.map f).prod| + |g a| * |(t.map f).prod - (t.map g).prod| := by rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * (t.map fun x => |f x - g x|).sum :=
          add_le_add (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg htf.1]; exact htf.2) (abs_nonneg _))
            (mul_le_mul (by rw [abs_of_nonneg hga0]; exact hga1) hIH (abs_nonneg _) zero_le_one)
      _ = |f a - g a| + (t.map fun x => |f x - g x|).sum := by ring

theorem polyBump_sandwich (P : StripPoly) {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    0 ≤ polyBumpMinus P η p ∧
    polyBumpMinus P η p ≤ scInd (P.mem p) ∧
    scInd (P.mem p) ≤ polyBumpPlus P η p ∧
    polyBumpPlus P η p ≤ 1 := by
  have hmB := list_prod_bounds P.allStrips (fun s => stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2))
    (fun s _ => (stripBump_bounds hη).1) (fun s _ => le_trans (stripBump_bounds hη).2.1 (scInd_bounds _).2)
  have hpB := list_prod_bounds P.allStrips (fun s => stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2))
    (fun s _ => le_trans (scInd_bounds _).1 (stripBump_bounds hη).2.2.1) (fun s _ => (stripBump_bounds hη).2.2.2)
  refine ⟨hmB.1, ?_, ?_, hpB.2⟩
  · unfold scInd; split_ifs with hIn
    · exact hmB.2
    · unfold StripPoly.mem at hIn; push Not at hIn
      rcases hIn with ⟨s, hs, hNotS⟩
      have h0 : stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2) = 0 := by
        have hLe := (stripBump_bounds (lo := s.lo) (hi := s.hi) (t := s.a * p.1 + s.b * p.2) hη).2.1
        have hInd0 : scInd (s.lo ≤ s.a * p.1 + s.b * p.2 ∧ s.a * p.1 + s.b * p.2 < s.hi) = 0 := by
          unfold scInd; exact if_neg hNotS
        rw [hInd0] at hLe
        exact le_antisymm hLe (stripBump_bounds hη).1
      have hZeroIn : (0 : ℝ) ∈ P.allStrips.map (fun st => stripBumpMinus st.lo st.hi η (st.a * p.1 + st.b * p.2)) :=
        List.mem_map.mpr ⟨s, hs, h0⟩
      rw [polyBumpMinus, List.prod_eq_zero hZeroIn]
  · unfold scInd; split_ifs with hIn
    · unfold polyBumpPlus
      have hAll1 : ∀ x ∈ P.allStrips.map (fun s => stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2)), x = 1 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        have hGe := (stripBump_bounds (lo := s.lo) (hi := s.hi) (t := s.a * p.1 + s.b * p.2) hη).2.2.1
        have hInd1 : scInd (s.lo ≤ s.a * p.1 + s.b * p.2 ∧ s.a * p.1 + s.b * p.2 < s.hi) = 1 := by
          unfold scInd; exact if_pos (hIn s hs)
        rw [hInd1] at hGe
        exact le_antisymm (stripBump_bounds hη).2.2.2 hGe
      rw [List.prod_eq_one hAll1]
    · exact hpB.1

lemma polyBumpPlus_lipschitz (P : StripPoly) {η : ℝ} (hη : 0 < η) (p q : ℝ × ℝ) :
    |polyBumpPlus P η p - polyBumpPlus P η q| ≤ (2 * P.normalSum / η) * max |p.1 - q.1| |p.2 - q.2| := by
  unfold polyBumpPlus
  have h1 := list_prod_sub_le P.allStrips
    (fun s => stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2))
    (fun s => stripBumpPlus s.lo s.hi η (s.a * q.1 + s.b * q.2))
    (fun _ _ => le_trans (scInd_bounds _).1 (stripBump_bounds hη).2.2.1)
    (fun _ _ => (stripBump_bounds hη).2.2.2)
    (fun _ _ => le_trans (scInd_bounds _).1 (stripBump_bounds hη).2.2.1)
    (fun _ _ => (stripBump_bounds hη).2.2.2)
  have hSumLe : ∀ l : List HalfOpenStrip,
      (l.map fun s => |stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2) - stripBumpPlus s.lo s.hi η (s.a * q.1 + s.b * q.2)|).sum ≤
      (2 * (l.map fun s => |s.a| + |s.b|).sum / η) * max |p.1 - q.1| |p.2 - q.2| := fun l => by
    induction l with
    | nil => simp
    | cons s t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hStep : |stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2) - stripBumpPlus s.lo s.hi η (s.a * q.1 + s.b * q.2)| ≤
          (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| := by
        have hLin : |(s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2)| ≤ (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by
          have hEq : (s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2) = s.a * (p.1 - q.1) + s.b * (p.2 - q.2) := by ring
          rw [hEq]
          calc |s.a * (p.1 - q.1) + s.b * (p.2 - q.2)|
              ≤ |s.a| * |p.1 - q.1| + |s.b| * |p.2 - q.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ |s.a| * max |p.1 - q.1| |p.2 - q.2| + |s.b| * max |p.1 - q.1| |p.2 - q.2| :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
            _ = (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by ring
        calc _ ≤ (2 / η) * |(s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2)| := abs_stripBumpPlus_sub_le hη _ _
          _ ≤ (2 / η) * ((|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2|) := mul_le_mul_of_nonneg_left hLin (by positivity)
          _ = (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| := by ring
      linarith [show (2 * ((|s.a| + |s.b|) + (t.map fun s => |s.a| + |s.b|).sum) / η) * max |p.1 - q.1| |p.2 - q.2| =
        (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| +
        (2 * (t.map fun s => |s.a| + |s.b|).sum / η) * max |p.1 - q.1| |p.2 - q.2| by ring]
  exact le_trans h1 (hSumLe P.allStrips)

lemma polyBumpMinus_lipschitz (P : StripPoly) {η : ℝ} (hη : 0 < η) (p q : ℝ × ℝ) :
    |polyBumpMinus P η p - polyBumpMinus P η q| ≤ (2 * P.normalSum / η) * max |p.1 - q.1| |p.2 - q.2| := by
  unfold polyBumpMinus
  have h1 := list_prod_sub_le P.allStrips
    (fun s => stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2))
    (fun s => stripBumpMinus s.lo s.hi η (s.a * q.1 + s.b * q.2))
    (fun _ _ => (stripBump_bounds hη).1)
    (fun _ _ => le_trans (stripBump_bounds hη).2.1 (scInd_bounds _).2)
    (fun _ _ => (stripBump_bounds hη).1)
    (fun _ _ => le_trans (stripBump_bounds hη).2.1 (scInd_bounds _).2)
  have hSumLe : ∀ l : List HalfOpenStrip,
      (l.map fun s => |stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2) - stripBumpMinus s.lo s.hi η (s.a * q.1 + s.b * q.2)|).sum ≤
      (2 * (l.map fun s => |s.a| + |s.b|).sum / η) * max |p.1 - q.1| |p.2 - q.2| := fun l => by
    induction l with
    | nil => simp
    | cons s t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hStep : |stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2) - stripBumpMinus s.lo s.hi η (s.a * q.1 + s.b * q.2)| ≤
          (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| := by
        have hLin : |(s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2)| ≤ (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by
          have hEq : (s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2) = s.a * (p.1 - q.1) + s.b * (p.2 - q.2) := by ring
          rw [hEq]
          calc |s.a * (p.1 - q.1) + s.b * (p.2 - q.2)|
              ≤ |s.a| * |p.1 - q.1| + |s.b| * |p.2 - q.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ |s.a| * max |p.1 - q.1| |p.2 - q.2| + |s.b| * max |p.1 - q.1| |p.2 - q.2| :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
            _ = (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by ring
        calc _ ≤ (2 / η) * |(s.a * p.1 + s.b * p.2) - (s.a * q.1 + s.b * q.2)| := abs_stripBumpMinus_sub_le hη _ _
          _ ≤ (2 / η) * ((|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2|) := mul_le_mul_of_nonneg_left hLin (by positivity)
          _ = (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| := by ring
      linarith [show (2 * ((|s.a| + |s.b|) + (t.map fun s => |s.a| + |s.b|).sum) / η) * max |p.1 - q.1| |p.2 - q.2| =
        (2 * (|s.a| + |s.b|) / η) * max |p.1 - q.1| |p.2 - q.2| +
        (2 * (t.map fun s => |s.a| + |s.b|).sum / η) * max |p.1 - q.1| |p.2 - q.2| by ring]
  exact le_trans h1 (hSumLe P.allStrips)

lemma polyBumpPlus_eq_zero_of_outside (P : StripPoly) {η : ℝ} (hη : 0 < η) {p : ℝ × ℝ}
    (hOut : ¬ (-η < p.1 ∧ p.1 < 1 + η ∧ -η < p.2 ∧ p.2 < 1 + η)) :
    polyBumpPlus P η p = 0 := by
  unfold polyBumpPlus StripPoly.allStrips
  simp only [List.map_cons, List.prod_cons, one_mul, zero_mul, add_zero, zero_add]
  have hCases : p.1 ≤ -η ∨ 1 + η ≤ p.1 ∨ p.2 ≤ -η ∨ 1 + η ≤ p.2 := by
    by_contra h; push Not at h; exact hOut h
  rcases hCases with h1 | h2 | h3 | h4
  · rw [show stripBumpPlus 0 1 η p.1 = 0 by unfold stripBumpPlus; rw [smoothRamp_eq_zero hη (t := p.1 - (0 - η)) (by linarith), zero_mul], zero_mul]
  · rw [show stripBumpPlus 0 1 η p.1 = 0 by unfold stripBumpPlus; rw [smoothRamp_eq_zero hη (t := (1 + η) - p.1) (by linarith), mul_zero], zero_mul]
  · rw [show stripBumpPlus 0 1 η p.2 = 0 by unfold stripBumpPlus; rw [smoothRamp_eq_zero hη (t := p.2 - (0 - η)) (by linarith), zero_mul], zero_mul, mul_zero]
  · rw [show stripBumpPlus 0 1 η p.2 = 0 by unfold stripBumpPlus; rw [smoothRamp_eq_zero hη (t := (1 + η) - p.2) (by linarith), mul_zero], zero_mul, mul_zero]

/-- Collar indicator bound: `polyBumpPlus P η p - polyBumpMinus P η p > 0` implies `p` lies in the
    `η`-collar of at least one boundary edge of `P`! -/
lemma polyBump_diff_support (P : StripPoly) {η : ℝ} (hη : 0 < η) {p : ℝ × ℝ}
    (hPos : 0 < polyBumpPlus P η p - polyBumpMinus P η p) :
    (-η < p.1 ∧ p.1 < 1 + η ∧ -η < p.2 ∧ p.2 < 1 + η) ∧
    ∃ s ∈ P.allStrips,
      |s.a * p.1 + s.b * p.2 - s.lo| ≤ η ∨ |s.a * p.1 + s.b * p.2 - s.hi| ≤ η := by
  have hIn : -η < p.1 ∧ p.1 < 1 + η ∧ -η < p.2 ∧ p.2 < 1 + η := by
    by_contra hOut
    have hp0 := polyBumpPlus_eq_zero_of_outside P hη hOut
    have hm0 := (polyBump_sandwich P hη p).1
    linarith
  refine ⟨hIn, ?_⟩
  by_contra hNone; push Not at hNone
  have hEqEach : ∀ s ∈ P.allStrips,
      stripBumpPlus s.lo s.hi η (s.a * p.1 + s.b * p.2) =
      stripBumpMinus s.lo s.hi η (s.a * p.1 + s.b * p.2) := fun s hs => by
    rcases hNone s hs with ⟨hLo, hHi⟩
    set t := s.a * p.1 + s.b * p.2
    unfold stripBumpPlus stripBumpMinus
    by_cases htLo : t < s.lo
    · have htLo' : t < s.lo - η := by rw [abs_of_neg (by linarith)] at hLo; linarith
      rw [smoothRamp_eq_zero hη (t := t - (s.lo - η)) (by linarith),
          smoothRamp_eq_zero hη (t := t - s.lo) (by linarith), zero_mul, zero_mul]
    · have htLo' : s.lo + η < t := by rw [abs_of_nonneg (by linarith)] at hLo; linarith
      by_cases htHi : t < s.hi
      · have htHi' : t < s.hi - η := by rw [abs_of_neg (by linarith)] at hHi; linarith
        rw [smoothRamp_eq_one hη (t := t - (s.lo - η)) (by linarith),
            smoothRamp_eq_one hη (t := (s.hi + η) - t) (by linarith),
            smoothRamp_eq_one hη (t := t - s.lo) (by linarith),
            smoothRamp_eq_one hη (t := s.hi - t) (by linarith)]
      · have htHi' : s.hi + η < t := by rw [abs_of_nonneg (by linarith)] at hHi; linarith
        rw [smoothRamp_eq_zero hη (t := (s.hi + η) - t) (by linarith),
            smoothRamp_eq_zero hη (t := s.hi - t) (by linarith), mul_zero, mul_zero]
  have hEq : polyBumpPlus P η p = polyBumpMinus P η p := by
    unfold polyBumpPlus polyBumpMinus
    congr 1; exact List.map_congr_left hEqEach
  linarith

/-- Symmetric fractional representative `fracSym t = fract(t + 1/2) - 1/2 ∈ [-1/2, 1/2)`. -/
noncomputable def fracSym (t : ℝ) : ℝ :=
  Int.fract (t + 1 / 2) - 1 / 2

lemma fracSym_eq_self {t : ℝ} (hLo : -(1 / 2 : ℝ) ≤ t) (hHi : t < 1 / 2) :
    fracSym t = t := by
  unfold fracSym
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring

lemma fracSym_add_int (t : ℝ) (m : ℤ) : fracSym (t + (m : ℝ)) = fracSym t := by
  unfold fracSym
  rw [show t + (m : ℝ) + 1 / 2 = (t + 1 / 2) + (m : ℝ) by ring, Int.fract_add_intCast]

lemma fracSym_bounds (t : ℝ) : -(1 / 2 : ℝ) ≤ fracSym t ∧ fracSym t < 1 / 2 := by
  unfold fracSym
  exact ⟨by linarith [Int.fract_nonneg (t + 1 / 2)], by linarith [Int.fract_lt_one (t + 1 / 2)]⟩

/-- Exact continuum chord length of a measurable set `C ⊆ [0, 1)²` through `p ∈ ℝ²` in primitive/nonzero
    direction `e ∈ ℤ × ℤ`, normalized by `r_∞(e)` (so `0 ≤ chordLen C p e ≤ 1` and ray-constant!). -/
noncomputable def chordLen (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) (e : ℤ × ℤ) : ℝ :=
  if e = (0, 0) then 0
  else if e.2.natAbs ≤ e.1.natAbs then
    ∫ t in (0 : ℝ)..1, scInd ((t, p.2 + ((e.2 : ℝ) / (e.1 : ℝ)) * (t - p.1)) ∈ C)
  else
    ∫ t in (0 : ℝ)..1, scInd ((p.1 + ((e.1 : ℝ) / (e.2 : ℝ)) * (t - p.2), t) ∈ C)

lemma chordLen_nonneg (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) (e : ℤ × ℤ) : 0 ≤ chordLen C p e := by
  unfold chordLen; split_ifs
  · exact le_rfl
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => (scInd_bounds _).1
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => (scInd_bounds _).1

lemma chordLen_le_one {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) (p : ℝ × ℝ) (e : ℤ × ℤ) :
    chordLen C p e ≤ 1 := by
  unfold chordLen; split_ifs
  · exact zero_le_one
  · have hInt : IntervalIntegrable (fun t : ℝ => scInd ((t, p.2 + ((e.2 : ℝ) / (e.1 : ℝ)) * (t - p.1)) ∈ C)) volume 0 1 := by
      let L : ℝ → ℝ × ℝ := fun t => (t, p.2 + ((e.2 : ℝ) / (e.1 : ℝ)) * (t - p.1))
      have hCont : Continuous L := by dsimp [L]; fun_prop
      have hEq : (fun t : ℝ => scInd (L t ∈ C)) = (L ⁻¹' C).indicator (fun _ => (1 : ℝ)) := by
        funext t; by_cases ht : L t ∈ C <;> simp [scInd, ht]
      rw [hEq]
      have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      exact ⟨hc.1.indicator (hC.preimage hCont.measurable), hc.2.indicator (hC.preimage hCont.measurable)⟩
    calc _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hInt intervalIntegrable_const fun _ _ => (scInd_bounds _).2
      _ = 1 := by simp
  · have hInt : IntervalIntegrable (fun t : ℝ => scInd ((p.1 + ((e.1 : ℝ) / (e.2 : ℝ)) * (t - p.2), t) ∈ C)) volume 0 1 := by
      let L : ℝ → ℝ × ℝ := fun t => (p.1 + ((e.1 : ℝ) / (e.2 : ℝ)) * (t - p.2), t)
      have hCont : Continuous L := by dsimp [L]; fun_prop
      have hEq : (fun t : ℝ => scInd (L t ∈ C)) = (L ⁻¹' C).indicator (fun _ => (1 : ℝ)) := by
        funext t; by_cases ht : L t ∈ C <;> simp [scInd, ht]
      rw [hEq]
      have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      exact ⟨hc.1.indicator (hC.preimage hCont.measurable), hc.2.indicator (hC.preimage hCont.measurable)⟩
    calc _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hInt intervalIntegrable_const fun _ _ => (scInd_bounds _).2
      _ = 1 := by simp

lemma chordLen_primVec (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    chordLen C p (primVec u) = chordLen C p u := by
  have hPrimNe : primVec u ≠ (0, 0) := by
    intro h0; have := mul_primVec_eq u; rw [h0] at this; simp at this; exact hu this.symm
  have hgPos : 0 < gcdVec u := gcdVec_pos_of_ne_zero hu
  have hgNe : (gcdVec u : ℝ) ≠ 0 := (Nat.cast_pos.mpr hgPos).ne'
  have hMul := mul_primVec_eq u
  have h1 : (u.1 : ℝ) = (gcdVec u : ℝ) * ((primVec u).1 : ℝ) := by
    have := congrArg Prod.fst hMul; dsimp only at this; exact_mod_cast this.symm
  have h2 : (u.2 : ℝ) = (gcdVec u : ℝ) * ((primVec u).2 : ℝ) := by
    have := congrArg Prod.snd hMul; dsimp only at this; exact_mod_cast this.symm
  have hAbs1 : u.1.natAbs = gcdVec u * (primVec u).1.natAbs := by
    have := congrArg (fun x : ℤ × ℤ => x.1.natAbs) hMul.symm; simpa [Int.natAbs_mul] using this
  have hAbs2 : u.2.natAbs = gcdVec u * (primVec u).2.natAbs := by
    have := congrArg (fun x : ℤ × ℤ => x.2.natAbs) hMul.symm; simpa [Int.natAbs_mul] using this
  have hIff : (primVec u).2.natAbs ≤ (primVec u).1.natAbs ↔ u.2.natAbs ≤ u.1.natAbs := by
    rw [hAbs1, hAbs2]; exact (Nat.mul_le_mul_left_iff hgPos).symm
  unfold chordLen; rw [if_neg hPrimNe, if_neg hu]
  by_cases hSec : (primVec u).2.natAbs ≤ (primVec u).1.natAbs
  · rw [if_pos hSec, if_pos (hIff.mp hSec)]
    have hSlope : (u.2 : ℝ) / (u.1 : ℝ) = ((primVec u).2 : ℝ) / ((primVec u).1 : ℝ) := by
      rw [h1, h2, mul_div_mul_left _ _ hgNe]
    rw [hSlope]
  · rw [if_neg hSec, if_neg (mt hIff.mpr hSec)]
    have hSlope : (u.1 : ℝ) / (u.2 : ℝ) = ((primVec u).1 : ℝ) / ((primVec u).2 : ℝ) := by
      rw [h1, h2, mul_div_mul_left _ _ hgNe]
    rw [hSlope]

/-- Bad-angle predicate: direction `e` is within angle `ε_bad` of some defining strip of `P`. -/
def IsBadAngle (P : StripPoly) (ε_bad : ℝ) (e : ℤ × ℤ) : Prop :=
  e = (0, 0) ∨ ∃ s ∈ P.allStrips,
    |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec e : ℝ)

lemma isBadAngle_primVec_iff (P : StripPoly) (ε_bad : ℝ) {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    IsBadAngle P ε_bad (primVec u) ↔ IsBadAngle P ε_bad u := by
  have hPrimNe : primVec u ≠ (0, 0) := by
    intro h0; have := mul_primVec_eq u; rw [h0] at this; simp at this; exact hu this.symm
  have hgPos : 0 < gcdVec u := gcdVec_pos_of_ne_zero hu
  have hgRPos : (0 : ℝ) < (gcdVec u : ℝ) := Nat.cast_pos.mpr hgPos
  have hMul := mul_primVec_eq u
  have h1 : (u.1 : ℝ) = (gcdVec u : ℝ) * ((primVec u).1 : ℝ) := by
    have := congrArg Prod.fst hMul; dsimp only at this; exact_mod_cast this.symm
  have h2 : (u.2 : ℝ) = (gcdVec u : ℝ) * ((primVec u).2 : ℝ) := by
    have := congrArg Prod.snd hMul; dsimp only at this; exact_mod_cast this.symm
  have hRInf : (rInfVec u : ℝ) = (gcdVec u : ℝ) * (rInfVec (primVec u) : ℝ) := by
    have hEq : rInfVec u = gcdVec u * rInfVec (primVec u) := by
      conv_lhs => rw [← hMul]
      simp [rInfVec, Int.natAbs_mul, Nat.mul_max_mul_left]
    exact_mod_cast hEq
  unfold IsBadAngle
  simp only [hPrimNe, hu, false_or]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  have hLHS : |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| = (gcdVec u : ℝ) * |s.a * ((primVec u).1 : ℝ) + s.b * ((primVec u).2 : ℝ)| := by
    rw [h1, h2, show s.a * ((gcdVec u : ℝ) * ((primVec u).1 : ℝ)) + s.b * ((gcdVec u : ℝ) * ((primVec u).2 : ℝ)) =
      (gcdVec u : ℝ) * (s.a * ((primVec u).1 : ℝ) + s.b * ((primVec u).2 : ℝ)) by ring, abs_mul, abs_of_pos hgRPos]
  rw [hLHS, hRInf, show ε_bad * (|s.a| + |s.b|) * ((gcdVec u : ℝ) * (rInfVec (primVec u) : ℝ)) =
    (gcdVec u : ℝ) * (ε_bad * (|s.a| + |s.b|) * (rInfVec (primVec u) : ℝ)) by ring]
  exact (mul_lt_mul_iff_right₀ hgRPos).symm

/-- **Good-Angle Uniform Spatial Lipschitz Stability of `chordLen P.toSet p e`**:
    Whenever `¬ IsBadAngle P ε_bad e` (`ε_bad > 0`), the chord length `p ↦ chordLen P.toSet p e`
    is uniformly `(4 / ε_bad)`-Lipschitz in `p` (INDEPENDENT of `e` and of `P.strips.length`!!)! -/
theorem abs_chordLen_sub_le_of_goodAngle (P : StripPoly) {ε_bad : ℝ} (hε : 0 < ε_bad)
    {e : ℤ × ℤ} (hGood : ¬ IsBadAngle P ε_bad e) (p q : ℝ × ℝ) :
    |chordLen P.toSet p e - chordLen P.toSet q e| ≤ (4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| := by
  have heNe : e ≠ (0, 0) := fun h0 => hGood (Or.inl h0)
  have hAllGood : ∀ s ∈ P.allStrips,
      ε_bad * (|s.a| + |s.b|) * (rInfVec e : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| := fun s hs => by
    by_contra hLt; exact hGood (Or.inr ⟨s, hs, lt_of_not_ge hLt⟩)
  set Δ : ℝ := (2 / ε_bad) * max |p.1 - q.1| |p.2 - q.2|
  have hΔ0 : 0 ≤ Δ := mul_nonneg (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
  -- General 1D shifted-interval-intersection lemma: if `|L_s(p) - L_s(q)| ≤ Δ` and `|R_s(p) - R_s(q)| ≤ Δ`
  -- on every strip, then `t ∈ A_p → ∀ u`? Even simpler: `A_p ⊆ A_q + [-Δ, Δ]` AND `A_q ⊆ A_p + [-Δ, Δ]`,
  -- and BOTH `A_p, A_q ⊆ [0, 1]` are convex (intervals!), so `|len(A_p) - len(A_q)| ≤ 2 * Δ`!
  have hIntervalShift : ∀ (A B : Set ℝ),
      MeasurableSet A → MeasurableSet B →
      A ⊆ Set.Icc (0 : ℝ) 1 → B ⊆ Set.Icc (0 : ℝ) 1 →
      A.OrdConnected → B.OrdConnected →
      (∀ t ∈ A, t + Δ ∈ B ∨ t - Δ ∈ B ∨ ∀ u ∈ A, |u - t| ≤ 2 * Δ) →
      (∀ t ∈ B, t + Δ ∈ A ∨ t - Δ ∈ A ∨ ∀ u ∈ B, |u - t| ≤ 2 * Δ) →
      |(∫ t in (0 : ℝ)..1, scInd (t ∈ A)) - (∫ t in (0 : ℝ)..1, scInd (t ∈ B))| ≤ 2 * Δ := by
    intro A B hMA hMB hSubA hSubB hOrdA hOrdB hShiftAB hShiftBA
    -- Express `∫_0^1 scInd (t ∈ S)` via `sSup S - sInf S` when `S.Nonempty` (else `0`)!
    have hIntEq : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Set.Icc (0 : ℝ) 1 → S.OrdConnected →
        (∫ t in (0 : ℝ)..1, scInd (t ∈ S)) = if S.Nonempty then sSup S - sInf S else 0 := fun S hMS hSubS hOrdS => by
      split_ifs with hNE
      · have hInd : (fun t : ℝ => scInd (t ∈ S)) = S.indicator (fun _ => (1 : ℝ)) := by
          funext t; by_cases ht : t ∈ S <;> simp [scInd, ht]
        rw [hInd]
        exact scIndicator_integral_eq_length S hMS hSubS hOrdS hNE
      · have hE : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hNE
        subst hE; simp [scInd]
    rw [hIntEq A hMA hSubA hOrdA, hIntEq B hMB hSubB hOrdB]
    have hDiam : ∀ (S T : Set ℝ), S ⊆ Set.Icc 0 1 → T ⊆ Set.Icc 0 1 → S.Nonempty →
        (∀ t ∈ S, t + Δ ∈ T ∨ t - Δ ∈ T ∨ ∀ u ∈ S, |u - t| ≤ 2 * Δ) →
        sSup S - sInf S ≤ (if T.Nonempty then sSup T - sInf T else 0) + 2 * Δ := by
      intro S T hSubS hSubT hNES hSh
      have hBS1 : BddAbove S := ⟨1, fun x hx => (hSubS hx).2⟩
      have hBS0 : BddBelow S := ⟨0, fun x hx => (hSubS hx).1⟩
      by_cases hSmall : sSup S - sInf S ≤ 2 * Δ
      · have hTNN : 0 ≤ if T.Nonempty then sSup T - sInf T else 0 := by
          split_ifs with hNET
          · exact sub_nonneg.mpr (csInf_le_csSup hNET ⟨0, fun x hx => (hSubT hx).1⟩ ⟨1, fun x hx => (hSubT hx).2⟩)
          · exact le_rfl
        linarith
      · have hGt : 2 * Δ < sSup S - sInf S := lt_of_not_ge hSmall
        -- For every `ε > 0`, pick `x, y ∈ S` near `sInf S` and `sSup S`; since `y - x > 2 * Δ`,
        -- `hSh` forces BOTH `x ± Δ ∈ T` and `y ± Δ ∈ T`, so `sSup T - sInf T ≥ y - x - 2 * Δ`!
        have hEps : ∀ ε : ℝ, 0 < ε → sSup S - sInf S - 2 * ε ≤ (if T.Nonempty then sSup T - sInf T else 0) + 2 * Δ := fun ε hεPos => by
          set δ₀ := min ε ((sSup S - sInf S - 2 * Δ) / 4)
          have hδ₀Pos : 0 < δ₀ := lt_min hεPos (by linarith)
          obtain ⟨x, hxS, hxLt⟩ := (csInf_lt_iff hBS0 hNES).mp (show sInf S < sInf S + δ₀ by linarith)
          obtain ⟨y, hyS, hyGt⟩ := (lt_csSup_iff hBS1 hNES).mp (show sSup S - δ₀ < sSup S by linarith)
          have hyxGt : 2 * Δ < y - x := by
            have h1 : δ₀ ≤ (sSup S - sInf S - 2 * Δ) / 4 := min_le_right _ _
            linarith
          have hxT : x + Δ ∈ T ∨ x - Δ ∈ T := by
            rcases hSh x hxS with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr h2
            · have := h3 y hyS; rw [abs_of_pos (by linarith)] at this; linarith
          have hyT : y + Δ ∈ T ∨ y - Δ ∈ T := by
            rcases hSh y hyS with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr h2
            · have := h3 x hxS; rw [abs_of_neg (by linarith)] at this; linarith
          have hNET : T.Nonempty := by rcases hxT with h | h <;> exact ⟨_, h⟩
          rw [if_pos hNET]
          have hBT1 : BddAbove T := ⟨1, fun z hz => (hSubT hz).2⟩
          have hBT0 : BddBelow T := ⟨0, fun z hz => (hSubT hz).1⟩
          have hInfLe : sInf T ≤ x + Δ := by
            rcases hxT with h | h
            · exact csInf_le hBT0 h
            · linarith [csInf_le hBT0 h]
          have hSupGe : y - Δ ≤ sSup T := by
            rcases hyT with h | h
            · linarith [le_csSup hBT1 h]
            · exact le_csSup hBT1 h
          have hδLe : δ₀ ≤ ε := min_le_left _ _
          linarith
        by_contra hNot
        have hGap : 0 < (sSup S - sInf S) - ((if T.Nonempty then sSup T - sInf T else 0) + 2 * Δ) := by linarith
        linarith [hEps (((sSup S - sInf S) - ((if T.Nonempty then sSup T - sInf T else 0) + 2 * Δ)) / 4) (by linarith)]
    rw [abs_le]; constructor
    · by_cases hNEB : B.Nonempty
      · rw [if_pos hNEB]; linarith [hDiam B A hSubB hSubA hNEB hShiftBA]
      · rw [if_neg hNEB]
        have hANN : 0 ≤ if A.Nonempty then sSup A - sInf A else 0 := by
          split_ifs with hNEA
          · exact sub_nonneg.mpr (csInf_le_csSup hNEA ⟨0, fun x hx => (hSubA hx).1⟩ ⟨1, fun x hx => (hSubA hx).2⟩)
          · exact le_rfl
        linarith
    · by_cases hNEA : A.Nonempty
      · rw [if_pos hNEA]; linarith [hDiam A B hSubA hSubB hNEA hShiftAB]
      · rw [if_neg hNEA]
        have hBNN : 0 ≤ if B.Nonempty then sSup B - sInf B else 0 := by
          split_ifs with hNEB
          · exact sub_nonneg.mpr (csInf_le_csSup hNEB ⟨0, fun x hx => (hSubB hx).1⟩ ⟨1, fun x hx => (hSubB hx).2⟩)
          · exact le_rfl
        linarith
  -- Helper proving the shift property for any affine parameterization `t ↦ (α t, β t)` of slope `≤ 1`!
  have hApply : ∀ (L_p L_q : ℝ → ℝ × ℝ) (u : ℝ × ℝ),
      (∀ t, L_p t = (p.1 + u.1 * (t - (if u.1 = 1 then p.1 else p.2)),
                     p.2 + u.2 * (t - (if u.1 = 1 then p.1 else p.2)))) →
      (∀ t, L_q t = (q.1 + u.1 * (t - (if u.1 = 1 then q.1 else q.2)),
                     q.2 + u.2 * (t - (if u.1 = 1 then q.1 else q.2)))) →
      (u.1 = 1 ∧ |u.2| ≤ 1 ∨ u.2 = 1 ∧ |u.1| ≤ 1) →
      (∀ s ∈ P.allStrips, ε_bad * (|s.a| + |s.b|) ≤ |s.a * u.1 + s.b * u.2|) →
      |(∫ t in (0 : ℝ)..1, scInd (L_p t ∈ P.toSet)) -
       (∫ t in (0 : ℝ)..1, scInd (L_q t ∈ P.toSet))| ≤ 2 * Δ := by
    intro L_p L_q u hLp hLq huNorm huGood
    let A : Set ℝ := { t | L_p t ∈ P.toSet }
    let B : Set ℝ := { t | L_q t ∈ P.toSet }
    have hContP : Continuous L_p := by
      have : L_p = fun t => (p.1 + u.1 * (t - (if u.1 = 1 then p.1 else p.2)),
                              p.2 + u.2 * (t - (if u.1 = 1 then p.1 else p.2))) := funext hLp
      rw [this]; fun_prop
    have hContQ : Continuous L_q := by
      have : L_q = fun t => (q.1 + u.1 * (t - (if u.1 = 1 then q.1 else q.2)),
                              q.2 + u.2 * (t - (if u.1 = 1 then q.1 else q.2))) := funext hLq
      rw [this]; fun_prop
    have hSub : ∀ (L : ℝ → ℝ × ℝ) (r : ℝ × ℝ),
        (∀ t, L t = (r.1 + u.1 * (t - (if u.1 = 1 then r.1 else r.2)),
                     r.2 + u.2 * (t - (if u.1 = 1 then r.1 else r.2)))) →
        { t | L t ∈ P.toSet } ⊆ Set.Icc (0 : ℝ) 1 := fun L r hL t ht => by
      have hBox := P.subset_unitSquare ht
      rw [hL t] at hBox
      rcases huNorm with ⟨hu1, _⟩ | ⟨hu2, _⟩
      · simp only [hu1, ↓reduceIte, one_mul, add_sub_cancel] at hBox
        exact ⟨hBox.1.1, hBox.1.2.le⟩
      · by_cases hu1 : u.1 = 1
        · simp only [hu1, ↓reduceIte, one_mul, add_sub_cancel] at hBox
          exact ⟨hBox.1.1, hBox.1.2.le⟩
        · simp only [hu1, ↓reduceIte, hu2, one_mul, add_sub_cancel] at hBox
          exact ⟨hBox.2.1, hBox.2.2.le⟩
    have hOrd : ∀ (L : ℝ → ℝ × ℝ) (r : ℝ × ℝ),
        (∀ t, L t = (r.1 + u.1 * (t - (if u.1 = 1 then r.1 else r.2)),
                     r.2 + u.2 * (t - (if u.1 = 1 then r.1 else r.2)))) →
        ({ t | L t ∈ P.toSet }).OrdConnected := fun L r hL => by
      let c₀ := if u.1 = 1 then r.1 else r.2
      let aff : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
        AffineMap.lineMap (r.1 - u.1 * c₀, r.2 - u.2 * c₀) (r.1 + u.1 * (1 - c₀), r.2 + u.2 * (1 - c₀))
      have hAff : ∀ t, aff t = L t := fun t => by
        rw [hL t]; dsimp only [aff]; rw [AffineMap.lineMap_apply_module']
        refine Prod.ext ?_ ?_
        · change t * ((r.1 + u.1 * (1 - c₀)) - (r.1 - u.1 * c₀)) + (r.1 - u.1 * c₀) = r.1 + u.1 * (t - c₀); ring
        · change t * ((r.2 + u.2 * (1 - c₀)) - (r.2 - u.2 * c₀)) + (r.2 - u.2 * c₀) = r.2 + u.2 * (t - c₀); ring
      have hEq : { t | L t ∈ P.toSet } = aff ⁻¹' P.toSet := by ext t; simp [hAff]
      rw [hEq]; exact (P.convex.affine_preimage aff).ordConnected
    -- Core shift check: for any `p', q'` with `|p' - q'| ≤ max |p-q|`, if `t ∈ S_{p'}` and `t + Δ ∉ S_{q'}` and `t - Δ ∉ S_{q'}`,
    -- then ANY `t' ∈ S_{p'}` must satisfy `|t' - t| ≤ 2 * Δ`!
    -- Even better: if `L_p(t₁), L_p(t₂) ∈ P.toSet` with `t₁ + 2 Δ < t₂`, then the midpoint `(t₁ + t₂) / 2`?
    -- Directly: if `t ∈ A` and `t + Δ ∉ B`, then some strip `s` fails at `L_q(t + Δ)` (either `< s.lo` or `≥ s.hi`),
    -- which by `|s·(L_q(t) - L_p(t))| ≤ |s·u| * Δ` implies `s·L_p(t')` leaves `[s.lo, s.hi)` for all `t' ≥ t + 2 Δ` (if upper) or `t' ≤ t - 2 Δ` (if lower)!
    have hShift : ∀ (r₁ r₂ : ℝ × ℝ) (L₁ L₂ : ℝ → ℝ × ℝ),
        max |r₁.1 - r₂.1| |r₁.2 - r₂.2| = max |p.1 - q.1| |p.2 - q.2| →
        (∀ t, L₁ t = (r₁.1 + u.1 * (t - (if u.1 = 1 then r₁.1 else r₁.2)),
                      r₁.2 + u.2 * (t - (if u.1 = 1 then r₁.1 else r₁.2)))) →
        (∀ t, L₂ t = (r₂.1 + u.1 * (t - (if u.1 = 1 then r₂.1 else r₂.2)),
                      r₂.2 + u.2 * (t - (if u.1 = 1 then r₂.1 else r₂.2)))) →
        ∀ t, L₁ t ∈ P.toSet → L₂ (t + Δ) ∈ P.toSet ∨ L₂ (t - Δ) ∈ P.toSet ∨ ∀ w, L₁ w ∈ P.toSet → |w - t| ≤ 2 * Δ := by
      intro r₁ r₂ L₁ L₂ hMaxEq hL₁ hL₂ t ht
      have hDiffDot : ∀ (s : HalfOpenStrip) (hs : s ∈ P.allStrips) (x : ℝ),
          |(s.a * (L₂ x).1 + s.b * (L₂ x).2) - (s.a * (L₁ x).1 + s.b * (L₁ x).2)| ≤ |s.a * u.1 + s.b * u.2| * Δ := by
        intro s hs x
        have hStep : |(s.a * (L₂ x).1 + s.b * (L₂ x).2) - (s.a * (L₁ x).1 + s.b * (L₁ x).2)| ≤
            2 * (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by
          rw [hL₁ x, hL₂ x, ← hMaxEq]
          set M := max |r₁.1 - r₂.1| |r₁.2 - r₂.2|
          have hM1 : |r₂.1 - r₁.1| ≤ M := by rw [abs_sub_comm]; exact le_max_left _ _
          have hM2 : |r₂.2 - r₁.2| ≤ M := by rw [abs_sub_comm]; exact le_max_right _ _
          split_ifs with hu1
          · have hEq : (s.a * (r₂.1 + u.1 * (x - r₂.1)) + s.b * (r₂.2 + u.2 * (x - r₂.1))) -
                (s.a * (r₁.1 + u.1 * (x - r₁.1)) + s.b * (r₁.2 + u.2 * (x - r₁.1))) =
                s.b * ((r₂.2 - r₁.2) - u.2 * (r₂.1 - r₁.1)) := by rw [hu1]; ring
            have hu2Le : |u.2| ≤ 1 := by
              rcases huNorm with ⟨_, h⟩ | ⟨h2, _⟩
              · exact h
              · rw [h2]; norm_num
            rw [hEq, abs_mul]
            calc |s.b| * |(r₂.2 - r₁.2) - u.2 * (r₂.1 - r₁.1)|
                ≤ |s.b| * (|r₂.2 - r₁.2| + |u.2| * |r₂.1 - r₁.1|) :=
                  mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact abs_sub _ _) (abs_nonneg _)
              _ ≤ |s.b| * (M + 1 * M) :=
                  mul_le_mul_of_nonneg_left (add_le_add hM2 (mul_le_mul hu2Le hM1 (abs_nonneg _) zero_le_one)) (abs_nonneg _)
              _ = 2 * |s.b| * M := by ring
              _ ≤ 2 * (|s.a| + |s.b|) * M := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg s.a]) (le_trans (abs_nonneg _) hM1)
          · have hu2 : u.2 = 1 := by rcases huNorm with ⟨h1, _⟩ | ⟨h2, _⟩; exact absurd h1 hu1; exact h2
            have hu1Le : |u.1| ≤ 1 := by rcases huNorm with ⟨h1, _⟩ | ⟨_, h1⟩; exact absurd h1 hu1; exact h1
            have hEq : (s.a * (r₂.1 + u.1 * (x - r₂.2)) + s.b * (r₂.2 + u.2 * (x - r₂.2))) -
                (s.a * (r₁.1 + u.1 * (x - r₁.2)) + s.b * (r₁.2 + u.2 * (x - r₁.2))) =
                s.a * ((r₂.1 - r₁.1) - u.1 * (r₂.2 - r₁.2)) := by rw [hu2]; ring
            rw [hEq, abs_mul]
            calc |s.a| * |(r₂.1 - r₁.1) - u.1 * (r₂.2 - r₁.2)|
                ≤ |s.a| * (|r₂.1 - r₁.1| + |u.1| * |r₂.2 - r₁.2|) :=
                  mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact abs_sub _ _) (abs_nonneg _)
              _ ≤ |s.a| * (M + 1 * M) :=
                  mul_le_mul_of_nonneg_left (add_le_add hM1 (mul_le_mul hu1Le hM2 (abs_nonneg _) zero_le_one)) (abs_nonneg _)
              _ = 2 * |s.a| * M := by ring
              _ ≤ 2 * (|s.a| + |s.b|) * M := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg s.b]) (le_trans (abs_nonneg _) hM1)
        have hGoodS := huGood s hs
        exact le_trans hStep (by
          dsimp only [Δ]
          have hMul := mul_le_mul_of_nonneg_right hGoodS (show 0 ≤ (2 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| by positivity)
          have hEqR : ε_bad * (|s.a| + |s.b|) * ((2 / ε_bad) * max |p.1 - q.1| |p.2 - q.2|) =
              2 * (|s.a| + |s.b|) * max |p.1 - q.1| |p.2 - q.2| := by field_simp [hε.ne']
          linarith)
      by_cases hPlus : L₂ (t + Δ) ∈ P.toSet
      · exact Or.inl hPlus
      by_cases hMinus : L₂ (t - Δ) ∈ P.toSet
      · exact Or.inr (Or.inl hMinus)
      right; right
      intro w hw
      have hDotShift : ∀ (s : HalfOpenStrip) (L : ℝ → ℝ × ℝ) (r : ℝ × ℝ),
          (∀ x, L x = (r.1 + u.1 * (x - (if u.1 = 1 then r.1 else r.2)),
                       r.2 + u.2 * (x - (if u.1 = 1 then r.1 else r.2)))) →
          ∀ x y : ℝ, (s.a * (L y).1 + s.b * (L y).2) - (s.a * (L x).1 + s.b * (L x).2) =
            (s.a * u.1 + s.b * u.2) * (y - x) := fun s L r hL x y => by rw [hL x, hL y]; ring
      -- Extract strip `s₁` violated at `t + Δ` and strip `s₂` violated at `t - Δ`:
      unfold StripPoly.toSet StripPoly.mem at hPlus hMinus
      simp only [Set.mem_setOf_eq] at hPlus hMinus
      push Not at hPlus hMinus
      rcases hPlus with ⟨s₁, hs₁, hFail1⟩
      rcases hMinus with ⟨s₂, hs₂, hFail2⟩
      have hSignCheck : ∀ (s : HalfOpenStrip) (hs : s ∈ P.allStrips) (σ : ℝ),
          (σ = 1 ∨ σ = -1) → ¬ s.mem (L₂ (t + σ * Δ)) → σ * (w - t) ≤ 2 * Δ := fun s hs σ hσ hFail => by
        have hDt := ht s hs; have hDw := hw s hs
        set μ := s.a * u.1 + s.b * u.2
        have hμPos : 0 < |μ| := lt_of_lt_of_le (mul_pos hε s.hNorm) (huGood s hs)
        have hD := hDiffDot s hs t
        have hL2Shift : (s.a * (L₂ (t + σ * Δ)).1 + s.b * (L₂ (t + σ * Δ)).2) - (s.a * (L₂ t).1 + s.b * (L₂ t).2) =
            μ * (σ * Δ) := by simpa [add_sub_cancel_left] using hDotShift s L₂ r₂ hL₂ t (t + σ * Δ)
        have hL1Shift : (s.a * (L₁ w).1 + s.b * (L₁ w).2) - (s.a * (L₁ t).1 + s.b * (L₁ t).2) =
            μ * (w - t) := hDotShift s L₁ r₁ hL₁ t w
        have hOut : s.a * (L₂ (t + σ * Δ)).1 + s.b * (L₂ (t + σ * Δ)).2 < s.lo ∨
            s.hi ≤ s.a * (L₂ (t + σ * Δ)).1 + s.b * (L₂ (t + σ * Δ)).2 := by
          unfold HalfOpenStrip.mem at hFail; by_contra h; push Not at h; exact hFail h
        rw [abs_le] at hD
        rcases lt_or_gt_of_ne (abs_pos.mp hμPos) with hμNeg | hμGt
        · have hAbs : |μ| = -μ := abs_of_neg hμNeg
          rw [hAbs] at hD
          rcases hσ with rfl | rfl
          · -- `σ = 1`, `μ < 0`: `L₂(t + Δ) = L₂(t) + μ Δ ≤ L₁(t) - μ Δ + μ Δ = L₁(t) < s.hi`! So `L₂(t+Δ) < s.lo`!
            rcases hOut with hLo | hHi
            · -- `s.lo > L₂(t + Δ) ≥ L₁(t) + 2 μ Δ`, and `L₁(w) = L₁(t) + μ(w - t) ≥ s.lo`, so `μ(w - t) > 2 μ Δ`, hence `w - t < 2 Δ`!
              have hIn1 : μ * (w - t) > 2 * μ * Δ := by linarith [hDw.1, hL1Shift, hL2Shift, hD.1, hLo]
              nlinarith only [hμNeg, hIn1]
            · linarith [hDt.2, hL2Shift, hD.2, hHi]
          · -- `σ = -1`, `μ < 0`: `L₂(t - Δ) = L₂(t) - μ Δ ≥ L₁(t) + μ Δ - μ Δ = L₁(t) ≥ s.lo`! So `L₂(t-Δ) ≥ s.hi`!
            rcases hOut with hLo | hHi
            · linarith [hDt.1, hL2Shift, hD.1, hLo]
            · have hIn1 : μ * (w - t) < -2 * μ * Δ := by linarith [hDw.2, hL1Shift, hL2Shift, hD.2, hHi]
              nlinarith only [hμNeg, hIn1]
        · have hAbs : |μ| = μ := abs_of_pos hμGt
          rw [hAbs] at hD
          rcases hσ with rfl | rfl
          · -- `σ = 1`, `μ > 0`: `L₂(t + Δ) ≥ L₁(t) ≥ s.lo`! So `L₂(t + Δ) ≥ s.hi`!
            rcases hOut with hLo | hHi
            · linarith [hDt.1, hL2Shift, hD.1, hLo]
            · have hIn1 : μ * (w - t) < 2 * μ * Δ := by linarith [hDw.2, hL1Shift, hL2Shift, hD.2, hHi]
              nlinarith only [hμGt, hIn1]
          · -- `σ = -1`, `μ > 0`: `L₂(t - Δ) ≤ L₁(t) < s.hi`! So `L₂(t - Δ) < s.lo`!
            rcases hOut with hLo | hHi
            · have hIn1 : μ * (w - t) > -2 * μ * Δ := by linarith [hDw.1, hL1Shift, hL2Shift, hD.1, hLo]
              nlinarith only [hμGt, hIn1]
            · linarith [hDt.2, hL2Shift, hD.2, hHi]
      have hUp := hSignCheck s₁ hs₁ 1 (Or.inl rfl) (by simpa using hFail1)
      have hDn := hSignCheck s₂ hs₂ (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hFail2)
      rw [abs_le]; constructor <;> linarith
    exact hIntervalShift A B (P.measurableSet.preimage hContP.measurable) (P.measurableSet.preimage hContQ.measurable)
      (hSub L_p p hLp) (hSub L_q q hLq) (hOrd L_p p hLp) (hOrd L_q q hLq)
      (hShift p q L_p L_q rfl hLp hLq)
      (hShift q p L_q L_p (by rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]) hLq hLp)
  -- Dispatch horizontal vs vertical sector!
  simp only [chordLen, heNe, ↓reduceIte]
  by_cases hSec : e.2.natAbs ≤ e.1.natAbs
  · simp only [hSec, ↓reduceIte]
    have he1Ne : (e.1 : ℝ) ≠ 0 := by
      intro h0; apply heNe
      have h1 : e.1 = 0 := by exact_mod_cast h0
      have h2 : e.2 = 0 := Int.natAbs_eq_zero.mp (by rw [h1] at hSec; simpa using hSec)
      exact Prod.ext h1 h2
    have hrEq : (rInfVec e : ℝ) = |(e.1 : ℝ)| := by
      unfold rInfVec; rw [max_eq_left hSec]
      rcases le_or_gt 0 e.1 with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (e.1 : ℝ))]
        have hR := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg h)
        simpa using hR
      · rw [abs_of_neg (by exact_mod_cast h : (e.1 : ℝ) < 0)]
        have hZ : (e.1.natAbs : ℤ) = -e.1 := Int.ofNat_natAbs_of_nonpos h.le
        have hR : ((e.1.natAbs : ℤ) : ℝ) = ((-e.1 : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
        simpa using hR
    have hsLe1 : |(e.2 : ℝ) / (e.1 : ℝ)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr he1Ne), ← hrEq]
      have h2 : |(e.2 : ℝ)| = (e.2.natAbs : ℝ) := by
        rcases le_or_gt 0 e.2 with h | h
        · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (e.2 : ℝ))]
          have hR := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg h)
          simpa using hR.symm
        · rw [abs_of_neg (by exact_mod_cast h : (e.2 : ℝ) < 0)]
          have hZ : (e.2.natAbs : ℤ) = -e.2 := Int.ofNat_natAbs_of_nonpos h.le
          have hR : ((e.2.natAbs : ℤ) : ℝ) = ((-e.2 : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
          simpa using hR.symm
      rw [h2]; exact_mod_cast le_max_right e.1.natAbs e.2.natAbs
    have huGood : ∀ s ∈ P.allStrips, ε_bad * (|s.a| + |s.b|) ≤ |s.a * 1 + s.b * ((e.2 : ℝ) / (e.1 : ℝ))| := fun s hs => by
      have hG := hAllGood s hs; rw [hrEq] at hG
      have hEq : |s.a * 1 + s.b * ((e.2 : ℝ) / (e.1 : ℝ))| = |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| / |(e.1 : ℝ)| := by
        rw [← abs_div]; congr 1; field_simp [he1Ne]
      rw [hEq, le_div_iff₀ (abs_pos.mpr he1Ne)]; exact hG
    have hRes := hApply (fun t => (t, p.2 + ((e.2 : ℝ) / (e.1 : ℝ)) * (t - p.1)))
      (fun t => (t, q.2 + ((e.2 : ℝ) / (e.1 : ℝ)) * (t - q.1)))
      (1, (e.2 : ℝ) / (e.1 : ℝ))
      (fun t => by simp) (fun t => by simp) (Or.inl ⟨rfl, hsLe1⟩) huGood
    dsimp only [Δ] at hRes
    linarith [show 2 * (2 / ε_bad * max |p.1 - q.1| |p.2 - q.2|) = 4 / ε_bad * max |p.1 - q.1| |p.2 - q.2| by ring]
  · simp only [hSec, ↓reduceIte]
    have hLt : e.1.natAbs < e.2.natAbs := lt_of_not_ge hSec
    have he2Ne : (e.2 : ℝ) ≠ 0 := by intro h0; have hZ : e.2 = 0 := (by exact_mod_cast h0); rw [hZ] at hLt; simp at hLt
    have hrEq : (rInfVec e : ℝ) = |(e.2 : ℝ)| := by
      unfold rInfVec; rw [max_eq_right hLt.le]
      rcases le_or_gt 0 e.2 with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (e.2 : ℝ))]
        have hR := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg h)
        simpa using hR
      · rw [abs_of_neg (by exact_mod_cast h : (e.2 : ℝ) < 0)]
        have hZ : (e.2.natAbs : ℤ) = -e.2 := Int.ofNat_natAbs_of_nonpos h.le
        have hR : ((e.2.natAbs : ℤ) : ℝ) = ((-e.2 : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
        simpa using hR
    have hsLt1 : |(e.1 : ℝ) / (e.2 : ℝ)| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr he2Ne), ← hrEq]
      have h1 : |(e.1 : ℝ)| = (e.1.natAbs : ℝ) := by
        rcases le_or_gt 0 e.1 with h | h
        · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ (e.1 : ℝ))]
          have hR := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg h)
          simpa using hR.symm
        · rw [abs_of_neg (by exact_mod_cast h : (e.1 : ℝ) < 0)]
          have hZ : (e.1.natAbs : ℤ) = -e.1 := Int.ofNat_natAbs_of_nonpos h.le
          have hR : ((e.1.natAbs : ℤ) : ℝ) = ((-e.1 : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
          simpa using hR.symm
      rw [h1]; unfold rInfVec; rw [max_eq_right hLt.le]; exact_mod_cast hLt
    have hu1Ne : (e.1 : ℝ) / (e.2 : ℝ) ≠ 1 := fun h => by rw [h, abs_one] at hsLt1; exact lt_irrefl 1 hsLt1
    have huGood : ∀ s ∈ P.allStrips, ε_bad * (|s.a| + |s.b|) ≤ |s.a * ((e.1 : ℝ) / (e.2 : ℝ)) + s.b * 1| := fun s hs => by
      have hG := hAllGood s hs; rw [hrEq] at hG
      have hEq : |s.a * ((e.1 : ℝ) / (e.2 : ℝ)) + s.b * 1| = |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| / |(e.2 : ℝ)| := by
        rw [← abs_div]; congr 1; field_simp [he2Ne]
      rw [hEq, le_div_iff₀ (abs_pos.mpr he2Ne)]; exact hG
    have hRes := hApply (fun t => (p.1 + ((e.1 : ℝ) / (e.2 : ℝ)) * (t - p.2), t))
      (fun t => (q.1 + ((e.1 : ℝ) / (e.2 : ℝ)) * (t - q.2), t))
      ((e.1 : ℝ) / (e.2 : ℝ), 1)
      (fun t => by simp [hu1Ne]) (fun t => by simp [hu1Ne]) (Or.inr ⟨rfl, hsLt1.le⟩) huGood
    dsimp only [Δ] at hRes
    linarith [show 2 * (2 / ε_bad * max |p.1 - q.1| |p.2 - q.2|) = 4 / ε_bad * max |p.1 - q.1| |p.2 - q.2| by ring]

/-! ### 2B. Collar Lattice Count, Bad-Angle `K0` Mass & Scale-40 Periodic Step Weights -/

/-- Sum of `1 / (|a| + |b|)` over all defining strips of `P` (used for collar lattice count). -/
noncomputable def StripPoly.invNormSum (P : StripPoly) : ℝ :=
  (P.allStrips.map fun s => 1 / (|s.a| + |s.b|)).sum

lemma StripPoly.invNormSum_nonneg (P : StripPoly) : 0 ≤ P.invNormSum := by
  unfold StripPoly.invNormSum
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
    exact div_nonneg zero_le_one s.hNorm.le

lemma StripPoly.normalSum_pos (P : StripPoly) : 0 < P.normalSum := by
  linarith [P.normalSum_ge_two]

/-- Elementary 1D integer interval cardinality: `|{m ∈ ℤ | |m - α| ≤ R}| ≤ 2 R + 1` for `R ≥ 0`. -/
private lemma card_int_abs_sub_le (S : Finset ℤ) (α R : ℝ) (hR : 0 ≤ R) :
    ((S.filter fun m : ℤ => |(m : ℝ) - α| ≤ R).card : ℝ) ≤ 2 * R + 1 := by
  set a : ℤ := Int.ceil (α - R)
  set b : ℤ := Int.floor (α + R)
  have hSub : S.filter (fun m : ℤ => |(m : ℝ) - α| ≤ R) ⊆ Finset.Icc a b := fun m hm => by
    have hAbs := (Finset.mem_filter.mp hm).2
    rw [abs_le] at hAbs
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hCardLe : (S.filter fun m : ℤ => |(m : ℝ) - α| ≤ R).card ≤ (Finset.Icc a b).card :=
    Finset.card_le_card hSub
  by_cases hab : a ≤ b
  · have hEq : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hNN : 0 ≤ b + 1 - a := by omega
      have hZ : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hNN
      rw [← Int.cast_natCast] at hZ
      push_cast at hZ
      linarith
    have hCast : ((S.filter fun m : ℤ => |(m : ℝ) - α| ≤ R).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) :=
      Nat.cast_le.mpr hCardLe
    have ha : α - R ≤ (a : ℝ) := Int.le_ceil _
    have hb : (b : ℝ) ≤ α + R := Int.floor_le _
    linarith
  · have hEmp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hEmp, Finset.card_empty, Nat.le_zero] at hCardLe
    rw [hCardLe, Nat.cast_zero]; linarith

/-- Lattice-point count of a single `η`-collar `|a * (v.1 / n) + b * (v.2 / n) - c| ≤ η` inside `[-n, 2n]²`. -/
lemma card_strip_collar_le (s : HalfOpenStrip) (c : ℝ) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    let B := Finset.Icc (-(n : ℤ)) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ))
    ((B.filter fun v : ℤ × ℤ => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ) ≤
      16 * (η / (|s.a| + |s.b|)) * (n : ℝ) ^ 2 + 4 * (n : ℝ) := by
  intro B
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set I : Finset ℤ := Finset.Icc (-(n : ℤ)) (2 * (n : ℤ))
  have hCardI : (I.card : ℝ) ≤ 4 * (n : ℝ) := by
    have hEq : I.card = 3 * n + 1 := by
      dsimp [I]; rw [Int.card_Icc]; omega
    rw [hEq]; push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hMain : ∀ (a' b' : ℝ), 0 < |a'| + |b'| → |a'| ≤ |b'| →
      ((I ×ˢ I).filter fun v : ℤ × ℤ => |a' * ((v.1 : ℝ) / (n : ℝ)) + b' * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card ≤
      ∑ x ∈ I, (I.filter fun y : ℤ => |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c| ≤ η).card := fun a' b' _ _ => by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hBound : ∀ (a' b' : ℝ) (hN : 0 < |a'| + |b'|), |a'| ≤ |b'| →
      (((I ×ˢ I).filter fun v : ℤ × ℤ => |a' * ((v.1 : ℝ) / (n : ℝ)) + b' * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ) ≤
        16 * (η / (|a'| + |b'|)) * (n : ℝ) ^ 2 + 4 * (n : ℝ) := fun a' b' hN hLe => by
    have hbPos : 0 < |b'| := by linarith
    have hbGe : (|a'| + |b'|) / 2 ≤ |b'| := by linarith
    have hRLe : (η / |b'|) * (n : ℝ) ≤ 2 * (η / (|a'| + |b'|)) * (n : ℝ) := by
      have h1 : η / |b'| ≤ η / ((|a'| + |b'|) / 2) := div_le_div_of_nonneg_left hη.le (by positivity) hbGe
      have h2 : η / ((|a'| + |b'|) / 2) = 2 * (η / (|a'| + |b'|)) := by field_simp [hN.ne']
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 hnPos.le
    have hCast : (((I ×ˢ I).filter fun v : ℤ × ℤ => |a' * ((v.1 : ℝ) / (n : ℝ)) + b' * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ) ≤
        ∑ x ∈ I, ((I.filter fun y : ℤ => |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ) := by
      exact_mod_cast hMain a' b' hN hLe
    refine le_trans hCast ?_
    calc ∑ x ∈ I, ((I.filter fun y : ℤ => |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ)
        ≤ ∑ _x ∈ I, (4 * (η / (|a'| + |b'|)) * (n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          set α := ((n : ℝ) * c - a' * (x : ℝ)) / b'
          have hSub : I.filter (fun y : ℤ => |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c| ≤ η) ⊆
              I.filter (fun y : ℤ => |(y : ℝ) - α| ≤ (η / |b'|) * (n : ℝ)) := fun y hy => by
            rcases Finset.mem_filter.mp hy with ⟨hyI, hIneq⟩
            refine Finset.mem_filter.mpr ⟨hyI, ?_⟩
            have hbNe : b' ≠ 0 := abs_pos.mp hbPos
            have hEq : (y : ℝ) - α = ((n : ℝ) / b') * (a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c) := by
              dsimp [α]; field_simp [hbNe, hnPos.ne']; ring
            rw [hEq, abs_mul, abs_div, abs_of_pos hnPos]
            calc (n : ℝ) / |b'| * |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c|
                ≤ (n : ℝ) / |b'| * η := mul_le_mul_of_nonneg_left hIneq (by positivity)
              _ = (η / |b'|) * (n : ℝ) := by ring
          have hC1 : ((I.filter fun y : ℤ => |a' * ((x : ℝ) / (n : ℝ)) + b' * ((y : ℝ) / (n : ℝ)) - c| ≤ η).card : ℝ) ≤
              ((I.filter fun y : ℤ => |(y : ℝ) - α| ≤ (η / |b'|) * (n : ℝ)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hSub)
          linarith [hC1, card_int_abs_sub_le I α ((η / |b'|) * (n : ℝ)) (by positivity), hRLe]
      _ = (I.card : ℝ) * (4 * (η / (|a'| + |b'|)) * (n : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (n : ℝ)) * (4 * (η / (|a'| + |b'|)) * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hCardI (by positivity)
      _ = 16 * (η / (|a'| + |b'|)) * (n : ℝ) ^ 2 + 4 * (n : ℝ) := by ring
  rcases le_total |s.a| |s.b| with hLe | hGe
  · exact hBound s.a s.b s.hNorm hLe
  · -- Swap coordinates `(v.1, v.2) ↦ (v.2, v.1)`!
    have hSwap : (B.filter fun v => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card =
        ((I ×ˢ I).filter fun v => |s.b * ((v.1 : ℝ) / (n : ℝ)) + s.a * ((v.2 : ℝ) / (n : ℝ)) - c| ≤ η).card := by
      refine Finset.card_bij (fun v _ => (v.2, v.1)) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvB, hCond⟩
        rcases Finset.mem_product.mp hvB with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩
        simpa [add_comm] using hCond
      · intro u _ v _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvB, hCond⟩
        rcases Finset.mem_product.mp hvB with ⟨h1, h2⟩
        exact ⟨(v.2, v.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by simpa [add_comm] using hCond⟩, rfl⟩
    rw [hSwap, add_comm |s.a| |s.b|]
    exact hBound s.b s.a (by linarith [s.hNorm]) hGe

/-- Exact `η`-collar count for `polyBumpPlus P η (v / n) - scInd (v / n ∈ P.toSet) > 0`
    summed over any `v ∈ ℤ × ℤ` (for `0 < η ≤ 1/2`):
    `∑_{v ∈ [-n, 2n]²} (polyBumpPlus P η (v / n) - 1_P(v / n)) ≤ 32 η P.invNormSum n² + 8 |P.allStrips| n`! -/
theorem sum_polyBumpPlus_sub_ind_le (P : StripPoly) {η : ℝ} (hη : 0 < η) (hηHalf : η ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    let B := Finset.Icc (-(n : ℤ)) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ))
    ∑ v ∈ B, (polyBumpPlus P η ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) -
        scInd (((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) ∈ P.toSet)) ≤
      32 * η * P.invNormSum * (n : ℝ) ^ 2 + 8 * (P.allStrips.length : ℝ) * (n : ℝ) := by
  intro B
  have hDiffBound : ∀ v : ℤ × ℤ,
      polyBumpPlus P η ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) -
        scInd (((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) ∈ P.toSet) ≤
      (P.allStrips.map fun s =>
        (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.lo| ≤ η then (1 : ℝ) else 0) +
        (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.hi| ≤ η then (1 : ℝ) else 0)).sum := fun v => by
    set p : ℝ × ℝ := ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ))
    have hSand := polyBump_sandwich P hη p
    have hDiffLe1 : polyBumpPlus P η p - scInd (p ∈ P.toSet) ≤ 1 := by
      linarith [hSand.2.2, (scInd_bounds (p ∈ P.toSet)).1]
    by_cases hPos : 0 < polyBumpPlus P η p - scInd (p ∈ P.toSet)
    · have hPosPM : 0 < polyBumpPlus P η p - polyBumpMinus P η p := by
        have hS21 : polyBumpMinus P η p ≤ scInd (p ∈ P.toSet) := hSand.2.1
        linarith
      rcases (polyBump_diff_support P hη hPosPM).2 with ⟨s, hs, hCol⟩
      have hTermGe1 : (1 : ℝ) ≤
          (if |s.a * p.1 + s.b * p.2 - s.lo| ≤ η then (1 : ℝ) else 0) +
          (if |s.a * p.1 + s.b * p.2 - s.hi| ≤ η then (1 : ℝ) else 0) := by
        rcases hCol with h1 | h2
        · rw [if_pos h1]; split_ifs <;> norm_num
        · rw [if_pos h2]; split_ifs <;> norm_num
      have hElemLeSum : ∀ (l : List HalfOpenStrip) (f : HalfOpenStrip → ℝ),
          (∀ x ∈ l, 0 ≤ f x) → ∀ x ∈ l, f x ≤ (l.map f).sum := fun l f hf => by
        induction l with
        | nil => intro _ hx; cases hx
        | cons hd tl ih =>
          intro x hx
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | htl
          · have hTl0 : 0 ≤ (tl.map f).sum := List.sum_nonneg fun y hy => by
              rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hf z (List.mem_cons_of_mem _ hz)
            linarith
          · have hHd0 : 0 ≤ f hd := hf hd (List.mem_cons_self)
            have hRec := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) x htl
            linarith
      exact le_trans hDiffLe1 (le_trans hTermGe1 (hElemLeSum P.allStrips _ (fun _ _ => by split_ifs <;> norm_num) s hs))
    · have hListNN : 0 ≤ (P.allStrips.map fun s =>
          (if |s.a * p.1 + s.b * p.2 - s.lo| ≤ η then (1 : ℝ) else 0) +
          (if |s.a * p.1 + s.b * p.2 - s.hi| ≤ η then (1 : ℝ) else 0)).sum :=
        List.sum_nonneg fun y hy => by rcases List.mem_map.mp hy with ⟨s, _, rfl⟩; split_ifs <;> norm_num
      linarith [not_lt.mp hPos]
  -- Interchange `∑ v ∈ B` and `List.sum` over `P.allStrips`:
  have hSwapList : ∀ (l : List HalfOpenStrip),
      ∑ v ∈ B, (l.map fun s =>
        (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.lo| ≤ η then (1 : ℝ) else 0) +
        (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.hi| ≤ η then (1 : ℝ) else 0)).sum =
      (l.map fun s =>
        ((B.filter fun v => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.lo| ≤ η).card : ℝ) +
        ((B.filter fun v => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.hi| ≤ η).card : ℝ)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [← ih]
      congr 1
      simp only [Finset.sum_boole]
  have hListBound : ∀ (l : List HalfOpenStrip),
      (l.map fun s =>
        ((B.filter fun v => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.lo| ≤ η).card : ℝ) +
        ((B.filter fun v => |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.hi| ≤ η).card : ℝ)).sum ≤
      32 * η * (l.map fun s => 1 / (|s.a| + |s.b|)).sum * (n : ℝ) ^ 2 + 8 * (l.length : ℝ) * (n : ℝ) := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := card_strip_collar_le s s.lo hη hn
      have h2 := card_strip_collar_le s s.hi hη hn
      have hEq : 32 * η * (1 / (|s.a| + |s.b|) + (tl.map fun s => 1 / (|s.a| + |s.b|)).sum) * (n : ℝ) ^ 2 +
            8 * ((tl.length : ℝ) + 1) * (n : ℝ) =
          (32 * (η / (|s.a| + |s.b|)) * (n : ℝ) ^ 2 + 8 * (n : ℝ)) +
          (32 * η * (tl.map fun s => 1 / (|s.a| + |s.b|)).sum * (n : ℝ) ^ 2 + 8 * (tl.length : ℝ) * (n : ℝ)) := by ring
      linarith [h1, h2, ih, hEq]
  have _ := hηHalf
  calc _ ≤ ∑ v ∈ B, (P.allStrips.map fun s =>
            (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.lo| ≤ η then (1 : ℝ) else 0) +
            (if |s.a * ((v.1 : ℝ) / (n : ℝ)) + s.b * ((v.2 : ℝ) / (n : ℝ)) - s.hi| ≤ η then (1 : ℝ) else 0)).sum :=
          Finset.sum_le_sum fun v _ => hDiffBound v
    _ = _ := hSwapList P.allStrips
    _ ≤ 32 * η * P.invNormSum * (n : ℝ) ^ 2 + 8 * (P.allStrips.length : ℝ) * (n : ℝ) := hListBound P.allStrips

/-- Exact shell count of bad-angle directions for a single `HalfOpenStrip`:
    `#{e ∈ intBox r | rInfVec e = r ∧ |s.a * e.1 + s.b * e.2| < ε_bad * (|s.a| + |s.b|) * r} ≤ 36 ε_bad r + 8`. -/
lemma card_badAngle_shell_strip_le (s : HalfOpenStrip) {ε_bad : ℝ} (hε : 0 < ε_bad) {r : ℕ} (hr : 1 ≤ r) :
    (((intBox r).filter fun e => rInfVec e = r ∧
        |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)).card : ℝ) ≤
      36 * ε_bad * (r : ℝ) + 8 := by
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  set I : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  set Sh := (intBox r).filter fun e => rInfVec e = r ∧
      |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)
  -- Boundary of `intBox r` has at most `4 * (2 r + 1) ≤ 12 r` points!
  have hBdySub : ∀ (a' b' : ℝ) (hN : 0 < |a'| + |b'|), |a'| ≤ |b'| →
      (((intBox r).filter fun e => rInfVec e = r ∧
          |a' * (e.1 : ℝ) + b' * (e.2 : ℝ)| < ε_bad * (|a'| + |b'|) * (r : ℝ)).card : ℝ) ≤
        36 * ε_bad * (r : ℝ) + 8 := fun a' b' hN hLe => by
    set T := (intBox r).filter fun e => rInfVec e = r ∧
        |a' * (e.1 : ℝ) + b' * (e.2 : ℝ)| < ε_bad * (|a'| + |b'|) * (r : ℝ)
    by_cases hBig : 1 / 3 ≤ ε_bad
    · -- Trivial boundary bound: `T ⊆ ({±r} × I) ∪ (I × {±r})`, card `≤ 4 * (2 r + 1) ≤ 12 r ≤ 36 ε_bad r`!
      set Bdy := ({(r : ℤ), -(r : ℤ)} ×ˢ I) ∪ (I ×ˢ {(r : ℤ), -(r : ℤ)})
      have hSub : T ⊆ Bdy := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heBox, hrEq, _⟩
        rcases Finset.mem_product.mp heBox with ⟨h1, h2⟩
        have hCases : e.1.natAbs = r ∨ e.2.natAbs = r := by
          unfold rInfVec at hrEq
          rcases max_cases e.1.natAbs e.2.natAbs with ⟨h, _⟩ | ⟨h, _⟩
          · left; omega
          · right; omega
        rw [Finset.mem_union]
        rcases hCases with hE1 | hE2
        · left; refine Finset.mem_product.mpr ⟨?_, h2⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq e.1 with hP | hM
          · left; omega
          · right; omega
        · right; refine Finset.mem_product.mpr ⟨h1, ?_⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq e.2 with hP | hM
          · left; omega
          · right; omega
      have hCardI : I.card = 2 * r + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
      have hCard2 : ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      have hBdyCard : Bdy.card ≤ 4 * (2 * r + 1) := by
        calc Bdy.card ≤ ({(r : ℤ), -(r : ℤ)} ×ˢ I).card + (I ×ˢ {(r : ℤ), -(r : ℤ)}).card := Finset.card_union_le _ _
          _ = ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card * I.card + I.card * ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card := by
              rw [Finset.card_product, Finset.card_product]
          _ ≤ 2 * (2 * r + 1) + (2 * r + 1) * 2 := by rw [hCardI]; exact Nat.add_le_add (Nat.mul_le_mul_right _ hCard2) (Nat.mul_le_mul_left _ hCard2)
          _ = 4 * (2 * r + 1) := by ring
      have hTLe : (T.card : ℝ) ≤ 4 * (2 * (r : ℝ) + 1) := by exact_mod_cast le_trans (Finset.card_le_card hSub) hBdyCard
      have h12 : 4 * (2 * (r : ℝ) + 1) ≤ 12 * (r : ℝ) := by linarith
      have h36 : 12 * (r : ℝ) ≤ 36 * ε_bad * (r : ℝ) := by nlinarith only [hBig, hrPos]
      linarith
    · -- `ε_bad < 1/3` and `|a'| ≤ |b'|`:
      -- Split `T` into `V_pos` (`e.1 = r`), `V_neg` (`e.1 = -r`), `H_pos` (`e.2 = r`), `H_neg` (`e.2 = -r`):
      have hEpsLt : ε_bad < 1 / 3 := lt_of_not_ge hBig
      have hbPos : 0 < |b'| := by linarith
      have hbNe : b' ≠ 0 := abs_pos.mp hbPos
      have hbGe : (|a'| + |b'|) / 2 ≤ |b'| := by linarith
      set Vp := T.filter fun e => e.1 = (r : ℤ)
      set Vm := T.filter fun e => e.1 = -(r : ℤ)
      set Hp := T.filter fun e => e.2 = (r : ℤ)
      set Hm := T.filter fun e => e.2 = -(r : ℤ)
      have hCov : T ⊆ Vp ∪ Vm ∪ Hp ∪ Hm := fun e he => by
        have hrEq := (Finset.mem_filter.mp he).2.1
        have hCases : e.1.natAbs = r ∨ e.2.natAbs = r := by
          unfold rInfVec at hrEq
          rcases max_cases e.1.natAbs e.2.natAbs with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> omega
        simp only [Finset.mem_union, Vp, Vm, Hp, Hm, Finset.mem_filter]
        rcases hCases with h1 | h2
        · rcases Int.natAbs_eq e.1 with hP | hM
          · left; left; left; exact ⟨he, by omega⟩
          · left; left; right; exact ⟨he, by omega⟩
        · rcases Int.natAbs_eq e.2 with hP | hM
          · left; right; exact ⟨he, by omega⟩
          · right; exact ⟨he, by omega⟩
      -- Helper for vertical sides `e.1 = σ * r`: `|e.2 - (-a' * σ * r / b')| ≤ 2 ε_bad r` ⇒ `≤ 4 ε_bad r + 1`!
      have hVert : ∀ (σ : ℤ), ((T.filter fun e => e.1 = σ * (r : ℤ)).card : ℝ) ≤ 4 * ε_bad * (r : ℝ) + 1 := fun σ => by
        set α := -(a' * ((σ * (r : ℤ) : ℤ) : ℝ)) / b'
        have hCardInj : (T.filter fun e => e.1 = σ * (r : ℤ)).card ≤
            (I.filter fun y : ℤ => |(y : ℝ) - α| ≤ 2 * ε_bad * (r : ℝ)).card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heT, he1⟩
            rcases Finset.mem_filter.mp heT with ⟨heBox, _, hBad⟩
            refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp heBox).2, ?_⟩
            have hEq : (e.2 : ℝ) - α = (a' * (e.1 : ℝ) + b' * (e.2 : ℝ)) / b' := by
              rw [he1]; dsimp [α]; field_simp [hbNe]; ring
            rw [hEq, abs_div]
            have h1 : |a' * (e.1 : ℝ) + b' * (e.2 : ℝ)| / |b'| ≤ (ε_bad * (|a'| + |b'|) * (r : ℝ)) / |b'| :=
              div_le_div_of_nonneg_right hBad.le hbPos.le
            have h2 : (ε_bad * (|a'| + |b'|) * (r : ℝ)) / |b'| ≤ (ε_bad * (|a'| + |b'|) * (r : ℝ)) / ((|a'| + |b'|) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hbGe
            have h3 : (ε_bad * (|a'| + |b'|) * (r : ℝ)) / ((|a'| + |b'|) / 2) = 2 * ε_bad * (r : ℝ) := by
              field_simp [hN.ne']
            linarith
          · intro u hu v hv h2
            exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) h2
        have hCast : ((T.filter fun e => e.1 = σ * (r : ℤ)).card : ℝ) ≤
            ((I.filter fun y : ℤ => |(y : ℝ) - α| ≤ 2 * ε_bad * (r : ℝ)).card : ℝ) := Nat.cast_le.mpr hCardInj
        linarith [hCast, card_int_abs_sub_le I α (2 * ε_bad * (r : ℝ)) (by positivity)]
      -- Helper for horizontal sides `e.2 = σ * r` (`σ = ±1`):
      -- If `|a'| ≤ |b'| / 2`: `|a' e.1 + b' e.2| ≥ |b'| r - |a'| r ≥ (|b'|/2) r ≥ (1/3)(|a'|+|b'|) r > ε_bad (|a'|+|b'|) r`, EMPTY!
      -- If `|a'| > |b'| / 2`: `|a'| > (1/3)(|a'| + |b'|)`, so `|e.1 - (-b' σ r / a')| ≤ 3 ε_bad r` ⇒ `≤ 6 ε_bad r + 1`!
      have hHoriz : ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) →
          ((T.filter fun e => e.2 = σ * (r : ℤ)).card : ℝ) ≤ 6 * ε_bad * (r : ℝ) + 1 := fun σ hσ => by
        by_cases haSmall : |a'| ≤ |b'| / 2
        · have hEmp : T.filter (fun e => e.2 = σ * (r : ℤ)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heT, he2⟩
            rcases Finset.mem_filter.mp heT with ⟨heBox, _, hBad⟩
            have he1Le : |(e.1 : ℝ)| ≤ (r : ℝ) := by
              have := Finset.mem_Icc.mp (Finset.mem_product.mp heBox).1
              rw [abs_le]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
            have he2Abs : |(e.2 : ℝ)| = (r : ℝ) := by
              rw [he2]; rcases hσ with rfl | rfl
              · simp [abs_of_pos hrPos]
              · simp [abs_of_pos hrPos]
            have hRev : |b'| * (r : ℝ) - |a'| * (r : ℝ) ≤ |a' * (e.1 : ℝ) + b' * (e.2 : ℝ)| := by
              have h1 := abs_sub_abs_le_abs_sub (b' * (e.2 : ℝ)) (-(a' * (e.1 : ℝ)))
              rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_mul, he2Abs] at h1
              have h2 : |a'| * |(e.1 : ℝ)| ≤ |a'| * (r : ℝ) := mul_le_mul_of_nonneg_left he1Le (abs_nonneg _)
              linarith
            have hGe : (1 / 3 : ℝ) * (|a'| + |b'|) * (r : ℝ) ≤ |b'| * (r : ℝ) - |a'| * (r : ℝ) := by
              nlinarith only [haSmall, hrPos]
            have hGt : ε_bad * (|a'| + |b'|) * (r : ℝ) < (1 / 3 : ℝ) * (|a'| + |b'|) * (r : ℝ) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hEpsLt hN) hrPos
            linarith
          rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
        · have haGt : |b'| / 2 < |a'| := lt_of_not_ge haSmall
          have haPos : 0 < |a'| := by linarith
          have haNe : a' ≠ 0 := abs_pos.mp haPos
          have haGe : (|a'| + |b'|) / 3 ≤ |a'| := by linarith
          set α := -(b' * ((σ * (r : ℤ) : ℤ) : ℝ)) / a'
          have hCardInj : (T.filter fun e => e.2 = σ * (r : ℤ)).card ≤
              (I.filter fun x : ℤ => |(x : ℝ) - α| ≤ 3 * ε_bad * (r : ℝ)).card := by
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro e he
              rcases Finset.mem_filter.mp he with ⟨heT, he2⟩
              rcases Finset.mem_filter.mp heT with ⟨heBox, _, hBad⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp heBox).1, ?_⟩
              have hEq : (e.1 : ℝ) - α = (a' * (e.1 : ℝ) + b' * (e.2 : ℝ)) / a' := by
                rw [he2]; dsimp [α]; field_simp [haNe]; ring
              rw [hEq, abs_div]
              have h1 : |a' * (e.1 : ℝ) + b' * (e.2 : ℝ)| / |a'| ≤ (ε_bad * (|a'| + |b'|) * (r : ℝ)) / |a'| :=
                div_le_div_of_nonneg_right hBad.le haPos.le
              have h2 : (ε_bad * (|a'| + |b'|) * (r : ℝ)) / |a'| ≤ (ε_bad * (|a'| + |b'|) * (r : ℝ)) / ((|a'| + |b'|) / 3) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) haGe
              have h3 : (ε_bad * (|a'| + |b'|) * (r : ℝ)) / ((|a'| + |b'|) / 3) = 3 * ε_bad * (r : ℝ) := by
                field_simp [hN.ne']
              linarith
            · intro u hu v hv h1
              exact Prod.ext h1 ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          have hCast : ((T.filter fun e => e.2 = σ * (r : ℤ)).card : ℝ) ≤
              ((I.filter fun x : ℤ => |(x : ℝ) - α| ≤ 3 * ε_bad * (r : ℝ)).card : ℝ) := Nat.cast_le.mpr hCardInj
          linarith [hCast, card_int_abs_sub_le I α (3 * ε_bad * (r : ℝ)) (by positivity)]
      have hCardCov : T.card ≤ Vp.card + Vm.card + Hp.card + Hm.card := by
        calc T.card ≤ (Vp ∪ Vm ∪ Hp ∪ Hm).card := Finset.card_le_card hCov
          _ ≤ (Vp ∪ Vm ∪ Hp).card + Hm.card := Finset.card_union_le _ _
          _ ≤ (Vp ∪ Vm).card + Hp.card + Hm.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ Vp.card + Vm.card + Hp.card + Hm.card := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      have hCast : (T.card : ℝ) ≤ (Vp.card : ℝ) + (Vm.card : ℝ) + (Hp.card : ℝ) + (Hm.card : ℝ) := by exact_mod_cast hCardCov
      have h1 := hVert 1; simp only [one_mul] at h1
      have h2 := hVert (-1); simp only [neg_mul, one_mul] at h2
      have h3 := hHoriz 1 (Or.inl rfl); simp only [one_mul] at h3
      have h4 := hHoriz (-1) (Or.inr rfl); simp only [neg_mul, one_mul] at h4
      linarith [hCast, h1, h2, h3, h4, show (0 : ℝ) ≤ ε_bad * (r : ℝ) by positivity]
  rcases le_total |s.a| |s.b| with hLe | hGe
  · exact hBdySub s.a s.b s.hNorm hLe
  · have hSwap : Sh.card = ((intBox r).filter fun e => rInfVec e = r ∧
        |s.b * (e.1 : ℝ) + s.a * (e.2 : ℝ)| < ε_bad * (|s.b| + |s.a|) * (r : ℝ)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heB, hrE, hBad⟩
        rcases Finset.mem_product.mp heB with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by simpa [rInfVec, max_comm] using hrE, ?_⟩
        simpa [add_comm] using hBad
      · intro u _ v _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heB, hrE, hBad⟩
        rcases Finset.mem_product.mp heB with ⟨h1, h2⟩
        exact ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩,
          by simpa [rInfVec, max_comm] using hrE, by simpa [add_comm] using hBad⟩, rfl⟩
    rw [hSwap]
    exact hBdySub s.b s.a (by linarith [s.hNorm]) hGe

private lemma rInfVec_eq_gcd_mul_prim (u : ℤ × ℤ) : rInfVec u = gcdVec u * rInfVec (primVec u) := by
  have h := mul_primVec_eq u
  have h1 : u.1 = (gcdVec u : ℤ) * (primVec u).1 := (congrArg Prod.fst h).symm
  have h2 : u.2 = (gcdVec u : ℤ) * (primVec u).2 := (congrArg Prod.snd h).symm
  unfold rInfVec
  rw [h1, h2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]

/-- Exact `K0` mass of bad-angle steps for a `StripPoly`:
    `∑_{u ∈ openBox n, IsBadAngle P ε_bad u} K0 n E_lo u ≤
      P.allStrips.length * n² * (36 * ε_bad * (1 + ln n) + 16 / E_lo)`! -/
theorem sum_K0_badAngle_le (P : StripPoly) {ε_bad E_lo : ℝ} (hε : 0 < ε_bad) (hElo : 1 ≤ E_lo)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ openBox n, (if IsBadAngle P ε_bad u then K0 n E_lo u else 0) ≤
      (P.allStrips.length : ℝ) * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Partition by `r = rInfVec (primVec u)` over `r ∈ Icc (Nat.floor E_lo + 1) n`:
  set R0 : ℕ := Nat.floor E_lo
  have hR0Pos : 1 ≤ R0 := Nat.le_floor hElo
  have hR0Ge : E_lo / 2 ≤ (R0 : ℝ) := by
    have hFl := Nat.sub_one_lt_floor E_lo
    have hR01 : (1 : ℝ) ≤ (R0 : ℝ) := Nat.one_le_cast.mpr hR0Pos
    linarith
  set S_bad := (openBox n).filter fun u => E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) ∧ IsBadAngle P ε_bad u
  have hEqSum : ∑ u ∈ openBox n, (if IsBadAngle P ε_bad u then K0 n E_lo u else 0) =
      ∑ u ∈ S_bad, (n : ℝ) / (rInfVec (primVec u) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hBox := mem_openBox_iff.mp hu
    unfold K0
    by_cases hA : IsBadAngle P ε_bad u <;> by_cases hB : E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) <;>
      simp [hA, hB, hBox.1, hBox.2]
  rw [hEqSum]
  -- Map `u ∈ S_bad` to `(r, e, m)` where `r = rInfVec (primVec u) ∈ Icc (R0 + 1) n`, `e = primVec u`, `m = gcdVec u ∈ Icc 1 (n / r)`:
  have hPerStrip : ∀ s : HalfOpenStrip,
      ∑ r ∈ Finset.Icc (R0 + 1) n,
        ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
          ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) ≤
        (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := fun s => by
    have hHarm : ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      calc ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ)
          ≤ ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (n : ℝ) := harmonic_sum_le hn
    have hInvSq : ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 / E_lo := by
      have hTele : ∀ r ∈ Finset.Icc (R0 + 1) n,
          (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ) := fun r hr => by
        have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr1Pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hSub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [hSub, div_sub_div _ _ (by linarith) hrPos.ne', div_le_div_iff₀ (sq_pos_of_pos hrPos) (by nlinarith)]
        nlinarith
      have hSumTele : ∑ r ∈ Finset.Icc (R0 + 1) n, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) ≤ 1 / (R0 : ℝ) := by
        by_cases hLe : R0 + 1 ≤ n
        · have hInd : ∀ m : ℕ, R0 ≤ m →
              ∑ r ∈ Finset.Icc (R0 + 1) m, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) =
              (1 : ℝ) / (R0 : ℝ) - (1 : ℝ) / (m : ℝ) := fun m hm => by
            induction m, hm using Nat.le_induction with
            | base =>
              have hEmp : Finset.Icc (R0 + 1) R0 = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hEmp, Finset.sum_empty, sub_self]
            | succ k hk ih =>
              rw [show Finset.Icc (R0 + 1) (k + 1) = insert (k + 1) (Finset.Icc (R0 + 1) k) by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                  Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]
              ring
          rw [hInd n (by omega)]; linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
        · have hEmp : Finset.Icc (R0 + 1) n = ∅ := Finset.Icc_eq_empty hLe
          rw [hEmp, Finset.sum_empty]; positivity
      calc ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2)
          ≤ 1 / (R0 : ℝ) := le_trans (Finset.sum_le_sum hTele) hSumTele
        _ ≤ 1 / (E_lo / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hR0Ge
        _ = 2 / E_lo := by field_simp [(by linarith : 0 < E_lo).ne']
    calc ∑ r ∈ Finset.Icc (R0 + 1) n,
          ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
            ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ))
        ≤ ∑ r ∈ Finset.Icc (R0 + 1) n, (36 * ε_bad * (r : ℝ) + 8) * ((n : ℝ) ^ 2 / ((r : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
          have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
          have hCardM : ((Finset.Icc 1 (n / r)).card : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
            exact Nat.cast_div_le
          have hInner : ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ 2 / ((r : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc ((Finset.Icc 1 (n / r)).card : ℝ) * ((n : ℝ) / (r : ℝ))
                ≤ ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_right hCardM (by positivity)
              _ = (n : ℝ) ^ 2 / ((r : ℝ) ^ 2) := by ring
          calc _ ≤ ∑ _e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
                    ((n : ℝ) ^ 2 / ((r : ℝ) ^ 2)) := Finset.sum_le_sum fun _ _ => hInner
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (36 * ε_bad * (r : ℝ) + 8) * ((n : ℝ) ^ 2 / ((r : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right (card_badAngle_shell_strip_le s hε hr1) (by positivity)
      _ = (n : ℝ) ^ 2 * (36 * ε_bad * (∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ)) +
            8 * (∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2))) := by
          symm
          rw [mul_add]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
          field_simp [hrPos.ne']
      _ ≤ (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left hHarm (show 0 ≤ 36 * ε_bad by positivity)
          have h2 := mul_le_mul_of_nonneg_left hInvSq (by norm_num : (0 : ℝ) ≤ 8)
          linarith [show 8 * (2 / E_lo) = 16 / E_lo by ring]
  -- Decompose `S_bad` over strips `s ∈ P.allStrips` using `u ↦ (rInfVec (primVec u), primVec u, gcdVec u)`:
  have hStripSum : ∀ s : HalfOpenStrip,
      ∑ u ∈ S_bad.filter (fun u => |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ)),
        ((n : ℝ) / (rInfVec (primVec u) : ℝ)) ≤
      ∑ r ∈ Finset.Icc (R0 + 1) n,
        ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
          ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) := fun s => by
    set dom := (Finset.Icc (R0 + 1) n).sigma fun r =>
      ((intBox r).filter fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)).sigma fun _e =>
        Finset.Icc 1 (n / r)
    have hRhsEq : ∑ r ∈ Finset.Icc (R0 + 1) n,
          ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
            ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) =
        ∑ t ∈ dom, ((n : ℝ) / (t.1 : ℝ)) := by
      dsimp [dom]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_sigma]
    rw [hRhsEq]
    set S_s := S_bad.filter fun u => |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ)
    let φ : ℤ × ℤ → Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ := fun u => ⟨rInfVec (primVec u), ⟨primVec u, gcdVec u⟩⟩
    have hInj : Set.InjOn φ S_s := fun u _ v _ hEq => by
      dsimp only [φ] at hEq
      have h1 : (⟨primVec u, gcdVec u⟩ : Σ _ : ℤ × ℤ, ℕ) = ⟨primVec v, gcdVec v⟩ :=
        eq_of_heq (Sigma.mk.inj hEq).2
      have hP : primVec u = primVec v := congrArg Sigma.fst h1
      have hG : gcdVec u = gcdVec v := eq_of_heq (Sigma.mk.inj h1).2
      have hu := mul_primVec_eq u
      have hv := mul_primVec_eq v
      rw [← hu, ← hv, hP, hG]
    have hSub : S_s.image φ ⊆ dom := fun t ht => by
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huBad, hStrip⟩
      rcases Finset.mem_filter.mp huBad with ⟨huBox, hEloGt, huNe, _⟩
      have hB := mem_openBox_iff.mp huBox
      set r := rInfVec (primVec u)
      set e := primVec u
      set m := gcdVec u
      have hmPos : 1 ≤ m := gcdVec_pos_of_ne_zero huNe
      have hmRPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
      have hMul := mul_primVec_eq u
      have hRInfU : rInfVec u = m * r := rInfVec_eq_gcd_mul_prim u
      have hRInfLt : rInfVec u < n := max_lt hB.1 hB.2
      have hrGe : R0 + 1 ≤ r := by
        have h1 : R0 < r := (Nat.floor_lt (by linarith)).mpr hEloGt
        omega
      have hrLe : r ≤ n := by
        have : r ≤ m * r := Nat.le_mul_of_pos_left r hmPos
        omega
      have hmLe : m ≤ n / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have heBox : e ∈ intBox r := by
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
        · have h1 : e.1.natAbs ≤ r := le_max_left _ _
          constructor <;> omega
        · have h2 : e.2.natAbs ≤ r := le_max_right _ _
          constructor <;> omega
      have heBad : |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ) := by
        have hu1 : (u.1 : ℝ) = (m : ℝ) * (e.1 : ℝ) := by
          have := congrArg Prod.fst hMul; dsimp only at this; exact_mod_cast this.symm
        have hu2 : (u.2 : ℝ) = (m : ℝ) * (e.2 : ℝ) := by
          have := congrArg Prod.snd hMul; dsimp only at this; exact_mod_cast this.symm
        have hLHS : |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| = (m : ℝ) * |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| := by
          rw [hu1, hu2, show s.a * ((m : ℝ) * (e.1 : ℝ)) + s.b * ((m : ℝ) * (e.2 : ℝ)) =
            (m : ℝ) * (s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)) by ring, abs_mul, abs_of_pos hmRPos]
        have hRHS : ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) = (m : ℝ) * (ε_bad * (|s.a| + |s.b|) * (r : ℝ)) := by
          rw [hRInfU, Nat.cast_mul]; ring
        rw [hLHS, hRHS] at hStrip
        exact (mul_lt_mul_iff_right₀ hmRPos).mp hStrip
      dsimp only [dom, φ]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hrGe, hrLe⟩, ?_⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨heBox, rfl, heBad⟩, ?_⟩
      exact Finset.mem_Icc.mpr ⟨hmPos, hmLe⟩
    calc ∑ u ∈ S_s, (n : ℝ) / (rInfVec (primVec u) : ℝ)
        = ∑ t ∈ S_s.image φ, (n : ℝ) / (t.1 : ℝ) :=
          (Finset.sum_image (f := fun t : Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ => (n : ℝ) / (t.1 : ℝ)) (fun a ha b hb h => hInj ha hb h)).symm
      _ ≤ ∑ t ∈ dom, (n : ℝ) / (t.1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
  -- Cover `S_bad` by `P.allStrips`:
  have hPtCov : ∀ u ∈ S_bad,
      (n : ℝ) / (rInfVec (primVec u) : ℝ) ≤
      (P.allStrips.map fun s =>
        if |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) then
          (n : ℝ) / (rInfVec (primVec u) : ℝ)
        else 0).sum := fun u hu => by
    have huNe := (Finset.mem_filter.mp hu).2.2.1
    have huBad := (Finset.mem_filter.mp hu).2.2.2
    rcases huBad with h0 | ⟨s, hs, hCond⟩
    · exact absurd h0 huNe
    · have hElemLe : ∀ (l : List HalfOpenStrip) (f : HalfOpenStrip → ℝ),
          (∀ x ∈ l, 0 ≤ f x) → ∀ x ∈ l, f x ≤ (l.map f).sum := fun l f hf => by
        induction l with
        | nil => intro _ hx; cases hx
        | cons hd tl ih =>
          intro x hx
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | htl
          · have hTl0 : 0 ≤ (tl.map f).sum := List.sum_nonneg fun y hy => by
              rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hf z (List.mem_cons_of_mem _ hz)
            linarith
          · have hHd0 : 0 ≤ f hd := hf hd (List.mem_cons_self)
            linarith [ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) x htl]
      have hLe := hElemLe P.allStrips (fun s =>
        if |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) then
          (n : ℝ) / (rInfVec (primVec u) : ℝ)
        else 0) (fun _ _ => by split_ifs <;> positivity) s hs
      simpa [if_pos hCond] using hLe
  have hSwapList : ∀ l : List HalfOpenStrip,
      ∑ u ∈ S_bad, (l.map fun s =>
        if |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) then
          (n : ℝ) / (rInfVec (primVec u) : ℝ)
        else 0).sum =
      (l.map fun s =>
        ∑ u ∈ S_bad.filter (fun u => |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ)),
          (n : ℝ) / (rInfVec (primVec u) : ℝ)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.sum_filter, ih]
  have hSumList : ∀ l : List HalfOpenStrip,
      (l.map fun s =>
        ∑ u ∈ S_bad.filter (fun u => |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ)),
          (n : ℝ) / (rInfVec (primVec u) : ℝ)).sum ≤
      (l.length : ℝ) * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := le_trans (hStripSum s) (hPerStrip s)
      have hEq : ((tl.length : ℝ) + 1) * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) =
          (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) +
          (tl.length : ℝ) * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := by ring
      linarith
  calc ∑ u ∈ S_bad, (n : ℝ) / (rInfVec (primVec u) : ℝ)
      ≤ ∑ u ∈ S_bad, (P.allStrips.map fun s =>
          if |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) then
            (n : ℝ) / (rInfVec (primVec u) : ℝ)
          else 0).sum := Finset.sum_le_sum hPtCov
    _ = _ := hSwapList P.allStrips
    _ ≤ (P.allStrips.length : ℝ) * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := hSumList P.allStrips

/-- Scale-40 periodic spatial step weight `w(x, y) = polyBumpPlus P_v η (40 fracSym x, 40 fracSym y) * chordLen P_m (40 fracSym x, 40 fracSym y) e`.
    On `N = 40 n`, agrees EXACTLY with `polyBumpPlus P_v η (v / n) * chordLen P_m (v / n) e` for ALL `|v|_∞ < 19 n`,
    is `1`-periodic on `ℝ²`, `[0, 1]`-valued, ray-constant in `e`, and uniformly periodic-Lipschitz when `¬ IsBadAngle P_m ε_bad e`! -/
noncomputable def stepWeightPer40 (P_v P_m : StripPoly) (η : ℝ) (e : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  polyBumpPlus P_v η (40 * fracSym p.1, 40 * fracSym p.2) *
  chordLen P_m.toSet (40 * fracSym p.1, 40 * fracSym p.2) e

lemma stepWeightPer40_bounds (P_v P_m : StripPoly) {η : ℝ} (hη : 0 < η) (e : ℤ × ℤ) (p : ℝ × ℝ) :
    0 ≤ stepWeightPer40 P_v P_m η e p ∧ stepWeightPer40 P_v P_m η e p ≤ 1 := by
  unfold stepWeightPer40
  have h1 := polyBump_sandwich P_v hη (40 * fracSym p.1, 40 * fracSym p.2)
  have h2 := chordLen_nonneg P_m.toSet (40 * fracSym p.1, 40 * fracSym p.2) e
  have h3 := chordLen_le_one P_m.measurableSet (40 * fracSym p.1, 40 * fracSym p.2) e
  have hP0 : 0 ≤ polyBumpPlus P_v η (40 * fracSym p.1, 40 * fracSym p.2) :=
    le_trans h1.1 (le_trans h1.2.1 h1.2.2.1)
  exact ⟨mul_nonneg hP0 h2, by nlinarith [h1.2.2.2, h2, h3, hP0]⟩

lemma stepWeightPer40_abs_le_one (P_v P_m : StripPoly) {η : ℝ} (hη : 0 < η) (e : ℤ × ℤ) (p : ℝ × ℝ) :
    |stepWeightPer40 P_v P_m η e p| ≤ 1 := by
  have h := stepWeightPer40_bounds P_v P_m hη e p
  rw [abs_of_nonneg h.1]; exact h.2

lemma stepWeightPer40_primVec (P_v P_m : StripPoly) (η : ℝ) {u : ℤ × ℤ} (hu : u ≠ (0, 0)) (p : ℝ × ℝ) :
    stepWeightPer40 P_v P_m η (primVec u) p = stepWeightPer40 P_v P_m η u p := by
  unfold stepWeightPer40; rw [chordLen_primVec _ _ hu]

lemma stepWeightPer40_eq_exact_of_box19 (P_v P_m : StripPoly) (η : ℝ) (e : ℤ × ℤ)
    {n : ℕ} (hn : 1 ≤ n) {v : ℤ × ℤ} (hv1 : v.1.natAbs < 19 * n) (hv2 : v.2.natAbs < 19 * n) :
    stepWeightPer40 P_v P_m η e ((v.1 : ℝ) / ((40 * n : ℕ) : ℝ), (v.2 : ℝ) / ((40 * n : ℕ) : ℝ)) =
      polyBumpPlus P_v η ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) *
      chordLen P_m.toSet ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) e := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFS' : ∀ a : ℤ, a.natAbs < 19 * n → 40 * fracSym ((a : ℝ) / ((40 * n : ℕ) : ℝ)) = (a : ℝ) / (n : ℝ) := fun a ha => by
    have hLoZ : -(19 * (n : ℤ)) < a := by omega
    have hHiZ : a < 19 * (n : ℤ) := by omega
    have hLoR : -(19 * (n : ℝ)) < (a : ℝ) := by exact_mod_cast hLoZ
    have hHiR : (a : ℝ) < 19 * (n : ℝ) := by exact_mod_cast hHiZ
    have hLo : -(1 / 2 : ℝ) ≤ (a : ℝ) / ((40 * n : ℕ) : ℝ) := by push_cast; rw [le_div_iff₀ (by positivity)]; linarith
    have hHi : (a : ℝ) / ((40 * n : ℕ) : ℝ) < 1 / 2 := by push_cast; rw [div_lt_iff₀ (by positivity)]; linarith
    rw [fracSym_eq_self hLo hHi]; push_cast; field_simp [hnPos.ne']
  unfold stepWeightPer40
  rw [hFS' v.1 hv1, hFS' v.2 hv2]

private lemma abs_fracSym_sub_eq_distToInt {x y : ℝ}
    (hx : |fracSym x| < 1 / 4) (hd : distToInt (x - y) < 1 / 8) :
    |fracSym x - fracSym y| = distToInt (x - y) := by
  obtain ⟨m, hm⟩ := distToInt_eq_abs_sub_round (x - y)
  set mx : ℤ := ⌊x + 1 / 2⌋
  set my : ℤ := ⌊y + 1 / 2⌋
  have hEqX : x = fracSym x + (mx : ℝ) := by unfold fracSym; dsimp [mx]; rw [Int.fract]; ring
  have hEqY : y = fracSym y + (my : ℝ) := by unfold fracSym; dsimp [my]; rw [Int.fract]; ring
  have hyBd : |fracSym y| ≤ 1 / 2 := by
    have h := fracSym_bounds y; rw [abs_le]; exact ⟨h.1, h.2.le⟩
  have hDiffBd : |fracSym x - fracSym y| < 3 / 4 := by
    calc |fracSym x - fracSym y| ≤ |fracSym x| + |fracSym y| := abs_sub _ _
      _ < 1 / 4 + 1 / 2 := by linarith
      _ = 3 / 4 := by norm_num
  have hIntZero : mx - my - m = 0 := by
    by_contra hNe
    have hGe1 : (1 : ℝ) ≤ |((mx - my - m : ℤ) : ℝ)| := by
      have hNat : 1 ≤ (mx - my - m).natAbs := Int.natAbs_pos.mpr hNe
      have hCast : (1 : ℝ) ≤ ((mx - my - m).natAbs : ℝ) := Nat.one_le_cast.mpr hNat
      have hAbsEq : |((mx - my - m : ℤ) : ℝ)| = ((mx - my - m).natAbs : ℝ) := by
        rcases le_or_gt 0 (mx - my - m) with h | h
        · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ _)]
          have hR := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg h)
          simpa using hR.symm
        · rw [abs_of_neg (by exact_mod_cast h : _ < (0 : ℝ))]
          have hZ : ((mx - my - m).natAbs : ℤ) = -(mx - my - m) := Int.ofNat_natAbs_of_nonpos h.le
          have hR : (((mx - my - m).natAbs : ℤ) : ℝ) = ((-(mx - my - m) : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hZ
          simpa using hR.symm
      linarith
    have hTri : |((mx - my - m : ℤ) : ℝ)| - |fracSym x - fracSym y| ≤ |(x - y) - (m : ℝ)| := by
      have hEq : (x - y) - (m : ℝ) = ((mx - my - m : ℤ) : ℝ) + (fracSym x - fracSym y) := by
        conv_lhs => rw [hEqX, hEqY]
        push_cast; ring
      rw [hEq]
      have h1 := abs_sub_abs_le_abs_sub ((mx - my - m : ℤ) : ℝ) (-(fracSym x - fracSym y))
      rw [sub_neg_eq_add, abs_neg] at h1; exact h1
    linarith [hm]
  have hEq : (x - y) - (m : ℝ) = fracSym x - fracSym y := by
    conv_lhs => rw [hEqX, hEqY]
    have hR : ((mx - my - m : ℤ) : ℝ) = 0 := by exact_mod_cast hIntZero
    push_cast at hR; linarith
  rw [hm, hEq]

/-- **Periodic Uniform Lipschitz Bound for `stepWeightPer40`**:
    For `0 < η ≤ 1/2`, `0 < ε_bad`, and ANY good direction `¬ IsBadAngle P_m ε_bad e`,
    `stepWeightPer40 P_v P_m η e` is `1`-periodic and `(80 * P_v.normalSum / η + 160 / ε_bad)`-Lipschitz
    on `ℝ / ℤ × ℝ / ℤ` (ready for direct plug-in into `tent2DTrigPoly_approx`!!)! -/
theorem stepWeightPer40_periodic_lipschitz (P_v P_m : StripPoly) {η ε_bad : ℝ}
    (hη : 0 < η) (hηHalf : η ≤ 1 / 2) (hε : 0 < ε_bad)
    {e : ℤ × ℤ} (hGood : ¬ IsBadAngle P_m ε_bad e) (x y x' y' : ℝ) :
    |stepWeightPer40 P_v P_m η e (x, y) - stepWeightPer40 P_v P_m η e (x', y')| ≤
      (80 * P_v.normalSum / η + 160 / ε_bad) * max (distToInt (x - x')) (distToInt (y - y')) := by
  set L : ℝ := 80 * P_v.normalSum / η + 160 / ε_bad
  set d : ℝ := max (distToInt (x - x')) (distToInt (y - y'))
  have hNSGe2 : 2 ≤ P_v.normalSum := by
    unfold StripPoly.normalSum StripPoly.allStrips
    simp only [List.map_cons, List.sum_cons, abs_one, abs_zero, add_zero, zero_add]
    have hT : 0 ≤ (P_v.strips.map fun s => |s.a| + |s.b|).sum :=
      List.sum_nonneg fun z hz => by rcases List.mem_map.mp hz with ⟨s, _, rfl⟩; exact s.hNorm.le
    linarith
  have hLGe8 : 8 ≤ L := by
    have h1 : 320 ≤ 80 * P_v.normalSum / η := by
      rw [le_div_iff₀ hη]; nlinarith
    have h2 : 0 ≤ 160 / ε_bad := by positivity
    dsimp [L]; linarith
  by_cases hdBig : 1 / 8 ≤ d
  · have h1 := stepWeightPer40_bounds P_v P_m hη e (x, y)
    have h2 := stepWeightPer40_bounds P_v P_m hη e (x', y')
    have hDiff1 : |stepWeightPer40 P_v P_m η e (x, y) - stepWeightPer40 P_v P_m η e (x', y')| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hLd : 1 ≤ L * d := by nlinarith
    linarith
  · have hdLt : d < 1 / 8 := lt_of_not_ge hdBig
    have hZeroOut : ∀ a b : ℝ, ¬ (|fracSym a| < 1 / 4 ∧ |fracSym b| < 1 / 4) →
        stepWeightPer40 P_v P_m η e (a, b) = 0 := fun a b hOut => by
      unfold stepWeightPer40
      have hOut2 : ¬ (-η < 40 * fracSym a ∧ 40 * fracSym a < 1 + η ∧ -η < 40 * fracSym b ∧ 40 * fracSym b < 1 + η) := by
        intro hIn; apply hOut
        have h1 : |fracSym a| < 1 / 4 := by rw [abs_lt]; constructor <;> linarith
        have h2 : |fracSym b| < 1 / 4 := by rw [abs_lt]; constructor <;> linarith
        exact ⟨h1, h2⟩
      rw [polyBumpPlus_eq_zero_of_outside P_v hη hOut2, zero_mul]
    have hMainStep : ∀ (a b a' b' : ℝ),
        |fracSym a| < 1 / 4 → |fracSym b| < 1 / 4 →
        distToInt (a - a') < 1 / 8 → distToInt (b - b') < 1 / 8 →
        |stepWeightPer40 P_v P_m η e (a, b) - stepWeightPer40 P_v P_m η e (a', b')| ≤
          L * max (distToInt (a - a')) (distToInt (b - b')) := fun a b a' b' ha hb hda hdb => by
      set p : ℝ × ℝ := (40 * fracSym a, 40 * fracSym b)
      set q : ℝ × ℝ := (40 * fracSym a', 40 * fracSym b')
      have hDistP : max |p.1 - q.1| |p.2 - q.2| = 40 * max (distToInt (a - a')) (distToInt (b - b')) := by
        have h1 : |p.1 - q.1| = 40 * distToInt (a - a') := by
          dsimp [p, q]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_fracSym_sub_eq_distToInt ha hda]
        have h2 : |p.2 - q.2| = 40 * distToInt (b - b') := by
          dsimp [p, q]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_fracSym_sub_eq_distToInt hb hdb]
        rw [h1, h2, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 40)]
      have hLip1 := polyBumpPlus_lipschitz P_v hη p q
      have hLip2 := abs_chordLen_sub_le_of_goodAngle P_m hε hGood p q
      have hBp := polyBump_sandwich P_v hη p
      have hBq := polyBump_sandwich P_v hη q
      have hCp0 := chordLen_nonneg P_m.toSet p e
      have hCp1 := chordLen_le_one P_m.measurableSet p e
      have hCq0 := chordLen_nonneg P_m.toSet q e
      have hCq1 := chordLen_le_one P_m.measurableSet q e
      have hBp0 : 0 ≤ polyBumpPlus P_v η p := le_trans hBp.1 (le_trans hBp.2.1 hBp.2.2.1)
      have hBq0 : 0 ≤ polyBumpPlus P_v η q := le_trans hBq.1 (le_trans hBq.2.1 hBq.2.2.1)
      unfold stepWeightPer40
      change |polyBumpPlus P_v η p * chordLen P_m.toSet p e - polyBumpPlus P_v η q * chordLen P_m.toSet q e| ≤ _
      have hSplit : polyBumpPlus P_v η p * chordLen P_m.toSet p e - polyBumpPlus P_v η q * chordLen P_m.toSet q e =
          (polyBumpPlus P_v η p - polyBumpPlus P_v η q) * chordLen P_m.toSet p e +
          polyBumpPlus P_v η q * (chordLen P_m.toSet p e - chordLen P_m.toSet q e) := by ring
      rw [hSplit]
      calc _ ≤ |(polyBumpPlus P_v η p - polyBumpPlus P_v η q) * chordLen P_m.toSet p e| +
                |polyBumpPlus P_v η q * (chordLen P_m.toSet p e - chordLen P_m.toSet q e)| := abs_add_le _ _
        _ = |polyBumpPlus P_v η p - polyBumpPlus P_v η q| * |chordLen P_m.toSet p e| +
            |polyBumpPlus P_v η q| * |chordLen P_m.toSet p e - chordLen P_m.toSet q e| := by rw [abs_mul, abs_mul]
        _ ≤ |polyBumpPlus P_v η p - polyBumpPlus P_v η q| * 1 + 1 * |chordLen P_m.toSet p e - chordLen P_m.toSet q e| := by
            rw [abs_of_nonneg hCp0, abs_of_nonneg hBq0]
            exact add_le_add (mul_le_mul_of_nonneg_left hCp1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hBq.2.2.2 (abs_nonneg _))
        _ ≤ (2 * P_v.normalSum / η) * max |p.1 - q.1| |p.2 - q.2| + (4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| := by
            linarith [hLip1, hLip2]
        _ = L * max (distToInt (a - a')) (distToInt (b - b')) := by rw [hDistP]; dsimp [L]; ring
    have hdx : distToInt (x - x') < 1 / 8 := lt_of_le_of_lt (le_max_left _ _) hdLt
    have hdy : distToInt (y - y') < 1 / 8 := lt_of_le_of_lt (le_max_right _ _) hdLt
    by_cases hIn1 : |fracSym x| < 1 / 4 ∧ |fracSym y| < 1 / 4
    · exact hMainStep x y x' y' hIn1.1 hIn1.2 hdx hdy
    · by_cases hIn2 : |fracSym x'| < 1 / 4 ∧ |fracSym y'| < 1 / 4
      · rw [abs_sub_comm]
        have hdx' : distToInt (x' - x) < 1 / 8 := by rw [← neg_sub, distToInt_neg]; exact hdx
        have hdy' : distToInt (y' - y) < 1 / 8 := by rw [← neg_sub, distToInt_neg]; exact hdy
        have h := hMainStep x' y' x y hIn2.1 hIn2.2 hdx' hdy'
        rw [show x' - x = -(x - x') by ring, show y' - y = -(y - y') by ring, distToInt_neg, distToInt_neg] at h
        exact h
      · rw [hZeroOut x y hIn1, hZeroOut x' y' hIn2, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (le_trans (distToInt_nonneg _) (le_max_left _ _))

/-! ### 3A. Uniform One-Step `K0` Spatial Collar Bound -/

/-- Exact one-step `K0` mass landing in a single strip's `η`-collar from ANY starting lattice point `v : ℤ × ℤ`:
    splits into bad angles (`≤ 36 ε_bad (1 + ln n) + 16 / E_lo`) and good angles (`≤ 24 η / (ε_bad (|a|+|b|)) (1 + ln n) + 12`). -/
theorem sum_K0_strip_collar_le (v : ℤ × ℤ) (s : HalfOpenStrip) (c : ℝ)
    {η ε_bad E_lo : ℝ} (hη : 0 < η) (hε : 0 < ε_bad) (hElo : 1 ≤ E_lo) {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ openBox n,
      (if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η
       then K0 n E_lo u else 0) ≤
      (n : ℝ) ^ 2 * ((36 * ε_bad + 24 * η / (ε_bad * (|s.a| + |s.b|))) * (1 + Real.log (n : ℝ)) +
        16 / E_lo + 12) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set R0 : ℕ := Nat.floor E_lo
  have hR0Pos : 1 ≤ R0 := Nat.le_floor hElo
  have hR0Ge : E_lo / 2 ≤ (R0 : ℝ) := by
    have hFl := Nat.sub_one_lt_floor E_lo
    have hR01 : (1 : ℝ) ≤ (R0 : ℝ) := Nat.one_le_cast.mpr hR0Pos
    linarith
  set P_col : ℤ × ℤ → Prop := fun u =>
    |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η
  set P_bad : ℤ × ℤ → Prop := fun u =>
    |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ)
  -- Split `u ∈ openBox n` into `P_bad u` (bounded by `sum_K0_badAngle_le` on `{ strips := [s] }`) and `¬ P_bad u`:
  have hSplit : ∑ u ∈ openBox n, (if P_col u then K0 n E_lo u else 0) ≤
      (∑ u ∈ openBox n, if P_bad u then K0 n E_lo u else 0) +
      (∑ u ∈ openBox n, if P_col u ∧ ¬ P_bad u then K0 n E_lo u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hK0 := K0_nonneg n E_lo u
    by_cases h1 : P_col u <;> by_cases h2 : P_bad u <;> simp [h1, h2, hK0]
  -- (1) Bad-angle part using single-strip shell count (exact same argument as `sum_K0_badAngle_le`):
  have hHarm : ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (n : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ => by positivity)
      (harmonic_sum_le hn)
  have hInvSq : ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 / E_lo := by
    have hTele : ∀ r ∈ Finset.Icc (R0 + 1) n,
        (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ) := fun r hr => by
      have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr1Pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hSub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hSub, div_sub_div _ _ (by linarith) hrPos.ne', div_le_div_iff₀ (sq_pos_of_pos hrPos) (by nlinarith)]
      nlinarith
    have hSumTele : ∑ r ∈ Finset.Icc (R0 + 1) n, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) ≤ 1 / (R0 : ℝ) := by
      by_cases hLe : R0 + 1 ≤ n
      · have hInd : ∀ m : ℕ, R0 ≤ m →
            ∑ r ∈ Finset.Icc (R0 + 1) m, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) =
            (1 : ℝ) / (R0 : ℝ) - (1 : ℝ) / (m : ℝ) := fun m hm => by
          induction m, hm using Nat.le_induction with
          | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          | succ k hk ih =>
            rw [show Finset.Icc (R0 + 1) (k + 1) = insert (k + 1) (Finset.Icc (R0 + 1) k) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]
            ring
        rw [hInd n (by omega)]; linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      · rw [Finset.Icc_eq_empty hLe, Finset.sum_empty]; positivity
    calc ∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2)
        ≤ 1 / (R0 : ℝ) := le_trans (Finset.sum_le_sum hTele) hSumTele
      _ ≤ 1 / (E_lo / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hR0Ge
      _ = 2 / E_lo := by field_simp [(by linarith : 0 < E_lo).ne']
  have hBadPart : ∑ u ∈ openBox n, (if P_bad u then K0 n E_lo u else 0) ≤
      (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) := by
    set S_b := (openBox n).filter fun u => E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) ∧ P_bad u
    have hEq : ∑ u ∈ openBox n, (if P_bad u then K0 n E_lo u else 0) = ∑ u ∈ S_b, (n : ℝ) / (rInfVec (primVec u) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu => ?_
      have hB := mem_openBox_iff.mp hu; unfold K0
      by_cases h1 : P_bad u <;> by_cases h2 : E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) <;>
        simp [h1, h2, hB.1, hB.2]
    rw [hEq]
    set dom := (Finset.Icc (R0 + 1) n).sigma fun r =>
      ((intBox r).filter fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)).sigma fun _e =>
        Finset.Icc 1 (n / r)
    let φ : ℤ × ℤ → Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ := fun u => ⟨rInfVec (primVec u), ⟨primVec u, gcdVec u⟩⟩
    have hInj : Set.InjOn φ S_b := fun u _ u' _ hE => by
      dsimp only [φ] at hE
      have h1 : (⟨primVec u, gcdVec u⟩ : Σ _ : ℤ × ℤ, ℕ) = ⟨primVec u', gcdVec u'⟩ := eq_of_heq (Sigma.mk.inj hE).2
      have hP : primVec u = primVec u' := congrArg Sigma.fst h1
      have hG : gcdVec u = gcdVec u' := eq_of_heq (Sigma.mk.inj h1).2
      rw [← mul_primVec_eq u, ← mul_primVec_eq u', hP, hG]
    have hSub : S_b.image φ ⊆ dom := fun t ht => by
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huBox, hEloGt, huNe, huBad⟩
      have hB := mem_openBox_iff.mp huBox
      set r := rInfVec (primVec u); set e := primVec u; set m := gcdVec u
      have hmPos : 1 ≤ m := gcdVec_pos_of_ne_zero huNe
      have hmRPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
      have hMul := mul_primVec_eq u
      have hRInfU : rInfVec u = m * r := rInfVec_eq_gcd_mul_prim u
      have hRInfLt : rInfVec u < n := max_lt hB.1 hB.2
      have hrGe : R0 + 1 ≤ r := by have := (Nat.floor_lt (by linarith)).mpr hEloGt; omega
      have hrLe : r ≤ n := by have := Nat.le_mul_of_pos_left r hmPos; omega
      have hmLe : m ≤ n / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have heBox : e ∈ intBox r := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by have : e.1.natAbs ≤ r := le_max_left _ _; omega, by have : e.1.natAbs ≤ r := le_max_left _ _; omega⟩,
        Finset.mem_Icc.mpr ⟨by have : e.2.natAbs ≤ r := le_max_right _ _; omega, by have : e.2.natAbs ≤ r := le_max_right _ _; omega⟩⟩
      have heBad : |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ) := by
        have hu1 : (u.1 : ℝ) = (m : ℝ) * (e.1 : ℝ) := by have := congrArg Prod.fst hMul; dsimp only at this; exact_mod_cast this.symm
        have hu2 : (u.2 : ℝ) = (m : ℝ) * (e.2 : ℝ) := by have := congrArg Prod.snd hMul; dsimp only at this; exact_mod_cast this.symm
        have hLHS : |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| = (m : ℝ) * |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| := by
          rw [hu1, hu2, show s.a * ((m : ℝ) * (e.1 : ℝ)) + s.b * ((m : ℝ) * (e.2 : ℝ)) = (m : ℝ) * (s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)) by ring, abs_mul, abs_of_pos hmRPos]
        have hRHS : ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) = (m : ℝ) * (ε_bad * (|s.a| + |s.b|) * (r : ℝ)) := by rw [hRInfU, Nat.cast_mul]; ring
        dsimp only [P_bad] at huBad; rw [hLHS, hRHS] at huBad
        exact (mul_lt_mul_iff_right₀ hmRPos).mp huBad
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hrGe, hrLe⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨heBox, rfl, heBad⟩, Finset.mem_Icc.mpr ⟨hmPos, hmLe⟩⟩⟩
    calc ∑ u ∈ S_b, (n : ℝ) / (rInfVec (primVec u) : ℝ)
        = ∑ t ∈ S_b.image φ, (n : ℝ) / (t.1 : ℝ) :=
          (Finset.sum_image (f := fun t : Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ => (n : ℝ) / (t.1 : ℝ)) (fun a ha b hb h => hInj ha hb h)).symm
      _ ≤ ∑ t ∈ dom, (n : ℝ) / (t.1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc (R0 + 1) n,
            ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
              ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) := by
            dsimp [dom]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => Finset.sum_sigma _ _ _
      _ ≤ ∑ r ∈ Finset.Icc (R0 + 1) n, (36 * ε_bad * (r : ℝ) + 8) * ((n : ℝ) ^ 2 / ((r : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
            have hCardM : ((Finset.Icc 1 (n / r)).card : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
              rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.cast_div_le
            have hIn : ∑ _m ∈ Finset.Icc 1 (n / r), ((n : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ 2 / ((r : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              calc _ ≤ ((n : ℝ) / (r : ℝ)) * ((n : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_right hCardM (by positivity)
                _ = (n : ℝ) ^ 2 / ((r : ℝ) ^ 2) := by ring
            calc _ ≤ ∑ _e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| < ε_bad * (|s.a| + |s.b|) * (r : ℝ)),
                      ((n : ℝ) ^ 2 / ((r : ℝ) ^ 2)) := Finset.sum_le_sum fun _ _ => hIn
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_right (card_badAngle_shell_strip_le s hε hr1) (by positivity)
      _ = (n : ℝ) ^ 2 * (36 * ε_bad * (∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ)) +
            8 * (∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / ((r : ℝ) ^ 2))) := by
            symm
            rw [mul_add]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
            field_simp [hrPos.ne']
      _ ≤ (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo) :=
            mul_le_mul_of_nonneg_left (by
              have h1 := mul_le_mul_of_nonneg_left hHarm (show 0 ≤ 36 * ε_bad by positivity)
              have h2 := mul_le_mul_of_nonneg_left hInvSq (by norm_num : (0 : ℝ) ≤ 8)
              linarith [show 8 * (2 / E_lo) = 16 / E_lo by ring]) (sq_nonneg _)
  -- (2) Good-angle collar part: along each good primitive ray `e` of height `r`, at most `2 (η / (ε_bad (|a|+|b|))) (n / r) + 1` multiples `m` hit the collar!
  have hGoodPart : ∑ u ∈ openBox n, (if P_col u ∧ ¬ P_bad u then K0 n E_lo u else 0) ≤
      (n : ℝ) ^ 2 * ((24 * η / (ε_bad * (|s.a| + |s.b|))) * (1 + Real.log (n : ℝ)) + 12) := by
    set S_g := (openBox n).filter fun u => E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) ∧ P_col u ∧ ¬ P_bad u
    have hEq : ∑ u ∈ openBox n, (if P_col u ∧ ¬ P_bad u then K0 n E_lo u else 0) =
        ∑ u ∈ S_g, (n : ℝ) / (rInfVec (primVec u) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu => ?_
      have hB := mem_openBox_iff.mp hu; unfold K0
      by_cases h1 : P_col u ∧ ¬ P_bad u <;> by_cases h2 : E_lo < (rInfVec (primVec u) : ℝ) ∧ u ≠ (0, 0) <;>
        simp [h1, h2, hB.1, hB.2]
    rw [hEq]
    set domG := (Finset.Icc (R0 + 1) n).sigma fun r =>
      ((intBox r).filter fun e => rInfVec e = r ∧ ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)|).sigma fun e =>
        (Finset.Icc 1 (n / r)).filter fun m : ℕ =>
          |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η
    let φ : ℤ × ℤ → Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ := fun u => ⟨rInfVec (primVec u), ⟨primVec u, gcdVec u⟩⟩
    have hInj : Set.InjOn φ S_g := fun u _ u' _ hE => by
      dsimp only [φ] at hE
      have h1 : (⟨primVec u, gcdVec u⟩ : Σ _ : ℤ × ℤ, ℕ) = ⟨primVec u', gcdVec u'⟩ := eq_of_heq (Sigma.mk.inj hE).2
      have hP : primVec u = primVec u' := congrArg Sigma.fst h1
      have hG : gcdVec u = gcdVec u' := eq_of_heq (Sigma.mk.inj h1).2
      rw [← mul_primVec_eq u, ← mul_primVec_eq u', hP, hG]
    have hSub : S_g.image φ ⊆ domG := fun t ht => by
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huBox, hEloGt, huNe, huCol, huNotBad⟩
      have hB := mem_openBox_iff.mp huBox
      set r := rInfVec (primVec u); set e := primVec u; set m := gcdVec u
      have hmPos : 1 ≤ m := gcdVec_pos_of_ne_zero huNe
      have hmRPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
      have hMul := mul_primVec_eq u
      have hRInfU : rInfVec u = m * r := rInfVec_eq_gcd_mul_prim u
      have hRInfLt : rInfVec u < n := max_lt hB.1 hB.2
      have hrGe : R0 + 1 ≤ r := by have := (Nat.floor_lt (by linarith)).mpr hEloGt; omega
      have hrLe : r ≤ n := by have := Nat.le_mul_of_pos_left r hmPos; omega
      have hmLe : m ≤ n / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have heBox : e ∈ intBox r := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by have : e.1.natAbs ≤ r := le_max_left _ _; omega, by have : e.1.natAbs ≤ r := le_max_left _ _; omega⟩,
        Finset.mem_Icc.mpr ⟨by have : e.2.natAbs ≤ r := le_max_right _ _; omega, by have : e.2.natAbs ≤ r := le_max_right _ _; omega⟩⟩
      have heGood : ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| := by
        have hGeU : ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) ≤ |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| := not_lt.mp huNotBad
        have hu1 : (u.1 : ℝ) = (m : ℝ) * (e.1 : ℝ) := by have := congrArg Prod.fst hMul; dsimp only at this; exact_mod_cast this.symm
        have hu2 : (u.2 : ℝ) = (m : ℝ) * (e.2 : ℝ) := by have := congrArg Prod.snd hMul; dsimp only at this; exact_mod_cast this.symm
        have hLHS : |s.a * (u.1 : ℝ) + s.b * (u.2 : ℝ)| = (m : ℝ) * |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)| := by
          rw [hu1, hu2, show s.a * ((m : ℝ) * (e.1 : ℝ)) + s.b * ((m : ℝ) * (e.2 : ℝ)) = (m : ℝ) * (s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)) by ring, abs_mul, abs_of_pos hmRPos]
        have hRHS : ε_bad * (|s.a| + |s.b|) * (rInfVec u : ℝ) = (m : ℝ) * (ε_bad * (|s.a| + |s.b|) * (r : ℝ)) := by rw [hRInfU, Nat.cast_mul]; ring
        rw [hLHS, hRHS] at hGeU
        exact (mul_le_mul_iff_right₀ hmRPos).mp hGeU
      have hmCol : |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η := by
        have h1 : (m : ℤ) * e.1 = u.1 := congrArg Prod.fst hMul
        have h2 : (m : ℤ) * e.2 = u.2 := congrArg Prod.snd hMul
        rw [h1, h2]; exact huCol
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hrGe, hrLe⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨heBox, rfl, heGood⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmPos, hmLe⟩, hmCol⟩⟩⟩
    have hShellCard : ∀ r : ℕ, 1 ≤ r → (((intBox r).filter fun e => rInfVec e = r).card : ℝ) ≤ 12 * (r : ℝ) := fun r hr => by
      set I := Finset.Icc (-(r : ℤ)) (r : ℤ)
      set Bdy := ({(r : ℤ), -(r : ℤ)} ×ˢ I) ∪ (I ×ˢ {(r : ℤ), -(r : ℤ)})
      have hSubB : (intBox r).filter (fun e => rInfVec e = r) ⊆ Bdy := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heB, hrE⟩
        rcases Finset.mem_product.mp heB with ⟨h1, h2⟩
        have hCases : e.1.natAbs = r ∨ e.2.natAbs = r := by
          unfold rInfVec at hrE; rcases max_cases e.1.natAbs e.2.natAbs with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> omega
        rw [Finset.mem_union]
        rcases hCases with hE1 | hE2
        · left; refine Finset.mem_product.mpr ⟨?_, h2⟩; rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq e.1 with hP | hM <;> [left; right] <;> omega
        · right; refine Finset.mem_product.mpr ⟨h1, ?_⟩; rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq e.2 with hP | hM <;> [left; right] <;> omega
      have hCardI : I.card = 2 * r + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
      have hCard2 : ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      have hBdyCard : Bdy.card ≤ 4 * (2 * r + 1) := by
        calc Bdy.card ≤ ({(r : ℤ), -(r : ℤ)} ×ˢ I).card + (I ×ˢ {(r : ℤ), -(r : ℤ)}).card := Finset.card_union_le _ _
          _ = ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card * I.card + I.card * ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card := by rw [Finset.card_product, Finset.card_product]
          _ ≤ 2 * (2 * r + 1) + (2 * r + 1) * 2 := by rw [hCardI]; exact Nat.add_le_add (Nat.mul_le_mul_right _ hCard2) (Nat.mul_le_mul_left _ hCard2)
          _ = 4 * (2 * r + 1) := by ring
      have hC : (((intBox r).filter fun e => rInfVec e = r).card : ℝ) ≤ 4 * (2 * (r : ℝ) + 1) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubB) hBdyCard
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      linarith
    calc ∑ u ∈ S_g, (n : ℝ) / (rInfVec (primVec u) : ℝ)
        = ∑ t ∈ S_g.image φ, (n : ℝ) / (t.1 : ℝ) :=
          (Finset.sum_image (f := fun t : Σ _ : ℕ, Σ _ : ℤ × ℤ, ℕ => (n : ℝ) / (t.1 : ℝ)) (fun a ha b hb h => hInj ha hb h)).symm
      _ ≤ ∑ t ∈ domG, (n : ℝ) / (t.1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc (R0 + 1) n,
            ∑ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)|),
              ∑ _m ∈ (Finset.Icc 1 (n / r)).filter (fun m : ℕ =>
                |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η),
                ((n : ℝ) / (r : ℝ)) := by
            dsimp [domG]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => Finset.sum_sigma _ _ _
      _ ≤ ∑ r ∈ Finset.Icc (R0 + 1) n, (12 * (r : ℝ)) *
            ((2 * (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ)) + 1) * ((n : ℝ) / (r : ℝ))) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
            have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
            have hEachE : ∀ e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)|),
                ∑ _m ∈ (Finset.Icc 1 (n / r)).filter (fun m : ℕ =>
                  |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η),
                  ((n : ℝ) / (r : ℝ)) ≤
                (2 * (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ)) + 1) * ((n : ℝ) / (r : ℝ)) := fun e he => by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hGoodE := (Finset.mem_filter.mp he).2.2
              set dE : ℝ := s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)
              have hdEPos : 0 < |dE| := lt_of_lt_of_le (by have := s.hNorm; positivity) hGoodE
              have hdENe : dE ≠ 0 := abs_pos.mp hdEPos
              set α : ℝ := ((n : ℝ) * c - (s.a * (v.1 : ℝ) + s.b * (v.2 : ℝ))) / dE
              set R_int : ℝ := (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ))
              have hRGe : η * (n : ℝ) / |dE| ≤ R_int := by
                have h1 := div_le_div_of_nonneg_left (mul_nonneg hη.le hnPos.le) (by have := s.hNorm; positivity) hGoodE
                have hEq : η * (n : ℝ) / (ε_bad * (|s.a| + |s.b|) * (r : ℝ)) = R_int := by
                  dsimp [R_int]; field_simp [hε.ne', s.hNorm.ne', hrPos.ne']
                linarith
              have hCardInj : ((Finset.Icc 1 (n / r)).filter fun m : ℕ =>
                  |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c| ≤ η).card ≤
                  ((Finset.Icc (1 : ℤ) ((n / r : ℕ) : ℤ)).filter fun z : ℤ => |(z : ℝ) - α| ≤ R_int).card := by
                refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ)) ?_ (fun a _ b _ h => Int.ofNat.inj h)
                intro m hm
                rcases Finset.mem_filter.mp hm with ⟨hmI, hmC⟩
                rcases Finset.mem_Icc.mp hmI with ⟨h1, h2⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
                have hEq : ((m : ℤ) : ℝ) - α =
                    ((n : ℝ) / dE) * (s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) +
                      s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c) := by
                  have hdE' : s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ) ≠ 0 := hdENe
                  dsimp [α, dE]; push_cast; field_simp [hdE', hnPos.ne']; ring
                rw [hEq, abs_mul, abs_div, abs_of_pos hnPos]
                calc (n : ℝ) / |dE| * |s.a * (((v.1 + (m : ℤ) * e.1 : ℤ) : ℝ) / (n : ℝ)) +
                        s.b * (((v.2 + (m : ℤ) * e.2 : ℤ) : ℝ) / (n : ℝ)) - c|
                    ≤ (n : ℝ) / |dE| * η := mul_le_mul_of_nonneg_left hmC (by positivity)
                  _ = η * (n : ℝ) / |dE| := by ring
                  _ ≤ R_int := hRGe
              have hCardLe := le_trans (Nat.cast_le.mpr hCardInj) (card_int_abs_sub_le _ α R_int (by have := s.hNorm; positivity))
              have hREq : 2 * R_int + 1 = 2 * (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ)) + 1 := by
                dsimp [R_int]; ring
              linarith
            calc _ ≤ ∑ _e ∈ (intBox r).filter (fun e => rInfVec e = r ∧ ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)|),
                      ((2 * (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ)) + 1) * ((n : ℝ) / (r : ℝ))) :=
                  Finset.sum_le_sum hEachE
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (12 * (r : ℝ)) * ((2 * (η / (ε_bad * (|s.a| + |s.b|))) * ((n : ℝ) / (r : ℝ)) + 1) * ((n : ℝ) / (r : ℝ))) := by
                  have hSubS : (intBox r).filter (fun e => rInfVec e = r ∧ ε_bad * (|s.a| + |s.b|) * (r : ℝ) ≤ |s.a * (e.1 : ℝ) + s.b * (e.2 : ℝ)|) ⊆
                      (intBox r).filter (fun e => rInfVec e = r) := fun e he =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
                  have hC := le_trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hSubS)) (hShellCard r hr1)
                  exact mul_le_mul_of_nonneg_right hC (by have := s.hNorm; positivity)
      _ = (n : ℝ) ^ 2 * ((24 * η / (ε_bad * (|s.a| + |s.b|))) * (∑ r ∈ Finset.Icc (R0 + 1) n, (1 : ℝ) / (r : ℝ))) +
            12 * (n : ℝ) * ((Finset.Icc (R0 + 1) n).card : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum, show 12 * (n : ℝ) * ((Finset.Icc (R0 + 1) n).card : ℝ) =
              ∑ _r ∈ Finset.Icc (R0 + 1) n, 12 * (n : ℝ) by rw [Finset.sum_const, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
            field_simp [hrPos.ne', hε.ne', s.hNorm.ne']; ring
      _ ≤ (n : ℝ) ^ 2 * ((24 * η / (ε_bad * (|s.a| + |s.b|))) * (1 + Real.log (n : ℝ)) + 12) := by
            have hCardR : ((Finset.Icc (R0 + 1) n).card : ℝ) ≤ (n : ℝ) := by
              have : (Finset.Icc (R0 + 1) n).card ≤ n := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHarm
              (show 0 ≤ 24 * η / (ε_bad * (|s.a| + |s.b|)) by have := s.hNorm; positivity)) (sq_nonneg (n : ℝ))
            have h2 := mul_le_mul_of_nonneg_left hCardR (show 0 ≤ 12 * (n : ℝ) by positivity)
            linarith
  linarith [hSplit, hBadPart, hGoodPart]

/-- Exact one-step `K0` spatial-collar gap for an entire `StripPoly` from ANY starting vertex `v : ℤ × ℤ`! -/
theorem sum_K0_polyBumpPlus_sub_ind_le (v : ℤ × ℤ) (P : StripPoly)
    {η ε_bad E_lo : ℝ} (hη : 0 < η) (hε : 0 < ε_bad) (hElo : 1 ≤ E_lo) {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ openBox n,
      K0 n E_lo u * (polyBumpPlus P η (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) -
        scInd ((((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) ∈ P.toSet)) ≤
      (n : ℝ) ^ 2 * ((72 * (P.allStrips.length : ℝ) * ε_bad + 48 * η * P.invNormSum / ε_bad) * (1 + Real.log (n : ℝ)) +
        (P.allStrips.length : ℝ) * (32 / E_lo + 24)) := by
  have hPt : ∀ u ∈ openBox n,
      K0 n E_lo u * (polyBumpPlus P η (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) -
        scInd ((((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) ∈ P.toSet)) ≤
      (P.allStrips.map fun s =>
        (if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.lo| ≤ η then K0 n E_lo u else 0) +
        (if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.hi| ≤ η then K0 n E_lo u else 0)).sum := fun u _ => by
    set p : ℝ × ℝ := (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ))
    have hK0 := K0_nonneg n E_lo u
    have hSand := polyBump_sandwich P hη p
    by_cases hPos : 0 < polyBumpPlus P η p - scInd (p ∈ P.toSet)
    · have hPosPM : 0 < polyBumpPlus P η p - polyBumpMinus P η p := by
        have hS21 : polyBumpMinus P η p ≤ scInd (p ∈ P.toSet) := hSand.2.1
        linarith
      rcases (polyBump_diff_support P hη hPosPM).2 with ⟨s, hs, hCol⟩
      have hDiff1 : polyBumpPlus P η p - scInd (p ∈ P.toSet) ≤ 1 := by linarith [hSand.2.2, (scInd_bounds (p ∈ P.toSet)).1]
      have hKLe : K0 n E_lo u * (polyBumpPlus P η p - scInd (p ∈ P.toSet)) ≤ K0 n E_lo u :=
        le_trans (mul_le_mul_of_nonneg_left hDiff1 hK0) (mul_one _).le
      have hTermGe : K0 n E_lo u ≤
          (if |s.a * p.1 + s.b * p.2 - s.lo| ≤ η then K0 n E_lo u else 0) +
          (if |s.a * p.1 + s.b * p.2 - s.hi| ≤ η then K0 n E_lo u else 0) := by
        rcases hCol with h1 | h2
        · rw [if_pos h1]; split_ifs <;> linarith
        · rw [if_pos h2]; split_ifs <;> linarith
      have hElemLe : ∀ (l : List HalfOpenStrip) (f : HalfOpenStrip → ℝ),
          (∀ x ∈ l, 0 ≤ f x) → ∀ x ∈ l, f x ≤ (l.map f).sum := fun l f hf => by
        induction l with
        | nil => intro _ hx; cases hx
        | cons hd tl ih =>
          intro x hx; simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | htl
          · have hTl0 : 0 ≤ (tl.map f).sum := List.sum_nonneg fun y hy => by rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hf z (List.mem_cons_of_mem _ hz)
            linarith
          · linarith [hf hd (List.mem_cons_self), ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) x htl]
      exact le_trans hKLe (le_trans hTermGe (hElemLe P.allStrips _ (fun _ _ => by split_ifs <;> linarith) s hs))
    · have hNN : 0 ≤ (P.allStrips.map fun s =>
          (if |s.a * p.1 + s.b * p.2 - s.lo| ≤ η then K0 n E_lo u else 0) +
          (if |s.a * p.1 + s.b * p.2 - s.hi| ≤ η then K0 n E_lo u else 0)).sum :=
        List.sum_nonneg fun y hy => by rcases List.mem_map.mp hy with ⟨s, _, rfl⟩; split_ifs <;> linarith
      have hLe0 : K0 n E_lo u * (polyBumpPlus P η p - scInd (p ∈ P.toSet)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK0 (not_lt.mp hPos)
      linarith
  have hSwap : ∀ l : List HalfOpenStrip,
      ∑ u ∈ openBox n, (l.map fun s =>
        (if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.lo| ≤ η then K0 n E_lo u else 0) +
        (if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.hi| ≤ η then K0 n E_lo u else 0)).sum =
      (l.map fun s =>
        (∑ u ∈ openBox n, if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.lo| ≤ η then K0 n E_lo u else 0) +
        (∑ u ∈ openBox n, if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.hi| ≤ η then K0 n E_lo u else 0)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hSumL : ∀ l : List HalfOpenStrip,
      (l.map fun s =>
        (∑ u ∈ openBox n, if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.lo| ≤ η then K0 n E_lo u else 0) +
        (∑ u ∈ openBox n, if |s.a * (((v.1 + u.1 : ℤ) : ℝ) / (n : ℝ)) + s.b * (((v.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) - s.hi| ≤ η then K0 n E_lo u else 0)).sum ≤
      (n : ℝ) ^ 2 * ((72 * (l.length : ℝ) * ε_bad + 48 * η * (l.map fun s => 1 / (|s.a| + |s.b|)).sum / ε_bad) * (1 + Real.log (n : ℝ)) +
        (l.length : ℝ) * (32 / E_lo + 24)) := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := sum_K0_strip_collar_le v s s.lo hη hε hElo hn
      have h2 := sum_K0_strip_collar_le v s s.hi hη hε hElo hn
      have hDiv : 24 * η / (ε_bad * (|s.a| + |s.b|)) = 24 * (η * (1 / (|s.a| + |s.b|)) / ε_bad) := by field_simp [hε.ne', s.hNorm.ne']
      rw [hDiv] at h1 h2
      linarith [h1, h2, ih, show (n : ℝ) ^ 2 * ((72 * ((tl.length : ℝ) + 1) * ε_bad +
          48 * η * (1 / (|s.a| + |s.b|) + (tl.map fun s => 1 / (|s.a| + |s.b|)).sum) / ε_bad) * (1 + Real.log (n : ℝ)) +
          ((tl.length : ℝ) + 1) * (32 / E_lo + 24)) =
        2 * ((n : ℝ) ^ 2 * ((36 * ε_bad + 24 * (η * (1 / (|s.a| + |s.b|)) / ε_bad)) * (1 + Real.log (n : ℝ)) + 16 / E_lo + 12)) +
        (n : ℝ) ^ 2 * ((72 * (tl.length : ℝ) * ε_bad + 48 * η * (tl.map fun s => 1 / (|s.a| + |s.b|)).sum / ε_bad) * (1 + Real.log (n : ℝ)) +
          (tl.length : ℝ) * (32 / E_lo + 24)) by ring]
  exact le_trans (Finset.sum_le_sum hPt) (by rw [hSwap]; exact hSumL P.allStrips)

/-! ### 3B. Exact Non-Collinear Block Convolutions & Uniform `O(1)` Bounds (`r ≥ 8`) -/

/-- Total `L¹` mass of `K0 n E_lo` on `openBox n`: `≤ 12 n² (1 + ln n)`. -/
lemma sum_K0_openBox_le {n : ℕ} (hn : 1 ≤ n) (E_lo : ℝ) :
    ∑ u ∈ openBox n, K0 n E_lo u ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  have hSub : ∑ u ∈ openBox n, K0 n E_lo u =
      ∑ u ∈ (openBox n).filter (fun u => 1 ≤ rInfVec (primVec u) ∧ rInfVec (primVec u) ≤ n), K0 n E_lo u := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu huNot => ?_
    by_cases hu0 : u = (0, 0)
    · subst hu0; unfold K0; simp
    · exfalso; apply huNot; refine Finset.mem_filter.mpr ⟨hu, ?_, ?_⟩
      · have hPrimNe : primVec u ≠ (0, 0) := by
          intro h0; have := mul_primVec_eq u; rw [h0] at this; simp at this; exact hu0 this.symm
        unfold rInfVec
        by_contra h0
        have h1 : (primVec u).1.natAbs = 0 := by omega
        have h2 : (primVec u).2.natAbs = 0 := by omega
        exact hPrimNe (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
      · have hB := mem_openBox_iff.mp hu
        have hgPos : 1 ≤ gcdVec u := gcdVec_pos_of_ne_zero hu0
        have hR : rInfVec u = gcdVec u * rInfVec (primVec u) := rInfVec_eq_gcd_mul_prim u
        have hLe : rInfVec (primVec u) ≤ rInfVec u := by rw [hR]; exact Nat.le_mul_of_pos_left _ hgPos
        have hLt : rInfVec u < n := max_lt hB.1 hB.2
        omega
  rw [hSub]
  exact le_trans (L1_K_shell_le n 1 n le_rfl E_lo)
    (mul_le_mul_of_nonneg_left (harmonic_sum_le hn) (by positivity))

/-- Total collinear pair weight `∑_{u, v ∈ openBox n, det2 u v = 0} K0 u * K0 v ≤ 48 n⁴ / E_lo²`. -/
lemma sum_collinear_K0_pair_le {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo) :
    ∑ u ∈ openBox n, ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_lo u * K0 n E_lo v else 0) ≤
      48 * (n : ℝ) ^ 4 / E_lo ^ 2 := by
  have hEq : ∑ w ∈ openBox (2 * n), convColZ n (K0 n E_lo) (K0 n E_lo) w =
      ∑ u ∈ openBox n, ∑ v ∈ openBox n, (if det2 u v = 0 then K0 n E_lo u * K0 n E_lo v else 0) := by
    unfold convColZ
    have hPush : ∀ w ∈ openBox (2 * n),
        (∑ u ∈ intBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0) =
        ∑ u ∈ openBox n, if det2 u (w.1 - u.1, w.2 - u.2) = 0 then K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0 := fun w _ => by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ huNot => ?_
      split_ifs
      · rw [K0_eq_zero_of_not_box (fun h => huNot (mem_openBox_iff.mpr h)), zero_mul]
      · rfl
    rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huB := mem_openBox_iff.mp hu
    let img := (openBox n).image (fun v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2))
    have hImgSub : img ⊆ openBox (2 * n) := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvB := mem_openBox_iff.mp hv
      rw [mem_openBox_iff]
      have h1 := Int.natAbs_add_le u.1 v.1; have h2 := Int.natAbs_add_le u.2 v.2
      omega
    have hRed : ∑ w ∈ openBox (2 * n), (if det2 u (w.1 - u.1, w.2 - u.2) = 0 then K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0) =
        ∑ w ∈ img, (if det2 u (w.1 - u.1, w.2 - u.2) = 0 then K0 n E_lo u * K0 n E_lo (w.1 - u.1, w.2 - u.2) else 0) := by
      symm; refine Finset.sum_subset hImgSub fun w _ hwNot => ?_
      split_ifs
      · have hvNot : ¬ ((w.1 - u.1).natAbs < n ∧ (w.2 - u.2).natAbs < n) := fun hvB =>
          hwNot (Finset.mem_image.mpr ⟨(w.1 - u.1, w.2 - u.2), mem_openBox_iff.mpr hvB, by ext <;> dsimp <;> ring⟩)
        rw [K0_eq_zero_of_not_box (w := (w.1 - u.1, w.2 - u.2)) hvNot, mul_zero]
      · rfl
    rw [hRed, Finset.sum_image (fun a _ b _ h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega))]
    refine Finset.sum_congr rfl fun v _ => by simp
  rw [← hEq]
  exact L1_K2_col_bound n hn hElo

/-- Pointwise cap `K0 n E_lo u ≤ n / E_lo` for `E_lo > 0`. -/
lemma K0_le_div_Elo (n : ℕ) {E_lo : ℝ} (hElo : 0 < E_lo) (u : ℤ × ℤ) :
    K0 n E_lo u ≤ (n : ℝ) / E_lo := by
  unfold K0; split_ifs with h
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hElo h.1.le
  · positivity

/-- Real-valued `k`-fold convolution of the non-collinear 2-step kernel `convNoncolZ n (K0 n E_lo) (K0 n E_lo)` on `ℤ × ℤ`. -/
noncomputable def realConvK0 (n : ℕ) (E_lo : ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => fun w => if w = (0, 0) then 1 else 0
  | k + 1 => fun w => ∑ v ∈ openBox (2 * n),
      realConvK0 n E_lo k (w.1 - v.1, w.2 - v.2) * convNoncolZ n (K0 n E_lo) (K0 n E_lo) v

lemma convNoncolZ_K0_nonneg (n : ℕ) (E_lo : ℝ) (v : ℤ × ℤ) :
    0 ≤ convNoncolZ n (K0 n E_lo) (K0 n E_lo) v := by
  unfold convNoncolZ
  exact Finset.sum_nonneg fun u _ => by split_ifs; exact mul_nonneg (K0_nonneg _ _ _) (K0_nonneg _ _ _); exact le_rfl

lemma convNoncolZ_K0_eq_zero_of_not_box2n (n : ℕ) (E_lo : ℝ) {v : ℤ × ℤ}
    (hv : v ∉ openBox (2 * n)) : convNoncolZ n (K0 n E_lo) (K0 n E_lo) v = 0 := by
  unfold convNoncolZ
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hDet
  · by_cases hu : u.1.natAbs < n ∧ u.2.natAbs < n
    · have hvu : ¬ ((v.1 - u.1).natAbs < n ∧ (v.2 - u.2).natAbs < n) := fun h => hv (mem_openBox_iff.mpr ⟨by
        have := Int.natAbs_add_le (v.1 - u.1) u.1; simpa [sub_add_cancel] using lt_of_le_of_lt this (by omega),
        by have := Int.natAbs_add_le (v.2 - u.2) u.2; simpa [sub_add_cancel] using lt_of_le_of_lt this (by omega)⟩)
      rw [K0_eq_zero_of_not_box (w := (v.1 - u.1, v.2 - u.2)) hvu, mul_zero]
    · rw [K0_eq_zero_of_not_box hu, zero_mul]
  · rfl

lemma realConvK0_nonneg (n : ℕ) (E_lo : ℝ) (k : ℕ) (w : ℤ × ℤ) :
    0 ≤ realConvK0 n E_lo k w := by
  induction k generalizing w with
  | zero => unfold realConvK0; split_ifs <;> norm_num
  | succ k ih =>
    unfold realConvK0
    exact Finset.sum_nonneg fun v _ => mul_nonneg (ih _) (convNoncolZ_K0_nonneg n E_lo v)

/-- Real-nonnegativity and lower bound of the torus `iterConv2D` against `realConvK0` (valid for ALL `N ≥ 4 n`!). -/
lemma realConvK0_le_iterConv {N n : ℕ} [NeZero N] (_hN : 4 * n ≤ N) (E_lo : ℝ) (k : ℕ) (w : ℤ × ℤ) :
    let g := embedTorus N n (convNoncolZ n (K0 n E_lo) (K0 n E_lo))
    (iterConv2D N g k (toTorus N w)).im = 0 ∧
    realConvK0 n E_lo k w ≤ (iterConv2D N g k (toTorus N w)).re := by
  intro g
  -- First prove `∀ z, (iterConv2D N g m z).im = 0 ∧ 0 ≤ (iterConv2D N g m z).re`:
  have hGIm : ∀ z, (g z).im = 0 ∧ 0 ≤ (g z).re := fun z => by
    dsimp [g]; unfold embedTorus
    rw [Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun v _ => by split_ifs <;> simp,
           Finset.sum_nonneg fun v _ => by split_ifs; simpa using convNoncolZ_K0_nonneg n E_lo v; simp⟩
  have hIterReal : ∀ m z, (iterConv2D N g m z).im = 0 ∧ 0 ≤ (iterConv2D N g m z).re := fun m => by
    induction m with
    | zero => intro z; unfold iterConv2D; split_ifs <;> simp
    | succ m ih =>
      cases m with
      | zero => exact hGIm
      | succ m' =>
        intro z
        show (conv2D N (iterConv2D N g (m' + 1)) g z).im = 0 ∧ 0 ≤ (conv2D N (iterConv2D N g (m' + 1)) g z).re
        unfold conv2D; rw [Complex.im_sum, Complex.re_sum]
        refine ⟨Finset.sum_eq_zero fun u _ => ?_, Finset.sum_nonneg fun u _ => ?_⟩
        · rw [Complex.mul_im, (ih u).1, (hGIm (z - u)).1]; ring
        · rw [Complex.mul_re, (ih u).1, (hGIm (z - u)).1]; nlinarith [(ih u).2, (hGIm (z - u)).2]
  -- Now prove the main inequality by induction on `k`:
  induction k generalizing w with
  | zero =>
    refine ⟨(hIterReal 0 _).1, ?_⟩
    unfold realConvK0 iterConv2D
    by_cases hw : w = (0, 0)
    · subst hw; have : toTorus N (0, 0) = (0, 0) := by unfold toTorus; simp
      rw [if_pos rfl, if_pos this]; simp
    · rw [if_neg hw]; split_ifs <;> simp
  | succ k ih =>
    refine ⟨(hIterReal (k + 1) _).1, ?_⟩
    cases k with
    | zero =>
      -- `k + 1 = 1`: `realConvK0 1 w = convNoncolZ w` (if `w ∈ openBox (2n)`) vs `g (toTorus N w)`:
      have hR1 : realConvK0 n E_lo 1 w = if w ∈ openBox (2 * n) then convNoncolZ n (K0 n E_lo) (K0 n E_lo) w else 0 := by
        unfold realConvK0
        by_cases hw : w ∈ openBox (2 * n)
        · rw [if_pos hw, Finset.sum_eq_single w]
          · simp [realConvK0]
          · intro v _ hvw
            have hNe : (w.1 - v.1, w.2 - v.2) ≠ (0, 0) := fun h => hvw (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
              (by have := congrArg Prod.snd h; dsimp at this; omega))
            simp [realConvK0, hNe]
          · intro h; exact absurd hw h
        · rw [if_neg hw]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hNe : (w.1 - v.1, w.2 - v.2) ≠ (0, 0) := fun h => hw (by
            have h1 : v = w := Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
              (by have := congrArg Prod.snd h; dsimp at this; omega)
            rwa [← h1])
          simp [realConvK0, hNe]
      rw [hR1]; show _ ≤ (g (toTorus N w)).re
      dsimp [g]; unfold embedTorus; rw [Complex.re_sum]
      by_cases hw : w ∈ openBox (2 * n)
      · rw [if_pos hw]
        have hSingle := Finset.single_le_sum (f := fun v => (if toTorus N v = toTorus N w then (convNoncolZ n (K0 n E_lo) (K0 n E_lo) v : ℂ) else 0).re)
          (fun v _ => by split_ifs; simpa using convNoncolZ_K0_nonneg n E_lo v; simp) hw
        simpa using hSingle
      · rw [if_neg hw]; exact Finset.sum_nonneg fun v _ => by split_ifs; simpa using convNoncolZ_K0_nonneg n E_lo v; simp
    | succ k' =>
      -- `k + 1 = k' + 2`: expand `conv2D N (iterConv2D N g (k' + 1)) g (toTorus N w)`:
      have hConvEq : (iterConv2D N g (k' + 2) (toTorus N w)).re =
          ∑ v ∈ openBox (2 * n), (iterConv2D N g (k' + 1) (toTorus N (w.1 - v.1, w.2 - v.2))).re *
            convNoncolZ n (K0 n E_lo) (K0 n E_lo) v := by
        show (conv2D N (iterConv2D N g (k' + 1)) g (toTorus N w)).re = _
        have hComm : conv2D N (iterConv2D N g (k' + 1)) g (toTorus N w) =
            ∑ u : ZMod N × ZMod N, iterConv2D N g (k' + 1) (toTorus N w - u) * g u := by
          unfold conv2D
          have hE := Equiv.sum_comp (Equiv.subLeft (toTorus N w)) (fun u => iterConv2D N g (k' + 1) u * g (toTorus N w - u))
          rw [← hE]; refine Finset.sum_congr rfl fun u _ => by simp
        rw [hComm]
        have hExp : ∑ u : ZMod N × ZMod N, iterConv2D N g (k' + 1) (toTorus N w - u) * g u =
            ∑ v ∈ openBox (2 * n), iterConv2D N g (k' + 1) (toTorus N (w.1 - v.1, w.2 - v.2)) *
              (convNoncolZ n (K0 n E_lo) (K0 n E_lo) v : ℂ) := by
          trans (∑ u : ZMod N × ZMod N, ∑ v ∈ openBox (2 * n),
              if toTorus N v = u then iterConv2D N g (k' + 1) (toTorus N w - u) * (convNoncolZ n (K0 n E_lo) (K0 n E_lo) v : ℂ) else 0)
          · refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [g]; unfold embedTorus; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single (toTorus N v)]
            · rw [if_pos rfl, ← toTorus_sub]
            · intro u _ huv; exact if_neg (Ne.symm huv)
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hExp, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hConvEq]; unfold realConvK0
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ih (w.1 - v.1, w.2 - v.2)).2 (convNoncolZ_K0_nonneg n E_lo v)

/-- **Uniform `O(1)` Bound for `realConvK0` (`k ≥ 4`)** directly from `PathArithSmoothKernel.iterConv_K2_O1_bound`! -/
theorem realConvK0_O1_bound {k : ℕ} (hk : 4 ≤ k) {η₁ : ℝ} (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7) :
    ∃ (C_k : ℝ) (N₀ : ℕ), 0 < C_k ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ w : ℤ × ℤ,
      realConvK0 n ((n : ℝ) ^ η₁) k w ≤
        C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * k) / ((n : ℝ) ^ 2) := by
  obtain ⟨C_k, N₀, hCk, hN0, hMain⟩ := iterConv_K2_O1_bound hk hη0 hη7 (C_N := 4) le_rfl
  refine ⟨C_k, N₀, hCk, hN0, fun n hnGe w => ?_⟩
  have hNeZ : NeZero (4 * n) := ⟨by omega⟩
  have hLe := (realConvK0_le_iterConv (N := 4 * n) le_rfl ((n : ℝ) ^ η₁) k w).2
  have hNorm : (iterConv2D (4 * n) (embedTorus (4 * n) n (convNoncolZ n (K0 n ((n : ℝ) ^ η₁)) (K0 n ((n : ℝ) ^ η₁)))) k (toTorus (4 * n) w)).re ≤
      ‖iterConv2D (4 * n) (embedTorus (4 * n) n (convNoncolZ n (K0 n ((n : ℝ) ^ η₁)) (K0 n ((n : ℝ) ^ η₁)))) k (toTorus (4 * n) w)‖ :=
    Complex.re_le_norm _
  exact le_trans hLe (le_trans hNorm (hMain n hnGe (4 * n) le_rfl (by push_cast; rfl) (toTorus (4 * n) w)))

/-- Exact `Fin k` expansion of `realConvK0 n E_lo k w` as a sum over `k` non-collinear block displacements. -/
lemma sum_fin_convNoncolZ_eq_realConvK0 (n : ℕ) (E_lo : ℝ) (k : ℕ) (w : ℤ × ℤ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)),
      (if (∑ i : Fin k, (v i).1) = w.1 ∧ (∑ i : Fin k, (v i).2) = w.2 then
        ∏ i : Fin k, convNoncolZ n (K0 n E_lo) (K0 n E_lo) (v i) else 0) =
    realConvK0 n E_lo k w := by
  induction k generalizing w with
  | zero =>
    unfold realConvK0
    rw [Finset.sum_eq_single (Fin.elim0)]
    · by_cases hw : w = (0, 0)
      · subst hw; simp
      · have hNe : ¬ ((0 : ℤ) = w.1 ∧ (0 : ℤ) = w.2) := fun ⟨h1, h2⟩ => hw (Prod.ext h1.symm h2.symm)
        simp [hw, hNe]
    · intro f _ hf; exact absurd (Subsingleton.elim f Fin.elim0) hf
    · intro h; exact absurd (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i) h
  | succ k ih =>
    unfold realConvK0
    -- Split `v : Fin (k + 1) → ℤ × ℤ` via `(Fin.init v, v (Fin.last k))`:
    let eSplit : (Fin (k + 1) → ℤ × ℤ) ≃ (Fin k → ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun v => (Fin.init v, v (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun ⟨f, a⟩ => by dsimp only; exact Prod.ext (by simp) (by simp) }
    have hBij : ∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 1) => openBox (2 * n)),
        (if (∑ i : Fin (k + 1), (v i).1) = w.1 ∧ (∑ i : Fin (k + 1), (v i).2) = w.2 then
          ∏ i : Fin (k + 1), convNoncolZ n (K0 n E_lo) (K0 n E_lo) (v i) else 0) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)) ×ˢ openBox (2 * n),
          (if (∑ i : Fin k, (p.1 i).1) + p.2.1 = w.1 ∧ (∑ i : Fin k, (p.1 i).2) + p.2.2 = w.2 then
            (∏ i : Fin k, convNoncolZ n (K0 n E_lo) (K0 n E_lo) (p.1 i)) * convNoncolZ n (K0 n E_lo) (K0 n E_lo) p.2 else 0) := by
      refine Finset.sum_bij (fun v _ => eSplit v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Fintype.mem_piFinset] at hv
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hv i.castSucc, hv (Fin.last k)⟩
      · intro v₁ _ v₂ _ h; exact eSplit.injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Fintype.mem_piFinset] at hp1
        refine ⟨eSplit.symm p, Fintype.mem_piFinset.mpr fun i => ?_, eSplit.apply_symm_apply p⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [eSplit] using hp2
        · simpa [eSplit] using hp1 j
      · intro v _
        dsimp [eSplit]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        rfl
    rw [hBij, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ih (w.1 - a.1, w.2 - a.2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hIff : ((∑ i : Fin k, (f i).1) + a.1 = w.1 ∧ (∑ i : Fin k, (f i).2) + a.2 = w.2) ↔
        ((∑ i : Fin k, (f i).1) = w.1 - a.1 ∧ (∑ i : Fin k, (f i).2) = w.2 - a.2) := by omega
    by_cases hc : (∑ i : Fin k, (f i).1) = w.1 - a.1 ∧ (∑ i : Fin k, (f i).2) = w.2 - a.2
    · rw [if_pos (hIff.mpr hc), if_pos hc]
    · rw [if_neg (mt hIff.mp hc), if_neg hc, zero_mul]

/-- Exact sum of `k` non-collinear pairs of steps `(u₁, u₂) ∈ openBox n × openBox n` with fixed total displacement `w`:
    equals `realConvK0 n E_lo k w`! -/
lemma sum_fin_noncol_pairs_eq_realConvK0 (n : ℕ) (E_lo : ℝ) (k : ℕ) (w : ℤ × ℤ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin k => openBox n ×ˢ openBox n),
      (if (∀ i : Fin k, det2 (u i).1 (u i).2 ≠ 0) ∧
          (∑ i : Fin k, ((u i).1.1 + (u i).2.1)) = w.1 ∧ (∑ i : Fin k, ((u i).1.2 + (u i).2.2)) = w.2 then
        ∏ i : Fin k, K0 n E_lo (u i).1 * K0 n E_lo (u i).2 else 0) =
    realConvK0 n E_lo k w := by
  rw [← sum_fin_convNoncolZ_eq_realConvK0 n E_lo k w]
  -- Expand each `convNoncolZ n (K0 n E_lo) (K0 n E_lo) (v i)` as a sum over `a ∈ openBox n`:
  have hConvOpen : ∀ v : ℤ × ℤ,
      convNoncolZ n (K0 n E_lo) (K0 n E_lo) v =
      ∑ p ∈ openBox n ×ˢ openBox n,
        if p.1.1 + p.2.1 = v.1 ∧ p.1.2 + p.2.2 = v.2 ∧ det2 p.1 p.2 ≠ 0 then
          K0 n E_lo p.1 * K0 n E_lo p.2 else 0 := fun v => by
    unfold convNoncolZ
    have hPush : ∑ a ∈ intBox n, (if det2 a (v.1 - a.1, v.2 - a.2) ≠ 0 then K0 n E_lo a * K0 n E_lo (v.1 - a.1, v.2 - a.2) else 0) =
        ∑ a ∈ openBox n, (if det2 a (v.1 - a.1, v.2 - a.2) ≠ 0 then K0 n E_lo a * K0 n E_lo (v.1 - a.1, v.2 - a.2) else 0) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ haNot => ?_
      split_ifs; rw [K0_eq_zero_of_not_box (fun h => haNot (mem_openBox_iff.mpr h)), zero_mul]; rfl
    rw [hPush, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hb : (v.1 - a.1, v.2 - a.2) ∈ openBox n
    · rw [Finset.sum_eq_single (v.1 - a.1, v.2 - a.2)]
      · have hEq1 : a.1 + (v.1 - a.1) = v.1 := by omega
        have hEq2 : a.2 + (v.2 - a.2) = v.2 := by omega
        simp [hEq1, hEq2]
      · intro b _ hba
        have hNe : ¬ (a.1 + b.1 = v.1 ∧ a.2 + b.2 = v.2 ∧ det2 a b ≠ 0) := fun ⟨h1, h2, _⟩ =>
          hba (Prod.ext (by omega) (by omega))
        exact if_neg hNe
      · intro h; exact absurd hb h
    · have hL0 : (if det2 a (v.1 - a.1, v.2 - a.2) ≠ 0 then K0 n E_lo a * K0 n E_lo (v.1 - a.1, v.2 - a.2) else 0) = 0 := by
        split_ifs; rw [K0_eq_zero_of_not_box (fun h => hb (mem_openBox_iff.mpr h)), mul_zero]; rfl
      have hR0 : ∑ b ∈ openBox n, (if a.1 + b.1 = v.1 ∧ a.2 + b.2 = v.2 ∧ det2 a b ≠ 0 then K0 n E_lo a * K0 n E_lo b else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hbIn => ?_
        have hNe : ¬ (a.1 + b.1 = v.1 ∧ a.2 + b.2 = v.2 ∧ det2 a b ≠ 0) := fun ⟨h1, h2, _⟩ => by
          have hEq : (v.1 - a.1, v.2 - a.2) = b := Prod.ext (by omega) (by omega)
          exact hb (hEq ▸ hbIn)
        exact if_neg hNe
      rw [hL0, hR0]
  -- Cleanly group LHS by `v i := ((u i).1.1 + (u i).2.1, (u i).1.2 + (u i).2.2) ∈ openBox (2 * n)`!
  have hFiber : ∀ v ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)),
      ∏ i : Fin k, convNoncolZ n (K0 n E_lo) (K0 n E_lo) (v i) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => openBox n ×ˢ openBox n),
        if ∀ i : Fin k, (u i).1.1 + (u i).2.1 = (v i).1 ∧ (u i).1.2 + (u i).2.2 = (v i).2 ∧ det2 (u i).1 (u i).2 ≠ 0 then
          ∏ i : Fin k, K0 n E_lo (u i).1 * K0 n E_lo (u i).2 else 0 := fun v _ => by
    simp_rw [hConvOpen]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hAll : ∀ i : Fin k, (u i).1.1 + (u i).2.1 = (v i).1 ∧ (u i).1.2 + (u i).2.2 = (v i).2 ∧ det2 (u i).1 (u i).2 ≠ 0
    · rw [if_pos hAll]; exact Finset.prod_congr rfl fun i _ => if_pos (hAll i)
    · rw [if_neg hAll]; obtain ⟨i, hi⟩ := not_forall.mp hAll
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  -- Sum `hFiber` over `v` and swap sums:
  symm
  calc ∑ v ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)),
          (if (∑ i : Fin k, (v i).1) = w.1 ∧ (∑ i : Fin k, (v i).2) = w.2 then
            ∏ i : Fin k, convNoncolZ n (K0 n E_lo) (K0 n E_lo) (v i) else 0)
      = ∑ v ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)),
          ∑ u ∈ Fintype.piFinset (fun _ : Fin k => openBox n ×ˢ openBox n),
            if ((∑ i : Fin k, (v i).1) = w.1 ∧ (∑ i : Fin k, (v i).2) = w.2) ∧
               (∀ i : Fin k, (u i).1.1 + (u i).2.1 = (v i).1 ∧ (u i).1.2 + (u i).2.2 = (v i).2 ∧ det2 (u i).1 (u i).2 ≠ 0) then
              ∏ i : Fin k, K0 n E_lo (u i).1 * K0 n E_lo (u i).2 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hFiber v hv]
          by_cases hw : (∑ i : Fin k, (v i).1) = w.1 ∧ (∑ i : Fin k, (v i).2) = w.2
          · rw [if_pos hw]; refine Finset.sum_congr rfl fun u _ => by simp [hw]
          · rw [if_neg hw]; symm; exact Finset.sum_eq_zero fun u _ => by simp [hw]
    _ = ∑ u ∈ Fintype.piFinset (fun _ : Fin k => openBox n ×ˢ openBox n),
          ∑ v ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)),
            if ((∑ i : Fin k, (v i).1) = w.1 ∧ (∑ i : Fin k, (v i).2) = w.2) ∧
               (∀ i : Fin k, (u i).1.1 + (u i).2.1 = (v i).1 ∧ (u i).1.2 + (u i).2.2 = (v i).2 ∧ det2 (u i).1 (u i).2 ≠ 0) then
              ∏ i : Fin k, K0 n E_lo (u i).1 * K0 n E_lo (u i).2 else 0 := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun u hu => ?_
          let v0 : Fin k → ℤ × ℤ := fun i => ((u i).1.1 + (u i).2.1, (u i).1.2 + (u i).2.2)
          have hv0Mem : v0 ∈ Fintype.piFinset (fun _ : Fin k => openBox (2 * n)) := by
            rw [Fintype.mem_piFinset] at hu ⊢
            intro i
            rcases Finset.mem_product.mp (hu i) with ⟨h1, h2⟩
            have hb1 := mem_openBox_iff.mp h1; have hb2 := mem_openBox_iff.mp h2
            rw [mem_openBox_iff]; dsimp [v0]
            have ha1 := Int.natAbs_add_le (u i).1.1 (u i).2.1
            have ha2 := Int.natAbs_add_le (u i).1.2 (u i).2.2
            omega
          rw [Finset.sum_eq_single v0]
          · dsimp [v0]
            have hIff : (((∑ i : Fin k, ((u i).1.1 + (u i).2.1)) = w.1 ∧ (∑ i : Fin k, ((u i).1.2 + (u i).2.2)) = w.2) ∧
                (∀ i : Fin k, (u i).1.1 + (u i).2.1 = (u i).1.1 + (u i).2.1 ∧ (u i).1.2 + (u i).2.2 = (u i).1.2 + (u i).2.2 ∧ det2 (u i).1 (u i).2 ≠ 0)) ↔
                ((∀ i : Fin k, det2 (u i).1 (u i).2 ≠ 0) ∧
                 (∑ i : Fin k, ((u i).1.1 + (u i).2.1)) = w.1 ∧ (∑ i : Fin k, ((u i).1.2 + (u i).2.2)) = w.2) := by
              simp only [true_and]; tauto
            by_cases hc : (∀ i : Fin k, det2 (u i).1 (u i).2 ≠ 0) ∧
                (∑ i : Fin k, ((u i).1.1 + (u i).2.1)) = w.1 ∧ (∑ i : Fin k, ((u i).1.2 + (u i).2.2)) = w.2
            · rw [if_pos (hIff.mpr hc), if_pos hc]
            · rw [if_neg (mt hIff.mp hc), if_neg hc]
          · intro v _ hvv0
            refine if_neg fun h => hvv0 ?_
            funext i; have hi := h.2 i; exact Prod.ext hi.1.symm hi.2.1.symm
          · intro h; exact absurd hv0Mem h

/-- **Uniform `O(1)` Bound for ANY Chain Length `r ≥ 8`** (handling BOTH even `2k` and odd `2k + 1`!):
    Sums `∏_{i : Fin r} K0 n (n^{η₁}) (u i)` over all `u : Fin r → openBox n` with `∑ u_i = w` and
    `det2 (u (2m)) (u (2m+1)) ≠ 0` for `m < r / 2`! -/
theorem iterConv_K0_any_len_le {r : ℕ} (hr : 8 ≤ r) {η₁ : ℝ} (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7) :
    ∃ (C_r : ℝ) (N₀ : ℕ), 0 < C_r ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ w : ℤ × ℤ,
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r => openBox n),
        (if (∀ m : Fin (r / 2), det2 (u ⟨2 * m.1, by omega⟩) (u ⟨2 * m.1 + 1, by omega⟩) ≠ 0) ∧
            (∑ i : Fin r, (u i).1) = w.1 ∧ (∑ i : Fin r, (u i).2) = w.2 then
          ∏ i : Fin r, K0 n ((n : ℝ) ^ η₁) (u i) else 0) ≤
        C_r * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r / ((n : ℝ) ^ 2) := by
  set k : ℕ := r / 2
  have hk4 : 4 ≤ k := by omega
  obtain ⟨C_k, N₀, hCk, hN0, hReal⟩ := realConvK0_O1_bound hk4 hη0 hη7
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · -- Even `r = 2 * m` (`m = k`):
    have hmk : m = k := by omega
    have hRealM : ∀ n ≥ N₀, ∀ w : ℤ × ℤ, realConvK0 n ((n : ℝ) ^ η₁) m w ≤
        C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2) := by
      rw [hmk]; exact hReal
    refine ⟨C_k, N₀, hCk, hN0, fun n hnGe w => ?_⟩
    -- Bijection `Fin (2 * m) → ℤ × ℤ ≃ Fin m → (ℤ × ℤ) × (ℤ × ℤ)`:
    let ePair : (Fin (2 * m) → ℤ × ℤ) ≃ (Fin m → (ℤ × ℤ) × (ℤ × ℤ)) :=
      { toFun := fun u i => (u ⟨2 * i.1, by omega⟩, u ⟨2 * i.1 + 1, by omega⟩)
        invFun := fun p j => if j.1 % 2 = 0 then (p ⟨j.1 / 2, by omega⟩).1 else (p ⟨j.1 / 2, by omega⟩).2
        left_inv := fun u => by
          funext j; dsimp only
          split_ifs with hE
          · congr 1; exact Fin.ext (by dsimp only; omega)
          · congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun p => by
          funext i; refine Prod.ext ?_ ?_
          · dsimp only
            have hE : (2 * i.1) % 2 = 0 := by omega
            rw [if_pos hE]; exact congrArg (fun j => (p j).1) (Fin.ext (by dsimp only; omega))
          · dsimp only
            have hO : (2 * i.1 + 1) % 2 ≠ 0 := by omega
            rw [if_neg hO]; exact congrArg (fun j => (p j).2) (Fin.ext (by dsimp only; omega)) }
    have hEqSum : ∑ u ∈ Fintype.piFinset (fun _ : Fin (2 * m) => openBox n),
        (if (∀ i : Fin ((2 * m) / 2), det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
            (∑ j : Fin (2 * m), (u j).1) = w.1 ∧ (∑ j : Fin (2 * m), (u j).2) = w.2 then
          ∏ j : Fin (2 * m), K0 n ((n : ℝ) ^ η₁) (u j) else 0) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin m => openBox n ×ˢ openBox n),
          (if (∀ i : Fin m, det2 (p i).1 (p i).2 ≠ 0) ∧
              (∑ i : Fin m, ((p i).1.1 + (p i).2.1)) = w.1 ∧ (∑ i : Fin m, ((p i).1.2 + (p i).2.2)) = w.2 then
            ∏ i : Fin m, K0 n ((n : ℝ) ^ η₁) (p i).1 * K0 n ((n : ℝ) ^ η₁) (p i).2 else 0) := by
      refine Finset.sum_bij (fun u _ => ePair u) ?_ (fun _ _ _ _ h => ePair.injective h) ?_ ?_
      · intro u hu; rw [Fintype.mem_piFinset] at hu ⊢
        intro i; exact Finset.mem_product.mpr ⟨hu _, hu _⟩
      · intro p hp; rw [Fintype.mem_piFinset] at hp
        refine ⟨ePair.symm p, Fintype.mem_piFinset.mpr fun j => ?_, ePair.apply_symm_apply p⟩
        dsimp [ePair]; split_ifs
        · exact (Finset.mem_product.mp (hp _)).1
        · exact (Finset.mem_product.mp (hp _)).2
      · intro u _
        let eIdx : Fin (2 * m) ≃ Fin m × Bool :=
          { toFun := fun j => (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
            invFun := fun ib => if ib.2 = false then ⟨2 * ib.1.1, by omega⟩ else ⟨2 * ib.1.1 + 1, by omega⟩
            left_inv := fun j => by
              dsimp only; split_ifs with h
              · have : j.1 % 2 = 0 := by simp at h; omega
                exact Fin.ext (by dsimp only; omega)
              · have : j.1 % 2 = 1 := by simp at h; exact h
                exact Fin.ext (by dsimp only; omega)
            right_inv := fun ⟨i, b⟩ => by
              cases b
              · dsimp only; simp only [↓reduceIte]
                exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp)
              · dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
                exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp [show (2 * i.1 + 1) % 2 = 1 by omega]) }
        have hSumPair : ∀ f : Fin (2 * m) → ℤ, ∑ j : Fin (2 * m), f j =
            ∑ i : Fin m, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := fun f => by
          rw [← Equiv.sum_comp eIdx.symm f, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]; rfl
        have hProdPair : ∀ f : Fin (2 * m) → ℝ, ∏ j : Fin (2 * m), f j =
            ∏ i : Fin m, (f ⟨2 * i.1, by omega⟩ * f ⟨2 * i.1 + 1, by omega⟩) := fun f => by
          rw [← Equiv.prod_comp eIdx.symm f, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ => by rw [Fintype.prod_bool, mul_comm]; rfl
        have hDetIff : (∀ i : Fin ((2 * m) / 2), det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ↔
            (∀ i : Fin m, det2 (ePair u i).1 (ePair u i).2 ≠ 0) :=
          ⟨fun h i => h ⟨i.1, by omega⟩, fun h i => h ⟨i.1, by omega⟩⟩
        rw [hSumPair (fun j => (u j).1), hSumPair (fun j => (u j).2), hProdPair (fun j => K0 n ((n : ℝ) ^ η₁) (u j))]
        dsimp [ePair]
        by_cases hC : (∀ i : Fin m, det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
            (∑ i : Fin m, ((u ⟨2 * i.1, by omega⟩).1 + (u ⟨2 * i.1 + 1, by omega⟩).1)) = w.1 ∧
            (∑ i : Fin m, ((u ⟨2 * i.1, by omega⟩).2 + (u ⟨2 * i.1 + 1, by omega⟩).2)) = w.2
        · rw [if_pos ⟨hDetIff.mpr hC.1, hC.2⟩, if_pos hC]
        · rw [if_neg (fun h => hC ⟨hDetIff.mp h.1, h.2⟩), if_neg hC]
    rw [hEqSum, sum_fin_noncol_pairs_eq_realConvK0]
    exact hRealM n hnGe w
  · -- Odd `r = 2 * m + 1` (`m = k ≥ 4`): peel off last step `u (Fin.last (2 * m))`!
    have hmk : m = k := by omega
    have hRealM : ∀ n ≥ N₀, ∀ w : ℤ × ℤ, realConvK0 n ((n : ℝ) ^ η₁) m w ≤
        C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2) := by
      rw [hmk]; exact hReal
    refine ⟨12 * C_k, N₀, by positivity, hN0, fun n hnGe w => ?_⟩
    have hn1 : 1 ≤ n := by omega
    -- Split `Fin (2 * m + 1)` into `Fin (2 * m)` + `Fin.last (2 * m)`:
    let eSplit : (Fin (2 * m + 1) → ℤ × ℤ) ≃ (Fin (2 * m) → ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun u => (Fin.init u, u (Fin.last (2 * m)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => Fin.snoc_init_self u
        right_inv := fun ⟨f, a⟩ => by dsimp only; exact Prod.ext (by simp) (by simp) }
    have hEqSplit : ∑ u ∈ Fintype.piFinset (fun _ : Fin (2 * m + 1) => openBox n),
        (if (∀ i : Fin ((2 * m + 1) / 2), det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
            (∑ j : Fin (2 * m + 1), (u j).1) = w.1 ∧ (∑ j : Fin (2 * m + 1), (u j).2) = w.2 then
          ∏ j : Fin (2 * m + 1), K0 n ((n : ℝ) ^ η₁) (u j) else 0) =
        ∑ a ∈ openBox n, K0 n ((n : ℝ) ^ η₁) a *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * m) => openBox n),
            (if (∀ i : Fin m, det2 (f ⟨2 * i.1, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
                (∑ j : Fin (2 * m), (f j).1) = w.1 - a.1 ∧ (∑ j : Fin (2 * m), (f j).2) = w.2 - a.2 then
              ∏ j : Fin (2 * m), K0 n ((n : ℝ) ^ η₁) (f j) else 0) := by
      have hBij : ∑ u ∈ Fintype.piFinset (fun _ : Fin (2 * m + 1) => openBox n),
          (if (∀ i : Fin ((2 * m + 1) / 2), det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m + 1), (u j).1) = w.1 ∧ (∑ j : Fin (2 * m + 1), (u j).2) = w.2 then
            ∏ j : Fin (2 * m + 1), K0 n ((n : ℝ) ^ η₁) (u j) else 0) =
          ∑ p ∈ Fintype.piFinset (fun _ : Fin (2 * m) => openBox n) ×ˢ openBox n,
            (if (∀ i : Fin m, det2 (p.1 ⟨2 * i.1, by omega⟩) (p.1 ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
                (∑ j : Fin (2 * m), (p.1 j).1) = w.1 - p.2.1 ∧ (∑ j : Fin (2 * m), (p.1 j).2) = w.2 - p.2.2 then
              K0 n ((n : ℝ) ^ η₁) p.2 * ∏ j : Fin (2 * m), K0 n ((n : ℝ) ^ η₁) (p.1 j) else 0) := by
        refine Finset.sum_bij (fun u _ => eSplit u) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_ ?_
        · intro u hu; rw [Fintype.mem_piFinset] at hu
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hu j.castSucc, hu (Fin.last _)⟩
        · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rw [Fintype.mem_piFinset] at hp1
          refine ⟨eSplit.symm p, Fintype.mem_piFinset.mpr fun j => ?_, eSplit.apply_symm_apply p⟩
          refine Fin.lastCases (by simpa [eSplit] using hp2) (fun i => by simpa [eSplit] using hp1 i) j
        · intro u _
          dsimp [eSplit]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
          have hIff : ((∀ i : Fin ((2 * m + 1) / 2), det2 (u ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m), (u j.castSucc).1) + (u (Fin.last (2 * m))).1 = w.1 ∧
              (∑ j : Fin (2 * m), (u j.castSucc).2) + (u (Fin.last (2 * m))).2 = w.2) ↔
              ((∀ i : Fin m, det2 (Fin.init u ⟨2 * i.1, by omega⟩) (Fin.init u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m), (Fin.init u j).1) = w.1 - (u (Fin.last (2 * m))).1 ∧
              (∑ j : Fin (2 * m), (Fin.init u j).2) = w.2 - (u (Fin.last (2 * m))).2) := by
            dsimp only [Fin.init]
            constructor
            · rintro ⟨hD, h1, h2⟩; exact ⟨fun i => hD ⟨i.1, by omega⟩, by omega, by omega⟩
            · rintro ⟨hD, h1, h2⟩; exact ⟨fun i => hD ⟨i.1, by omega⟩, by omega, by omega⟩
          by_cases hc : (∀ i : Fin m, det2 (Fin.init u ⟨2 * i.1, by omega⟩) (Fin.init u ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m), (Fin.init u j).1) = w.1 - (u (Fin.last (2 * m))).1 ∧
              (∑ j : Fin (2 * m), (Fin.init u j).2) = w.2 - (u (Fin.last (2 * m))).2
          · rw [if_pos (hIff.mpr hc), if_pos hc, mul_comm]; rfl
          · rw [if_neg (mt hIff.mp hc), if_neg hc]
      rw [hBij, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
    rw [hEqSplit]
    -- Bound the inner `2 * m`-step sum uniformly by `C_k * (n² (1 + ln n))^{2m} / n²` using `realConvK0_O1_bound`:
    have hInner : ∀ a : ℤ × ℤ,
        ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * m) => openBox n),
          (if (∀ i : Fin m, det2 (f ⟨2 * i.1, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m), (f j).1) = w.1 - a.1 ∧ (∑ j : Fin (2 * m), (f j).2) = w.2 - a.2 then
            ∏ j : Fin (2 * m), K0 n ((n : ℝ) ^ η₁) (f j) else 0) ≤
        C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2) := fun a => by
      let ePair : (Fin (2 * m) → ℤ × ℤ) ≃ (Fin m → (ℤ × ℤ) × (ℤ × ℤ)) :=
        { toFun := fun u i => (u ⟨2 * i.1, by omega⟩, u ⟨2 * i.1 + 1, by omega⟩)
          invFun := fun p j => if j.1 % 2 = 0 then (p ⟨j.1 / 2, by omega⟩).1 else (p ⟨j.1 / 2, by omega⟩).2
          left_inv := fun u => by
            funext j; dsimp only
            split_ifs with hE
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := fun p => by
            funext i; refine Prod.ext ?_ ?_
            · dsimp only
              have hE : (2 * i.1) % 2 = 0 := by omega
              rw [if_pos hE]; exact congrArg (fun j => (p j).1) (Fin.ext (by dsimp only; omega))
            · dsimp only
              have hO : (2 * i.1 + 1) % 2 ≠ 0 := by omega
              rw [if_neg hO]; exact congrArg (fun j => (p j).2) (Fin.ext (by dsimp only; omega)) }
      have hEq : ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * m) => openBox n),
          (if (∀ i : Fin m, det2 (f ⟨2 * i.1, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ j : Fin (2 * m), (f j).1) = w.1 - a.1 ∧ (∑ j : Fin (2 * m), (f j).2) = w.2 - a.2 then
            ∏ j : Fin (2 * m), K0 n ((n : ℝ) ^ η₁) (f j) else 0) =
          realConvK0 n ((n : ℝ) ^ η₁) m (w.1 - a.1, w.2 - a.2) := by
        rw [← sum_fin_noncol_pairs_eq_realConvK0]
        refine Finset.sum_bij (fun u _ => ePair u) ?_ (fun _ _ _ _ h => ePair.injective h) ?_ ?_
        · intro u hu; rw [Fintype.mem_piFinset] at hu ⊢; intro i; exact Finset.mem_product.mpr ⟨hu _, hu _⟩
        · intro p hp; rw [Fintype.mem_piFinset] at hp
          refine ⟨ePair.symm p, Fintype.mem_piFinset.mpr fun j => ?_, ePair.apply_symm_apply p⟩
          dsimp [ePair]; split_ifs
          · exact (Finset.mem_product.mp (hp _)).1
          · exact (Finset.mem_product.mp (hp _)).2
        · intro u _
          let eIdx : Fin (2 * m) ≃ Fin m × Bool :=
            { toFun := fun j => (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
              invFun := fun ib => if ib.2 = false then ⟨2 * ib.1.1, by omega⟩ else ⟨2 * ib.1.1 + 1, by omega⟩
              left_inv := fun j => by
                dsimp only; split_ifs with h
                · have : j.1 % 2 = 0 := by simp at h; omega
                  exact Fin.ext (by dsimp only; omega)
                · have : j.1 % 2 = 1 := by simp at h; exact h
                  exact Fin.ext (by dsimp only; omega)
              right_inv := fun ⟨i, b⟩ => by
                cases b
                · dsimp only; simp only [↓reduceIte]
                  exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp)
                · dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
                  exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp [show (2 * i.1 + 1) % 2 = 1 by omega]) }
          have hSP : ∀ g : Fin (2 * m) → ℤ, ∑ j : Fin (2 * m), g j =
              ∑ i : Fin m, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩) := fun g => by
            rw [← Equiv.sum_comp eIdx.symm g, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]; rfl
          have hPP : ∀ g : Fin (2 * m) → ℝ, ∏ j : Fin (2 * m), g j =
              ∏ i : Fin m, (g ⟨2 * i.1, by omega⟩ * g ⟨2 * i.1 + 1, by omega⟩) := fun g => by
            rw [← Equiv.prod_comp eIdx.symm g, Fintype.prod_prod_type]
            refine Finset.prod_congr rfl fun i _ => by rw [Fintype.prod_bool, mul_comm]; rfl
          rw [hSP (fun j => (u j).1), hSP (fun j => (u j).2), hPP (fun j => K0 n ((n : ℝ) ^ η₁) (u j))]
          rfl
      rw [hEq]; exact hRealM n hnGe (w.1 - a.1, w.2 - a.2)
    calc ∑ a ∈ openBox n, K0 n ((n : ℝ) ^ η₁) a * _
        ≤ ∑ a ∈ openBox n, K0 n ((n : ℝ) ^ η₁) a * (C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hInner a) (K0_nonneg _ _ _)
      _ = (∑ a ∈ openBox n, K0 n ((n : ℝ) ^ η₁) a) * (C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) * (C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m) / ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (sum_K0_openBox_le hn1 _) (by have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity)
      _ = 12 * C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (2 * m + 1) / ((n : ℝ) ^ 2) := by
          rw [pow_succ]; ring

/-! ### 3C. Exact Lattice-Line Chord Rounding, `StripPoly` Geo-Paths & Lemma 3.8(i) -/

/-- Exact Bézout line parameter `t` such that `(t * e.1, t * e.2) = p` whenever `IsPrimitiveVec e` and `det2 e p = 0`. -/
private def intLineParamSC (e p : ℤ × ℤ) : ℤ :=
  Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2

private lemma primitive_det_zero_paramSC {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : (intLineParamSC e p * e.1, intLineParamSC e p * e.2) = p := by
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.1 = p.1
    linear_combination - p.1 * hb + Int.gcdB e.1 e.2 * hp
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.2 = p.2
    linear_combination - p.2 * hb - Int.gcdA e.1 e.2 * hp

/-- **Exact Lattice-Line Midpoint Rounding**:
    For ANY lattice point `v : Fin n × Fin n`, ANY nonzero step `u ∈ openBox n` with `E_lo < rInfVec (primVec u)`,
    and ANY `P : StripPoly`, the exact number of lattice points of `P` on the line through `v` with direction `primVec u`
    satisfies `|#(scLinePtsDir v (primVec u) (scLatticeCellPts n P.toSet)) - K0 n E_lo u * chordLen P.toSet (v/n) (primVec u)| ≤ 3`! -/
theorem scLinePtsDir_card_sub_K0_chordLen_le_three {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ}
    (v : Fin n × Fin n) {u : ℤ × ℤ} (huBox : u ∈ openBox n) (huNe : u ≠ (0, 0))
    (hElo : E_lo < (rInfVec (primVec u) : ℝ)) (P : StripPoly) :
    |((scLinePtsDir v (primVec u) (scLatticeCellPts n P.toSet)).card : ℝ) -
      K0 n E_lo u * chordLen P.toSet ((v.1.1 : ℝ) / (n : ℝ), (v.2.1 : ℝ) / (n : ℝ)) (primVec u)| ≤ 3 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB := mem_openBox_iff.mp huBox
  set e := primVec u
  have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec huNe
  have heNe : e ≠ (0, 0) := by
    intro h0; have := mul_primVec_eq u; rw [show primVec u = (0, 0) from h0] at this; simp at this; exact huNe this.symm
  have hrPosN : 1 ≤ rInfVec e := by
    unfold rInfVec; by_contra h0
    have h1 : e.1.natAbs = 0 := by omega
    have h2 : e.2.natAbs = 0 := by omega
    exact heNe (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  have hrPos : (0 : ℝ) < (rInfVec e : ℝ) := Nat.cast_pos.mpr hrPosN
  have hK0Eq : K0 n E_lo u = (n : ℝ) / (rInfVec e : ℝ) := by
    unfold K0; rw [if_pos ⟨hElo, huNe, hB.1, hB.2⟩]
  have hhPos : (0 : ℝ) < (rInfVec e : ℝ) / (n : ℝ) := div_pos hrPos hnPos
  set a : ℝ := (v.1.1 : ℝ) / (n : ℝ)
  set b : ℝ := (v.2.1 : ℝ) / (n : ℝ)
  have hBoxSub : P.toSet ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := P.subset_unitSquare
  have hRayInd : ∀ J : Set ℝ, (fun t : ℝ => scInd (t ∈ J)) = J.indicator (fun _ => (1 : ℝ)) := fun J => by
    funext t; by_cases ht : t ∈ J <;> simp [scInd, ht]
  -- Dispatch horizontal vs vertical sector:
  unfold chordLen; rw [if_neg heNe, hK0Eq]
  by_cases hSec : e.2.natAbs ≤ e.1.natAbs
  · rw [if_pos hSec]
    have hrEq : rInfVec e = e.1.natAbs := by unfold rInfVec; exact max_eq_left hSec
    have he1NeZ : e.1 ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hrEq; omega
    have he1NeR : (e.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he1NeZ
    set σ : ℤ := if 0 ≤ e.1 then 1 else -1
    have hσMul : σ * e.1 = (rInfVec e : ℤ) := by
      rw [hrEq]; dsimp [σ]; split_ifs with h0
      · rw [one_mul]; exact (Int.natAbs_of_nonneg h0).symm
      · rw [neg_mul, one_mul]; exact (Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)).symm
    have hσSq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
    set s : ℝ := (e.2 : ℝ) / (e.1 : ℝ)
    set J : Set ℝ := {t : ℝ | (t, b + s * (t - a)) ∈ P.toSet}
    let L : ℝ → ℝ × ℝ := fun t => (t, b + s * (t - a))
    have hCont : Continuous L := by dsimp [L]; fun_prop
    have hJM : MeasurableSet J := P.measurableSet.preimage hCont.measurable
    have hJSub : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨(hBoxSub ht).1.1, (hBoxSub ht).1.2.le⟩
    have hJOrd : J.OrdConnected := ⟨fun t₁ ht₁ t₂ ht₂ t ⟨h1, h2⟩ => by
      by_cases hEq : t₁ = t₂
      · have : t = t₁ := le_antisymm (by linarith) (by linarith); rwa [this]
      · have hLt : t₁ < t₂ := lt_of_le_of_ne (le_trans h1 h2) hEq
        set θ : ℝ := (t - t₁) / (t₂ - t₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hConv := P.convex ht₁ ht₂ (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        have hPtEq : (1 - θ) • (t₁, b + s * (t₁ - a)) + θ • (t₂, b + s * (t₂ - a)) = (t, b + s * (t - a)) := by
          ext <;> dsimp [θ] <;> field_simp [(by linarith : t₂ - t₁ ≠ 0)] <;> ring
        rwa [hPtEq] at hConv⟩
    have hCardEq : (scLinePtsDir v e (scLatticeCellPts n P.toSet)).card =
        (scProgressionIndices J a ((rInfVec e : ℝ) / (n : ℝ))).card := by
      refine Finset.card_bij (fun w _ => σ * intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwP, hDet⟩
        have hMemP : ((w.1.1 : ℝ) / (n : ℝ), (w.2.1 : ℝ) / (n : ℝ)) ∈ P.toSet := (Finset.mem_filter.mp hwP).2
        have hPar := primitive_det_zero_paramSC hePrim hDet
        set i := σ * intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
        have hX : (w.1.1 : ℤ) = (v.1.1 : ℤ) + i * (rInfVec e : ℤ) := by
          have h1 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 = (w.1.1 : ℤ) - (v.1.1 : ℤ) :=
            congrArg Prod.fst hPar
          have h2 : i * (rInfVec e : ℤ) = intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 := by
            dsimp [i]; rw [← hσMul]; linear_combination (intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1) * hσSq
          omega
        have hY : (w.2.1 : ℤ) = (v.2.1 : ℤ) + i * (σ * e.2) := by
          have h1 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 = (w.2.1 : ℤ) - (v.2.1 : ℤ) :=
            congrArg Prod.snd hPar
          have h2 : i * (σ * e.2) = intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 := by
            dsimp [i]; linear_combination (intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2) * hσSq
          omega
        have hXR : (w.1.1 : ℝ) / (n : ℝ) = a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ) := by
          have hC : (w.1.1 : ℝ) = (v.1.1 : ℝ) + (i : ℝ) * (rInfVec e : ℝ) := by exact_mod_cast hX
          rw [hC]; dsimp [a]; ring
        have hYR : (w.2.1 : ℝ) / (n : ℝ) = b + s * ((a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - a) := by
          have hC : (w.2.1 : ℝ) = (v.2.1 : ℝ) + (i : ℝ) * ((σ : ℝ) * (e.2 : ℝ)) := by exact_mod_cast hY
          have hσR : (σ : ℝ) * (e.1 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          rw [hC]; dsimp [a, b, s]; rw [← hσR]; field_simp [he1NeR, hnPos.ne']; ring
        rw [mem_scProgressionIndices_iff hJSub hhPos]
        change (a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ), b + s * ((a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - a)) ∈ P.toSet
        rw [← hYR, ← hXR]; exact hMemP
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hEqT : intLineParamSC e ((w₁.1.1 : ℤ) - (v.1.1 : ℤ), (w₁.2.1 : ℤ) - (v.2.1 : ℤ)) =
            intLineParamSC e ((w₂.1.1 : ℤ) - (v.1.1 : ℤ), (w₂.2.1 : ℤ) - (v.2.1 : ℤ)) := by
          have hM := congrArg (σ * ·) hEq
          simp only [← mul_assoc, hσSq, one_mul] at hM; exact hM
        have hP₁ := primitive_det_zero_paramSC hePrim (Finset.mem_filter.mp hw₁).2
        have hP₂ := primitive_det_zero_paramSC hePrim (Finset.mem_filter.mp hw₂).2
        rw [hEqT] at hP₁
        have hEqP := hP₁.symm.trans hP₂
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst hEqP; dsimp at this; omega))
          (Fin.ext (by have := congrArg Prod.snd hEqP; dsimp at this; omega))
      · intro i hi
        have hInP : (a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ), b + s * ((a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - a)) ∈ P.toSet :=
          (mem_scProgressionIndices_iff hJSub hhPos).mp hi
        set wxZ : ℤ := (v.1.1 : ℤ) + (σ * i) * e.1
        set wyZ : ℤ := (v.2.1 : ℤ) + (σ * i) * e.2
        have hXEq : a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ) = (wxZ : ℝ) / (n : ℝ) := by
          have hσR : (σ : ℝ) * (e.1 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          dsimp [a, wxZ]; push_cast; rw [← hσR]; ring
        have hYEq : b + s * ((a + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - a) = (wyZ : ℝ) / (n : ℝ) := by
          have hσR : (σ : ℝ) * (e.1 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          dsimp [a, b, s, wyZ]; push_cast; rw [← hσR]; field_simp [he1NeR, hnPos.ne']; ring
        rw [hYEq, hXEq] at hInP
        have hBoxPt := hBoxSub hInP
        have hwx0 : 0 ≤ wxZ := by
          exact_mod_cast ((div_nonneg_iff.mp hBoxPt.1.1).resolve_right (fun h => by linarith)).1
        have hwxLt : wxZ < (n : ℤ) := by exact_mod_cast (div_lt_one hnPos).mp hBoxPt.1.2
        have hwy0 : 0 ≤ wyZ := by
          exact_mod_cast ((div_nonneg_iff.mp hBoxPt.2.1).resolve_right (fun h => by linarith)).1
        have hwyLt : wyZ < (n : ℤ) := by exact_mod_cast (div_lt_one hnPos).mp hBoxPt.2.2
        let w : Fin n × Fin n := (⟨wxZ.toNat, by omega⟩, ⟨wyZ.toNat, by omega⟩)
        have hw1 : (w.1.1 : ℤ) = wxZ := Int.toNat_of_nonneg hwx0
        have hw2 : (w.2.1 : ℤ) = wyZ := Int.toNat_of_nonneg hwy0
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · have hw1R : (w.1.1 : ℝ) = (wxZ : ℝ) := by exact_mod_cast hw1
          have hw2R : (w.2.1 : ℝ) = (wyZ : ℝ) := by exact_mod_cast hw2
          rwa [hw1R, hw2R]
        · unfold det2; dsimp only; rw [hw1, hw2]; dsimp [wxZ, wyZ]; ring
        · have hPar := primitive_det_zero_paramSC hePrim (show det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 by
            unfold det2; dsimp only; rw [hw1, hw2]; dsimp [wxZ, wyZ]; ring)
          have hFst : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 = (σ * i) * e.1 := by
            have h1 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 = (w.1.1 : ℤ) - (v.1.1 : ℤ) :=
              congrArg Prod.fst hPar
            rw [h1, hw1]; dsimp [wxZ]; ring
          have hT : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = σ * i :=
            mul_right_cancel₀ he1NeZ hFst
          rw [hT, ← mul_assoc, hσSq, one_mul]
    dsimp only
    change |((scLinePtsDir v e (scLatticeCellPts n P.toSet)).card : ℝ) -
        ((n : ℝ) / (rInfVec e : ℝ)) * ∫ t in (0 : ℝ)..1, scInd (t ∈ J)| ≤ 3
    rw [hCardEq, hRayInd J]
    have hR := scProgression_card_sub_integral_le_three J hJM hJSub hJOrd a ((rInfVec e : ℝ) / (n : ℝ)) hhPos
    have hDivEq : (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) / ((rInfVec e : ℝ) / (n : ℝ)) =
        ((n : ℝ) / (rInfVec e : ℝ)) * ∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t := by
      field_simp [hnPos.ne', hrPos.ne']
    rwa [← hDivEq]
  · -- Vertical sector `e.1.natAbs < e.2.natAbs`:
    rw [if_neg hSec]
    have hLt : e.1.natAbs < e.2.natAbs := lt_of_not_ge hSec
    have hrEq : rInfVec e = e.2.natAbs := by unfold rInfVec; exact max_eq_right hLt.le
    have he2NeZ : e.2 ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hrEq; omega
    have he2NeR : (e.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he2NeZ
    set σ : ℤ := if 0 ≤ e.2 then 1 else -1
    have hσMul : σ * e.2 = (rInfVec e : ℤ) := by
      rw [hrEq]; dsimp [σ]; split_ifs with h0
      · rw [one_mul]; exact (Int.natAbs_of_nonneg h0).symm
      · rw [neg_mul, one_mul]; exact (Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)).symm
    have hσSq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
    set s : ℝ := (e.1 : ℝ) / (e.2 : ℝ)
    set J : Set ℝ := {t : ℝ | (a + s * (t - b), t) ∈ P.toSet}
    let L : ℝ → ℝ × ℝ := fun t => (a + s * (t - b), t)
    have hCont : Continuous L := by dsimp [L]; fun_prop
    have hJM : MeasurableSet J := P.measurableSet.preimage hCont.measurable
    have hJSub : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨(hBoxSub ht).2.1, (hBoxSub ht).2.2.le⟩
    have hJOrd : J.OrdConnected := ⟨fun t₁ ht₁ t₂ ht₂ t ⟨h1, h2⟩ => by
      by_cases hEq : t₁ = t₂
      · have : t = t₁ := le_antisymm (by linarith) (by linarith); rwa [this]
      · have hLtT : t₁ < t₂ := lt_of_le_of_ne (le_trans h1 h2) hEq
        set θ : ℝ := (t - t₁) / (t₂ - t₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hConv := P.convex ht₁ ht₂ (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        have hPtEq : (1 - θ) • (a + s * (t₁ - b), t₁) + θ • (a + s * (t₂ - b), t₂) = (a + s * (t - b), t) := by
          ext <;> dsimp [θ] <;> field_simp [(by linarith : t₂ - t₁ ≠ 0)] <;> ring
        rwa [hPtEq] at hConv⟩
    have hCardEq : (scLinePtsDir v e (scLatticeCellPts n P.toSet)).card =
        (scProgressionIndices J b ((rInfVec e : ℝ) / (n : ℝ))).card := by
      refine Finset.card_bij (fun w _ => σ * intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwP, hDet⟩
        have hMemP : ((w.1.1 : ℝ) / (n : ℝ), (w.2.1 : ℝ) / (n : ℝ)) ∈ P.toSet := (Finset.mem_filter.mp hwP).2
        have hPar := primitive_det_zero_paramSC hePrim hDet
        set i := σ * intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
        have hY : (w.2.1 : ℤ) = (v.2.1 : ℤ) + i * (rInfVec e : ℤ) := by
          have h1 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 = (w.2.1 : ℤ) - (v.2.1 : ℤ) :=
            congrArg Prod.snd hPar
          have h2 : i * (rInfVec e : ℤ) = intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 := by
            dsimp [i]; rw [← hσMul]; linear_combination (intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2) * hσSq
          omega
        have hX : (w.1.1 : ℤ) = (v.1.1 : ℤ) + i * (σ * e.1) := by
          have h1 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 = (w.1.1 : ℤ) - (v.1.1 : ℤ) :=
            congrArg Prod.fst hPar
          have h2 : i * (σ * e.1) = intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1 := by
            dsimp [i]; linear_combination (intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.1) * hσSq
          omega
        have hYR : (w.2.1 : ℝ) / (n : ℝ) = b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ) := by
          have hC : (w.2.1 : ℝ) = (v.2.1 : ℝ) + (i : ℝ) * (rInfVec e : ℝ) := by exact_mod_cast hY
          rw [hC]; dsimp [b]; ring
        have hXR : (w.1.1 : ℝ) / (n : ℝ) = a + s * ((b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - b) := by
          have hC : (w.1.1 : ℝ) = (v.1.1 : ℝ) + (i : ℝ) * ((σ : ℝ) * (e.1 : ℝ)) := by exact_mod_cast hX
          have hσR : (σ : ℝ) * (e.2 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          rw [hC]; dsimp [a, b, s]; rw [← hσR]; field_simp [he2NeR, hnPos.ne']; ring
        rw [mem_scProgressionIndices_iff hJSub hhPos]
        change (a + s * ((b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - b), b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) ∈ P.toSet
        rwa [← hXR, ← hYR]
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hEqT : intLineParamSC e ((w₁.1.1 : ℤ) - (v.1.1 : ℤ), (w₁.2.1 : ℤ) - (v.2.1 : ℤ)) =
            intLineParamSC e ((w₂.1.1 : ℤ) - (v.1.1 : ℤ), (w₂.2.1 : ℤ) - (v.2.1 : ℤ)) := by
          have hM := congrArg (σ * ·) hEq
          simp only [← mul_assoc, hσSq, one_mul] at hM; exact hM
        have hP₁ := primitive_det_zero_paramSC hePrim (Finset.mem_filter.mp hw₁).2
        have hP₂ := primitive_det_zero_paramSC hePrim (Finset.mem_filter.mp hw₂).2
        rw [hEqT] at hP₁
        have hEqP := hP₁.symm.trans hP₂
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst hEqP; dsimp at this; omega))
          (Fin.ext (by have := congrArg Prod.snd hEqP; dsimp at this; omega))
      · intro i hi
        have hInP : (a + s * ((b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - b), b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) ∈ P.toSet :=
          (mem_scProgressionIndices_iff hJSub hhPos).mp hi
        set wxZ : ℤ := (v.1.1 : ℤ) + (σ * i) * e.1
        set wyZ : ℤ := (v.2.1 : ℤ) + (σ * i) * e.2
        have hYEq : b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ) = (wyZ : ℝ) / (n : ℝ) := by
          have hσR : (σ : ℝ) * (e.2 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          dsimp [b, wyZ]; push_cast; rw [← hσR]; ring
        have hXEq : a + s * ((b + ((rInfVec e : ℝ) / (n : ℝ)) * (i : ℝ)) - b) = (wxZ : ℝ) / (n : ℝ) := by
          have hσR : (σ : ℝ) * (e.2 : ℝ) = (rInfVec e : ℝ) := by exact_mod_cast hσMul
          dsimp [a, b, s, wxZ]; push_cast; rw [← hσR]; field_simp [he2NeR, hnPos.ne']; ring
        rw [hXEq, hYEq] at hInP
        have hBoxPt := hBoxSub hInP
        have hwx0 : 0 ≤ wxZ := by
          exact_mod_cast ((div_nonneg_iff.mp hBoxPt.1.1).resolve_right (fun h => by linarith)).1
        have hwxLt : wxZ < (n : ℤ) := by exact_mod_cast (div_lt_one hnPos).mp hBoxPt.1.2
        have hwy0 : 0 ≤ wyZ := by
          exact_mod_cast ((div_nonneg_iff.mp hBoxPt.2.1).resolve_right (fun h => by linarith)).1
        have hwyLt : wyZ < (n : ℤ) := by exact_mod_cast (div_lt_one hnPos).mp hBoxPt.2.2
        let w : Fin n × Fin n := (⟨wxZ.toNat, by omega⟩, ⟨wyZ.toNat, by omega⟩)
        have hw1 : (w.1.1 : ℤ) = wxZ := Int.toNat_of_nonneg hwx0
        have hw2 : (w.2.1 : ℤ) = wyZ := Int.toNat_of_nonneg hwy0
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · have hw1R : (w.1.1 : ℝ) = (wxZ : ℝ) := by exact_mod_cast hw1
          have hw2R : (w.2.1 : ℝ) = (wyZ : ℝ) := by exact_mod_cast hw2
          rwa [hw1R, hw2R]
        · unfold det2; dsimp only; rw [hw1, hw2]; dsimp [wxZ, wyZ]; ring
        · have hPar := primitive_det_zero_paramSC hePrim (show det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 by
            unfold det2; dsimp only; rw [hw1, hw2]; dsimp [wxZ, wyZ]; ring)
          have hSnd : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 = (σ * i) * e.2 := by
            have h2 : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * e.2 = (w.2.1 : ℤ) - (v.2.1 : ℤ) :=
              congrArg Prod.snd hPar
            rw [h2, hw2]; dsimp [wyZ]; ring
          have hT : intLineParamSC e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = σ * i :=
            mul_right_cancel₀ he2NeZ hSnd
          rw [hT, ← mul_assoc, hσSq, one_mul]
    dsimp only
    change |((scLinePtsDir v e (scLatticeCellPts n P.toSet)).card : ℝ) -
        ((n : ℝ) / (rInfVec e : ℝ)) * ∫ t in (0 : ℝ)..1, scInd (t ∈ J)| ≤ 3
    rw [hCardEq, hRayInd J]
    have hR := scProgression_card_sub_integral_le_three J hJM hJSub hJOrd b ((rInfVec e : ℝ) / (n : ℝ)) hhPos
    have hDivEq : (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) / ((rInfVec e : ℝ) / (n : ℝ)) =
        ((n : ℝ) / (rInfVec e : ℝ)) * ∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t := by
      field_simp [hnPos.ne', hrPos.ne']
    rwa [← hDivEq]

lemma scLinePtsDir_card_le_four_K0 {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ}
    (v : Fin n × Fin n) {u : ℤ × ℤ} (huBox : u ∈ openBox n) (huNe : u ≠ (0, 0))
    (hElo : E_lo < (rInfVec (primVec u) : ℝ)) (P : StripPoly) :
    ((scLinePtsDir v (primVec u) (scLatticeCellPts n P.toSet)).card : ℝ) ≤ 4 * K0 n E_lo u := by
  have hB := mem_openBox_iff.mp huBox
  have hR := scLinePtsDir_card_sub_K0_chordLen_le_three hn v huBox huNe hElo P
  have hC1 := chordLen_le_one P.measurableSet ((v.1.1 : ℝ) / (n : ℝ), (v.2.1 : ℝ) / (n : ℝ)) (primVec u)
  have hK0Ge1 : 1 ≤ K0 n E_lo u := by
    unfold K0; rw [if_pos ⟨hElo, huNe, hB.1, hB.2⟩]
    have hgPos : 1 ≤ gcdVec u := gcdVec_pos_of_ne_zero huNe
    have hMul := mul_primVec_eq u
    have hEqR : rInfVec u = gcdVec u * rInfVec (primVec u) := rInfVec_eq_gcd_mul_prim u
    have hLe : rInfVec (primVec u) ≤ rInfVec u := by rw [hEqR]; exact Nat.le_mul_of_pos_left _ hgPos
    have hLt : rInfVec u < n := max_lt hB.1 hB.2
    have hrPos : (0 : ℝ) < (rInfVec (primVec u) : ℝ) := by
      have : primVec u ≠ (0, 0) := by intro h0; rw [h0] at hMul; simp at hMul; exact huNe hMul.symm
      unfold rInfVec; exact Nat.cast_pos.mpr (by by_contra h0; exact this (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega))))
    rw [one_le_div hrPos]; exact_mod_cast (by omega : rInfVec (primVec u) ≤ n)
  have h1 := (abs_le.mp hR).2
  have h2 := mul_le_mul_of_nonneg_left hC1 (K0_nonneg n E_lo u)
  linarith

/-- Static geometric predicate for an `r`-triple `StripPoly` Band-3 simple-path realization with fixed endpoints `x, z`. -/
def IsStripPolyGeoPath {n r : ℕ} (R0 : ℕ) (E_lo : ℝ)
    (P_v : Fin (r - 1) → StripPoly) (P_m : Fin r → StripPoly)
    (x z : Fin n × Fin n) (f : Fin (2 * r + 1) → Fin n × Fin n) : Prop :=
  Function.Injective f ∧
  f ⟨0, by omega⟩ = x ∧
  f ⟨2 * r, by omega⟩ = z ∧
  (∀ j : Fin (r - 1),
    (((f ⟨2 * (j.1 + 1), by omega⟩).1.1 : ℝ) / (n : ℝ),
     ((f ⟨2 * (j.1 + 1), by omega⟩).2.1 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet) ∧
  (∀ j : Fin r,
    (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℝ) / (n : ℝ),
     ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℝ) / (n : ℝ)) ∈ (P_m j).toSet) ∧
  (∀ i j : Fin (2 * r + 1), i ≠ j →
    ¬ ((i.1 = 0 ∨ i.1 = 2 * r) ∧ (j.1 = 0 ∨ j.1 = 2 * r)) →
    R0 < rInfVec (primVec (((f j).1.1 : ℤ) - ((f i).1.1 : ℤ), ((f j).2.1 : ℤ) - ((f i).2.1 : ℤ)))) ∧
  (∀ j : Fin r,
    Collinear (((f ⟨2 * j.1, by omega⟩).1.1 : ℤ), ((f ⟨2 * j.1, by omega⟩).2.1 : ℤ))
              (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ), ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ))
              (((f ⟨2 * j.1 + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * j.1 + 2, by omega⟩).2.1 : ℤ)) ∧
    E_lo < (rInfVec (primVec (((f ⟨2 * j.1 + 2, by omega⟩).1.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).1.1 : ℤ),
                              ((f ⟨2 * j.1 + 2, by omega⟩).2.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).2.1 : ℤ))) : ℝ)) ∧
  (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
    ¬ Collinear (((f ⟨2 * j₁.1, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₁.1, by omega⟩).2.1 : ℤ))
                (((f ⟨2 * j₁.1 + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₁.1 + 2, by omega⟩).2.1 : ℤ))
                (((f ⟨2 * j₂.1, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₂.1, by omega⟩).2.1 : ℤ)) ∨
    ¬ Collinear (((f ⟨2 * j₁.1, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₁.1, by omega⟩).2.1 : ℤ))
                (((f ⟨2 * j₁.1 + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₁.1 + 2, by omega⟩).2.1 : ℤ))
                (((f ⟨2 * j₂.1 + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * j₂.1 + 2, by omega⟩).2.1 : ℤ)))

/-- Exact count of `r`-triple `StripPoly` Band-3 simple-path realizations between `x` and `z`. -/
noncomputable def stripPolyPathCount {n r : ℕ} (R0 : ℕ) (E_lo : ℝ)
    (P_v : Fin (r - 1) → StripPoly) (P_m : Fin r → StripPoly)
    (x z : Fin n × Fin n) : ℝ :=
  ((Finset.univ.filter (IsStripPolyGeoPath R0 E_lo P_v P_m x z)).card : ℝ)

/-- **LEMMA 3.8(i) CONCRETE `StripPoly` `O(1)` UPPER BOUND (`stripPolyPathCount_O1_upper_bound`)**:
    For EVERY `r ≥ 8`, EVERY `η₁ ∈ (0, 1/7)`, and ANY `StripPoly` templates `P_v, P_m`,
    `stripPolyPathCount R0 (n^{η₁}) P_v P_m x z ≤ C_r * (n² (1 + ln n))^r / n²` uniformly over ALL `x, z`! -/
theorem stripPolyPathCount_O1_upper_bound {r : ℕ} (hr : 8 ≤ r) {η₁ : ℝ} (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7) :
    ∃ (C_r : ℝ) (N₀ : ℕ), 0 < C_r ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (R0 : ℕ)
      (P_v : Fin (r - 1) → StripPoly) (P_m : Fin r → StripPoly) (x z : Fin n × Fin n),
      stripPolyPathCount R0 ((n : ℝ) ^ η₁) P_v P_m x z ≤
        C_r * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r / ((n : ℝ) ^ 2) := by
  obtain ⟨C_k, N₀, hCk, hN0, hAny⟩ := iterConv_K0_any_len_le hr hη0 hη7
  refine ⟨(4 : ℝ) ^ r * C_k, N₀, by positivity, hN0, fun n hnGe R0 P_v P_m x z => ?_⟩
  have hn1 : 1 ≤ n := by omega
  set E_lo : ℝ := (n : ℝ) ^ η₁
  set w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  set U_valid := (Fintype.piFinset (fun _ : Fin r => openBox n)).filter fun u =>
    (∀ m : Fin (r / 2), det2 (u ⟨2 * m.1, by omega⟩) (u ⟨2 * m.1 + 1, by omega⟩) ≠ 0) ∧
    (∑ i : Fin r, (u i).1) = w.1 ∧ (∑ i : Fin r, (u i).2) = w.2 ∧
    (∀ j : Fin r, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0))
  -- Map each `f` to its spine step vector `stepOf f : Fin r → ℤ × ℤ`:
  let stepOf : (Fin (2 * r + 1) → Fin n × Fin n) → (Fin r → ℤ × ℤ) := fun f j =>
    (((f ⟨2 * j.1 + 2, by omega⟩).1.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).1.1 : ℤ),
     ((f ⟨2 * j.1 + 2, by omega⟩).2.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).2.1 : ℤ))
  set G := Finset.univ.filter (IsStripPolyGeoPath R0 E_lo P_v P_m x z)
  have hMapMem : ∀ f ∈ G, stepOf f ∈ U_valid := fun f hf => by
    rcases (Finset.mem_filter.mp hf).2 with ⟨hInj, h0, hEnd, _, _, _, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_openBox_iff.mpr ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (f ⟨2 * j.1 + 2, by omega⟩).1.isLt; have h2 := (f ⟨2 * j.1, by omega⟩).1.isLt
      have h3 := (f ⟨2 * j.1 + 2, by omega⟩).2.isLt; have h4 := (f ⟨2 * j.1, by omega⟩).2.isLt
      dsimp [stepOf]; omega
    · intro m
      have hNe : (⟨2 * m.1, by omega⟩ : Fin r) ≠ ⟨2 * m.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hD := hDist ⟨2 * m.1, by omega⟩ ⟨2 * m.1 + 1, by omega⟩ hNe
      have hSelf : Collinear (((f ⟨2 * (2 * m.1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1), by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1) + 2, by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1 + 1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1 + 1), by omega⟩).2.1 : ℤ)) := by
        rw [collinear_iff_det2_eq_zero]
        have hEqFin : (⟨2 * (2 * m.1) + 2, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * (2 * m.1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hEqFin]; unfold det2; ring
      have hNotCol : ¬ Collinear (((f ⟨2 * (2 * m.1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1), by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1) + 2, by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1 + 1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1 + 1) + 2, by omega⟩).2.1 : ℤ)) :=
        hD.resolve_left (not_not.mpr hSelf)
      intro hDet0; apply hNotCol; rw [collinear_iff_det2_eq_zero]
      have hEqMid : (⟨2 * (2 * m.1) + 2, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * (2 * m.1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      dsimp [stepOf] at hDet0; unfold det2 at hDet0 ⊢; dsimp only at hDet0 ⊢
      rw [hEqMid] at hDet0 ⊢; linarith
    · -- Telescoping x-sum = `w.1`:
      have hTele : ∀ k : ℕ, (hk : k ≤ r) →
          ∑ i : Fin k, (((f ⟨2 * i.1 + 2, by omega⟩).1.1 : ℤ) - ((f ⟨2 * i.1, by omega⟩).1.1 : ℤ)) =
          ((f ⟨2 * k, by omega⟩).1.1 : ℤ) - ((f ⟨0, by omega⟩).1.1 : ℤ) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc, Fin.val_last]; rw [ih (by omega)]; ring
      rw [hTele r le_rfl, h0, hEnd]
    · -- Telescoping y-sum = `w.2`:
      have hTele : ∀ k : ℕ, (hk : k ≤ r) →
          ∑ i : Fin k, (((f ⟨2 * i.1 + 2, by omega⟩).2.1 : ℤ) - ((f ⟨2 * i.1, by omega⟩).2.1 : ℤ)) =
          ((f ⟨2 * k, by omega⟩).2.1 : ℤ) - ((f ⟨0, by omega⟩).2.1 : ℤ) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc, Fin.val_last]; rw [ih (by omega)]; ring
      rw [hTele r le_rfl, h0, hEnd]
    · intro j
      refine ⟨(hTrip j).2, fun hEq0 => ?_⟩
      have h1 := congrArg Prod.fst hEq0; have h2 := congrArg Prod.snd hEq0
      dsimp [stepOf] at h1 h2
      have hPtEq : f ⟨2 * j.1 + 2, by omega⟩ = f ⟨2 * j.1, by omega⟩ :=
        Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have := congrArg Fin.val (hInj hPtEq); dsimp at this; omega
  -- Bound each fiber `#{f ∈ G | stepOf f = u} ≤ (4 : ℝ)^r * ∏ j, K0 n E_lo (u j)`:
  have hFiberLe : ∀ u ∈ U_valid,
      (((G.filter fun f => stepOf f = u).card : ℝ)) ≤ (4 : ℝ) ^ r * ∏ j : Fin r, K0 n E_lo (u j) := fun u hu => by
    by_cases hEmp : (G.filter fun f => stepOf f = u).Nonempty
    · rcases hEmp with ⟨f₀, hf₀⟩
      have hf₀Eq : stepOf f₀ = u := (Finset.mem_filter.mp hf₀).2
      -- All `f` in the fiber share the EXACT SAME spine vertices `f ⟨2 * j, _⟩ = f₀ ⟨2 * j, _⟩`!
      have hSpineEq : ∀ f ∈ G.filter (fun f => stepOf f = u), ∀ j : Fin (r + 1),
          f ⟨2 * j.1, by omega⟩ = f₀ ⟨2 * j.1, by omega⟩ := fun f hf j => by
        have hF0 : f ⟨0, by omega⟩ = f₀ ⟨0, by omega⟩ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.symm
        have hStepEq : stepOf f = stepOf f₀ := (Finset.mem_filter.mp hf).2.trans hf₀Eq.symm
        rcases j with ⟨k, hk⟩
        induction k with
        | zero => exact hF0
        | succ k ih =>
          have hPrev := ih (by omega)
          have hSk := congrFun hStepEq ⟨k, by omega⟩
          have h1 := congrArg Prod.fst hSk; have h2 := congrArg Prod.snd hSk
          dsimp [stepOf] at h1 h2
          have hp1 : (f ⟨2 * k, by omega⟩).1.1 = (f₀ ⟨2 * k, by omega⟩).1.1 := congrArg (fun p => p.1.1) hPrev
          have hp2 : (f ⟨2 * k, by omega⟩).2.1 = (f₀ ⟨2 * k, by omega⟩).2.1 := congrArg (fun p => p.2.1) hPrev
          have hIdxEq : (⟨2 * (⟨k + 1, hk⟩ : Fin (r + 1)).1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * k + 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hIdxEq]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      -- Thus `f ↦ (fun j : Fin r => f ⟨2 * j + 1, _⟩)` injects the fiber into `∏ j, scLinePtsDir (f₀ ⟨2*j, _⟩) (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)`!
      let midBox := Fintype.piFinset fun j : Fin r =>
        scLinePtsDir (f₀ ⟨2 * j.1, by omega⟩) (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)
      have hCardInj : (G.filter fun f => stepOf f = u).card ≤ midBox.card := by
        refine Finset.card_le_card_of_injOn (fun f j => f ⟨2 * j.1 + 1, by omega⟩) ?_ ?_
        · intro f hf
          rw [Finset.mem_coe] at hf ⊢; dsimp only [midBox]
          rw [Fintype.mem_piFinset]; intro j
          have hGeo := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hS0 := hSpineEq f hf ⟨j.1, by omega⟩
          have hMidMem := hGeo.2.2.2.2.1 j
          have hCol := (hGeo.2.2.2.2.2.2.1 j).1
          have hDetU : det2 (u j) (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).1.1 : ℤ),
              ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).2.1 : ℤ)) = 0 := by
            have hSF := congrFun (Finset.mem_filter.mp hf).2 j
            rw [← hSF, ← hS0]; dsimp [stepOf]
            have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
            unfold det2 at hC ⊢; dsimp only at hC ⊢; linarith
          have hDetPrim : det2 (primVec (u j)) (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).1.1 : ℤ),
              ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).2.1 : ℤ)) = 0 := by
            have huNe := ((Finset.mem_filter.mp hu).2.2.2.2 j).2
            have hgNe : (gcdVec (u j) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero huNe).ne'
            have hMul := mul_primVec_eq (u j)
            have hEqD : (gcdVec (u j) : ℤ) * det2 (primVec (u j)) (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).1.1 : ℤ),
                ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).2.1 : ℤ)) = 0 := by
              have h1 := congrArg Prod.fst hMul; have h2 := congrArg Prod.snd hMul; dsimp at h1 h2
              unfold det2 at hDetU ⊢; dsimp only at hDetU ⊢; linear_combination hDetU + (((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).2.1 : ℤ)) * h1 -
                (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((f₀ ⟨2 * j.1, by omega⟩).1.1 : ℤ)) * h2
            exact (mul_eq_zero.mp hEqD).resolve_left hgNe
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMidMem⟩, hDetPrim⟩
        · intro f₁ hf₁ f₂ hf₂ hMidEq
          funext i
          rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
          · have hIdx : i = ⟨2 * k, by omega⟩ := Fin.ext hk
            rw [hIdx, hSpineEq f₁ hf₁ ⟨k, by omega⟩, hSpineEq f₂ hf₂ ⟨k, by omega⟩]
          · have hIdx : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
            rw [hIdx]; exact congrFun hMidEq ⟨k, by omega⟩
      have hCardProd : (midBox.card : ℝ) = ∏ j : Fin r, ((scLinePtsDir (f₀ ⟨2 * j.1, by omega⟩) (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)).card : ℝ) := by
        dsimp [midBox]; rw [Fintype.card_piFinset, Nat.cast_prod]
      have hCast : ((G.filter fun f => stepOf f = u).card : ℝ) ≤ (midBox.card : ℝ) := Nat.cast_le.mpr hCardInj
      calc ((G.filter fun f => stepOf f = u).card : ℝ)
          ≤ ∏ j : Fin r, ((scLinePtsDir (f₀ ⟨2 * j.1, by omega⟩) (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)).card : ℝ) := by
            rwa [← hCardProd]
        _ ≤ ∏ j : Fin r, (4 * K0 n E_lo (u j)) := by
            gcongr with j _
            have huBox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 j
            have huCond := (Finset.mem_filter.mp hu).2.2.2.2 j
            exact scLinePtsDir_card_le_four_K0 hn1 (f₀ ⟨2 * j.1, by omega⟩) huBox huCond.2 huCond.1 (P_m j)
        _ = (4 : ℝ) ^ r * ∏ j : Fin r, K0 n E_lo (u j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
  -- Sum fibers over `u ∈ U_valid` and apply `iterConv_K0_any_len_le`!
  have hPartCard : (G.card : ℝ) = ∑ u ∈ U_valid, ((G.filter fun f => stepOf f = u).card : ℝ) := by
    have hNat : G.card = ∑ u ∈ U_valid, (G.filter fun f => stepOf f = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hf => ⟨stepOf f, hMapMem f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
      · intro u₁ _ u₂ _ hNe; change Disjoint _ _; rw [Finset.disjoint_left]
        intro f h1 h2; exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hNat
  unfold stripPolyPathCount
  calc (G.card : ℝ) = ∑ u ∈ U_valid, ((G.filter fun f => stepOf f = u).card : ℝ) := hPartCard
    _ ≤ ∑ u ∈ U_valid, (4 : ℝ) ^ r * ∏ j : Fin r, K0 n E_lo (u j) := Finset.sum_le_sum hFiberLe
    _ = (4 : ℝ) ^ r * ∑ u ∈ U_valid, ∏ j : Fin r, K0 n E_lo (u j) := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ r * ∑ u ∈ Fintype.piFinset (fun _ : Fin r => openBox n),
          (if (∀ m : Fin (r / 2), det2 (u ⟨2 * m.1, by omega⟩) (u ⟨2 * m.1 + 1, by omega⟩) ≠ 0) ∧
              (∑ i : Fin r, (u i).1) = w.1 ∧ (∑ i : Fin r, (u i).2) = w.2 then
            ∏ i : Fin r, K0 n E_lo (u i) else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
          rcases Finset.mem_filter.mp hu with ⟨huPi, hDet, h1, h2, _⟩
          exact Finset.mem_filter.mpr ⟨huPi, hDet, h1, h2⟩
    _ ≤ (4 : ℝ) ^ r * (C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r / ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hAny n hnGe w) (by positivity)
    _ = (4 : ℝ) ^ r * C_k * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r / ((n : ℝ) ^ 2) := by ring

/-! ### 3D. Master 18-Step Block-Peeling Bounds (C1–C4) for Exclusions & Smoothing -/

/-- Valid 18-step non-collinear block space `U18 n w`: `u : Fin 18 → openBox n` with
    `det2 (u (2m)) (u (2m+1)) ≠ 0` for all `m : Fin 9` and `∑ u_i = w`. -/
noncomputable def U18 (n : ℕ) (w : ℤ × ℤ) : Finset (Fin 18 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 18 => openBox n)).filter fun u =>
    (∀ m : Fin 9, det2 (u ⟨2 * m.1, by omega⟩) (u ⟨2 * m.1 + 1, by omega⟩) ≠ 0) ∧
    (∑ i : Fin 18, (u i).1) = w.1 ∧ (∑ i : Fin 18, (u i).2) = w.2

/-- Exact block-subset summation identity on `Fin 18`:
    for ANY `S : Finset (Fin 9)` and ANY target displacement `w : ℤ × ℤ`, summing `∏ K0` over the
    steps belonging to blocks `m ∈ S` (with `det2 ≠ 0` on each block in `S` and total sum `w`)
    equals `realConvK0 n E_lo S.card w`! -/
lemma sum_fin18_subset_blocks_eq_realConvK0 (n : ℕ) (E_lo : ℝ) (S : Finset (Fin 9)) (w : ℤ × ℤ) :
    let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    ∑ u ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∈ I_S} => openBox n),
      (if (∀ m : Fin 9, (hm : m ∈ S) →
            det2 (u ⟨⟨2 * m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hm⟩⟩)
                 (u ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                   have hD : (2 * m.1 + 1) / 2 = m.1 := by omega
                   simpa [hD] using hm⟩⟩) ≠ 0) ∧
          (∑ j : {j : Fin 18 // j ∈ I_S}, (u j).1) = w.1 ∧
          (∑ j : {j : Fin 18 // j ∈ I_S}, (u j).2) = w.2 then
        ∏ j : {j : Fin 18 // j ∈ I_S}, K0 n E_lo (u j) else 0) =
    realConvK0 n E_lo S.card w := by
  intro I_S
  rw [← sum_fin_noncol_pairs_eq_realConvK0 n E_lo S.card w]
  let eS : Fin S.card ≃ {m : Fin 9 // m ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hMem2 : ∀ m : Fin 9, m ∈ S → (⟨2 * m.1, by omega⟩ : Fin 18) ∈ I_S := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hD : (2 * m.1) / 2 = m.1 := by omega
      have hEq : (⟨(2 * m.1) / 2, by omega⟩ : Fin 9) = m := Fin.ext hD
      rwa [hEq]⟩
  have hMem21 : ∀ m : Fin 9, m ∈ S → (⟨2 * m.1 + 1, by omega⟩ : Fin 18) ∈ I_S := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hD : (2 * m.1 + 1) / 2 = m.1 := by omega
      have hEq : (⟨(2 * m.1 + 1) / 2, by omega⟩ : Fin 9) = m := Fin.ext hD
      rwa [hEq]⟩
  let ePairs : ({j : Fin 18 // j ∈ I_S} → ℤ × ℤ) ≃ (Fin S.card → (ℤ × ℤ) × (ℤ × ℤ)) :=
    { toFun := fun u i =>
        let m := eS i
        (u ⟨⟨2 * m.1.1, by omega⟩, hMem2 m.1 m.2⟩, u ⟨⟨2 * m.1.1 + 1, by omega⟩, hMem21 m.1 m.2⟩)
      invFun := fun p j =>
        let m : {m : Fin 9 // m ∈ S} := ⟨⟨j.1.1 / 2, by omega⟩, (Finset.mem_filter.mp j.2).2⟩
        if j.1.1 % 2 = 0 then (p (eS.symm m)).1 else (p (eS.symm m)).2
      left_inv := fun u => by
        funext j; dsimp only
        set m : {m : Fin 9 // m ∈ S} := ⟨⟨j.1.1 / 2, by omega⟩, (Finset.mem_filter.mp j.2).2⟩
        have hVal : (eS (eS.symm m)).1.1 = m.1.1 := congrArg (fun x => x.1.1) (eS.apply_symm_apply m)
        split_ifs with hE
        · congr 1; exact Subtype.ext (Fin.ext (by dsimp only [m] at hVal ⊢; omega))
        · congr 1; exact Subtype.ext (Fin.ext (by dsimp only [m] at hVal ⊢; omega))
      right_inv := fun p => by
        funext i; dsimp only
        have hEq1 : (⟨⟨(2 * (eS i).1.1) / 2, by omega⟩, (Finset.mem_filter.mp (hMem2 (eS i).1 (eS i).2)).2⟩ : {m : Fin 9 // m ∈ S}) = eS i :=
          Subtype.ext (Fin.ext (by dsimp only; omega))
        have hEq2 : (⟨⟨(2 * (eS i).1.1 + 1) / 2, by omega⟩, (Finset.mem_filter.mp (hMem21 (eS i).1 (eS i).2)).2⟩ : {m : Fin 9 // m ∈ S}) = eS i :=
          Subtype.ext (Fin.ext (by dsimp only; omega))
        ext <;> simp [hEq1, hEq2, (by omega : (2 * (eS i).1.1) % 2 = 0), (by omega : (2 * (eS i).1.1 + 1) % 2 ≠ 0)] }
  -- Helper partitioning `{j : Fin 18 // j ∈ I_S}` into pairs `{2m, 2m+1}` via `eS`:
  let eIdx : {j : Fin 18 // j ∈ I_S} ≃ Fin S.card × Bool :=
    { toFun := fun j =>
        let m : {m : Fin 9 // m ∈ S} := ⟨⟨j.1.1 / 2, by omega⟩, (Finset.mem_filter.mp j.2).2⟩
        (eS.symm m, decide (j.1.1 % 2 = 1))
      invFun := fun ib =>
        let m := eS ib.1
        if ib.2 = false then ⟨⟨2 * m.1.1, by omega⟩, hMem2 m.1 m.2⟩
        else ⟨⟨2 * m.1.1 + 1, by omega⟩, hMem21 m.1 m.2⟩
      left_inv := fun j => by
        dsimp only
        set m : {m : Fin 9 // m ∈ S} := ⟨⟨j.1.1 / 2, by omega⟩, (Finset.mem_filter.mp j.2).2⟩
        have hVal : (eS (eS.symm m)).1.1 = m.1.1 := congrArg (fun x => x.1.1) (eS.apply_symm_apply m)
        by_cases hE : j.1.1 % 2 = 1
        · simp only [hE, decide_true, Bool.true_eq_false, ↓reduceIte]
          exact Subtype.ext (Fin.ext (by dsimp only [m] at hVal ⊢; omega))
        · simp only [hE, decide_false, ↓reduceIte]
          exact Subtype.ext (Fin.ext (by dsimp only [m] at hVal ⊢; omega))
      right_inv := fun ⟨i, b⟩ => by
        cases b <;> dsimp only
        · have hEq1 : (⟨⟨(2 * (eS i).1.1) / 2, by omega⟩, (Finset.mem_filter.mp (hMem2 (eS i).1 (eS i).2)).2⟩ : {m : Fin 9 // m ∈ S}) = eS i :=
            Subtype.ext (Fin.ext (by dsimp only; omega))
          have hMod : (2 * (eS i).1.1) % 2 ≠ 1 := by omega
          simp [hEq1, hMod]
        · have hEq2 : (⟨⟨(2 * (eS i).1.1 + 1) / 2, by omega⟩, (Finset.mem_filter.mp (hMem21 (eS i).1 (eS i).2)).2⟩ : {m : Fin 9 // m ∈ S}) = eS i :=
            Subtype.ext (Fin.ext (by dsimp only; omega))
          have hMod : (2 * (eS i).1.1 + 1) % 2 = 1 := by omega
          simp [hEq2, hMod] }
  refine Finset.sum_bij (fun u _ => ePairs u) ?_ (fun _ _ _ _ h => ePairs.injective h) ?_ ?_
  · intro u hu; rw [Fintype.mem_piFinset] at hu ⊢
    intro i; exact Finset.mem_product.mpr ⟨hu _, hu _⟩
  · intro p hp; rw [Fintype.mem_piFinset] at hp
    refine ⟨ePairs.symm p, Fintype.mem_piFinset.mpr fun j => ?_, ePairs.apply_symm_apply p⟩
    dsimp [ePairs]; split_ifs
    · exact (Finset.mem_product.mp (hp _)).1
    · exact (Finset.mem_product.mp (hp _)).2
  · intro u _
    have hSumEq : ∀ f : {j : Fin 18 // j ∈ I_S} → ℤ,
        ∑ j : {j : Fin 18 // j ∈ I_S}, f j =
        ∑ i : Fin S.card, (f ⟨⟨2 * (eS i).1.1, by omega⟩, hMem2 (eS i).1 (eS i).2⟩ +
                           f ⟨⟨2 * (eS i).1.1 + 1, by omega⟩, hMem21 (eS i).1 (eS i).2⟩) := fun f => by
      rw [← Equiv.sum_comp eIdx.symm f, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]; rfl
    have hProdEq : ∀ f : {j : Fin 18 // j ∈ I_S} → ℝ,
        ∏ j : {j : Fin 18 // j ∈ I_S}, f j =
        ∏ i : Fin S.card, (f ⟨⟨2 * (eS i).1.1, by omega⟩, hMem2 (eS i).1 (eS i).2⟩ *
                           f ⟨⟨2 * (eS i).1.1 + 1, by omega⟩, hMem21 (eS i).1 (eS i).2⟩) := fun f => by
      rw [← Equiv.prod_comp eIdx.symm f, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => by rw [Fintype.prod_bool, mul_comm]; rfl
    have hDetIff : (∀ m : Fin 9, (hm : m ∈ S) →
          det2 (u ⟨⟨2 * m.1, by omega⟩, hMem2 m hm⟩) (u ⟨⟨2 * m.1 + 1, by omega⟩, hMem21 m hm⟩) ≠ 0) ↔
        (∀ i : Fin S.card, det2 (ePairs u i).1 (ePairs u i).2 ≠ 0) := by
      constructor
      · intro h i; exact h (eS i).1 (eS i).2
      · intro h m hm
        have hI := h (eS.symm ⟨m, hm⟩)
        dsimp [ePairs] at hI
        have hVal : (eS (eS.symm ⟨m, hm⟩)).1.1 = m.1 := congrArg (fun x => x.1.1) (eS.apply_symm_apply ⟨m, hm⟩)
        have hE1 : (⟨⟨2 * (eS (eS.symm ⟨m, hm⟩)).1.1, by omega⟩, hMem2 (eS (eS.symm ⟨m, hm⟩)).1 (eS (eS.symm ⟨m, hm⟩)).2⟩ : {j : Fin 18 // j ∈ I_S}) =
            ⟨⟨2 * m.1, by omega⟩, hMem2 m hm⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
        have hE2 : (⟨⟨2 * (eS (eS.symm ⟨m, hm⟩)).1.1 + 1, by omega⟩, hMem21 (eS (eS.symm ⟨m, hm⟩)).1 (eS (eS.symm ⟨m, hm⟩)).2⟩ : {j : Fin 18 // j ∈ I_S}) =
            ⟨⟨2 * m.1 + 1, by omega⟩, hMem21 m hm⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
        rwa [hE1, hE2] at hI
    rw [hSumEq (fun j => (u j).1), hSumEq (fun j => (u j).2), hProdEq (fun j => K0 n E_lo (u j))]
    dsimp [ePairs]
    by_cases hC : (∀ i : Fin S.card,
        det2 (u ⟨⟨2 * (eS i).1.1, by omega⟩, hMem2 (eS i).1 (eS i).2⟩)
             (u ⟨⟨2 * (eS i).1.1 + 1, by omega⟩, hMem21 (eS i).1 (eS i).2⟩) ≠ 0) ∧
        (∑ i : Fin S.card, ((u ⟨⟨2 * (eS i).1.1, by omega⟩, hMem2 (eS i).1 (eS i).2⟩).1 +
                            (u ⟨⟨2 * (eS i).1.1 + 1, by omega⟩, hMem21 (eS i).1 (eS i).2⟩).1)) = w.1 ∧
        (∑ i : Fin S.card, ((u ⟨⟨2 * (eS i).1.1, by omega⟩, hMem2 (eS i).1 (eS i).2⟩).2 +
                            (u ⟨⟨2 * (eS i).1.1 + 1, by omega⟩, hMem21 (eS i).1 (eS i).2⟩).2)) = w.2
    · rw [if_pos ⟨hDetIff.mpr hC.1, hC.2⟩, if_pos hC]
    · rw [if_neg (fun h => hC ⟨hDetIff.mp h.1, h.2⟩), if_neg hC]

/-- Splitting a sum over `Fin 18 → openBox n` along ANY subset `I : Finset (Fin 18)` into
    `u_out : {j // j ∉ I} → openBox n` and `u_in : {j // j ∈ I} → openBox n`. -/
private lemma sum_pi18_split (n : ℕ) (I : Finset (Fin 18)) (F : (Fin 18 → ℤ × ℤ) → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin 18 => openBox n), F u =
    ∑ u_out ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I} => openBox n),
      ∑ u_in ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∈ I} => openBox n),
        F (fun j => if hj : j ∈ I then u_in ⟨j, hj⟩ else u_out ⟨j, hj⟩) := by
  let e : (Fin 18 → ℤ × ℤ) ≃ ({j : Fin 18 // j ∉ I} → ℤ × ℤ) × ({j : Fin 18 // j ∈ I} → ℤ × ℤ) :=
    { toFun := fun u => (fun j => u j.1, fun j => u j.1)
      invFun := fun p j => if hj : j ∈ I then p.2 ⟨j, hj⟩ else p.1 ⟨j, hj⟩
      left_inv := fun u => by funext j; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨j, hj⟩ => dif_neg hj) (funext fun ⟨j, hj⟩ => dif_pos hj) }
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro u hu; rw [Fintype.mem_piFinset] at hu
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hu j.1, Fintype.mem_piFinset.mpr fun j => hu j.1⟩
  · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Fintype.mem_piFinset] at h1 h2
    refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun j => ?_, e.apply_symm_apply p⟩
    dsimp [e]; split_ifs with hj; exact h2 ⟨j, hj⟩; exact h1 ⟨j, hj⟩
  · intro u _; congr 1; exact (e.left_inv u).symm

/-- **Master Block-Peeling Upper Bound on `U18 n w`**:
    For ANY subset of blocks `S ⊆ univ` (`Fin 9`), ANY nonnegative function `H` depending ONLY on the
    outside steps `j ∉ I_S`, and ANY uniform bound `B_S` on `realConvK0 n E_lo S.card`,
    `∑ u ∈ U18 n w, H u * ∏_{j ∈ I_S} K0 (u j) ≤ B_S * ∑ u_out, H u_out`! -/
lemma sum_U18_peel_blocks_le (n : ℕ) (E_lo : ℝ) (w : ℤ × ℤ) (S : Finset (Fin 9))
    {B_S : ℝ} (hBS : ∀ z : ℤ × ℤ, realConvK0 n E_lo S.card z ≤ B_S)
    (H : ({j : Fin 18 // j ∉ (Finset.univ.filter fun j : Fin 18 => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S)} → ℤ × ℤ) → ℝ)
    (hH0 : ∀ u_out, 0 ≤ H u_out) :
    let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    ∑ u ∈ U18 n w, H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) ≤
      B_S * ∑ u_out ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H u_out := by
  intro I_S
  unfold U18
  rw [Finset.sum_filter, sum_pi18_split n I_S, Finset.mul_sum]
  refine Finset.sum_le_sum fun u_out _ => ?_
  set w_rem : ℤ × ℤ := (w.1 - ∑ j : {j : Fin 18 // j ∉ I_S}, (u_out j).1,
                        w.2 - ∑ j : {j : Fin 18 // j ∉ I_S}, (u_out j).2)
  have hEach : ∀ u_in : {j : Fin 18 // j ∈ I_S} → ℤ × ℤ,
      let u : Fin 18 → ℤ × ℤ := fun j => if hj : j ∈ I_S then u_in ⟨j, hj⟩ else u_out ⟨j, hj⟩
      (if (∀ m : Fin 9, det2 (u ⟨2 * m.1, by omega⟩) (u ⟨2 * m.1 + 1, by omega⟩) ≠ 0) ∧
          (∑ i : Fin 18, (u i).1) = w.1 ∧ (∑ i : Fin 18, (u i).2) = w.2 then
        H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) else 0) ≤
      H u_out *
        (if (∀ m : Fin 9, (hm : m ∈ S) →
              det2 (u_in ⟨⟨2 * m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hm⟩⟩)
                   (u_in ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                     have hD : (2 * m.1 + 1) / 2 = m.1 := by omega
                     simpa [hD] using hm⟩⟩) ≠ 0) ∧
            (∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).1) = w_rem.1 ∧
            (∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).2) = w_rem.2 then
          ∏ j : {j : Fin 18 // j ∈ I_S}, K0 n E_lo (u_in j) else 0) := fun u_in => by
    intro u
    have hUOut : (fun j : {j : Fin 18 // j ∉ I_S} => u j.1) = u_out := funext fun ⟨j, hj⟩ => dif_neg hj
    have hProdIn : ∏ j ∈ I_S, K0 n E_lo (u j) = ∏ j : {j : Fin 18 // j ∈ I_S}, K0 n E_lo (u_in j) :=
      Finset.prod_bij (fun j hj => ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨j, hj⟩ _ => ⟨j, hj, rfl⟩)
        (fun j hj => by simp only [u, hj, ↓reduceDIte])
    have hSumSplit : ∀ g : Fin 18 → ℤ,
        ∑ i : Fin 18, g i = (∑ j ∈ I_S, g j) + (∑ j : {j : Fin 18 // j ∉ I_S}, g j.1) := fun g => by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 18)) (· ∈ I_S)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) (fun _ _ => rfl)
    split_ifs with hL hR
    · rw [hUOut, hProdIn]
    · exfalso; apply hR; refine ⟨?_, ?_, ?_⟩
      · intro m hm
        have hD := hL.1 m
        have hM1 : (⟨2 * m.1, by omega⟩ : Fin 18) ∈ I_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hDiv1 : (2 * m.1) / 2 = m.1 := by omega
          have hEq : (⟨(2 * m.1) / 2, by omega⟩ : Fin 9) = m := Fin.ext hDiv1
          rwa [hEq]⟩
        have hM2 : (⟨2 * m.1 + 1, by omega⟩ : Fin 18) ∈ I_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hDiv2 : (2 * m.1 + 1) / 2 = m.1 := by omega
          have hEq : (⟨(2 * m.1 + 1) / 2, by omega⟩ : Fin 9) = m := Fin.ext hDiv2
          rwa [hEq]⟩
        simp only [u, hM1, hM2, ↓reduceDIte] at hD; exact hD
      · have hS1 := hSumSplit (fun i => (u i).1); rw [hL.2.1] at hS1
        have hGoal1 : ∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).1 = ∑ j ∈ I_S, (u j).1 :=
          Finset.sum_bij (fun j _ => j.1) (fun j _ => j.2) (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
            (fun ⟨j, hj⟩ _ => by simp only [u, hj, ↓reduceDIte])
        have hOut1 : ∑ j : {j : Fin 18 // j ∉ I_S}, (u j.1).1 = ∑ j : {j : Fin 18 // j ∉ I_S}, (u_out j).1 :=
          Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp only [u, hj, ↓reduceDIte]
        rw [hGoal1]; rw [hOut1] at hS1; dsimp [w_rem]; omega
      · have hS2 := hSumSplit (fun i => (u i).2); rw [hL.2.2] at hS2
        have hGoal2 : ∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).2 = ∑ j ∈ I_S, (u j).2 :=
          Finset.sum_bij (fun j _ => j.1) (fun j _ => j.2) (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
            (fun ⟨j, hj⟩ _ => by simp only [u, hj, ↓reduceDIte])
        have hOut2 : ∑ j : {j : Fin 18 // j ∉ I_S}, (u j.1).2 = ∑ j : {j : Fin 18 // j ∉ I_S}, (u_out j).2 :=
          Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp only [u, hj, ↓reduceDIte]
        rw [hGoal2]; rw [hOut2] at hS2; dsimp [w_rem]; omega
    · exact mul_nonneg (hH0 u_out) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    · rw [mul_zero]
  calc _ ≤ ∑ u_in ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∈ I_S} => openBox n),
            H u_out * (if (∀ m : Fin 9, (hm : m ∈ S) →
              det2 (u_in ⟨⟨2 * m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hm⟩⟩)
                   (u_in ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                     have hD : (2 * m.1 + 1) / 2 = m.1 := by omega
                     simpa [hD] using hm⟩⟩) ≠ 0) ∧
              (∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).1) = w_rem.1 ∧
              (∑ j : {j : Fin 18 // j ∈ I_S}, (u_in j).2) = w_rem.2 then
              ∏ j : {j : Fin 18 // j ∈ I_S}, K0 n E_lo (u_in j) else 0) :=
          Finset.sum_le_sum fun u_in _ => hEach u_in
    _ = H u_out * realConvK0 n E_lo S.card w_rem := by
          rw [← Finset.mul_sum, sum_fin18_subset_blocks_eq_realConvK0]
    _ ≤ H u_out * B_S := mul_le_mul_of_nonneg_left (hBS w_rem) (hH0 u_out)
    _ = B_S * H u_out := mul_comm _ _

/-- **(C1) Replace One Step `j₀ : Fin 18` by Any Nonnegative Weight `g`** (peeling block `m₀ = j₀ / 2`, leaving 8 blocks!):
    `∑ u ∈ U18 n w, g (u j₀) * ∏_{j ≠ j₀} K0 (u j) ≤ B₈ * (12 n² (1 + ln n)) * (∑_{v ∈ openBox n} g v)`! -/
lemma sum_U18_replace_one_step_le {n : ℕ} (hn : 1 ≤ n) (E_lo : ℝ) (w : ℤ × ℤ)
    (j₀ : Fin 18) (g : ℤ × ℤ → ℝ) (hg0 : ∀ v, 0 ≤ g v)
    {B₈ : ℝ} (hB8 : ∀ z : ℤ × ℤ, realConvK0 n E_lo 8 z ≤ B₈) :
    ∑ u ∈ U18 n w, g (u j₀) * ∏ j ∈ Finset.univ.erase j₀, K0 n E_lo (u j) ≤
      B₈ * (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) * (∑ v ∈ openBox n, g v) := by
  set m₀ : Fin 9 := ⟨j₀.1 / 2, by omega⟩
  set S : Finset (Fin 9) := Finset.univ.erase m₀
  have hSCard : S.card = 8 := by dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  set I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
  set j₁ : Fin 18 := if hE : j₀.1 % 2 = 0 then ⟨j₀.1 + 1, by omega⟩ else ⟨j₀.1 - 1, by omega⟩
  have hj₀Not : j₀ ∉ I_S := by simp [I_S, S, m₀]
  have hj₁Not : j₁ ∉ I_S := by
    simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, not_ne_iff]
    exact Fin.ext (by dsimp [j₁, m₀]; split_ifs <;> dsimp only <;> omega)
  have hjNe : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp [j₁] at this; split_ifs at this <;> dsimp only at this <;> omega
  have hCompl : ∀ j : Fin 18, j ∉ I_S ↔ j = j₀ ∨ j = j₁ := fun j => by
    simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, not_ne_iff]
    constructor
    · intro hEq
      have hDiv : j.1 / 2 = j₀.1 / 2 := congrArg Fin.val hEq
      dsimp [j₁]; split_ifs <;> [rcases (show j.1 = j₀.1 ∨ j.1 = j₀.1 + 1 by omega) with h | h;
                                rcases (show j.1 = j₀.1 ∨ j.1 = j₀.1 - 1 by omega) with h | h]
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl | rfl)
      · rfl
      · exact Fin.ext (by dsimp [j₁, m₀]; split_ifs <;> dsimp only <;> omega)
  have hEraseEq : Finset.univ.erase j₀ = insert j₁ I_S := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
    by_cases h1 : j = j₀
    · subst h1; simp [hjNe, hj₀Not]
    · by_cases h2 : j = j₁
      · subst h2; simp [hjNe.symm]
      · have hMemI : j ∈ I_S := by by_contra hNot; rcases (hCompl j).mp hNot with rfl | rfl <;> contradiction
        simp [h1, h2, hMemI]
  let H : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → ℝ := fun u_out =>
    g (u_out ⟨j₀, hj₀Not⟩) * K0 n E_lo (u_out ⟨j₁, hj₁Not⟩)
  have hEqTerm : ∀ u : Fin 18 → ℤ × ℤ,
      g (u j₀) * ∏ j ∈ Finset.univ.erase j₀, K0 n E_lo (u j) =
      H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) := fun u => by
    rw [hEraseEq, Finset.prod_insert hj₁Not]; dsimp [H]; ring
  simp_rw [hEqTerm]
  have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rwa [hSCard]) H (fun u_out => mul_nonneg (hg0 _) (K0_nonneg _ _ _))
  -- Evaluate `∑ u_out, H u_out = (∑ g) * (∑ K0)`:
  let eOut : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun f => (f ⟨j₀, hj₀Not⟩, f ⟨j₁, hj₁Not⟩)
      invFun := fun p j => if j.1 = j₀ then p.1 else p.2
      left_inv := fun f => by
        funext ⟨j, hj⟩; dsimp only
        rcases (hCompl j).mp hj with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg hjNe.symm]
      right_inv := fun ⟨a, b⟩ => by ext <;> simp [hjNe.symm] }
  have hSumOut : ∑ u_out ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H u_out =
      (∑ v ∈ openBox n, g v) * (∑ v ∈ openBox n, K0 n E_lo v) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => eOut f) ?_ (fun _ _ _ _ h => eOut.injective h) ?_ (fun _ _ => rfl)
    · intro f hf; rw [Fintype.mem_piFinset] at hf; exact Finset.mem_product.mpr ⟨hf _, hf _⟩
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      refine ⟨eOut.symm p, Fintype.mem_piFinset.mpr fun ⟨j, hj⟩ => ?_, eOut.apply_symm_apply p⟩
      dsimp [eOut]; split_ifs <;> assumption
  dsimp only at hPeel; rw [hSumOut] at hPeel
  have hB8NN : 0 ≤ B₈ := le_trans (realConvK0_nonneg n E_lo 8 (0, 0)) (hB8 (0, 0))
  have hGNN : 0 ≤ ∑ v ∈ openBox n, g v := Finset.sum_nonneg fun v _ => hg0 v
  calc _ ≤ B₈ * ((∑ v ∈ openBox n, g v) * (∑ v ∈ openBox n, K0 n E_lo v)) := hPeel
    _ ≤ B₈ * ((∑ v ∈ openBox n, g v) * (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_K0_openBox_le hn E_lo) hGNN) hB8NN
    _ = _ := by ring

/-- **(C3) Collinear Pair `det2 (u j₁) (u j₂) = 0` Bound on `U18 n w`** (peeling blocks `j₁/2, j₂/2`, leaving 7 blocks!):
    Covers BOTH `R_consec` (across block boundaries) AND `R_nonadj` in ONE shot! -/
lemma sum_U18_collinear_pair_le {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo) (w : ℤ × ℤ)
    {j₁ j₂ : Fin 18} (hNe : j₁ ≠ j₂)
    {B₇ : ℝ} (hB7 : ∀ z : ℤ × ℤ, realConvK0 n E_lo 7 z ≤ B₇) :
    ∑ u ∈ U18 n w, (if det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
      B₇ * (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) := by
  set m₁ : Fin 9 := ⟨j₁.1 / 2, by omega⟩
  set m₂ : Fin 9 := ⟨j₂.1 / 2, by omega⟩
  have hB7NN : 0 ≤ B₇ := le_trans (realConvK0_nonneg n E_lo 7 (0, 0)) (hB7 (0, 0))
  by_cases hmEq : m₁ = m₂
  · -- Same 2-step block: `det2 (u j₁) (u j₂) ≠ 0` already holds for every `u ∈ U18 n w`, so sum is `0`!
    have hZero : ∑ u ∈ U18 n w, (if det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => if_neg fun hDet => ?_
      have hBlk := (Finset.mem_filter.mp hu).2.1 m₁
      have hDiv : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val hmEq
      have hNeV : j₁.1 ≠ j₂.1 := fun h => hNe (Fin.ext h)
      have hCases : (j₁ = ⟨2 * m₁.1, by omega⟩ ∧ j₂ = ⟨2 * m₁.1 + 1, by omega⟩) ∨
                    (j₁ = ⟨2 * m₁.1 + 1, by omega⟩ ∧ j₂ = ⟨2 * m₁.1, by omega⟩) := by
        by_cases hE : j₁.1 % 2 = 0
        · left; exact ⟨Fin.ext (by dsimp [m₁]; omega), Fin.ext (by dsimp [m₁]; omega)⟩
        · right; exact ⟨Fin.ext (by dsimp [m₁]; omega), Fin.ext (by dsimp [m₁]; omega)⟩
      rcases hCases with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · have hU1 : u j₁ = u ⟨2 * m₁.1, by omega⟩ := congrArg u hj1
        have hU2 : u j₂ = u ⟨2 * m₁.1 + 1, by omega⟩ := congrArg u hj2
        rw [hU1, hU2] at hDet; exact hBlk hDet
      · have hU1 : u j₁ = u ⟨2 * m₁.1 + 1, by omega⟩ := congrArg u hj1
        have hU2 : u j₂ = u ⟨2 * m₁.1, by omega⟩ := congrArg u hj2
        rw [hU1, hU2] at hDet; apply hBlk; unfold det2 at hDet ⊢; linarith
    rw [hZero]; have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn); positivity
  · -- Distinct blocks `m₁ ≠ m₂`: peel `{m₁, m₂}`, leaving 7 blocks!
    set S : Finset (Fin 9) := (Finset.univ.erase m₁).erase m₂
    have hSCard : S.card = 7 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hmEq, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    set I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    set k₁ : Fin 18 := if hE : j₁.1 % 2 = 0 then ⟨j₁.1 + 1, by omega⟩ else ⟨j₁.1 - 1, by omega⟩
    set k₂ : Fin 18 := if hE : j₂.1 % 2 = 0 then ⟨j₂.1 + 1, by omega⟩ else ⟨j₂.1 - 1, by omega⟩
    have hj₁Not : j₁ ∉ I_S := by simp [I_S, S, m₁]
    have hj₂Not : j₂ ∉ I_S := by simp [I_S, S, m₂]
    have hk₁Not : k₁ ∉ I_S := by
      simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, not_and]
      intro _ h; exfalso; exact h (Fin.ext (by dsimp [k₁, m₁]; split_ifs <;> dsimp only <;> omega))
    have hk₂Not : k₂ ∉ I_S := by
      simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, not_and]
      intro h; exfalso; exact h (Fin.ext (by dsimp [k₂, m₂]; split_ifs <;> dsimp only <;> omega))
    have hDivNe : j₁.1 / 2 ≠ j₂.1 / 2 := fun h => hmEq (Fin.ext h)
    have hPairwise : j₁ ≠ j₂ ∧ j₁ ≠ k₁ ∧ j₁ ≠ k₂ ∧ j₂ ≠ k₁ ∧ j₂ ≠ k₂ ∧ k₁ ≠ k₂ := by
      refine ⟨hNe, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hV := congrArg Fin.val h <;> dsimp [k₁, k₂] at hV <;> split_ifs at hV <;> dsimp only at hV <;> omega
    have hCompl : ∀ j : Fin 18, j ∉ I_S ↔ j = j₁ ∨ j = j₂ ∨ j = k₁ ∨ j = k₂ := fun j => by
      simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hNot
        have hOr : j.1 / 2 = j₁.1 / 2 ∨ j.1 / 2 = j₂.1 / 2 := by
          by_contra hBoth; push Not at hBoth; apply hNot
          exact ⟨fun h => hBoth.2 (congrArg Fin.val h), fun h => hBoth.1 (congrArg Fin.val h)⟩
        rcases hOr with h1 | h2
        · dsimp [k₁]; split_ifs <;> [rcases (show j.1 = j₁.1 ∨ j.1 = j₁.1 + 1 by omega) with h | h;
                                    rcases (show j.1 = j₁.1 ∨ j.1 = j₁.1 - 1 by omega) with h | h]
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · dsimp [k₂]; split_ifs <;> [rcases (show j.1 = j₂.1 ∨ j.1 = j₂.1 + 1 by omega) with h | h;
                                    rcases (show j.1 = j₂.1 ∨ j.1 = j₂.1 - 1 by omega) with h | h]
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      · rintro (rfl | rfl | rfl | rfl) ⟨h2, h1⟩
        · exact h1 rfl
        · exact h2 rfl
        · exact h1 (Fin.ext (by dsimp [k₁, m₁]; split_ifs <;> dsimp only <;> omega))
        · exact h2 (Fin.ext (by dsimp [k₂, m₂]; split_ifs <;> dsimp only <;> omega))
    let H : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → ℝ := fun f =>
      (if det2 (f ⟨j₁, hj₁Not⟩) (f ⟨j₂, hj₂Not⟩) = 0 then
        K0 n E_lo (f ⟨j₁, hj₁Not⟩) * K0 n E_lo (f ⟨j₂, hj₂Not⟩) else 0) *
      K0 n E_lo (f ⟨k₁, hk₁Not⟩) * K0 n E_lo (f ⟨k₂, hk₂Not⟩)
    have hTermEq : ∀ u : Fin 18 → ℤ × ℤ,
        (if det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
        H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) := fun u => by
      have hUnivEq : (Finset.univ : Finset (Fin 18)) = insert j₁ (insert j₂ (insert k₁ (insert k₂ I_S))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]; have := hCompl j; tauto
      have hProd4 : ∏ j : Fin 18, K0 n E_lo (u j) =
          K0 n E_lo (u j₁) * K0 n E_lo (u j₂) * K0 n E_lo (u k₁) * K0 n E_lo (u k₂) * ∏ j ∈ I_S, K0 n E_lo (u j) := by
        conv_lhs => rw [hUnivEq]
        rw [Finset.prod_insert (by simp [hPairwise.1, hPairwise.2.1, hPairwise.2.2.1, hj₁Not]),
            Finset.prod_insert (by simp [hPairwise.2.2.2.1, hPairwise.2.2.2.2.1, hj₂Not]),
            Finset.prod_insert (by simp [hPairwise.2.2.2.2.2, hk₁Not]),
            Finset.prod_insert hk₂Not]
        ring
      dsimp [H]; split_ifs <;> [rw [hProd4]; skip] <;> ring
    simp_rw [hTermEq]
    have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rwa [hSCard]) H (fun f => by
      dsimp [H]
      exact mul_nonneg (mul_nonneg (by split_ifs; exact mul_nonneg (K0_nonneg _ _ _) (K0_nonneg _ _ _); exact le_rfl)
        (K0_nonneg _ _ _)) (K0_nonneg _ _ _))
    let e4 : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) :=
      { toFun := fun f => ((f ⟨j₁, hj₁Not⟩, f ⟨j₂, hj₂Not⟩), (f ⟨k₁, hk₁Not⟩, f ⟨k₂, hk₂Not⟩))
        invFun := fun p j => if j.1 = j₁ then p.1.1 else if j.1 = j₂ then p.1.2 else if j.1 = k₁ then p.2.1 else p.2.2
        left_inv := fun f => by
          funext ⟨j, hj⟩; dsimp only
          rcases (hCompl j).mp hj with rfl | rfl | rfl | rfl
          · simp
          · simp [hPairwise.1.symm]
          · simp [hPairwise.2.1.symm, hPairwise.2.2.2.1.symm]
          · simp [hPairwise.2.2.1.symm, hPairwise.2.2.2.2.1.symm, hPairwise.2.2.2.2.2.symm]
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
          ext <;> simp [hPairwise.1.symm, hPairwise.2.1.symm, hPairwise.2.2.1.symm,
            hPairwise.2.2.2.1.symm, hPairwise.2.2.2.2.1.symm, hPairwise.2.2.2.2.2.symm] }
    have hSumOut : ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f =
        (∑ a ∈ openBox n, ∑ b ∈ openBox n, if det2 a b = 0 then K0 n E_lo a * K0 n E_lo b else 0) *
        (∑ c ∈ openBox n, K0 n E_lo c) * (∑ d ∈ openBox n, K0 n E_lo d) := by
      have hProd4S : (∑ a ∈ openBox n, ∑ b ∈ openBox n, if det2 a b = 0 then K0 n E_lo a * K0 n E_lo b else 0) *
            (∑ c ∈ openBox n, K0 n E_lo c) * (∑ d ∈ openBox n, K0 n E_lo d) =
          ∑ p ∈ (openBox n ×ˢ openBox n) ×ˢ (openBox n ×ˢ openBox n),
            (if det2 p.1.1 p.1.2 = 0 then K0 n E_lo p.1.1 * K0 n E_lo p.1.2 else 0) *
            K0 n E_lo p.2.1 * K0 n E_lo p.2.2 := by
        rw [Finset.sum_product, Finset.sum_product]
        simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hProd4S]
      refine Finset.sum_bij (fun f _ => e4 f) ?_ (fun _ _ _ _ h => e4.injective h) ?_ (fun _ _ => rfl)
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hf _, hf _⟩, Finset.mem_product.mpr ⟨hf _, hf _⟩⟩
      · intro p hp; rcases Finset.mem_product.mp hp with ⟨h12, h34⟩
        rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩; rcases Finset.mem_product.mp h34 with ⟨h3, h4⟩
        refine ⟨e4.symm p, Fintype.mem_piFinset.mpr fun j => ?_, e4.apply_symm_apply p⟩
        dsimp [e4]; split_ifs <;> assumption
    dsimp only at hPeel; rw [hSumOut] at hPeel
    have hK1 := sum_K0_openBox_le hn E_lo
    have hCol := sum_collinear_K0_pair_le hn hElo
    have hColNN : 0 ≤ ∑ a ∈ openBox n, ∑ b ∈ openBox n, if det2 a b = 0 then K0 n E_lo a * K0 n E_lo b else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact mul_nonneg (K0_nonneg _ _ _) (K0_nonneg _ _ _); exact le_rfl
    have hK1NN : 0 ≤ ∑ c ∈ openBox n, K0 n E_lo c := Finset.sum_nonneg fun _ _ => K0_nonneg _ _ _
    have h12Pos : 0 ≤ 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn); positivity
    calc _ ≤ B₇ * ((48 * (n : ℝ) ^ 4 / E_lo ^ 2) * (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) *
              (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)))) :=
          le_trans hPeel (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hCol hK1 hK1NN (by positivity)) hK1 hK1NN (by positivity)) hB7NN)
      _ = _ := by ring

/-- Partial spine vertex `v_t = x + ∑_{i < t} u_i` along an 18-step path `u`. -/
def spinePos18 {n : ℕ} (x : Fin n × Fin n) (u : Fin 18 → ℤ × ℤ) (t : ℕ) : ℤ × ℤ :=
  ((x.1.1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < t), (u i).1,
   (x.2.1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < t), (u i).2)

private lemma K0_neg_vec (n : ℕ) (E_lo : ℝ) (u : ℤ × ℤ) :
    K0 n E_lo (-u.1, -u.2) = K0 n E_lo u := by
  have hGcd : gcdVec (-u.1, -u.2) = gcdVec u := by unfold gcdVec; simp
  have hPrim : primVec (-u.1, -u.2) = (-(primVec u).1, -(primVec u).2) := by
    unfold primVec; rw [hGcd]; dsimp only
    by_cases hg : gcdVec u = 0
    · have hu0 : u = (0, 0) := by
        by_contra hne; exact absurd hg (gcdVec_pos_of_ne_zero hne).ne'
      subst hu0; simp
    · have hMul := mul_primVec_eq u
      have hd1 : (gcdVec u : ℤ) ∣ u.1 := ⟨(primVec u).1, (congrArg Prod.fst hMul).symm⟩
      have hd2 : (gcdVec u : ℤ) ∣ u.2 := ⟨(primVec u).2, (congrArg Prod.snd hMul).symm⟩
      ext <;> dsimp only
      · rw [Int.neg_ediv_of_dvd hd1]
      · rw [Int.neg_ediv_of_dvd hd2]
  have hRInf : rInfVec (primVec (-u.1, -u.2)) = rInfVec (primVec u) := by
    rw [hPrim]; unfold rInfVec; simp
  have hNe : (-u.1, -u.2) ≠ (0, 0) ↔ u ≠ (0, 0) := by
    constructor <;> intro h h0 <;> apply h <;> ext <;> [have := congrArg Prod.fst h0; have := congrArg Prod.snd h0;
      have := congrArg Prod.fst h0; have := congrArg Prod.snd h0] <;> dsimp at * <;> omega
  unfold K0; simp only [hRInf, hNe, Int.natAbs_neg]

/-- Product of `K0` over any `Finset` `A` summed over `f : A → openBox n`, with one distinguished coordinate `a₀ ∈ A`
    weighted by any nonnegative function `g (f_other) (f a₀)` uniformly bounded in `f_other` by `G`. -/
private lemma sum_pi_peel_one_coord_le {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) (E_lo : ℝ)
    (A : Finset α) {a₀ : α} (ha₀ : a₀ ∈ A)
    (g : ({a : α // a ∈ A.erase a₀} → ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ f_oth : {a : α // a ∈ A.erase a₀} → ℤ × ℤ, ∑ v ∈ openBox n, g f_oth v ≤ G) :
    ∑ f ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A} => openBox n),
      g (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀⟩) *
        ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ≤
      (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (A.card - 1) * G := by
  let e : ({a : α // a ∈ A} → ℤ × ℤ) ≃ ({a : α // a ∈ A.erase a₀} → ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun f => (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩, f ⟨a₀, ha₀⟩)
      invFun := fun p a => if h : a.1 = a₀ then p.2 else p.1 ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
      left_inv := fun f => by
        funext ⟨a, ha⟩; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨p1, p2⟩ => by
        dsimp only
        exact Prod.ext (funext fun ⟨a, ha⟩ => by simp [(Finset.mem_erase.mp ha).1]) (by simp) }
  have hBij : ∑ f ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A} => openBox n),
      g (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀⟩) *
        ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) =
      ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
        (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * (∑ v ∈ openBox n, g f_oth v) := by
    have h1 : ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
        (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * (∑ v ∈ openBox n, g f_oth v) =
        ∑ p ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n) ×ˢ openBox n,
          g p.1 p.2 * ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (p.1 a) := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun f_oth _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [h1]
    refine Finset.sum_bij (fun f _ => e f) ?_ (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
    · intro f hf; rw [Fintype.mem_piFinset] at hf
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a => hf _, hf _⟩
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Fintype.mem_piFinset] at h1
      refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun a => ?_, e.apply_symm_apply p⟩
      dsimp [e]; split_ifs; exact h2; exact h1 _
  rw [hBij]
  have hSumProd : ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
      ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a) =
      (∑ v ∈ openBox n, K0 n E_lo v) ^ (A.card - 1) := by
    rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem ha₀]
  have hSumK0Le := sum_K0_openBox_le hn E_lo
  have hSumK0NN : 0 ≤ ∑ v ∈ openBox n, K0 n E_lo v := Finset.sum_nonneg fun _ _ => K0_nonneg _ _ _
  calc _ ≤ ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
            (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * G :=
          Finset.sum_le_sum fun f_oth _ => mul_le_mul_of_nonneg_left (hG f_oth) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    _ = (∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
          ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * G := (Finset.sum_mul _ _ _).symm
    _ = (∑ v ∈ openBox n, K0 n E_lo v) ^ (A.card - 1) * G := by rw [hSumProd]
    _ ≤ (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (A.card - 1) * G :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSumK0NN hSumK0Le _) hG0

/-- **(C2) Spatial Collar Gap Bound at ANY Internal Spine Vertex `v_{j₀ + 1}` (`j₀ : Fin 17`) on `U18 n (z - x)`**:
    Uses fixed `S_hi = {4,5,6,7,8}` (`5` blocks) for `j₀ ≤ 7` and fixed `S_lo = {0,1,2,3}` (`4` blocks)
    for `8 ≤ j₀ ≤ 16`, uniformly bounding the collar gap across ALL `17` internal vertices! -/
lemma sum_U18_vertex_collar_le {n : ℕ} (hn : 1 ≤ n) {η ε_bad E_lo : ℝ}
    (hη : 0 < η) (hε : 0 < ε_bad) (hElo : 1 ≤ E_lo)
    (x z : Fin n × Fin n) (j₀ : Fin 17) (P : StripPoly)
    {C₄₅ : ℝ} (hC45 : 0 ≤ C₄₅)
    (hB4 : ∀ w : ℤ × ℤ, realConvK0 n E_lo 4 w ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2))
    (hB5 : ∀ w : ℤ × ℤ, realConvK0 n E_lo 5 w ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 10 / ((n : ℝ) ^ 2)) :
    let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
    let G_col : ℝ := (n : ℝ) ^ 2 * ((72 * (P.allStrips.length : ℝ) * ε_bad + 48 * η * P.invNormSum / ε_bad) * (1 + Real.log (n : ℝ)) +
      (P.allStrips.length : ℝ) * (32 / E_lo + 24))
    ∑ u ∈ U18 n w,
      (polyBumpPlus P η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
        scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ P.toSet)) *
      ∏ j : Fin 18, K0 n E_lo (u j) ≤
      (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col := by
  intro w G_col
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h1Log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hGcolNN : 0 ≤ G_col := by dsimp [G_col]; have := P.invNormSum_nonneg; positivity
  have hDiffNN : ∀ p : ℝ × ℝ, 0 ≤ polyBumpPlus P η p - scInd (p ∈ P.toSet) := fun p => by
    have hS := polyBump_sandwich P hη p
    have hS2 : scInd (p ∈ P.toSet) ≤ polyBumpPlus P η p := hS.2.2.1
    linarith
  by_cases hjLo : j₀.1 ≤ 7
  · -- Case A (`j₀ ≤ 7`): peel blocks `S = {4, 5, 6, 7, 8}` (`5` blocks, steps `{8..17}`), leaving `{0..7}` (`8` steps)!
    set S : Finset (Fin 9) := Finset.univ.filter fun m => 4 ≤ m.1
    have hSCard : S.card = 5 := by dsimp [S]; decide
    set I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    set Out : Finset (Fin 18) := Finset.univ.filter fun j => j ∉ I_S
    have hOutIff : ∀ j : Fin 18, j ∉ I_S ↔ j.1 < 8 := fun j => by
      simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hOutCard : Out.card = 8 := by
      rw [show Out = Finset.univ.filter (fun j : Fin 18 => j.1 < 8) by ext j; simp [Out, hOutIff]]
      decide
    set a₀ : Fin 18 := ⟨j₀.1, by omega⟩
    have ha₀Not : a₀ ∉ I_S := (hOutIff a₀).mpr (by dsimp [a₀]; omega)
    have ha₀Out : a₀ ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀Not⟩
    let extZ : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f i => if hi : i ∉ I_S then f ⟨i, hi⟩ else (0, 0)
    let H : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → ℝ := fun f =>
      let v : ℤ × ℤ := spinePos18 x (extZ f) (j₀.1 + 1)
      (polyBumpPlus P η ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) -
        scInd (((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) ∈ P.toSet)) *
      ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j)
    have hEqTerm : ∀ u : Fin 18 → ℤ × ℤ,
        (polyBumpPlus P η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
          scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ P.toSet)) *
        ∏ j : Fin 18, K0 n E_lo (u j) =
        H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) := fun u => by
      have hPosEq : spinePos18 x (extZ (fun j => u j.1)) (j₀.1 + 1) = spinePos18 x u (j₀.1 + 1) := by
        unfold spinePos18
        refine Prod.ext ?_ ?_
        · dsimp only; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          have hiLt : i.1 < j₀.1 + 1 := (Finset.mem_filter.mp hi).2
          have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
          simp [extZ, hiNot]
        · dsimp only; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          have hiLt : i.1 < j₀.1 + 1 := (Finset.mem_filter.mp hi).2
          have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
          simp [extZ, hiNot]
      have hProdSplit : ∏ j : Fin 18, K0 n E_lo (u j) =
          (∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (u j.1)) * ∏ j ∈ I_S, K0 n E_lo (u j) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 18)) (· ∉ I_S)]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
            (fun _ _ => rfl)
        · exact congrArg (fun s => ∏ j ∈ s, K0 n E_lo (u j)) (by ext j; simp)
      dsimp only [H]; rw [hPosEq, hProdSplit]; ring
    simp_rw [hEqTerm]
    have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rw [hSCard]; exact hB5) H
      (fun f => mul_nonneg (hDiffNN _) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _))
    dsimp only at hPeel
    let extOth : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f_oth i => if hi : i ∈ Out.erase a₀ then f_oth ⟨i, hi⟩ else (0, 0)
    let g_in : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun f_oth v_a0 =>
      let v_pre : ℤ × ℤ := spinePos18 x (extOth f_oth) j₀.1
      K0 n E_lo v_a0 *
        (polyBumpPlus P η (((v_pre.1 + v_a0.1 : ℤ) : ℝ) / (n : ℝ), ((v_pre.2 + v_a0.2 : ℤ) : ℝ) / (n : ℝ)) -
          scInd ((((v_pre.1 + v_a0.1 : ℤ) : ℝ) / (n : ℝ), ((v_pre.2 + v_a0.2 : ℤ) : ℝ) / (n : ℝ)) ∈ P.toSet))
    have hOutSumEq : ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f =
        ∑ f ∈ Fintype.piFinset (fun _ : {a : Fin 18 // a ∈ Out} => openBox n),
          g_in (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀Out⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
      let eSub : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) ≃ ({a : Fin 18 // a ∈ Out} → ℤ × ℤ) :=
        { toFun := fun f a => f ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.sum_bij (fun f _ => eSub f) ?_ (fun _ _ _ _ h => eSub.injective h) ?_ ?_
      · intro f hf; rw [Fintype.mem_piFinset] at hf ⊢; intro a; exact hf _
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        exact ⟨eSub.symm f, Fintype.mem_piFinset.mpr fun j => hf _, rfl⟩
      · intro f _
        have hFiltIns : Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1 + 1) =
            insert a₀ (Finset.univ.filter fun i : Fin 18 => i.1 < j₀.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a₀]
          constructor
          · intro hi; by_cases hEq : i.1 = j₀.1
            · left; exact Fin.ext hEq
            · right; omega
          · rintro (rfl | hi)
            · dsimp only; omega
            · omega
        have ha₀NotLt : a₀ ∉ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1) := by dsimp only [a₀]; simp
        have hV1 : (spinePos18 x (extZ f) (j₀.1 + 1)).1 =
            (spinePos18 x (extOth fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) j₀.1).1 + (f ⟨a₀, ha₀Not⟩).1 := by
          unfold spinePos18; dsimp only; rw [hFiltIns, Finset.sum_insert ha₀NotLt]
          have hRest : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1), (extZ f i).1 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1), (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiLt : i.1 < j₀.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            have hiEr : i ∈ Out.erase a₀ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at hiLt; dsimp [a₀] at hiLt; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩⟩
            have hErP := Finset.mem_erase.mp hiEr
            simp [extZ, extOth, eSub, hiNot, hErP.1, hErP.2]
          rw [hRest]; simp [extZ, ha₀Not]; ring
        have hV2 : (spinePos18 x (extZ f) (j₀.1 + 1)).2 =
            (spinePos18 x (extOth fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) j₀.1).2 + (f ⟨a₀, ha₀Not⟩).2 := by
          unfold spinePos18; dsimp only; rw [hFiltIns, Finset.sum_insert ha₀NotLt]
          have hRest : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1), (extZ f i).2 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1), (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiLt : i.1 < j₀.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            have hiEr : i ∈ Out.erase a₀ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at hiLt; dsimp [a₀] at hiLt; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩⟩
            have hErP := Finset.mem_erase.mp hiEr
            simp [extZ, extOth, eSub, hiNot, hErP.1, hErP.2]
          rw [hRest]; simp [extZ, ha₀Not]; ring
        have hProdA : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) =
            K0 n E_lo (f ⟨a₀, ha₀Not⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
          have hL : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) = ∏ j ∈ Out, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun j _ => j.1)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by simp [extZ, j.2])
          have hR : ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) =
              ∏ j ∈ Out.erase a₀, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun a _ => a.1)
              (fun a _ => a.2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
              (fun a _ => by simp [extZ, eSub, (Finset.mem_filter.mp (Finset.mem_of_mem_erase a.2)).2])
          rw [hL, hR, ← Finset.mul_prod_erase Out (fun j => K0 n E_lo (extZ f j)) ha₀Out]
          simp [extZ, ha₀Not]
        dsimp only [H, g_in]
        have hE0 : eSub f ⟨a₀, ha₀Out⟩ = f ⟨a₀, ha₀Not⟩ := rfl
        rw [hV1, hV2, hProdA, hE0]; ring
    have hPeelCoord := sum_pi_peel_one_coord_le hn E_lo Out ha₀Out g_in hGcolNN
      (fun f_oth => sum_K0_polyBumpPlus_sub_ind_le (spinePos18 x (extOth f_oth) j₀.1) P hη hε hElo hn)
    rw [hOutCard] at hPeelCoord
    have h12Le : (12 : ℝ) ^ 7 ≤ (12 : ℝ) ^ 9 := by norm_num
    have hPowEq : C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 10 / ((n : ℝ) ^ 2) *
        ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 7 * G_col) =
        (12 : ℝ) ^ 7 * (C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col) := by ring
    have hTargetEq : (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col =
        (12 : ℝ) ^ 9 * (C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col) := by ring
    calc _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 10 / ((n : ℝ) ^ 2) *
              ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f := hPeel
      _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 10 / ((n : ℝ) ^ 2) *
              ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 7 * G_col) :=
            mul_le_mul_of_nonneg_left (by rw [hOutSumEq]; exact hPeelCoord) (by positivity)
      _ = (12 : ℝ) ^ 7 * (C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col) := hPowEq
      _ ≤ (12 : ℝ) ^ 9 * (C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col) :=
            mul_le_mul_of_nonneg_right h12Le (by positivity)
      _ = _ := hTargetEq.symm
  · -- Case B (`8 ≤ j₀ ≤ 16`): peel blocks `S = {0, 1, 2, 3}` (`4` blocks, steps `{0..7}`), leaving `{8..17}` (`10` steps)!
    set S : Finset (Fin 9) := Finset.univ.filter fun m => m.1 < 4
    have hSCard : S.card = 4 := by dsimp [S]; decide
    set I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    set Out : Finset (Fin 18) := Finset.univ.filter fun j => j ∉ I_S
    have hOutIff : ∀ j : Fin 18, j ∉ I_S ↔ 8 ≤ j.1 := fun j => by
      simp only [I_S, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hOutCard : Out.card = 10 := by
      rw [show Out = Finset.univ.filter (fun j : Fin 18 => 8 ≤ j.1) by ext j; simp [Out, hOutIff]]
      decide
    set a₀ : Fin 18 := ⟨j₀.1 + 1, by omega⟩
    have ha₀Not : a₀ ∉ I_S := (hOutIff a₀).mpr (by dsimp [a₀]; omega)
    have ha₀Out : a₀ ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀Not⟩
    let extZ : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f i => if hi : i ∉ I_S then f ⟨i, hi⟩ else (0, 0)
    let tailPos : (Fin 18 → ℤ × ℤ) → ℕ → ℤ × ℤ := fun u m =>
      ((z.1.1 : ℤ) - ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => m ≤ i.1), (u i).1,
       (z.2.1 : ℤ) - ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => m ≤ i.1), (u i).2)
    let H : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → ℝ := fun f =>
      let v : ℤ × ℤ := tailPos (extZ f) (j₀.1 + 1)
      (polyBumpPlus P η ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) -
        scInd (((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) ∈ P.toSet)) *
      ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j)
    have hSumEqH : ∑ u ∈ U18 n w,
        (polyBumpPlus P η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
          scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ P.toSet)) *
        ∏ j : Fin 18, K0 n E_lo (u j) =
        ∑ u ∈ U18 n w, H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hU := (Finset.mem_filter.mp hu).2
      have hPosEq : spinePos18 x u (j₀.1 + 1) = tailPos (extZ (fun j => u j.1)) (j₀.1 + 1) := by
        have hNotLt : Finset.univ.filter (fun i : Fin 18 => ¬ i.1 < j₀.1 + 1) =
            Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1) := by ext i; simp
        have hSplit1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1 + 1), (u i).1) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (u i).1) = w.1 := by
          rw [← hNotLt, Finset.sum_filter_add_sum_filter_not]; exact hU.2.1
        have hSplit2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1 + 1), (u i).2) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (u i).2) = w.2 := by
          rw [← hNotLt, Finset.sum_filter_add_sum_filter_not]; exact hU.2.2
        have hTail1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (extZ (fun j => u j.1) i).1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (u i).1 :=
          Finset.sum_congr rfl fun i hi => by
            have hiGe : j₀.1 + 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            simp [extZ, hiNot]
        have hTail2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (extZ (fun j => u j.1) i).2 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1), (u i).2 :=
          Finset.sum_congr rfl fun i hi => by
            have hiGe : j₀.1 + 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            simp [extZ, hiNot]
        unfold spinePos18; dsimp only [tailPos, w] at hSplit1 hSplit2 ⊢
        rw [hTail1, hTail2]; refine Prod.ext (by omega) (by omega)
      have hProdSplit : ∏ j : Fin 18, K0 n E_lo (u j) =
          (∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (u j.1)) * ∏ j ∈ I_S, K0 n E_lo (u j) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 18)) (· ∉ I_S)]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
            (fun _ _ => rfl)
        · exact congrArg (fun s => ∏ j ∈ s, K0 n E_lo (u j)) (by ext j; simp)
      dsimp only [H]; rw [hPosEq, hProdSplit]; ring
    rw [hSumEqH]
    have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rw [hSCard]; exact hB4) H
      (fun f => mul_nonneg (hDiffNN _) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _))
    dsimp only at hPeel
    let extOth : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f_oth i => if hi : i ∈ Out.erase a₀ then f_oth ⟨i, hi⟩ else (0, 0)
    let g_in : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun f_oth v_a0 =>
      let v_post : ℤ × ℤ := tailPos (extOth f_oth) (j₀.1 + 2)
      K0 n E_lo v_a0 *
        (polyBumpPlus P η (((v_post.1 - v_a0.1 : ℤ) : ℝ) / (n : ℝ), ((v_post.2 - v_a0.2 : ℤ) : ℝ) / (n : ℝ)) -
          scInd ((((v_post.1 - v_a0.1 : ℤ) : ℝ) / (n : ℝ), ((v_post.2 - v_a0.2 : ℤ) : ℝ) / (n : ℝ)) ∈ P.toSet))
    have hOutSumEq : ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f =
        ∑ f ∈ Fintype.piFinset (fun _ : {a : Fin 18 // a ∈ Out} => openBox n),
          g_in (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀Out⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
      let eSub : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) ≃ ({a : Fin 18 // a ∈ Out} → ℤ × ℤ) :=
        { toFun := fun f a => f ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.sum_bij (fun f _ => eSub f) ?_ (fun _ _ _ _ h => eSub.injective h) ?_ ?_
      · intro f hf; rw [Fintype.mem_piFinset] at hf ⊢; intro a; exact hf _
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        exact ⟨eSub.symm f, Fintype.mem_piFinset.mpr fun j => hf _, rfl⟩
      · intro f _
        have hFiltIns : Finset.univ.filter (fun i : Fin 18 => j₀.1 + 1 ≤ i.1) =
            insert a₀ (Finset.univ.filter fun i : Fin 18 => j₀.1 + 2 ≤ i.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a₀]
          constructor
          · intro hi; by_cases hEq : i.1 = j₀.1 + 1
            · left; exact Fin.ext hEq
            · right; omega
          · rintro (rfl | hi)
            · dsimp only; omega
            · omega
        have ha₀NotGe : a₀ ∉ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 2 ≤ i.1) := by dsimp only [a₀]; simp
        have hV1 : (tailPos (extZ f) (j₀.1 + 1)).1 =
            (tailPos (extOth fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (j₀.1 + 2)).1 - (f ⟨a₀, ha₀Not⟩).1 := by
          dsimp only [tailPos]; rw [hFiltIns, Finset.sum_insert ha₀NotGe]
          have hRest : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 2 ≤ i.1), (extZ f i).1 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 2 ≤ i.1), (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiGe : j₀.1 + 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            have hiEr : i ∈ Out.erase a₀ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at hiGe; dsimp [a₀] at hiGe; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩⟩
            have hErP := Finset.mem_erase.mp hiEr
            simp [extZ, extOth, eSub, hiNot, hErP.1, hErP.2]
          rw [hRest]; simp [extZ, ha₀Not]; ring
        have hV2 : (tailPos (extZ f) (j₀.1 + 1)).2 =
            (tailPos (extOth fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (j₀.1 + 2)).2 - (f ⟨a₀, ha₀Not⟩).2 := by
          dsimp only [tailPos]; rw [hFiltIns, Finset.sum_insert ha₀NotGe]
          have hRest : ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 2 ≤ i.1), (extZ f i).2 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => j₀.1 + 2 ≤ i.1), (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiGe : j₀.1 + 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
            have hiNot : i ∉ I_S := (hOutIff i).mpr (by omega)
            have hiEr : i ∈ Out.erase a₀ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at hiGe; dsimp [a₀] at hiGe; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩⟩
            have hErP := Finset.mem_erase.mp hiEr
            simp [extZ, extOth, eSub, hiNot, hErP.1, hErP.2]
          rw [hRest]; simp [extZ, ha₀Not]; ring
        have hProdA : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) =
            K0 n E_lo (f ⟨a₀, ha₀Not⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
          have hL : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) = ∏ j ∈ Out, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun j _ => j.1)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by simp [extZ, j.2])
          have hR : ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) =
              ∏ j ∈ Out.erase a₀, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun a _ => a.1)
              (fun a _ => a.2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
              (fun a _ => by simp [extZ, eSub, (Finset.mem_filter.mp (Finset.mem_of_mem_erase a.2)).2])
          rw [hL, hR, ← Finset.mul_prod_erase Out (fun j => K0 n E_lo (extZ f j)) ha₀Out]
          simp [extZ, ha₀Not]
        dsimp only [H, g_in]
        have hE0 : eSub f ⟨a₀, ha₀Out⟩ = f ⟨a₀, ha₀Not⟩ := rfl
        rw [hV1, hV2, hProdA, hE0]; ring
    have hGinBound : ∀ f_oth : {a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ, ∑ v ∈ openBox n, g_in f_oth v ≤ G_col := fun f_oth => by
      set v_post : ℤ × ℤ := tailPos (extOth f_oth) (j₀.1 + 2)
      have hNegBij : ∑ v ∈ openBox n, g_in f_oth v =
          ∑ u ∈ openBox n, K0 n E_lo u *
            (polyBumpPlus P η (((v_post.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v_post.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) -
              scInd ((((v_post.1 + u.1 : ℤ) : ℝ) / (n : ℝ), ((v_post.2 + u.2 : ℤ) : ℝ) / (n : ℝ)) ∈ P.toSet)) := by
        refine Finset.sum_bij (fun v _ => (-v.1, -v.2)) ?_ ?_ ?_ ?_
        · intro v hv; rcases mem_openBox_iff.mp hv with ⟨h1, h2⟩
          exact mem_openBox_iff.mpr ⟨by simpa using h1, by simpa using h2⟩
        · intro v₁ _ v₂ _ h
          exact Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
            (by have := congrArg Prod.snd h; dsimp at this; omega)
        · intro u hu; rcases mem_openBox_iff.mp hu with ⟨h1, h2⟩
          exact ⟨(-u.1, -u.2), mem_openBox_iff.mpr ⟨by simpa using h1, by simpa using h2⟩, by simp⟩
        · intro v _
          dsimp only [g_in, v_post]
          rw [K0_neg_vec n E_lo v]; simp only [sub_eq_add_neg]
      rw [hNegBij]
      exact sum_K0_polyBumpPlus_sub_ind_le v_post P hη hε hElo hn
    have hPeelCoord := sum_pi_peel_one_coord_le hn E_lo Out ha₀Out g_in hGcolNN hGinBound
    rw [hOutCard] at hPeelCoord
    have hPowEq : C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
        ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 9 * G_col) =
        (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * G_col := by ring
    calc _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
              ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f := hPeel
      _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
              ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 9 * G_col) :=
            mul_le_mul_of_nonneg_left (by rw [hOutSumEq]; exact hPeelCoord) (by positivity)
      _ = _ := hPowEq

end NoThreeInLine.Analytic
