import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Geometry.MicroTriangulation
import NoThreeInLine.Analytic.MobiusContinuum

/-!
# Band-3 Discrete-to-Continuum Energy Comparison & Angular Continuity

Integrates the bounded-variation Möbius continuum engine (`thm_mobius_continuum_bv`) with
convex-cell angular chord variation, half-open lattice progression rounding, and exact
primitive-direction sector bijections to prove:
1. Uniform BV quadrature premises (`eVariationOn ≤ 4`, `|g| ≤ 1`, interval integrability)
   for horizontal and vertical chord-product integrands of any two measurable convex cells
   `C₁, C₂ ⊆ [0, 1]²` (`sector_indicator_product_bv`);
2. Full-cutoff normalized primitive-sector comparison (`normalized_sector_comparison`) with
   explicit error `(3K + 56) / ln n` at exact cutoffs `n` and `R` (no steep-range split);
3. Exact lattice progression rounding for arbitrary measurable bounded convex sections
   (`progression_card_sub_integral_le_three`, `distinct_offcenter_pairs_rounding`);
4. Exact normalized Band-3 collinear pair comparison (`band3OrderedPairs_normalized_approx`)
   giving `≤ 286 / ln n` error uniformly over all `v ∈ [0, n)²`, `1 ≤ RB2 ≤ n`, and all
   measurable convex cells `C₁, C₂ ⊆ [0, 1)²`;
5. Explicit `O(√δ)` angular `L¹` modulus of continuity (`pH_rect_L1_modulus`, `pV_rect_L1_modulus`)
   for axis-aligned rectangles `R = [x₁, x₂) × [y₁, y₂) ⊆ [0, 1)²`, providing `M_dir`-independent
   continuum derivative oscillation bounds!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators ENNReal
open Classical MeasureTheory intervalIntegral
open NoThreeInLine NoThreeInLine.Geometry

/-! ### 1. Bounded-Variation Angular Chord Products -/

noncomputable def rayIndicator (P : Prop) : ℝ := if P then 1 else 0

private lemma rayIndicator_bounds (P : Prop) : 0 ≤ rayIndicator P ∧ rayIndicator P ≤ 1 := by
  unfold rayIndicator
  split_ifs <;> norm_num

private lemma rayIndicator_mono {P Q : Prop} (h : P → Q) : rayIndicator P ≤ rayIndicator Q := by
  unfold rayIndicator
  split_ifs with hP hQ hQ <;> try norm_num
  exact (hQ (h hP)).elim

private lemma interval_indicator_variation (P : ℕ → Prop)
    (hConn : ∀ i j k, i ≤ j → j ≤ k → P i → P k → P j) (m : ℕ) :
    (∑ j ∈ Finset.range m, |rayIndicator (P (j + 1)) - rayIndicator (P j)|) ≤ 2 := by
  let U := fun j : ℕ => ∃ i ≤ j, P i
  let V := fun j : ℕ => U j ∧ ¬ P j
  have hU {i j : ℕ} (hij : i ≤ j) : U i → U j := by
    rintro ⟨t, ht, hP⟩
    exact ⟨t, ht.trans hij, hP⟩
  have hV {i j : ℕ} (hij : i ≤ j) : V i → V j := by
    rintro ⟨⟨t, ht, hPt⟩, hNi⟩
    exact ⟨⟨t, ht.trans hij, hPt⟩, fun hPj => hNi (hConn t i j ht hij hPt hPj)⟩
  have hDiff (j : ℕ) : rayIndicator (P j) = rayIndicator (U j) - rayIndicator (V j) := by
    by_cases hp : P j
    · have hu : U j := ⟨j, le_rfl, hp⟩
      have hv : ¬ V j := fun hv => hv.2 hp
      simp [rayIndicator, hp, hu, hv]
    · by_cases hu : U j
      · have hv : V j := ⟨hu, hp⟩
        simp [rayIndicator, hp, hu, hv]
      · have hv : ¬ V j := fun hv => hu hv.1
        simp [rayIndicator, hp, hu, hv]
  calc
    _ ≤ ∑ j ∈ Finset.range m,
        ((rayIndicator (U (j + 1)) - rayIndicator (U j)) + (rayIndicator (V (j + 1)) - rayIndicator (V j))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hu' := rayIndicator_mono (hU (Nat.le_succ j))
      have hv' := rayIndicator_mono (hV (Nat.le_succ j))
      rw [hDiff j, hDiff (j + 1), abs_le]
      constructor <;> linarith
    _ = (rayIndicator (U m) - rayIndicator (U 0)) + (rayIndicator (V m) - rayIndicator (V 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j => rayIndicator (U j)),
          Finset.sum_range_sub (fun j => rayIndicator (V j))]
    _ ≤ _ := by
      linarith [(rayIndicator_bounds (U m)).2, (rayIndicator_bounds (U 0)).1,
        (rayIndicator_bounds (V m)).2, (rayIndicator_bounds (V 0)).1]

/-- The slope chord length is the integral of sitewise interval indicators. -/
noncomputable def chordFromSections (P : ℝ → ℝ → Prop) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, rayIndicator (P x s)

set_option maxHeartbeats 500000 in
lemma chord_section_sum_variation_le_two (P : ℝ → ℝ → Prop)
    (hCone : ∀ x, (Set.ofPred (P x)).OrdConnected)
    (hInt : ∀ s, IntervalIntegrable (fun x => rayIndicator (P x s)) volume 0 1)
    (u : ℕ → ℝ) (hu : Monotone u) (m : ℕ) :
    (∑ j ∈ Finset.range m, |chordFromSections P (u (j + 1)) - chordFromSections P (u j)|) ≤ 2 := by
  let f (j : ℕ) (x : ℝ) := rayIndicator (P x (u j))
  have hF (j : ℕ) : IntervalIntegrable (fun x => |f (j + 1) x - f j x|) volume 0 1 :=
    ((hInt (u (j + 1))).sub (hInt (u j))).abs
  have hSumInt : IntervalIntegrable (fun x => ∑ j ∈ Finset.range m, |f (j + 1) x - f j x|) volume 0 1 := by
    have hEq : (fun x : ℝ => ∑ j ∈ Finset.range m, |f (j + 1) x - f j x|) =
        ∑ j ∈ Finset.range m, (fun x : ℝ => |f (j + 1) x - f j x|) := by
      funext x
      rw [Finset.sum_apply]
    rw [hEq]
    exact IntervalIntegrable.sum _ (fun j _ => hF j)
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∫ x in (0 : ℝ)..1, |f (j + 1) x - f j x| := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold chordFromSections
      rw [← intervalIntegral.integral_sub (hInt (u (j + 1))) (hInt (u j))]
      exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ = ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range m, |f (j + 1) x - f j x| := by
      symm
      exact intervalIntegral.integral_finsetSum fun j _ => hF j
    _ ≤ ∫ _x in (0 : ℝ)..1, (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hSumInt intervalIntegrable_const ?_
      intro x _
      exact interval_indicator_variation (fun j => P x (u j))
        (fun i j k hij hjk hi hk => (hCone x).out hi hk ⟨hu hij, hu hjk⟩) m
    _ = _ := by simp [intervalIntegral.integral_const]

/-- Uniform angular variation ≤ 2, including slopes whose ray lies on a polygon boundary. -/
theorem chord_eVariation_le_two (P : ℝ → ℝ → Prop)
    (hCone : ∀ x, (Set.ofPred (P x)).OrdConnected)
    (hInt : ∀ s, IntervalIntegrable (fun x => rayIndicator (P x s)) volume 0 1)
    (S : Set ℝ) : eVariationOn (chordFromSections P) S ≤ 2 := by
  unfold eVariationOn
  apply iSup_le
  intro q
  let g := chordFromSections P
  let u := q.2.1
  have hMono : Monotone u := q.2.2.1
  change (∑ i ∈ Finset.range q.1, edist (g (u (i + 1))) (g (u i))) ≤ 2
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal (chord_section_sum_variation_le_two P hCone hInt u hMono q.1)).trans_eq (by norm_num)

lemma convex_horizontal_sections (C : Set (ℝ × ℝ)) (hC : Convex ℝ C) (a b x : ℝ) :
    (Set.ofPred (fun m : ℝ => (x, b + m * (x - a)) ∈ C)).OrdConnected := by
  let L : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap (x, b) (x, b + (x - a))
  have hL (m : ℝ) : L m = (x, b + m * (x - a)) := by
    dsimp only [L]
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;> simp <;> ring
  have hEq : Set.ofPred (fun m : ℝ => (x, b + m * (x - a)) ∈ C) = L ⁻¹' C := by
    ext m
    simp [hL]
  rw [hEq]
  exact (hC.affine_preimage L).ordConnected

private lemma eVariation_mul_le_of_unit {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x ∈ S, |f x| ≤ 1) (hg : ∀ x ∈ S, |g x| ≤ 1) :
    eVariationOn (fun x => f x * g x) S ≤ eVariationOn f S + eVariationOn g S := by
  unfold eVariationOn at ⊢
  apply iSup_le
  intro p
  let u := p.2.1
  have hu : Monotone u := p.2.2.1
  have hmem : ∀ i, u i ∈ S := p.2.2.2
  change (∑ i ∈ Finset.range p.1, edist (f (u (i + 1)) * g (u (i + 1))) (f (u i) * g (u i))) ≤ _
  have hStep (i : ℕ) : edist (f (u (i + 1)) * g (u (i + 1))) (f (u i) * g (u i)) ≤
      edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i)) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.dist_eq]
    calc |f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i)|
        = |(f (u (i + 1)) - f (u i)) * g (u (i + 1)) + f (u i) * (g (u (i + 1)) - g (u i))| := by
          congr 1; ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ |f (u (i + 1)) - f (u i)| * 1 + 1 * |g (u (i + 1)) - g (u i)| :=
                add_le_add (mul_le_mul_of_nonneg_left (hg _ (hmem _)) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (hf _ (hmem _)) (abs_nonneg _))
          _ = _ := by rw [mul_one, one_mul]
  refine (Finset.sum_le_sum fun i _ => hStep i).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (eVariationOn.sum_le (f := f) hu hmem)
    (eVariationOn.sum_le (f := g) hu hmem)

private lemma chordFromSections_unit (P : ℝ → ℝ → Prop) (s : ℝ)
    (hInt : IntervalIntegrable (fun x => rayIndicator (P x s)) volume 0 1) :
    |chordFromSections P s| ≤ 1 := by
  have hNonneg : 0 ≤ chordFromSections P s :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => (rayIndicator_bounds (P x s)).1
  rw [abs_of_nonneg hNonneg]
  calc _ ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) hInt intervalIntegrable_const
        (fun x _ => (rayIndicator_bounds (P x s)).2)
    _ = _ := by simp [intervalIntegral.integral_const]

private lemma rayIndicator_intervalIntegrable (C : Set (ℝ × ℝ))
    (hC : MeasurableSet C) (a b s : ℝ) :
    IntervalIntegrable (fun x => rayIndicator ((x, b + s * (x - a)) ∈ C)) volume 0 1 := by
  let L : ℝ → ℝ × ℝ := fun x => (x, b + s * (x - a))
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hPre := hC.preimage hL.measurable
  have hEq : (fun x => rayIndicator ((x, b + s * (x - a)) ∈ C)) = (L ⁻¹' C).indicator (fun _ => 1) := by
    funext x
    by_cases hx : L x ∈ C <;> simp [rayIndicator, L] at hx ⊢ <;> simp [hx]
  rw [hEq]
  have hConst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  exact ⟨hConst.1.indicator hPre, hConst.2.indicator hPre⟩

private lemma pH_indicator_eq_chord (C : Set (ℝ × ℝ))
    (hBox : ∀ z ∈ C, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (a b s : ℝ) :
    NoThreeInLine.pH (C.indicator fun _ => 1) a b s =
      chordFromSections (fun x m => (x, b + m * (x - a)) ∈ C) s := by
  have hExtend (z : ℝ × ℝ) : NoThreeInLine.extendZero (C.indicator fun _ => 1) z = rayIndicator (z ∈ C) := by
    by_cases hz : z ∈ C
    · simp [NoThreeInLine.extendZero, rayIndicator, hz, hBox _ hz]
    · simp [NoThreeInLine.extendZero, rayIndicator, hz]
  unfold NoThreeInLine.pH chordFromSections
  simp only [hExtend]

set_option maxHeartbeats 600000 in
/-- Uniform total variation ≤ 4 of the actual horizontal chord-product integrand for two convex cells. -/
theorem pH_indicator_product_eVariation_le_four (C₁ C₂ : Set (ℝ × ℝ))
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hMeas₁ : MeasurableSet C₁) (hMeas₂ : MeasurableSet C₂)
    (hBox₁ : ∀ z ∈ C₁, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (hBox₂ : ∀ z ∈ C₂, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (a b : ℝ) (S : Set ℝ) :
    eVariationOn (fun s => NoThreeInLine.pH (C₁.indicator fun _ => 1) a b s *
      NoThreeInLine.pH (C₂.indicator fun _ => 1) a b s) S ≤ 4 := by
  let P₁ := fun x m : ℝ => (x, b + m * (x - a)) ∈ C₁
  let P₂ := fun x m : ℝ => (x, b + m * (x - a)) ∈ C₂
  have hI₁ : ∀ s, IntervalIntegrable (fun x => rayIndicator (P₁ x s)) volume 0 1 :=
    rayIndicator_intervalIntegrable C₁ hMeas₁ a b
  have hI₂ : ∀ s, IntervalIntegrable (fun x => rayIndicator (P₂ x s)) volume 0 1 :=
    rayIndicator_intervalIntegrable C₂ hMeas₂ a b
  simp only [pH_indicator_eq_chord C₁ hBox₁, pH_indicator_eq_chord C₂ hBox₂]
  have hV₁ := chord_eVariation_le_two P₁ (convex_horizontal_sections C₁ hC₁ a b) hI₁ S
  have hV₂ := chord_eVariation_le_two P₂ (convex_horizontal_sections C₂ hC₂ a b) hI₂ S
  exact (eVariation_mul_le_of_unit (fun s _ => chordFromSections_unit P₁ s (hI₁ s))
    (fun s _ => chordFromSections_unit P₂ s (hI₂ s))).trans ((add_le_add hV₁ hV₂).trans_eq (by norm_num))

lemma pH_indicator_measurable_and_unit (C : Set (ℝ × ℝ))
    (hC : MeasurableSet C) (hBox : ∀ z ∈ C, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (a b : ℝ) :
    Measurable (NoThreeInLine.pH (C.indicator fun _ => 1) a b) ∧
      ∀ s, |NoThreeInLine.pH (C.indicator fun _ => 1) a b s| ≤ 1 := by
  simp only [funext (pH_indicator_eq_chord C hBox a b)]
  refine ⟨?_, fun s => chordFromSections_unit _ s (rayIndicator_intervalIntegrable C hC a b s)⟩
  let L : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, b + z.1 * (z.2 - a))
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hP : Measurable (fun z : ℝ × ℝ => rayIndicator ((z.2, b + z.1 * (z.2 - a)) ∈ C)) := by
    change Measurable (fun z => rayIndicator (z ∈ L ⁻¹' C))
    have hEq : (fun z => rayIndicator (z ∈ L ⁻¹' C)) =
        (L ⁻¹' C).piecewise (fun _ => (1 : ℝ)) (fun _ => 0) := by
      funext z
      by_cases hz : z ∈ L ⁻¹' C <;> simp [rayIndicator, Set.piecewise, hz]
    rw [hEq]
    exact measurable_const.piecewise (hC.preimage hL.measurable) measurable_const
  change Measurable (fun s => ∫ x in (0 : ℝ)..1, rayIndicator ((x, b + s * (x - a)) ∈ C))
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (hP.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable

private lemma transposeIndicator (C : Set (ℝ × ℝ)) :
    (Prod.swap ⁻¹' C).indicator (fun _ => (1 : ℝ)) = (fun z => C.indicator (fun _ => 1) z.swap) := by
  funext z
  by_cases hz : z.swap ∈ C <;> simp [Set.indicator, hz]

/-- Both horizontal (`vertical = false`) and vertical (`vertical = true`) cell-pair chord-product
    integrands satisfy all bounded-variation Möbius quadrature premises uniformly (`TV ≤ 4`, `|g| ≤ 1`). -/
theorem sector_indicator_product_bv (vertical : Bool) (C₁ C₂ : Set (ℝ × ℝ))
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hMeas₁ : MeasurableSet C₁) (hMeas₂ : MeasurableSet C₂)
    (hBox₁ : ∀ z ∈ C₁, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (hBox₂ : ∀ z ∈ C₂, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (a b : ℝ) (S : Set ℝ) :
    let p := if vertical then NoThreeInLine.pV else NoThreeInLine.pH
    let g := fun s => p (C₁.indicator fun _ => 1) a b s * p (C₂.indicator fun _ => 1) a b s
    eVariationOn g S ≤ 4 ∧ (∀ s, |g s| ≤ 1) ∧ ∀ u v, IntervalIntegrable g volume u v := by
  have hH (A B : Set (ℝ × ℝ)) (hA : Convex ℝ A) (hB : Convex ℝ B)
      (hmA : MeasurableSet A) (hmB : MeasurableSet B)
      (hbA : ∀ z ∈ A, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
      (hbB : ∀ z ∈ B, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
      (x y : ℝ) :
      let g := fun s => NoThreeInLine.pH (A.indicator fun _ => 1) x y s *
        NoThreeInLine.pH (B.indicator fun _ => 1) x y s
      eVariationOn g S ≤ 4 ∧ (∀ s, |g s| ≤ 1) ∧ ∀ u v, IntervalIntegrable g volume u v := by
    intro g
    obtain ⟨hmHA, hHA⟩ := pH_indicator_measurable_and_unit A hmA hbA x y
    obtain ⟨hmHB, hHB⟩ := pH_indicator_measurable_and_unit B hmB hbB x y
    have hBd (s : ℝ) : |g s| ≤ 1 := by
      dsimp only [g]
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hHA s) (hHB s) (abs_nonneg _) zero_le_one
    refine ⟨pH_indicator_product_eVariation_le_four A B hA hB hmA hmB hbA hbB x y S, hBd, ?_⟩
    intro u v
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume u v := intervalIntegrable_const
    have hm : Measurable g := hmHA.mul hmHB
    rw [intervalIntegrable_iff] at hc ⊢
    exact hc.integrable.mono hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hBd s)
  cases vertical
  · exact hH C₁ C₂ hC₁ hC₂ hMeas₁ hMeas₂ hBox₁ hBox₂ a b
  · let L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
    have hL : (L : ℝ × ℝ → ℝ × ℝ) = Prod.swap := rfl
    have hConv (C : Set (ℝ × ℝ)) (hC : Convex ℝ C) : Convex ℝ (Prod.swap ⁻¹' C) := by
      rw [← hL]
      exact hC.affine_preimage L
    have hBox (C : Set (ℝ × ℝ)) (hC : ∀ z ∈ C, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) :
        ∀ z ∈ Prod.swap ⁻¹' C, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
      intro z hz
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hC z.swap hz
      exact ⟨h₃, h₄, h₁, h₂⟩
    have hV := hH (Prod.swap ⁻¹' C₁) (Prod.swap ⁻¹' C₂) (hConv C₁ hC₁) (hConv C₂ hC₂)
      (hMeas₁.preimage measurable_swap) (hMeas₂.preimage measurable_swap) (hBox C₁ hBox₁) (hBox C₂ hBox₂) b a
    have hSwap (C : Set (ℝ × ℝ)) :
        NoThreeInLine.pH ((Prod.swap ⁻¹' C).indicator fun _ => 1) b a =
          NoThreeInLine.pV (C.indicator fun _ => 1) a b := by
      rw [transposeIndicator]
      exact funext (NoThreeInLine.pH_swap (C.indicator fun _ => 1) b a)
    dsimp only at hV ⊢
    simpa only [hSwap, if_pos trivial] using hV

/-! ### 2. Full-Cutoff Primitive Sector Comparison -/

def slopeNums (q : ℕ) : Finset ℤ :=
  (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun p => Nat.gcd q p.natAbs = 1)

lemma primSlopeSum_diff_eq_sum {g : ℝ → ℝ} {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) :
    primSlopeSum g n - primSlopeSum g R =
      ∑ q ∈ Finset.Ioc R n, ∑ p ∈ slopeNums q, g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2 := by
  have hUnion : Finset.Icc 1 n = Finset.Icc 1 R ∪ Finset.Ioc R n := by
    ext q
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hDisj : Disjoint (Finset.Icc 1 R) (Finset.Ioc R n) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    exact (not_lt_of_ge (Finset.mem_Icc.mp hq₁).2) (Finset.mem_Ioc.mp hq₂).1
  unfold primSlopeSum
  conv_lhs => rw [hUnion, Finset.sum_union hDisj]
  rw [add_sub_cancel_left]
  rfl

lemma slopeNums_card_le {q : ℕ} (hq : 1 ≤ q) : ((slopeNums q).card : ℝ) ≤ 3 * (q : ℝ) := by
  have hIcc : (Finset.Icc (-(q : ℤ)) (q : ℤ)).card = 2 * q + 1 := by
    rw [Int.card_Icc]
    omega
  have hN : (slopeNums q).card ≤ 3 * q :=
    (Finset.card_filter_le _ _).trans (hIcc ▸ (by omega))
  exact_mod_cast hN

/-- Summing a per-line lattice rounding error `K * (n / q + 1)` up to the full cutoff `n` costs `≤ 6 K n²`. -/
theorem rounded_sector_sum_error (g : ℝ → ℝ) (cnt : ℕ → ℤ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n)
    (hRound : ∀ q ∈ Finset.Ioc R n, ∀ p ∈ slopeNums q,
      |cnt q p - (n : ℝ) ^ 2 * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)| ≤ K * ((n : ℝ) / (q : ℝ) + 1)) :
    |(∑ q ∈ Finset.Ioc R n, ∑ p ∈ slopeNums q, cnt q p) -
      (n : ℝ) ^ 2 * (primSlopeSum g n - primSlopeSum g R)| ≤ 6 * K * (n : ℝ) ^ 2 := by
  rw [primSlopeSum_diff_eq_sum hR hRn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hEach (q : ℕ) (hq : q ∈ Finset.Ioc R n) :
      |(∑ p ∈ slopeNums q, cnt q p) - (n : ℝ) ^ 2 *
        ∑ p ∈ slopeNums q, g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2| ≤ 6 * K * (n : ℝ) := by
    have hqN := Finset.mem_Ioc.mp hq
    have hq1 : 1 ≤ q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    have hQle : (q : ℝ) ≤ n := by exact_mod_cast hqN.2
    have hRatio : 1 ≤ (n : ℝ) / (q : ℝ) := (le_div_iff₀ hqR).mpr (by simpa using hQle)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hRound q hq)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (3 * (q : ℝ)) * (K * ((n : ℝ) / (q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (slopeNums_card_le hq1) (by positivity)
      _ ≤ (3 * (q : ℝ)) * (K * (2 * ((n : ℝ) / (q : ℝ)))) := by gcongr; linarith
      _ = _ := by field_simp [hqR.ne']; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hEach).trans ?_)
  have hCard : ((Finset.Ioc R n).card : ℝ) ≤ n := by
    have hSub : Finset.Ioc R n ⊆ Finset.Icc 1 n := by
      intro q hq
      have h := Finset.mem_Ioc.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have h := Finset.card_le_card hSub
    rw [Nat.card_Icc] at h
    exact_mod_cast (show (Finset.Ioc R n).card ≤ n by omega)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) * (6 * K * (n : ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

private lemma log_le_two_sqrt_local {r : ℝ} (hr : 1 ≤ r) : Real.log r ≤ 2 * Real.sqrt r := by
  have hr0 : 0 < r := by linarith
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hr0)
  rw [Real.log_sqrt hr0.le] at hs
  linarith

private lemma log_remainder_le_six {r : ℝ} (hr : 1 ≤ r) :
    (1 + Real.log r) * Real.log r / r ≤ 6 := by
  have hr0 : 0 < r := by linarith
  have hlog0 := Real.log_nonneg hr
  have hs0 := Real.sqrt_nonneg r
  have hs2 := Real.sq_sqrt hr0.le
  have hlog := log_le_two_sqrt_local hr
  have hsr : Real.sqrt r ≤ r := by
    have h1 : 1 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hr0.le).mpr (by simpa using hr)
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 h1)]
  have hl2 : (Real.log r) ^ 2 ≤ 4 * r := by
    nlinarith [mul_le_mul hlog hlog hlog0 (by positivity)]
  exact (div_le_iff₀ hr0).mpr (by nlinarith)

lemma primSlopeSum_bv_uniform_error {g : ℝ → ℝ} {R : ℕ} (hR : 1 ≤ R)
    (hV : eVariationOn g (Set.Icc (-1 : ℝ) 1) ≤ 4)
    (hInt : ∀ a b, IntervalIntegrable g volume a b)
    (hBd : ∀ s, |g s| ≤ 1) :
    |primSlopeSum g R - (6 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, g s) * Real.log R| ≤ 56 := by
  let I := ∫ s in (-1 : ℝ)..1, g s
  have hI : |I| ≤ 2 := by
    unfold I
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc (∫ s in (-1 : ℝ)..1, |g s|) ≤ ∫ _s in (-1 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hInt _ _).abs intervalIntegrable_const
            (fun s _ => hBd s)
      _ = _ := by norm_num [intervalIntegral.integral_const]
  have hBV : BoundedVariationOn g (Set.Icc (-1 : ℝ) 1) :=
    ne_top_of_le_ne_top (by simp) hV
  have hVr : (eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal ≤ 4 := by
    simpa using ENNReal.toReal_mono (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hV
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRem := mul_le_mul (show 2 * |I| ≤ 4 by linarith) (log_remainder_le_six hRR)
    (show 0 ≤ (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) by
      have := Real.log_nonneg hRR; positivity) (by norm_num : (0 : ℝ) ≤ 4)
  refine (thm_mobius_continuum_bv hBV (by norm_num : 0 ≤ (1 : ℝ))
    (fun a b _ _ => hInt a b) (fun s _ => hBd s) hR).trans ?_
  change 6 * |I| + 4 * ((eVariationOn g _).toReal + 1) +
    2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) ≤ 56
  have hEq : 2 * |I| * (1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ) =
    (2 * |I|) * ((1 + Real.log (R : ℝ)) * Real.log (R : ℝ) / (R : ℝ)) := by ring
  rw [hEq]
  linarith

/-- Normalized primitive-sector comparison at exact cutoffs `n` and `R`, error `(3K + 56) / ln n`. -/
theorem normalized_sector_comparison (g : ℝ → ℝ) (cnt : ℕ → ℤ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hn : 1 < n)
    (hV : eVariationOn g (Set.Icc (-1 : ℝ) 1) ≤ 4)
    (hInt : ∀ a b, IntervalIntegrable g volume a b) (hBd : ∀ s, |g s| ≤ 1)
    (hRound : ∀ q ∈ Finset.Ioc R n, ∀ p ∈ slopeNums q,
      |cnt q p - (n : ℝ) ^ 2 * (g ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)| ≤ K * ((n : ℝ) / (q : ℝ) + 1)) :
    |(∑ q ∈ Finset.Ioc R n, ∑ p ∈ slopeNums q, cnt q p) / (2 * (n : ℝ) ^ 2 * Real.log n) -
      (3 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, g s) * ((Real.log n - Real.log R) / Real.log n)| ≤
        (3 * K + 56) / Real.log n := by
  let T := ∑ q ∈ Finset.Ioc R n, ∑ p ∈ slopeNums q, cnt q p
  let A := (6 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, g s)
  let D := primSlopeSum g n - primSlopeSum g R
  let L := Real.log n - Real.log R
  have hNR : (1 : ℝ) < n := by exact_mod_cast hn
  have hLog : 0 < Real.log (n : ℝ) := Real.log_pos hNR
  have hN2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hDen : 0 < 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
  have hP := rounded_sector_sum_error g cnt hK hR hRn hRound
  have hA : |D - A * L| ≤ 112 := by
    have hEq : D - A * L = (primSlopeSum g n - A * Real.log n) - (primSlopeSum g R - A * Real.log R) := by
      dsimp only [D, L]; ring
    rw [hEq]
    have hN := primSlopeSum_bv_uniform_error (hR.trans hRn) hV hInt hBd
    have hLower := primSlopeSum_bv_uniform_error hR hV hInt hBd
    change |primSlopeSum g n - A * Real.log n| ≤ 56 at hN
    change |primSlopeSum g R - A * Real.log R| ≤ 56 at hLower
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have hSplit : T - (n : ℝ) ^ 2 * (A * L) = (T - (n : ℝ) ^ 2 * D) + (n : ℝ) ^ 2 * (D - A * L) := by ring
  have hTot : |T - (n : ℝ) ^ 2 * (A * L)| ≤ (6 * K + 112) * (n : ℝ) ^ 2 := by
    rw [hSplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hN2]
    change |T - (n : ℝ) ^ 2 * D| ≤ 6 * K * (n : ℝ) ^ 2 at hP
    nlinarith [mul_le_mul_of_nonneg_left hA hN2.le]
  have hNorm : T / (2 * (n : ℝ) ^ 2 * Real.log n) -
      (3 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, g s) * ((Real.log n - Real.log R) / Real.log n) =
      (T - (n : ℝ) ^ 2 * (A * L)) / (2 * (n : ℝ) ^ 2 * Real.log n) := by
    dsimp only [A, L]
    field_simp [hLog.ne', hN2.ne']
    <;> ring
  change |T / (2 * (n : ℝ) ^ 2 * Real.log n) - _| ≤ _
  rw [hNorm, abs_div, abs_of_pos hDen]
  calc _ ≤ ((6 * K + 112) * (n : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2 * Real.log n) :=
      div_le_div_of_nonneg_right hTot hDen.le
    _ = _ := by field_simp [hLog.ne', hN2.ne']; ring

/-! ### 3. Half-Open Convex Section Lattice Progression Rounding -/

noncomputable def progressionIndices (J : Set ℝ) (x h : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Icc (Int.ceil ((sInf J - x) / h)) (Int.floor ((sSup J - x) / h))).filter
    (fun i : ℤ => x + h * (i : ℝ) ∈ J)

private lemma connected_interval_sandwich (J : Set ℝ) (hJ : J.OrdConnected)
    (hB : BddBelow J) (hA : BddAbove J) (hN : J.Nonempty) :
    Set.Ioo (sInf J) (sSup J) ⊆ J ∧ J ⊆ Set.Icc (sInf J) (sSup J) := by
  refine ⟨?_, fun z hz => ⟨csInf_le hB hz, le_csSup hA hz⟩⟩
  rintro z ⟨h₁, h₂⟩
  obtain ⟨l, hl, hlz⟩ := (csInf_lt_iff hB hN).mp h₁
  obtain ⟨r, hr, hzr⟩ := (lt_csSup_iff hA hN).mp h₂
  exact hJ.out hl hr ⟨hlz.le, hzr.le⟩

private lemma indicator_integral_eq_length (J : Set ℝ) (hM : MeasurableSet J)
    (hS : J ⊆ Set.Icc (0 : ℝ) 1) (hJ : J.OrdConnected) (hN : J.Nonempty) :
    (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) = sSup J - sInf J := by
  have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
  have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
  have hLo : 0 ≤ sInf J := le_csInf hN fun _ hz => (hS hz).1
  have hHi : sSup J ≤ 1 := csSup_le hN fun _ hz => (hS hz).2
  have hOrd : sInf J ≤ sSup J := csInf_le_csSup hN hB hA
  obtain ⟨hInside, hOutside⟩ := connected_interval_sandwich J hJ hB hA hN
  have hIn : Set.Ioo (sInf J) (sSup J) ⊆ J ∩ Set.Ioc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨hInside hz, hLo.trans_lt hz.1, hz.2.le.trans hHi⟩
  have hOut : J ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (sInf J) (sSup J) :=
    fun _ hz => hOutside hz.1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_indicator_const 1 hM,
    measureReal_restrict_apply hM, smul_eq_mul, mul_one]
  have hUpper := measureReal_mono (μ := volume) hOut (by rw [Real.volume_Icc]; simp)
  have hLower := measureReal_mono (μ := volume) hIn
    (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hOut))
  simp only [measureReal_def, Real.volume_Ioo, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hOrd)] at hUpper hLower
  exact le_antisymm hUpper hLower

/-- The selected indices are exactly the lattice progression points of a bounded convex section. -/
theorem mem_progressionIndices_iff {J : Set ℝ} (hS : J ⊆ Set.Icc (0 : ℝ) 1)
    {x h : ℝ} (hh : 0 < h) {i : ℤ} :
    i ∈ progressionIndices J x h ↔ x + h * (i : ℝ) ∈ J := by
  classical
  unfold progressionIndices
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
  have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh]
  constructor
  · have := csInf_le hB hi
    linarith
  · have := le_csSup hA hi
    linarith

set_option maxHeartbeats 500000 in
/-- Chord count rounding for ANY measurable bounded convex section (including half-open, empty, singleton). -/
theorem progression_card_sub_integral_le_three (J : Set ℝ) (hM : MeasurableSet J)
    (hS : J ⊆ Set.Icc (0 : ℝ) 1) (hJ : J.OrdConnected) (x h : ℝ) (hh : 0 < h) :
    |((progressionIndices J x h).card : ℝ) -
      (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) / h| ≤ 3 := by
  classical
  by_cases hN : J.Nonempty
  · have hB : BddBelow J := ⟨0, fun z hz => (hS hz).1⟩
    have hA : BddAbove J := ⟨1, fun z hz => (hS hz).2⟩
    have hOrd : sInf J ≤ sSup J := csInf_le_csSup hN hB hA
    have hIn := (connected_interval_sandwich J hJ hB hA hN).1
    let a := (sInf J - x) / h
    let b := (sSup J - x) / h
    let C := Finset.Icc (Int.ceil a) (Int.floor b)
    let F := progressionIndices J x h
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
      rw [div_lt_iff₀ hh] at hLoR
      rw [lt_div_iff₀ hh] at hHiR
      exact (mem_progressionIndices_iff hS hh).mpr (hIn ⟨by linarith, by linarith⟩)
    have hUp : F.card ≤ C.card := Finset.card_le_card hC1
    have hLow : C.card ≤ F.card + 2 := by
      have h₁ := Finset.pred_card_le_card_erase (s := C) (a := Int.ceil a)
      have h₂ := Finset.pred_card_le_card_erase (s := C.erase (Int.ceil a)) (a := Int.floor b)
      have h₃ := Finset.card_le_card hC2
      omega
    have hRound := NoThreeInLine.Geometry.lattice_interval_card_sub_len_le_one
      (show a ≤ b from div_le_div_of_nonneg_right (sub_le_sub_right hOrd _) hh.le)
    change |(C.card : ℝ) - (b - a)| ≤ 1 at hRound
    have hUpR : (F.card : ℝ) ≤ C.card := by exact_mod_cast hUp
    have hLowR : (C.card : ℝ) ≤ (F.card : ℝ) + 2 := by exact_mod_cast hLow
    have hEq : b - a = (sSup J - sInf J) / h := by dsimp only [a, b]; ring
    rw [indicator_integral_eq_length J hM hS hJ hN, ← hEq, abs_le]
    rw [abs_le] at hRound
    change -3 ≤ (F.card : ℝ) - (b - a) ∧ (F.card : ℝ) - (b - a) ≤ 3
    constructor <;> linarith [hRound.1, hRound.2]
  · have hEmpty : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hN
    subst J
    simp [progressionIndices]

private lemma erased_card_error {V : Type*} [DecidableEq V] (A : Finset V) (v : V) (x : ℝ)
    (h : |(A.card : ℝ) - x| ≤ 3) : |((A.erase v).card : ℝ) - x| ≤ 4 := by
  have h₁ : ((A.erase v).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_erase_le (s := A) (a := v)
  have h₂ : (A.card : ℝ) ≤ ((A.erase v).card : ℝ) + 1 := by
    exact_mod_cast (show A.card ≤ (A.erase v).card + 1 by
      have := Finset.pred_card_le_card_erase (s := A) (a := v)
      omega)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

set_option maxHeartbeats 500000 in
/-- Counting ordered noncentral distinct pairs on a line increases the chord-rounding error only by `29 L`. -/
theorem distinct_offcenter_pairs_rounding {V : Type*} [DecidableEq V] (A B : Finset V) (v : V)
    {L a b : ℝ} (hL : 1 ≤ L) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hA : |(A.card : ℝ) - L * a| ≤ 3) (hB : |(B.card : ℝ) - L * b| ≤ 3) :
    let G := ((A.erase v) ×ˢ (B.erase v)).filter fun wz => wz.1 ≠ wz.2
    |(G.card : ℝ) - L ^ 2 * (a * b)| ≤ 29 * L := by
  intro G
  let C := A.erase v
  let D := B.erase v
  let diag := (C ×ˢ D).filter fun wz => wz.1 = wz.2
  have hPart : G.card + diag.card = C.card * D.card := by
    rw [← Finset.card_product]
    have h := Finset.card_filter_add_card_filter_not (s := C ×ˢ D) (p := fun wz => wz.1 ≠ wz.2)
    simpa [G, C, D, diag] using h
  have hDiag : diag.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hpEq := (Finset.mem_filter.mp hp).2
      have hqEq := (Finset.mem_filter.mp hq).2
      exact Prod.ext heq (hpEq.symm.trans (heq.trans hqEq))
  have hC := erased_card_error A v (L * a) hA
  have hD := erased_card_error B v (L * b) hB
  have hL0 : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans hL
  have hLa : L * a ≤ L := mul_le_of_le_one_right hL0 ha₁
  have hLb : L * b ≤ L := mul_le_of_le_one_right hL0 hb₁
  have hC5 : (C.card : ℝ) ≤ 5 * L := by
    have := (abs_le.mp hC).2
    dsimp only [C]
    linarith
  have hD5 : (D.card : ℝ) ≤ 5 * L := by
    have := (abs_le.mp hD).2
    dsimp only [D]
    linarith
  have hProd : |(C.card : ℝ) * (D.card : ℝ) - L ^ 2 * (a * b)| ≤ 24 * L := by
    have hEq : (C.card : ℝ) * (D.card : ℝ) - L ^ 2 * (a * b) =
        ((C.card : ℝ) - L * a) * (D.card : ℝ) + L * a * ((D.card : ℝ) - L * b) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ((C.card : ℝ) - L * a) (D.card : ℝ),
      abs_mul (L * a) ((D.card : ℝ) - L * b),
      abs_of_nonneg (Nat.cast_nonneg D.card : 0 ≤ (D.card : ℝ)), abs_of_nonneg (mul_nonneg hL0 ha₀)]
    have hOne := mul_le_mul hC hD5 (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have hTwo := mul_le_mul hLa hD (abs_nonneg _) hL0
    linarith
  have hDg : (diag.card : ℝ) ≤ C.card := by exact_mod_cast hDiag
  have hPartR : (G.card : ℝ) + diag.card = (C.card : ℝ) * D.card := by exact_mod_cast hPart
  have hEq : (G.card : ℝ) - L ^ 2 * (a * b) = ((C.card : ℝ) * D.card - L ^ 2 * (a * b)) + -(diag.card : ℝ) := by linarith
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg (diag.card : ℝ), abs_of_nonneg (Nat.cast_nonneg diag.card : 0 ≤ (diag.card : ℝ))]
  linarith

/-! ### 4. Exact Band-3 Sector Partition & Full Pair Comparison for Convex Unit-Square Cells -/

/-- Lattice points in `[0, n)²` whose normalized coordinates `(p.1 / n, p.2 / n)` lie in `C`. -/
noncomputable def latticeCellPts (n : ℕ) (C : Set (ℝ × ℝ)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) ∈ C

/-- Ordered Band-3 collinear pairs `(w, z) ∈ S₁ × S₂` with `v, w, z` distinct, collinear, and
    `RB2 < r_∞(primVec (w - v))` (definitionally identical to `ConcretePaperProcess.band3CollinearPairs`). -/
noncomputable def band3OrderedPairs {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n)
    (S₁ S₂ : Finset (Fin n × Fin n)) : ℕ :=
  ((S₁ ×ˢ S₂).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear ((v.1.1 : ℤ), (v.2.1 : ℤ)) ((wz.1.1.1 : ℤ), (wz.1.2.1 : ℤ)) ((wz.2.1.1 : ℤ), (wz.2.2.1 : ℤ)) ∧
    RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))).card

private def intLineParamB3 (e p : ℤ × ℤ) : ℤ :=
  Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2

private lemma primitive_det_zero_param {e p : ℤ × ℤ} (he : IsPrimitiveVec e)
    (hp : det2 e p = 0) : (intLineParamB3 e p * e.1, intLineParamB3 e p * e.2) = p := by
  have hb := Int.gcd_eq_gcd_ab e.1 e.2
  change (Int.gcd e.1 e.2) = 1 at he
  rw [he] at hb; norm_num at hb
  unfold det2 at hp
  refine Prod.ext ?_ ?_
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.1 = p.1
    linear_combination - p.1 * hb + Int.gcdB e.1 e.2 * hp
  · change (Int.gcdA e.1 e.2 * p.1 + Int.gcdB e.1 e.2 * p.2) * e.2 = p.2
    linear_combination - p.2 * hb - Int.gcdA e.1 e.2 * hp

private lemma rInfVec_smul_eq (k : ℤ) (e : ℤ × ℤ) :
    rInfVec (k * e.1, k * e.2) = k.natAbs * rInfVec e := by
  simp [rInfVec, Int.natAbs_mul, Nat.mul_max_mul_left]

private lemma rInfVec_primVec_smul {k : ℤ} (hk : k ≠ 0) {e : ℤ × ℤ} (he : IsPrimitiveVec e) :
    rInfVec (primVec (k * e.1, k * e.2)) = rInfVec e := by
  have hGcd : gcdVec (k * e.1, k * e.2) = k.natAbs := by
    unfold gcdVec
    dsimp only
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
    change k.natAbs * Nat.gcd e.1.natAbs e.2.natAbs = k.natAbs
    rw [he, mul_one]
  unfold primVec
  rw [hGcd]
  dsimp only
  have h1 : ((k * e.1) / (k.natAbs : ℤ)).natAbs = e.1.natAbs := by
    have hDvd : (k.natAbs : ℤ) ∣ k * e.1 := dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) _
    rw [Int.natAbs_ediv_of_dvd hDvd, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_div_right _ (Int.natAbs_pos.mpr hk)
  have h2 : ((k * e.2) / (k.natAbs : ℤ)).natAbs = e.2.natAbs := by
    have hDvd : (k.natAbs : ℤ) ∣ k * e.2 := dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) _
    rw [Int.natAbs_ediv_of_dvd hDvd, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_div_right _ (Int.natAbs_pos.mpr hk)
  unfold rInfVec
  rw [h1, h2]

private lemma primitive_det_zero_eq_or_neg {e₁ e₂ : ℤ × ℤ}
    (h₁ : IsPrimitiveVec e₁) (h₂ : IsPrimitiveVec e₂) (hDet : det2 e₁ e₂ = 0) :
    e₂ = e₁ ∨ e₂ = (-e₁.1, -e₁.2) := by
  have hParam := primitive_det_zero_param h₁ hDet
  set k := intLineParamB3 e₁ e₂
  have hGcd2 : gcdVec e₂ = 1 := h₂
  rw [← hParam] at hGcd2
  have hGcdK : gcdVec (k * e₁.1, k * e₁.2) = k.natAbs := by
    unfold gcdVec; dsimp only
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
    change k.natAbs * Nat.gcd e₁.1.natAbs e₁.2.natAbs = k.natAbs
    rw [h₁, mul_one]
  rw [hGcdK] at hGcd2
  rcases Int.natAbs_eq_iff.mp hGcd2 with hk | hk
  · left; rw [hk] at hParam; simpa using hParam.symm
  · right; rw [hk] at hParam; simpa using hParam.symm

private lemma slopeNums_natAbs_lt {q : ℕ} (hq : 2 ≤ q) {p : ℤ} (hp : p ∈ slopeNums q) :
    p.natAbs < q := by
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hGcd⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hLo, hHi⟩
  have hLe : p.natAbs ≤ q := by omega
  by_contra hGe
  have hEq : p.natAbs = q := by omega
  rw [hEq, Nat.gcd_self] at hGcd
  omega

/-- Points of `A` lying on the lattice line through `v` in direction `e`. -/
def linePtsDir {n : ℕ} (v : Fin n × Fin n) (e : ℤ × ℤ)
    (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  A.filter fun w => det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0

/-- Ordered distinct off-center pairs `(w, z) ∈ A × B` lying on the line through `v` with direction `e`. -/
def sectorPairSet {n : ℕ} (v : Fin n × Fin n) (e : ℤ × ℤ)
    (A B : Finset (Fin n × Fin n)) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (((linePtsDir v e A).erase v) ×ˢ ((linePtsDir v e B).erase v)).filter fun wz => wz.1 ≠ wz.2

private lemma sectorPairSet_disjoint_of_det_ne_zero {n : ℕ} (v : Fin n × Fin n)
    {e₁ e₂ : ℤ × ℤ} (hDet : det2 e₁ e₂ ≠ 0) (A B : Finset (Fin n × Fin n)) :
    Disjoint (sectorPairSet v e₁ A B) (sectorPairSet v e₂ A B) := by
  rw [Finset.disjoint_left]
  intro wz h1 h2
  have hw1 := Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
  have hw2 := Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hd1 := (Finset.mem_filter.mp hw1.2).2
  have hd2 := (Finset.mem_filter.mp hw2.2).2
  set dx : ℤ := (wz.1.1.1 : ℤ) - (v.1.1 : ℤ)
  set dy : ℤ := (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)
  have hNotZero : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    apply hw1.1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  unfold det2 at hd1 hd2 hDet
  dsimp only at hd1 hd2
  apply hDet
  rcases hNotZero with hdx | hdy
  · have hMul : dx * (e₁.1 * e₂.2 - e₁.2 * e₂.1) = 0 := by linear_combination e₂.1 * hd1 - e₁.1 * hd2
    exact (mul_eq_zero.mp hMul).resolve_left hdx
  · have hMul : dy * (e₁.1 * e₂.2 - e₁.2 * e₂.1) = 0 := by linear_combination e₂.2 * hd1 - e₁.2 * hd2
    exact (mul_eq_zero.mp hMul).resolve_left hdy

set_option maxHeartbeats 800000 in
/-- Exact disjoint decomposition of `band3OrderedPairs` into horizontal and vertical primitive sectors. -/
theorem band3OrderedPairs_eq_sector_sums {n RB2 : ℕ} (hRB2 : 1 ≤ RB2) (hLe : RB2 ≤ n)
    (v : Fin n × Fin n) (A B : Finset (Fin n × Fin n)) :
    band3OrderedPairs RB2 v A B =
      (∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, (sectorPairSet v ((q : ℤ), p) A B).card) +
      (∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, (sectorPairSet v (p, (q : ℤ)) A B).card) := by
  let T := (A ×ˢ B).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear ((v.1.1 : ℤ), (v.2.1 : ℤ)) ((wz.1.1.1 : ℤ), (wz.1.2.1 : ℤ)) ((wz.2.1.1 : ℤ), (wz.2.2.1 : ℤ)) ∧
    RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))
  let Hq := fun q => (slopeNums q).biUnion fun p => sectorPairSet v ((q : ℤ), p) A B
  let Vq := fun q => (slopeNums q).biUnion fun p => sectorPairSet v (p, (q : ℤ)) A B
  let H := (Finset.Ioc RB2 n).biUnion Hq
  let V := (Finset.Ioc RB2 n).biUnion Vq
  have hPrimH : ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q, IsPrimitiveVec ((q : ℤ), p) := by
    intro q _ p hp
    unfold IsPrimitiveVec
    simpa [Int.natAbs_natCast] using (Finset.mem_filter.mp hp).2
  have hPrimV : ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q, IsPrimitiveVec (p, (q : ℤ)) := by
    intro q _ p hp
    unfold IsPrimitiveVec
    rw [Nat.gcd_comm]
    simpa [Int.natAbs_natCast] using (Finset.mem_filter.mp hp).2
  have hDetHH : ∀ q₁ ∈ Finset.Ioc RB2 n, ∀ p₁ ∈ slopeNums q₁,
      ∀ q₂ ∈ Finset.Ioc RB2 n, ∀ p₂ ∈ slopeNums q₂,
      (q₁ ≠ q₂ ∨ p₁ ≠ p₂) → det2 ((q₁ : ℤ), p₁) ((q₂ : ℤ), p₂) ≠ 0 := by
    intro q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ hNe hZero
    rcases primitive_det_zero_eq_or_neg (hPrimH q₁ hq₁ p₁ hp₁) (hPrimH q₂ hq₂ p₂ hp₂) hZero with hEq | hNeg
    · have hqEq : q₁ = q₂ := by have := congrArg Prod.fst hEq; omega
      have hpEq : p₁ = p₂ := (congrArg Prod.snd hEq).symm
      rcases hNe with h | h <;> exact h (by assumption)
    · have := congrArg Prod.fst hNeg
      have hq1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp hq₁).1; omega
      have hq2 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp hq₂).1; omega
      omega
  have hDetVV : ∀ q₁ ∈ Finset.Ioc RB2 n, ∀ p₁ ∈ slopeNums q₁,
      ∀ q₂ ∈ Finset.Ioc RB2 n, ∀ p₂ ∈ slopeNums q₂,
      (q₁ ≠ q₂ ∨ p₁ ≠ p₂) → det2 (p₁, (q₁ : ℤ)) (p₂, (q₂ : ℤ)) ≠ 0 := by
    intro q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ hNe hZero
    rcases primitive_det_zero_eq_or_neg (hPrimV q₁ hq₁ p₁ hp₁) (hPrimV q₂ hq₂ p₂ hp₂) hZero with hEq | hNeg
    · have hqEq : q₁ = q₂ := by have := congrArg Prod.snd hEq; omega
      have hpEq : p₁ = p₂ := (congrArg Prod.fst hEq).symm
      rcases hNe with h | h <;> exact h (by assumption)
    · have := congrArg Prod.snd hNeg
      have hq1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp hq₁).1; omega
      have hq2 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp hq₂).1; omega
      omega
  have hDetHV : ∀ q₁ ∈ Finset.Ioc RB2 n, ∀ p₁ ∈ slopeNums q₁,
      ∀ q₂ ∈ Finset.Ioc RB2 n, ∀ p₂ ∈ slopeNums q₂,
      det2 ((q₁ : ℤ), p₁) (p₂, (q₂ : ℤ)) ≠ 0 := by
    intro q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ hZero
    have h1 : p₁.natAbs < q₁ := slopeNums_natAbs_lt (by have := (Finset.mem_Ioc.mp hq₁).1; omega) hp₁
    have h2 : p₂.natAbs < q₂ := slopeNums_natAbs_lt (by have := (Finset.mem_Ioc.mp hq₂).1; omega) hp₂
    rcases primitive_det_zero_eq_or_neg (hPrimH q₁ hq₁ p₁ hp₁) (hPrimV q₂ hq₂ p₂ hp₂) hZero with hEq | hNeg
    · have hf := congrArg Prod.fst hEq
      have hs := congrArg Prod.snd hEq
      have : p₂.natAbs = q₁ := by omega
      have : q₂ = p₁.natAbs := by omega
      omega
    · have hf := congrArg Prod.fst hNeg
      have hs := congrArg Prod.snd hNeg
      have : p₂.natAbs = q₁ := by omega
      have : q₂ = p₁.natAbs := by omega
      omega
  have hDisjHV : Disjoint H V := by
    rw [Finset.disjoint_biUnion_left]
    intro q₁ hq₁
    rw [Finset.disjoint_biUnion_left]
    intro p₁ hp₁
    rw [Finset.disjoint_biUnion_right]
    intro q₂ hq₂
    rw [Finset.disjoint_biUnion_right]
    intro p₂ hp₂
    exact sectorPairSet_disjoint_of_det_ne_zero v (hDetHV q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂) A B
  have hCardH : H.card = ∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, (sectorPairSet v ((q : ℤ), p) A B).card := by
    dsimp only [H, Hq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.card_biUnion]
      intro p₁ hp₁ p₂ hp₂ hNe
      exact sectorPairSet_disjoint_of_det_ne_zero v (hDetHH q hq p₁ hp₁ q hq p₂ hp₂ (Or.inr hNe)) A B
    · intro q₁ hq₁ q₂ hq₂ hNe
      change Disjoint _ _
      rw [Finset.disjoint_biUnion_left]
      intro p₁ hp₁
      rw [Finset.disjoint_biUnion_right]
      intro p₂ hp₂
      exact sectorPairSet_disjoint_of_det_ne_zero v (hDetHH q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ (Or.inl hNe)) A B
  have hCardV : V.card = ∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, (sectorPairSet v (p, (q : ℤ)) A B).card := by
    dsimp only [V, Vq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.card_biUnion]
      intro p₁ hp₁ p₂ hp₂ hNe
      exact sectorPairSet_disjoint_of_det_ne_zero v (hDetVV q hq p₁ hp₁ q hq p₂ hp₂ (Or.inr hNe)) A B
    · intro q₁ hq₁ q₂ hq₂ hNe
      change Disjoint _ _
      rw [Finset.disjoint_biUnion_left]
      intro p₁ hp₁
      rw [Finset.disjoint_biUnion_right]
      intro p₂ hp₂
      exact sectorPairSet_disjoint_of_det_ne_zero v (hDetVV q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ (Or.inl hNe)) A B
  have hMemHelper : ∀ (e : ℤ × ℤ) (he : IsPrimitiveVec e) (hR : RB2 < rInfVec e) (wz : (Fin n × Fin n) × (Fin n × Fin n)),
      wz ∈ sectorPairSet v e A B → wz ∈ T := by
    intro e he hR wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, hNeWZ⟩
    rcases Finset.mem_product.mp hProd with ⟨hwE, hzE⟩
    rcases Finset.mem_erase.mp hwE with ⟨hwNeV, hwLine⟩
    rcases Finset.mem_erase.mp hzE with ⟨hzNeV, hzLine⟩
    rcases Finset.mem_filter.mp hwLine with ⟨hwA, hDetW⟩
    rcases Finset.mem_filter.mp hzLine with ⟨hzB, hDetZ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwA, hzB⟩, hwNeV.symm, hzNeV.symm, hNeWZ, ?_, ?_⟩
    · rw [collinear_iff_det2_eq_zero]
      have hPw := primitive_det_zero_param he hDetW
      have hPz := primitive_det_zero_param he hDetZ
      rw [← hPw, ← hPz, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    · have hPw := primitive_det_zero_param he hDetW
      have hkNe : intLineParamB3 e ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_mul] at hPw
        apply hwNeV
        have h1 := congrArg Prod.fst hPw
        have h2 := congrArg Prod.snd hPw
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [← hPw, rInfVec_primVec_smul hkNe he]
      exact hR
  have hEqSet : T = H ∪ V := by
    ext wz
    constructor
    · intro hT
      rcases Finset.mem_filter.mp hT with ⟨hProd, hvNeW, hvNeZ, hwNeZ, hColl, hR⟩
      rcases Finset.mem_product.mp hProd with ⟨hwA, hzB⟩
      set dw : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
      set dz : ℤ × ℤ := ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ))
      have hdwNe : dw ≠ (0, 0) := by
        intro h0
        apply hvNeW
        have h1 := congrArg Prod.fst h0
        have h2 := congrArg Prod.snd h0
        dsimp only [dw] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      set e0 := primVec dw
      have he0 : IsPrimitiveVec e0 := isPrimitiveVec_primVec hdwNe
      have hMulE0 := mul_primVec_eq dw
      have hGcdPos : 0 < gcdVec dw := gcdVec_pos_of_ne_zero hdwNe
      have hRInfLe : rInfVec e0 ≤ n := by
        have hDwLe : rInfVec dw ≤ n := by
          unfold rInfVec dw; dsimp only
          have h1 := wz.1.1.isLt; have h2 := v.1.isLt
          have h3 := wz.1.2.isLt; have h4 := v.2.isLt
          exact max_le (by omega) (by omega)
        have hEqR : rInfVec dw = gcdVec dw * rInfVec e0 := by
          conv_lhs => rw [← hMulE0]
          simpa [Int.natAbs_natCast] using rInfVec_smul_eq (gcdVec dw : ℤ) e0
        have : rInfVec e0 ≤ gcdVec dw * rInfVec e0 := Nat.le_mul_of_pos_left _ hGcdPos
        omega
      have hDetE0W : det2 e0 dw = 0 := by
        conv_rhs => rw [← mul_zero (gcdVec dw : ℤ)]
        have h := det2_smul_right (gcdVec dw : ℤ) e0 e0
        rw [hMulE0, det2_self, mul_zero] at h
        exact h
      have hDetE0Z : det2 e0 dz = 0 := by
        have hCollDet : det2 dw dz = 0 := (collinear_iff_det2_eq_zero _ _ _).mp hColl
        rw [← hMulE0, det2_smul_left] at hCollDet
        exact (mul_eq_zero.mp hCollDet).resolve_left (by exact_mod_cast hGcdPos.ne')
      have hNeAbs : e0.1.natAbs ≠ e0.2.natAbs := by
        intro hEqA
        have hG : Nat.gcd e0.1.natAbs e0.2.natAbs = 1 := he0
        rw [hEqA, Nat.gcd_self] at hG
        have hRInf : rInfVec e0 = e0.2.natAbs := by unfold rInfVec; rw [hEqA, max_self]
        omega
      rw [Finset.mem_union]
      rcases lt_or_gt_of_ne hNeAbs with hLt | hGt
      · -- Vertical sector: e0.1.natAbs < e0.2.natAbs
        right
        set q := e0.2.natAbs
        have hqR : rInfVec e0 = q := by unfold rInfVec; exact max_eq_right hLt.le
        have hqMem : q ∈ Finset.Ioc RB2 n := Finset.mem_Ioc.mpr ⟨hqR ▸ hR, hqR ▸ hRInfLe⟩
        refine Finset.mem_biUnion.mpr ⟨q, hqMem, ?_⟩
        by_cases hPos : 0 ≤ e0.2
        · have he2 : (q : ℤ) = e0.2 := Int.natAbs_of_nonneg hPos
          have hpMem : e0.1 ∈ slopeNums q := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Nat.gcd_comm]; exact he0⟩
          refine Finset.mem_biUnion.mpr ⟨e0.1, hpMem, ?_⟩
          have heEq : (e0.1, (q : ℤ)) = e0 := Prod.ext rfl he2
          rw [heEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hvNeW.symm, Finset.mem_filter.mpr ⟨hwA, hDetE0W⟩⟩,
             Finset.mem_erase.mpr ⟨hvNeZ.symm, Finset.mem_filter.mpr ⟨hzB, hDetE0Z⟩⟩⟩, hwNeZ⟩
        · have he2 : (q : ℤ) = -e0.2 := by omega
          have hpMem : -e0.1 ∈ slopeNums q := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Int.natAbs_neg, Nat.gcd_comm]; exact he0⟩
          refine Finset.mem_biUnion.mpr ⟨-e0.1, hpMem, ?_⟩
          have hDetW' : det2 (-e0.1, (q : ℤ)) dw = 0 := by rw [he2]; unfold det2 at hDetE0W ⊢; dsimp only at hDetE0W ⊢; linarith
          have hDetZ' : det2 (-e0.1, (q : ℤ)) dz = 0 := by rw [he2]; unfold det2 at hDetE0Z ⊢; dsimp only at hDetE0Z ⊢; linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hvNeW.symm, Finset.mem_filter.mpr ⟨hwA, hDetW'⟩⟩,
             Finset.mem_erase.mpr ⟨hvNeZ.symm, Finset.mem_filter.mpr ⟨hzB, hDetZ'⟩⟩⟩, hwNeZ⟩
      · -- Horizontal sector: e0.2.natAbs < e0.1.natAbs
        left
        set q := e0.1.natAbs
        have hqR : rInfVec e0 = q := by unfold rInfVec; exact max_eq_left hGt.le
        have hqMem : q ∈ Finset.Ioc RB2 n := Finset.mem_Ioc.mpr ⟨hqR ▸ hR, hqR ▸ hRInfLe⟩
        refine Finset.mem_biUnion.mpr ⟨q, hqMem, ?_⟩
        by_cases hPos : 0 ≤ e0.1
        · have he1 : (q : ℤ) = e0.1 := Int.natAbs_of_nonneg hPos
          have hpMem : e0.2 ∈ slopeNums q := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he0⟩
          refine Finset.mem_biUnion.mpr ⟨e0.2, hpMem, ?_⟩
          have heEq : ((q : ℤ), e0.2) = e0 := Prod.ext he1 rfl
          rw [heEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hvNeW.symm, Finset.mem_filter.mpr ⟨hwA, hDetE0W⟩⟩,
             Finset.mem_erase.mpr ⟨hvNeZ.symm, Finset.mem_filter.mpr ⟨hzB, hDetE0Z⟩⟩⟩, hwNeZ⟩
        · have he1 : (q : ℤ) = -e0.1 := by omega
          have hpMem : -e0.2 ∈ slopeNums q := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Int.natAbs_neg]; exact he0⟩
          refine Finset.mem_biUnion.mpr ⟨-e0.2, hpMem, ?_⟩
          have hDetW' : det2 ((q : ℤ), -e0.2) dw = 0 := by rw [he1]; unfold det2 at hDetE0W ⊢; dsimp only at hDetE0W ⊢; linarith
          have hDetZ' : det2 ((q : ℤ), -e0.2) dz = 0 := by rw [he1]; unfold det2 at hDetE0Z ⊢; dsimp only at hDetE0Z ⊢; linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hvNeW.symm, Finset.mem_filter.mpr ⟨hwA, hDetW'⟩⟩,
             Finset.mem_erase.mpr ⟨hvNeZ.symm, Finset.mem_filter.mpr ⟨hzB, hDetZ'⟩⟩⟩, hwNeZ⟩
    · intro hUV
      rcases Finset.mem_union.mp hUV with hH | hV
      · rcases Finset.mem_biUnion.mp hH with ⟨q, hq, hHq⟩
        rcases Finset.mem_biUnion.mp hHq with ⟨p, hp, hwz⟩
        have hLt : p.natAbs < q := slopeNums_natAbs_lt (by have := (Finset.mem_Ioc.mp hq).1; omega) hp
        have hRInf : RB2 < rInfVec ((q : ℤ), p) := by
          unfold rInfVec; rw [Int.natAbs_natCast, max_eq_left hLt.le]; exact (Finset.mem_Ioc.mp hq).1
        exact hMemHelper ((q : ℤ), p) (hPrimH q hq p hp) hRInf wz hwz
      · rcases Finset.mem_biUnion.mp hV with ⟨q, hq, hVq⟩
        rcases Finset.mem_biUnion.mp hVq with ⟨p, hp, hwz⟩
        have hLt : p.natAbs < q := slopeNums_natAbs_lt (by have := (Finset.mem_Ioc.mp hq).1; omega) hp
        have hRInf : RB2 < rInfVec (p, (q : ℤ)) := by
          unfold rInfVec; rw [Int.natAbs_natCast, max_eq_right hLt.le]; exact (Finset.mem_Ioc.mp hq).1
        exact hMemHelper (p, (q : ℤ)) (hPrimV q hq p hp) hRInf wz hwz
  change T.card = _
  rw [hEqSet, Finset.card_union_of_disjoint hDisjHV, hCardH, hCardV]

private lemma linePtsDir_card_eq_progression_H {n : ℕ} (hn : 0 < n) (v : Fin n × Fin n)
    {q : ℕ} (hq : 1 ≤ q) {p : ℤ} (hPrim : IsPrimitiveVec ((q : ℤ), p))
    (C : Set (ℝ × ℝ)) (hBox : C ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    let a : ℝ := (v.1.1 : ℝ) / (n : ℝ)
    let b : ℝ := (v.2.1 : ℝ) / (n : ℝ)
    let s : ℝ := (p : ℝ) / (q : ℝ)
    let J : Set ℝ := {t : ℝ | (t, b + s * (t - a)) ∈ C}
    (linePtsDir v ((q : ℤ), p) (latticeCellPts n C)).card =
      (progressionIndices J a ((q : ℝ) / (n : ℝ))).card := by
  intro a b s J
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hhPos : (0 : ℝ) < (q : ℝ) / (n : ℝ) := div_pos hqPos hnPos
  have hJSub : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hBox ht).1.1, (hBox ht).1.2.le⟩
  apply Finset.card_bij (fun w _ => intLineParamB3 ((q : ℤ), p) ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)))
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwC, hDet⟩
    have hMemC : ((w.1.1 : ℝ) / (n : ℝ), (w.2.1 : ℝ) / (n : ℝ)) ∈ C := (Finset.mem_filter.mp hwC).2
    have hParam := primitive_det_zero_param hPrim hDet
    set i := intLineParamB3 ((q : ℤ), p) ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ))
    have hX : (w.1.1 : ℤ) = (v.1.1 : ℤ) + i * (q : ℤ) := by have := congrArg Prod.fst hParam; dsimp only at this; omega
    have hY : (w.2.1 : ℤ) = (v.2.1 : ℤ) + i * p := by have := congrArg Prod.snd hParam; dsimp only at this; omega
    have hXR : (w.1.1 : ℝ) / (n : ℝ) = a + ((q : ℝ) / (n : ℝ)) * (i : ℝ) := by
      have h1 : (w.1.1 : ℝ) = (v.1.1 : ℝ) + (i : ℝ) * (q : ℝ) := by exact_mod_cast hX
      rw [h1]; dsimp only [a]; ring
    have hYR : (w.2.1 : ℝ) / (n : ℝ) = b + s * ((a + ((q : ℝ) / (n : ℝ)) * (i : ℝ)) - a) := by
      have h2 : (w.2.1 : ℝ) = (v.2.1 : ℝ) + (i : ℝ) * (p : ℝ) := by exact_mod_cast hY
      rw [h2]; dsimp only [a, b, s]; field_simp [hqPos.ne', hnPos.ne']; ring
    rw [mem_progressionIndices_iff hJSub hhPos]
    change (a + ((q : ℝ) / (n : ℝ)) * (i : ℝ), b + s * ((a + ((q : ℝ) / (n : ℝ)) * (i : ℝ)) - a)) ∈ C
    rwa [← hYR, ← hXR]
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hP₁ := primitive_det_zero_param hPrim (Finset.mem_filter.mp hw₁).2
    have hP₂ := primitive_det_zero_param hPrim (Finset.mem_filter.mp hw₂).2
    rw [hEq] at hP₁
    have hEqP := hP₁.symm.trans hP₂
    have h1 := congrArg Prod.fst hEqP
    have h2 := congrArg Prod.snd hEqP
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro i hi
    have hInC : (a + ((q : ℝ) / (n : ℝ)) * (i : ℝ), b + s * ((a + ((q : ℝ) / (n : ℝ)) * (i : ℝ)) - a)) ∈ C :=
      (mem_progressionIndices_iff hJSub hhPos).mp hi
    have hBoxPt := hBox hInC
    set wxZ : ℤ := (v.1.1 : ℤ) + i * (q : ℤ)
    set wyZ : ℤ := (v.2.1 : ℤ) + i * p
    have hXEq : a + ((q : ℝ) / (n : ℝ)) * (i : ℝ) = (wxZ : ℝ) / (n : ℝ) := by
      dsimp only [a, wxZ]; push_cast; ring
    have hYEq : b + s * ((a + ((q : ℝ) / (n : ℝ)) * (i : ℝ)) - a) = (wyZ : ℝ) / (n : ℝ) := by
      dsimp only [a, b, s, wyZ]; push_cast; field_simp [hqPos.ne', hnPos.ne']; ring
    rw [hYEq, hXEq] at hBoxPt hInC
    have hwx0 : 0 ≤ wxZ := by
      have h0 : (0 : ℝ) ≤ (wxZ : ℝ) := by
        have := (div_nonneg_iff.mp hBoxPt.1.1)
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      exact_mod_cast h0
    have hwxLt : wxZ < (n : ℤ) := by
      have h1 : (wxZ : ℝ) < (n : ℝ) := (div_lt_one hnPos).mp hBoxPt.1.2
      exact_mod_cast h1
    have hwy0 : 0 ≤ wyZ := by
      have h0 : (0 : ℝ) ≤ (wyZ : ℝ) := by
        have := (div_nonneg_iff.mp hBoxPt.2.1)
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      exact_mod_cast h0
    have hwyLt : wyZ < (n : ℤ) := by
      have h1 : (wyZ : ℝ) < (n : ℝ) := (div_lt_one hnPos).mp hBoxPt.2.2
      exact_mod_cast h1
    let w : Fin n × Fin n := (⟨wxZ.toNat, by omega⟩, ⟨wyZ.toNat, by omega⟩)
    have hw1 : (w.1.1 : ℤ) = wxZ := Int.toNat_of_nonneg hwx0
    have hw2 : (w.2.1 : ℤ) = wyZ := Int.toNat_of_nonneg hwy0
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, ?_⟩, ?_⟩
    · have h1 : (w.1.1 : ℝ) = (wxZ : ℝ) := by exact_mod_cast hw1
      have h2 : (w.2.1 : ℝ) = (wyZ : ℝ) := by exact_mod_cast hw2
      simpa only [h1, h2] using hInC
    · unfold det2; dsimp only; rw [hw1, hw2]; dsimp only [wxZ, wyZ]; ring
    · have hDet : det2 ((q : ℤ), p) ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
        unfold det2; dsimp only; rw [hw1, hw2]; dsimp only [wxZ, wyZ]; ring
      have hP := primitive_det_zero_param hPrim hDet
      have h1 : intLineParamB3 ((q : ℤ), p) ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) * (q : ℤ) =
          (w.1.1 : ℤ) - (v.1.1 : ℤ) := congrArg Prod.fst hP
      have hqNe : (q : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hqNe (by rw [h1, hw1]; dsimp only [wxZ]; ring)

private lemma linePtsDir_card_eq_progression_V {n : ℕ} (hn : 0 < n) (v : Fin n × Fin n)
    {q : ℕ} (hq : 1 ≤ q) {p : ℤ} (hPrim : IsPrimitiveVec (p, (q : ℤ)))
    (C : Set (ℝ × ℝ)) (hBox : C ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    let a : ℝ := (v.1.1 : ℝ) / (n : ℝ)
    let b : ℝ := (v.2.1 : ℝ) / (n : ℝ)
    let s : ℝ := (p : ℝ) / (q : ℝ)
    let J : Set ℝ := {t : ℝ | (a + s * (t - b), t) ∈ C}
    (linePtsDir v (p, (q : ℤ)) (latticeCellPts n C)).card =
      (progressionIndices J b ((q : ℝ) / (n : ℝ))).card := by
  intro a b s J
  have hPrimSwap : IsPrimitiveVec ((q : ℤ), p) := by
    unfold IsPrimitiveVec at hPrim ⊢; rw [Nat.gcd_comm]; exact hPrim
  have hBoxSwap : Prod.swap ⁻¹' C ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ hxy
    have h := hBox hxy
    exact ⟨h.2, h.1⟩
  have hCardSwap :
      (linePtsDir v (p, (q : ℤ)) (latticeCellPts n C)).card =
      (linePtsDir v.swap ((q : ℤ), p) (latticeCellPts n (Prod.swap ⁻¹' C))).card := by
    apply Finset.card_bij (fun w _ => w.swap)
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwC, hDet⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwC).2⟩, ?_⟩
      unfold det2 at hDet ⊢; dsimp only [Prod.swap] at hDet ⊢; linarith
    · intro w₁ _ w₂ _ hEq; exact Prod.swap_injective hEq
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwC, hDet⟩
      refine ⟨w.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, Prod.swap_swap w⟩
      · simpa using (Finset.mem_filter.mp hwC).2
      · unfold det2 at hDet ⊢; dsimp only [Prod.swap] at hDet ⊢; linarith
  rw [hCardSwap]
  simpa only [a, b, s, J, Set.mem_preimage, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] using
    linePtsDir_card_eq_progression_H hn v.swap hq hPrimSwap (Prod.swap ⁻¹' C) hBoxSwap

set_option maxHeartbeats 900000 in
/-- **Uniform Normalized Band-3 Collinear Pair Comparison for Any Two Measurable Convex Cells**:
    For ANY `1 ≤ RB2 ≤ n` (`1 < n`), ANY `v : Fin n × Fin n`, and ANY measurable convex
    `C₁, C₂ ⊆ [0, 1)²`, the normalized Band-3 collinear pair count matches the continuum
    chord-product integral up to `286 / ln n` — independent of `RB2`, `M_dir`, and `v`! -/
theorem band3OrderedPairs_normalized_approx {n RB2 : ℕ} (hRB2 : 1 ≤ RB2) (hLe : RB2 ≤ n)
    (hn : 1 < n) (v : Fin n × Fin n) (C₁ C₂ : Set (ℝ × ℝ))
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hMeas₁ : MeasurableSet C₁) (hMeas₂ : MeasurableSet C₂)
    (hBox₁ : C₁ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
    (hBox₂ : C₂ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    let a : ℝ := (v.1.1 : ℝ) / (n : ℝ)
    let b : ℝ := (v.2.1 : ℝ) / (n : ℝ)
    let gH := fun s => NoThreeInLine.pH (C₁.indicator fun _ => 1) a b s *
      NoThreeInLine.pH (C₂.indicator fun _ => 1) a b s
    let gV := fun s => NoThreeInLine.pV (C₁.indicator fun _ => 1) a b s *
      NoThreeInLine.pV (C₂.indicator fun _ => 1) a b s
    |(band3OrderedPairs RB2 v (latticeCellPts n C₁) (latticeCellPts n C₂) : ℝ) /
        (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) -
      (3 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, (gH s + gV s)) *
        ((Real.log (n : ℝ) - Real.log (RB2 : ℝ)) / Real.log (n : ℝ))| ≤
      286 / Real.log (n : ℝ) := by
  intro a b gH gV
  have hnPos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hDenPos : 0 < 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
  have hClBox₁ : ∀ z ∈ C₁, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz =>
    ⟨(hBox₁ hz).1.1, (hBox₁ hz).1.2.le, (hBox₁ hz).2.1, (hBox₁ hz).2.2.le⟩
  have hClBox₂ : ∀ z ∈ C₂, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz =>
    ⟨(hBox₂ hz).1.1, (hBox₂ hz).1.2.le, (hBox₂ hz).2.1, (hBox₂ hz).2.2.le⟩
  have hBVH := sector_indicator_product_bv false C₁ C₂ hC₁ hC₂ hMeas₁ hMeas₂ hClBox₁ hClBox₂ a b (Set.Icc (-1 : ℝ) 1)
  have hBVV := sector_indicator_product_bv true C₁ C₂ hC₁ hC₂ hMeas₁ hMeas₂ hClBox₁ hClBox₂ a b (Set.Icc (-1 : ℝ) 1)
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hBVH hBVV
  -- Helper: rounding bound on a single horizontal line (q, p)
  have hLineH : ∀ (C : Set (ℝ × ℝ)), Convex ℝ C → MeasurableSet C →
      (C ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) →
      ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q,
      |((linePtsDir v ((q : ℤ), p) (latticeCellPts n C)).card : ℝ) -
        ((n : ℝ) / (q : ℝ)) * NoThreeInLine.pH (C.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ))| ≤ 3 := by
    intro C hC hM hBox q hq p hp
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hPrim : IsPrimitiveVec ((q : ℤ), p) := by
      unfold IsPrimitiveVec; simpa [Int.natAbs_natCast] using (Finset.mem_filter.mp hp).2
    let s : ℝ := (p : ℝ) / (q : ℝ)
    let J : Set ℝ := {t : ℝ | (t, b + s * (t - a)) ∈ C}
    rw [linePtsDir_card_eq_progression_H hnPos v hq1 hPrim C hBox]
    have hL : Continuous (fun t : ℝ => (t, b + s * (t - a))) := by fun_prop
    have hJM : MeasurableSet J := hM.preimage hL.measurable
    have hJSub : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨(hBox ht).1.1, (hBox ht).1.2.le⟩
    have hJConn : J.OrdConnected := by
      let L : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap (0, b - s * a) (1, b + s * (1 - a))
      have hLA : ∀ t : ℝ, L t = (t, b + s * (t - a)) := fun t => by
        dsimp only [L]; rw [AffineMap.lineMap_apply_module']; apply Prod.ext <;> simp <;> ring
      have hJEq : J = L ⁻¹' C := by ext t; simp [J, hLA]
      rw [hJEq]; exact (hC.affine_preimage L).ordConnected
    have hIntEq : (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) =
        NoThreeInLine.pH (C.indicator fun _ => 1) a b s := by
      unfold NoThreeInLine.pH
      congr 1 with t
      by_cases ht : (t, b + s * (t - a)) ∈ C
      · have hb := hBox ht
        simp [J, Set.indicator, NoThreeInLine.extendZero, ht, hb.1.1, hb.1.2.le, hb.2.1, hb.2.2.le]
      · simp [J, Set.indicator, NoThreeInLine.extendZero, ht]
    have hProg := progression_card_sub_integral_le_three J hJM hJSub hJConn a ((q : ℝ) / (n : ℝ))
      (div_pos hqPos hnR)
    rw [hIntEq, div_div_eq_mul_div] at hProg
    have hEqM : (n : ℝ) / (q : ℝ) * NoThreeInLine.pH (C.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) =
        NoThreeInLine.pH (C.indicator fun _ => 1) a b s * (n : ℝ) / (q : ℝ) := by dsimp only [s]; ring
    rw [hEqM]
    exact hProg
  -- Helper: rounding bound on a single vertical line (p, q)
  have hLineV : ∀ (C : Set (ℝ × ℝ)), Convex ℝ C → MeasurableSet C →
      (C ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) →
      ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q,
      |((linePtsDir v (p, (q : ℤ)) (latticeCellPts n C)).card : ℝ) -
        ((n : ℝ) / (q : ℝ)) * NoThreeInLine.pV (C.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ))| ≤ 3 := by
    intro C hC hM hBox q hq p hp
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hPrim : IsPrimitiveVec (p, (q : ℤ)) := by
      unfold IsPrimitiveVec; rw [Nat.gcd_comm]; simpa [Int.natAbs_natCast] using (Finset.mem_filter.mp hp).2
    let s : ℝ := (p : ℝ) / (q : ℝ)
    let J : Set ℝ := {t : ℝ | (a + s * (t - b), t) ∈ C}
    rw [linePtsDir_card_eq_progression_V hnPos v hq1 hPrim C hBox]
    have hL : Continuous (fun t : ℝ => (a + s * (t - b), t)) := by fun_prop
    have hJM : MeasurableSet J := hM.preimage hL.measurable
    have hJSub : J ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨(hBox ht).2.1, (hBox ht).2.2.le⟩
    have hJConn : J.OrdConnected := by
      let L : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap (a - s * b, 0) (a + s * (1 - b), 1)
      have hLA : ∀ t : ℝ, L t = (a + s * (t - b), t) := fun t => by
        dsimp only [L]; rw [AffineMap.lineMap_apply_module']; apply Prod.ext <;> simp <;> ring
      have hJEq : J = L ⁻¹' C := by ext t; simp [J, hLA]
      rw [hJEq]; exact (hC.affine_preimage L).ordConnected
    have hIntEq : (∫ t in (0 : ℝ)..1, J.indicator (fun _ => (1 : ℝ)) t) =
        NoThreeInLine.pV (C.indicator fun _ => 1) a b s := by
      unfold NoThreeInLine.pV
      congr 1 with t
      by_cases ht : (a + s * (t - b), t) ∈ C
      · have hb := hBox ht
        simp [J, Set.indicator, NoThreeInLine.extendZero, ht, hb.1.1, hb.1.2.le, hb.2.1, hb.2.2.le]
      · simp [J, Set.indicator, NoThreeInLine.extendZero, ht]
    have hProg := progression_card_sub_integral_le_three J hJM hJSub hJConn b ((q : ℝ) / (n : ℝ))
      (div_pos hqPos hnR)
    rw [hIntEq, div_div_eq_mul_div] at hProg
    have hEqM : (n : ℝ) / (q : ℝ) * NoThreeInLine.pV (C.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) =
        NoThreeInLine.pV (C.indicator fun _ => 1) a b s * (n : ℝ) / (q : ℝ) := by dsimp only [s]; ring
    rw [hEqM]
    exact hProg
  -- Apply normalized_sector_comparison to H and V separately with K = 29
  let cntH : ℕ → ℤ → ℝ := fun q p => ((sectorPairSet v ((q : ℤ), p) (latticeCellPts n C₁) (latticeCellPts n C₂)).card : ℝ)
  let cntV : ℕ → ℤ → ℝ := fun q p => ((sectorPairSet v (p, (q : ℤ)) (latticeCellPts n C₁) (latticeCellPts n C₂)).card : ℝ)
  have hRoundH : ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q,
      |cntH q p - (n : ℝ) ^ 2 * (gH ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)| ≤ 29 * ((n : ℝ) / (q : ℝ) + 1) := by
    intro q hq p hp
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hLGe1 : 1 ≤ (n : ℝ) / (q : ℝ) := (le_div_iff₀ hqPos).mpr (by rw [one_mul]; exact_mod_cast (Finset.mem_Ioc.mp hq).2)
    have hp1NN : 0 ≤ NoThreeInLine.pH (C₁.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
        unfold NoThreeInLine.extendZero; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        · exact le_rfl
    have hp2NN : 0 ≤ NoThreeInLine.pH (C₂.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
        unfold NoThreeInLine.extendZero; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        · exact le_rfl
    have hp1Le1 : NoThreeInLine.pH (C₁.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) ≤ 1 := by
      have := (pH_indicator_measurable_and_unit C₁ hMeas₁ hClBox₁ a b).2 ((p : ℝ) / (q : ℝ))
      rwa [abs_of_nonneg hp1NN] at this
    have hp2Le1 : NoThreeInLine.pH (C₂.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) ≤ 1 := by
      have := (pH_indicator_measurable_and_unit C₂ hMeas₂ hClBox₂ a b).2 ((p : ℝ) / (q : ℝ))
      rwa [abs_of_nonneg hp2NN] at this
    have hPair := distinct_offcenter_pairs_rounding
      (linePtsDir v ((q : ℤ), p) (latticeCellPts n C₁))
      (linePtsDir v ((q : ℤ), p) (latticeCellPts n C₂)) v hLGe1 hp1NN hp1Le1 hp2NN hp2Le1
      (hLineH C₁ hC₁ hMeas₁ hBox₁ q hq p hp) (hLineH C₂ hC₂ hMeas₂ hBox₂ q hq p hp)
    have hAlg : ((n : ℝ) / (q : ℝ)) ^ 2 * gH ((p : ℝ) / (q : ℝ)) =
        (n : ℝ) ^ 2 * (gH ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) := by
      field_simp [hqPos.ne']
    change |cntH q p - ((n : ℝ) / (q : ℝ)) ^ 2 * gH ((p : ℝ) / (q : ℝ))| ≤ 29 * ((n : ℝ) / (q : ℝ)) at hPair
    rw [hAlg] at hPair
    linarith
  have hRoundV : ∀ q ∈ Finset.Ioc RB2 n, ∀ p ∈ slopeNums q,
      |cntV q p - (n : ℝ) ^ 2 * (gV ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2)| ≤ 29 * ((n : ℝ) / (q : ℝ) + 1) := by
    intro q hq p hp
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hLGe1 : 1 ≤ (n : ℝ) / (q : ℝ) := (le_div_iff₀ hqPos).mpr (by rw [one_mul]; exact_mod_cast (Finset.mem_Ioc.mp hq).2)
    have hp1NN : 0 ≤ NoThreeInLine.pV (C₁.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
        unfold NoThreeInLine.extendZero; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        · exact le_rfl
    have hp2NN : 0 ≤ NoThreeInLine.pV (C₂.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
        unfold NoThreeInLine.extendZero; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        · exact le_rfl
    have hp1Le1 : NoThreeInLine.pV (C₁.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) ≤ 1 := by
      have hS := NoThreeInLine.pH_swap (C₁.indicator fun _ => 1) b a ((p : ℝ) / (q : ℝ))
      have hEqF : (fun q : ℝ × ℝ => C₁.indicator (fun _ => (1 : ℝ)) (q.2, q.1)) =
          (Prod.swap ⁻¹' C₁).indicator (fun _ => 1) := (transposeIndicator C₁).symm
      rw [hEqF] at hS
      have hBoxS : ∀ z ∈ Prod.swap ⁻¹' C₁, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz => by
        have h := hClBox₁ z.swap hz; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      have := (pH_indicator_measurable_and_unit (Prod.swap ⁻¹' C₁) (hMeas₁.preimage measurable_swap) hBoxS b a).2 ((p : ℝ) / (q : ℝ))
      rw [hS, abs_of_nonneg hp1NN] at this; exact this
    have hp2Le1 : NoThreeInLine.pV (C₂.indicator fun _ => 1) a b ((p : ℝ) / (q : ℝ)) ≤ 1 := by
      have hS := NoThreeInLine.pH_swap (C₂.indicator fun _ => 1) b a ((p : ℝ) / (q : ℝ))
      have hEqF : (fun q : ℝ × ℝ => C₂.indicator (fun _ => (1 : ℝ)) (q.2, q.1)) =
          (Prod.swap ⁻¹' C₂).indicator (fun _ => 1) := (transposeIndicator C₂).symm
      rw [hEqF] at hS
      have hBoxS : ∀ z ∈ Prod.swap ⁻¹' C₂, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz => by
        have h := hClBox₂ z.swap hz; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      have := (pH_indicator_measurable_and_unit (Prod.swap ⁻¹' C₂) (hMeas₂.preimage measurable_swap) hBoxS b a).2 ((p : ℝ) / (q : ℝ))
      rw [hS, abs_of_nonneg hp2NN] at this; exact this
    have hPair := distinct_offcenter_pairs_rounding
      (linePtsDir v (p, (q : ℤ)) (latticeCellPts n C₁))
      (linePtsDir v (p, (q : ℤ)) (latticeCellPts n C₂)) v hLGe1 hp1NN hp1Le1 hp2NN hp2Le1
      (hLineV C₁ hC₁ hMeas₁ hBox₁ q hq p hp) (hLineV C₂ hC₂ hMeas₂ hBox₂ q hq p hp)
    have hAlg : ((n : ℝ) / (q : ℝ)) ^ 2 * gV ((p : ℝ) / (q : ℝ)) =
        (n : ℝ) ^ 2 * (gV ((p : ℝ) / (q : ℝ)) / (q : ℝ) ^ 2) := by
      field_simp [hqPos.ne']
    change |cntV q p - ((n : ℝ) / (q : ℝ)) ^ 2 * gV ((p : ℝ) / (q : ℝ))| ≤ 29 * ((n : ℝ) / (q : ℝ)) at hPair
    rw [hAlg] at hPair
    linarith
  have hCompH := normalized_sector_comparison gH cntH (by norm_num : (0 : ℝ) ≤ 29) hRB2 hLe hn
    hBVH.1 hBVH.2.2 hBVH.2.1 hRoundH
  have hCompV := normalized_sector_comparison gV cntV (by norm_num : (0 : ℝ) ≤ 29) hRB2 hLe hn
    hBVV.1 hBVV.2.2 hBVV.2.1 hRoundV
  have hPartR : (band3OrderedPairs RB2 v (latticeCellPts n C₁) (latticeCellPts n C₂) : ℝ) =
      (∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntH q p) +
      (∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntV q p) := by
    rw [band3OrderedPairs_eq_sector_sums hRB2 hLe v (latticeCellPts n C₁) (latticeCellPts n C₂)]
    push_cast; rfl
  have hIntAdd : (∫ s in (-1 : ℝ)..1, (gH s + gV s)) =
      (∫ s in (-1 : ℝ)..1, gH s) + (∫ s in (-1 : ℝ)..1, gV s) :=
    intervalIntegral.integral_add (hBVH.2.2 (-1) 1) (hBVV.2.2 (-1) 1)
  rw [hPartR, hIntAdd]
  have hSplit :
      ((∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntH q p) +
       (∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntV q p)) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) -
      (3 / Real.pi ^ 2) * ((∫ s in (-1 : ℝ)..1, gH s) + (∫ s in (-1 : ℝ)..1, gV s)) *
        ((Real.log (n : ℝ) - Real.log (RB2 : ℝ)) / Real.log (n : ℝ)) =
      ((∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntH q p) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) -
        (3 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, gH s) *
          ((Real.log (n : ℝ) - Real.log (RB2 : ℝ)) / Real.log (n : ℝ))) +
      ((∑ q ∈ Finset.Ioc RB2 n, ∑ p ∈ slopeNums q, cntV q p) / (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) -
        (3 / Real.pi ^ 2) * (∫ s in (-1 : ℝ)..1, gV s) *
          ((Real.log (n : ℝ) - Real.log (RB2 : ℝ)) / Real.log (n : ℝ))) := by ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ?_
  have hSumNum : (3 * (29 : ℝ) + 56) / Real.log (n : ℝ) + (3 * 29 + 56) / Real.log (n : ℝ) =
      286 / Real.log (n : ℝ) := by ring
  linarith

/-! ### 5. Explicit `O(√δ)` Angular `L¹` Modulus of Continuity for Axis-Aligned Rectangles -/

private lemma integral_indicator_Ico_eq (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (∫ t in (0 : ℝ)..1, (Set.Ico a b).indicator (fun _ => (1 : ℝ)) t) = max 0 (b - a) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_indicator_const 1 measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
      smul_eq_mul, mul_one]
  by_cases hab : a ≤ b
  · have hIn : Set.Ioo a b ⊆ Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1 := fun t ht =>
      ⟨⟨ht.1.le, ht.2⟩, ⟨lt_of_le_of_lt ha ht.1, ht.2.le.trans hb⟩⟩
    have hOut : Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc a b := fun t ht =>
      ⟨ht.1.1, ht.1.2.le⟩
    have hUp := measureReal_mono (μ := volume) hOut (by rw [Real.volume_Icc]; simp)
    have hLo := measureReal_mono (μ := volume) hIn
      (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hOut))
    simp only [measureReal_def, Real.volume_Ioo, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hUp hLo
    rw [max_eq_right (sub_nonneg.mpr hab)]
    exact le_antisymm hUp hLo
  · have hEmp : Set.Ico a b = ∅ := Set.Ico_eq_empty (not_lt.mpr (le_of_not_ge hab))
    rw [hEmp, Set.empty_inter, measureReal_empty, max_eq_left (by linarith)]

private lemma pH_rect_formula {x₁ x₂ y₁ y₂ x y s : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1) (hs : s ≠ 0) :
    let R := Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂
    NoThreeInLine.pH (R.indicator fun _ => 1) x y s =
      if 0 < s then
        max 0 (min x₂ (x + (y₂ - y) / s) - max x₁ (x + (y₁ - y) / s))
      else
        max 0 (min x₂ (x + (y₁ - y) / s) - max x₁ (x + (y₂ - y) / s)) := by
  intro R
  have hRBox : ∀ z ∈ R, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz =>
    ⟨hx₁.trans hz.1.1, hz.1.2.le.trans hx₂, hy₁.trans hz.2.1, hz.2.2.le.trans hy₂⟩
  have hEqInd : ∀ t : ℝ, NoThreeInLine.extendZero (R.indicator fun _ => 1) (t, y + s * (t - x)) =
      (if (t, y + s * (t - x)) ∈ R then (1 : ℝ) else 0) := fun t => by
    by_cases ht : (t, y + s * (t - x)) ∈ R
    · simp [NoThreeInLine.extendZero, Set.indicator, ht, hRBox _ ht]
    · simp [NoThreeInLine.extendZero, Set.indicator, ht]
  unfold NoThreeInLine.pH
  simp_rw [hEqInd]
  split_ifs with hPos
  · -- s > 0: y₁ ≤ y + s(t-x) < y₂ ↔ x + (y₁ - y)/s ≤ t < x + (y₂ - y)/s
    set A := max x₁ (x + (y₁ - y) / s)
    set B := min x₂ (x + (y₂ - y) / s)
    have hPt : ∀ t : ℝ, (if (t, y + s * (t - x)) ∈ R then (1 : ℝ) else 0) =
        (Set.Ico A B).indicator (fun _ => (1 : ℝ)) t := fun t => by
      have hIff : (t, y + s * (t - x)) ∈ R ↔ t ∈ Set.Ico A B := by
        simp only [R, Set.mem_prod, Set.mem_Ico, A, B, max_le_iff, lt_min_iff]
        have h1 : y₁ ≤ y + s * (t - x) ↔ x + (y₁ - y) / s ≤ t := by
          constructor <;> intro h
          · have : (y₁ - y) / s ≤ t - x := (div_le_iff₀ hPos).mpr (by linarith)
            linarith
          · have : y₁ - y ≤ (t - x) * s := (div_le_iff₀ hPos).mp (by linarith)
            linarith
        have h2 : y + s * (t - x) < y₂ ↔ t < x + (y₂ - y) / s := by
          constructor <;> intro h
          · have : t - x < (y₂ - y) / s := (lt_div_iff₀ hPos).mpr (by linarith)
            linarith
          · have : (t - x) * s < y₂ - y := (lt_div_iff₀ hPos).mp (by linarith)
            linarith
        tauto
      by_cases ht : t ∈ Set.Ico A B
      · rw [if_pos (hIff.mpr ht), Set.indicator_of_mem ht]
      · rw [if_neg (mt hIff.mp ht), Set.indicator_of_notMem ht]
    simp_rw [hPt]
    exact integral_indicator_Ico_eq A B (le_trans hx₁ (le_max_left _ _)) (le_trans (min_le_left _ _) hx₂)
  · -- s < 0: y₁ ≤ y + s(t-x) < y₂ ↔ x + (y₂ - y)/s < t ≤ x + (y₁ - y)/s
    have hNeg : s < 0 := lt_of_le_of_ne (not_lt.mp hPos) hs
    set A := max x₁ (x + (y₂ - y) / s)
    set B := min x₂ (x + (y₁ - y) / s)
    -- Almost everywhere equal to Ico A B (differs at most at the two endpoints A, B!)
    have hIn : Set.Ioo A B ⊆ {t : ℝ | (t, y + s * (t - x)) ∈ R} ∩ Set.Ioc (0 : ℝ) 1 := by
      rintro t ⟨hA, hB⟩
      have hA1 : x₁ < t := lt_of_le_of_lt (le_max_left _ _) hA
      have hA2 : x + (y₂ - y) / s < t := lt_of_le_of_lt (le_max_right _ _) hA
      have hB1 : t < x₂ := lt_of_lt_of_le hB (min_le_left _ _)
      have hB2 : t < x + (y₁ - y) / s := lt_of_lt_of_le hB (min_le_right _ _)
      have hyHi : y + s * (t - x) < y₂ := by
        have : (y₂ - y) / s < t - x := by linarith
        have hMul := (div_lt_iff_of_neg hNeg).mp this
        linarith
      have hyLo : y₁ ≤ y + s * (t - x) := by
        have : t - x < (y₁ - y) / s := by linarith
        have hMul := (lt_div_iff_of_neg hNeg).mp this
        linarith
      exact ⟨⟨⟨hA1.le, hB1⟩, ⟨hyLo, hyHi⟩⟩, ⟨lt_of_le_of_lt hx₁ hA1, hB1.le.trans hx₂⟩⟩
    have hOut : {t : ℝ | (t, y + s * (t - x)) ∈ R} ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc A B := by
      rintro t ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, _⟩
      refine ⟨max_le h1 ?_, le_min h2.le ?_⟩
      · have : (y₂ - y) / s < t - x := (div_lt_iff_of_neg hNeg).mpr (by linarith)
        linarith
      · have : t - x ≤ (y₁ - y) / s := (le_div_iff_of_neg hNeg).mpr (by linarith)
        linarith
    have hMeasS : MeasurableSet {t : ℝ | (t, y + s * (t - x)) ∈ R} :=
      (measurableSet_Ico.prod measurableSet_Ico).preimage (by fun_prop : Continuous fun t : ℝ => (t, y + s * (t - x))).measurable
    have hEqInd2 : (fun t => if (t, y + s * (t - x)) ∈ R then (1 : ℝ) else 0) =
        {t : ℝ | (t, y + s * (t - x)) ∈ R}.indicator (fun _ => (1 : ℝ)) := by
      funext t; by_cases ht : (t, y + s * (t - x)) ∈ R <;> simp [Set.indicator, ht]
    rw [hEqInd2, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_indicator_const 1 hMeasS, measureReal_restrict_apply hMeasS, smul_eq_mul, mul_one]
    by_cases hAB : A ≤ B
    · have hUp := measureReal_mono (μ := volume) hOut (by rw [Real.volume_Icc]; simp)
      have hLo := measureReal_mono (μ := volume) hIn
        (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hOut))
      simp only [measureReal_def, Real.volume_Ioo, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hAB)] at hUp hLo
      rw [max_eq_right (sub_nonneg.mpr hAB)]
      exact le_antisymm hUp hLo
    · have hEmpty : {t : ℝ | (t, y + s * (t - x)) ∈ R} ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro t ht
        have := hOut ht
        linarith [this.1, this.2]
      rw [hEmpty, measureReal_empty, max_eq_left (by linarith)]

private lemma abs_max0_min_max_shift {x₁ x₂ u₁ u₂ c : ℝ} :
    |max 0 (min x₂ (u₂ + c) - max x₁ (u₁ + c)) - max 0 (min x₂ u₂ - max x₁ u₁)| ≤ 2 * |c| := by
  have hMin : |min x₂ (u₂ + c) - min x₂ u₂| ≤ |c| := by
    rw [abs_le]; constructor <;>
    · have := le_abs_self c; have := neg_le_abs c
      rcases le_total x₂ (u₂ + c) with h1 | h1 <;> rcases le_total x₂ u₂ with h2 | h2 <;>
      simp [min_eq_left, min_eq_right, h1, h2] <;> linarith
  have hMax : |max x₁ (u₁ + c) - max x₁ u₁| ≤ |c| := by
    rw [abs_le]; constructor <;>
    · have := le_abs_self c; have := neg_le_abs c
      rcases le_total x₁ (u₁ + c) with h1 | h1 <;> rcases le_total x₁ u₁ with h2 | h2 <;>
      simp [max_eq_left, max_eq_right, h1, h2] <;> linarith
  have hDiff : |(min x₂ (u₂ + c) - max x₁ (u₁ + c)) - (min x₂ u₂ - max x₁ u₁)| ≤ 2 * |c| := by
    have hEq : (min x₂ (u₂ + c) - max x₁ (u₁ + c)) - (min x₂ u₂ - max x₁ u₁) =
        (min x₂ (u₂ + c) - min x₂ u₂) + -(max x₁ (u₁ + c) - max x₁ u₁) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  have hMax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp [max_eq_left, max_eq_right, ha, hb] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hMax0 _ _).trans hDiff

/-- **Pointwise `O(δ / |s|)` Continuity of Horizontal Chord of an Axis-Aligned Rectangle**:
    If `|x' - x| ≤ δ`, `|y' - y| ≤ δ`, and `0 < |s| ≤ 1`, then
    `|pH(1_R; x', y', s) - pH(1_R; x, y, s)| ≤ 4 δ / |s|`. -/
lemma pH_rect_pointwise_diff {x₁ x₂ y₁ y₂ x y x' y' s δ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1)
    (hs0 : s ≠ 0) (hs1 : |s| ≤ 1) (hdx : |x' - x| ≤ δ) (hdy : |y' - y| ≤ δ) :
    let R := Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂
    |NoThreeInLine.pH (R.indicator fun _ => 1) x' y' s -
     NoThreeInLine.pH (R.indicator fun _ => 1) x y s| ≤ 4 * δ / |s| := by
  intro R
  rw [pH_rect_formula hx₁ hx₂ hy₁ hy₂ hs0, pH_rect_formula hx₁ hx₂ hy₁ hy₂ hs0]
  set c : ℝ := (x' - x) - (y' - y) / s
  have hc : |c| ≤ 2 * δ / |s| := by
    have hsPos : 0 < |s| := abs_pos.mpr hs0
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hdx
    have h1 : |x' - x| ≤ δ / |s| := le_trans hdx (le_div_iff₀ hsPos |>.mpr (by nlinarith))
    have h2 : |(y' - y) / s| ≤ δ / |s| := by
      rw [abs_div]; exact div_le_div_of_nonneg_right hdy hsPos.le
    dsimp only [c]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have hSum : δ / |s| + δ / |s| = 2 * δ / |s| := by ring
    linarith
  have hShift1 : x' + (y₁ - y') / s = (x + (y₁ - y) / s) + c := by dsimp only [c]; field_simp [hs0]; ring
  have hShift2 : x' + (y₂ - y') / s = (x + (y₂ - y) / s) + c := by dsimp only [c]; field_simp [hs0]; ring
  have h2c : 2 * |c| ≤ 4 * δ / |s| := by
    have hEq : 2 * (2 * δ / |s|) = 4 * δ / |s| := by ring
    linarith
  split_ifs
  · rw [hShift1, hShift2]
    exact (abs_max0_min_max_shift (x₁ := x₁) (x₂ := x₂) (u₁ := x + (y₁ - y) / s)
      (u₂ := x + (y₂ - y) / s) (c := c)).trans h2c
  · rw [hShift1, hShift2]
    exact (abs_max0_min_max_shift (x₁ := x₁) (x₂ := x₂) (u₁ := x + (y₂ - y) / s)
      (u₂ := x + (y₁ - y) / s) (c := c)).trans h2c

set_option maxHeartbeats 600000 in
/-- **Explicit `O(√δ)` Angular `L¹` Modulus for Axis-Aligned Rectangles (`pH`)**:
    For ANY rectangle `R = [x₁, x₂) × [y₁, y₂) ⊆ [0, 1]²` and ANY `(x, y), (x', y')` with
    `|x' - x| ≤ δ`, `|y' - y| ≤ δ`, `0 ≤ δ ≤ 1`:
    `∫_{-1}^1 |pH(1_R; x', y', s) - pH(1_R; x, y, s)| ds ≤ 10 * √δ`. -/
theorem pH_rect_L1_modulus {x₁ x₂ y₁ y₂ x y x' y' δ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hdx : |x' - x| ≤ δ) (hdy : |y' - y| ≤ δ) :
    let R := Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂
    (∫ s in (-1 : ℝ)..1,
      |NoThreeInLine.pH (R.indicator fun _ => 1) x' y' s -
       NoThreeInLine.pH (R.indicator fun _ => 1) x y s|) ≤ 10 * Real.sqrt δ := by
  intro R
  let f : ℝ → ℝ := fun s =>
    |NoThreeInLine.pH (R.indicator fun _ => 1) x' y' s -
     NoThreeInLine.pH (R.indicator fun _ => 1) x y s|
  have hRMeas : MeasurableSet R := measurableSet_Ico.prod measurableSet_Ico
  have hRBox : ∀ z ∈ R, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := fun z hz =>
    ⟨hx₁.trans hz.1.1, hz.1.2.le.trans hx₂, hy₁.trans hz.2.1, hz.2.2.le.trans hy₂⟩
  obtain ⟨hm1, hb1⟩ := pH_indicator_measurable_and_unit R hRMeas hRBox x' y'
  obtain ⟨hm2, hb2⟩ := pH_indicator_measurable_and_unit R hRMeas hRBox x y
  have hfLe2 : ∀ s, f s ≤ 2 := fun s => by
    dsimp only [f]
    refine (abs_sub _ _).trans ?_
    linarith [hb1 s, hb2 s]
  have hfInt : ∀ a b, IntervalIntegrable f volume a b := fun a b => by
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume a b := intervalIntegrable_const
    rw [intervalIntegrable_iff] at hc ⊢
    exact hc.integrable.mono (continuous_abs.measurable.comp (hm1.sub hm2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hfLe2 s)
  by_cases hδZero : δ = 0
  · subst hδZero
    have hxEq : x' = x := sub_eq_zero.mp (abs_nonpos_iff.mp hdx)
    have hyEq : y' = y := sub_eq_zero.mp (abs_nonpos_iff.mp hdy)
    subst hxEq; subst hyEq
    simp
  · have hδPos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδZero)
    set τ : ℝ := Real.sqrt δ
    have hτPos : 0 < τ := Real.sqrt_pos.mpr hδPos
    have hτLe1 : τ ≤ 1 := Real.sqrt_le_one.mpr hδ1
    have hSplit1 := intervalIntegral.integral_add_adjacent_intervals (hfInt (-1) (-τ)) (hfInt (-τ) 1)
    have hSplit2 := intervalIntegral.integral_add_adjacent_intervals (hfInt (-τ) τ) (hfInt τ 1)
    have hFar : ∀ s, τ ≤ |s| → |s| ≤ 1 → f s ≤ 4 * τ := fun s hGe hLe => by
      have hs0 : s ≠ 0 := by intro h; rw [h, abs_zero] at hGe; linarith
      calc f s ≤ 4 * δ / |s| := pH_rect_pointwise_diff hx₁ hx₂ hy₁ hy₂ hs0 hLe hdx hdy
        _ ≤ 4 * δ / τ := div_le_div_of_nonneg_left (by positivity) hτPos hGe
        _ = 4 * τ := by
            have hSq : τ * τ = δ := Real.mul_self_sqrt hδ0
            field_simp [hτPos.ne']; linarith
    have hLeft : (∫ s in (-1 : ℝ)..(-τ), f s) ≤ (1 - τ) * (4 * τ) := by
      calc (∫ s in (-1 : ℝ)..(-τ), f s)
          ≤ ∫ _s in (-1 : ℝ)..(-τ), (4 * τ) :=
            intervalIntegral.integral_mono_on (by linarith) (hfInt _ _) intervalIntegrable_const
              fun s hs => hFar s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
                (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
        _ = (1 - τ) * (4 * τ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hRight : (∫ s in τ..1, f s) ≤ (1 - τ) * (4 * τ) := by
      calc (∫ s in τ..1, f s)
          ≤ ∫ _s in τ..1, (4 * τ) :=
            intervalIntegral.integral_mono_on hτLe1 (hfInt _ _) intervalIntegrable_const
              fun s hs => hFar s (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
                (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2)
        _ = (1 - τ) * (4 * τ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hfLe1 : ∀ s, f s ≤ 1 := fun s => by
      have hp1NN : 0 ≤ NoThreeInLine.pH (R.indicator fun _ => 1) x' y' s :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
          unfold NoThreeInLine.extendZero; split_ifs
          · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          · exact le_rfl
      have hp2NN : 0 ≤ NoThreeInLine.pH (R.indicator fun _ => 1) x y s :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
          unfold NoThreeInLine.extendZero; split_ifs
          · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          · exact le_rfl
      have h1 : NoThreeInLine.pH (R.indicator fun _ => 1) x' y' s ≤ 1 := by
        have := hb1 s; rwa [abs_of_nonneg hp1NN] at this
      have h2 : NoThreeInLine.pH (R.indicator fun _ => 1) x y s ≤ 1 := by
        have := hb2 s; rwa [abs_of_nonneg hp2NN] at this
      dsimp only [f]; rw [abs_le]; constructor <;> linarith
    have hMid1 : (∫ s in (-τ)..τ, f s) ≤ 2 * τ := by
      calc (∫ s in (-τ)..τ, f s)
          ≤ ∫ _s in (-τ)..τ, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hfInt _ _) intervalIntegrable_const
              fun s _ => hfLe1 s
        _ = 2 * τ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hTotal : (∫ s in (-1 : ℝ)..1, f s) ≤ (1 - τ) * (4 * τ) + 2 * τ + (1 - τ) * (4 * τ) := by
      linarith [hSplit1, hSplit2, hLeft, hMid1, hRight]
    have hTauSq : 0 ≤ τ * τ := mul_nonneg hτPos.le hτPos.le
    nlinarith

/-- **Explicit `O(√δ)` Angular `L¹` Modulus for Axis-Aligned Rectangles (`pV`)**:
    Follows identically from `pH_rect_L1_modulus` by swapping coordinates! -/
theorem pV_rect_L1_modulus {x₁ x₂ y₁ y₂ x y x' y' δ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hdx : |x' - x| ≤ δ) (hdy : |y' - y| ≤ δ) :
    let R := Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂
    (∫ s in (-1 : ℝ)..1,
      |NoThreeInLine.pV (R.indicator fun _ => 1) x' y' s -
       NoThreeInLine.pV (R.indicator fun _ => 1) x y s|) ≤ 10 * Real.sqrt δ := by
  intro R
  have hSwapR : Prod.swap ⁻¹' R = Set.Ico y₁ y₂ ×ˢ Set.Ico x₁ x₂ := by
    ext ⟨u, v⟩; simp [R]
  have hPV : ∀ (u v s : ℝ), NoThreeInLine.pV (R.indicator fun _ => 1) u v s =
      NoThreeInLine.pH ((Set.Ico y₁ y₂ ×ˢ Set.Ico x₁ x₂).indicator fun _ => 1) v u s := fun u v s => by
    rw [← hSwapR, transposeIndicator]
    exact (NoThreeInLine.pH_swap (R.indicator fun _ => 1) v u s).symm
  simp_rw [hPV]
  exact pH_rect_L1_modulus hy₁ hy₂ hx₁ hx₂ hδ0 hδ1 hdy hdx

end NoThreeInLine.Analytic
