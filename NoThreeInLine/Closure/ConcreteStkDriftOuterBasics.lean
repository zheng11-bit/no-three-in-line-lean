import NoThreeInLine.DEM.SubLemmas
import NoThreeInLine.Closure.ConcreteStkDriftPart1
import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma mem_band3GeoRealizationsRes_iff {n : ℕ} {hn : 0 < n} {R0 M_dir RB2 : ℕ}
    {m_micro : ℕ} {hm : 0 < m_micro} {D₀ m : ℕ}
    {T : Band3PathTemplateRes R0 M_dir m_micro D₀ m}
    {isPinned : Fin (2 * m + 1) → Prop}
    {bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop}
    {f : Fin (2 * m + 1) → Fin n × Fin n} :
    f ∈ band3GeoRealizationsRes hn R0 M_dir RB2 hm D₀ T isPinned bdyPred ↔
      IsBand3GeoPathRes hn R0 M_dir RB2 hm D₀ T isPinned bdyPred f := by
  unfold band3GeoRealizationsRes; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

lemma stkP3_mem_conResGeo_tier0_iff {n : ℕ} {hn : 0 < n} {R0 M_dir RB2 R_bdy : ℕ}
    {m_micro : ℕ} {hm : 0 < m_micro} {D₀ L : ℕ}
    {x w : Fin n × Fin n} {T : Band3PathTemplateRes R0 M_dir m_micro D₀ L}
    {f : Fin (2 * L + 1) → Fin n × Fin n} :
    f ∈ conResGeo hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x w T) ↔
      IsBand3GeoPathRes hn R0 M_dir RB2 hm D₀ T (fun i : Fin (2 * L + 1) => i.1 = 0 ∨ i.1 = 2 * L)
        (fun g => x ≠ w ∧ g (spineSlot (0 : Fin (L + 1))) = x ∧ g (spineSlot (Fin.last L)) = w) f :=
  mem_band3GeoRealizationsRes_iff

lemma stkP3_mem_stkGeoRealizationsRes_iff {n : ℕ} {hn : 0 < n} {R0 M_dir RB2 : ℕ}
    {m_micro : ℕ} {hm : 0 < m_micro} {D₀ M_stk : ℕ}
    {r : StkResIdx n R0 M_dir m_micro D₀ M_stk}
    {f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n} :
    f ∈ stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r ↔
      IsStkGeoPathRes hn R0 M_dir RB2 hm D₀ M_stk r f := by
  unfold stkGeoRealizationsRes; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

lemma stkP3_filter_union_filter_not_self {α : Type*} [DecidableEq α] (p : α → Prop) (s : Finset α)
    [DecidablePred p] [DecidablePred fun a => ¬ p a] :
    s.filter p ∪ s.filter (fun a => ¬ p a) = s := by
  ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma stkP3_disjoint_filter_filter_not_self {α : Type*} (s₁ s₂ : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred fun a => ¬ p a] :
    Disjoint (s₁.filter p) (s₂.filter (fun a => ¬ p a)) := by
  rw [Finset.disjoint_left]; intro a h1 h2
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma stkP3_mem_placedSlots_iff {R0 M_dir m_micro D₀ m : ℕ}
    {T : Band3PathTemplateRes R0 M_dir m_micro D₀ m} {i : Fin (2 * m + 1)} :
    i ∈ T.placedSlots ↔ T.isPlaced i = true := by
  simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and]

lemma stkP3_mem_openSlots_iff {R0 M_dir m_micro D₀ m : ℕ}
    {T : Band3PathTemplateRes R0 M_dir m_micro D₀ m} {i : Fin (2 * m + 1)} :
    i ∈ T.openSlots ↔ T.isPlaced i = false := by
  simp only [Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]

lemma stkP3_mem_nonRootPlacedSlots_iff {R0 M_dir m_micro D₀ m : ℕ}
    {T : Band3PathTemplateRes R0 M_dir m_micro D₀ m} {i : Fin (2 * m + 1)} :
    i ∈ T.nonRootPlacedSlots ↔ T.isPlaced i = true ∧ i.1 ≠ 0 := by
  simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma stkP3_mem_nonRootOpenSlots_iff {R0 M_dir m_micro D₀ m : ℕ}
    {T : Band3PathTemplateRes R0 M_dir m_micro D₀ m} {i : Fin (2 * m + 1)} :
    i ∈ T.nonRootOpenSlots ↔ T.isPlaced i = false ∧ i.1 ≠ 0 := by
  simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma stkP3_isPlaced_stkResDepth1Prefix_eq {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * ((stkResDepth1Prefix r).len.1 + 1) + 1)) :
    (stkResDepth1Prefix r).template.isPlaced i =
      r.template.isPlaced ⟨i.1, by have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; omega⟩ := by
  unfold Band3PathTemplateRes.isPlaced; dsimp only [stkResDepth1Prefix]
  by_cases hOdd : i.1 % 2 = 1
  · rw [dif_pos hOdd, dif_pos hOdd]
    congr 1; apply Fin.ext; have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; dsimp only; omega
  · rw [dif_neg hOdd, dif_neg hOdd]

lemma stkP3_isPlaced_stkResDepth1Prefix_rev {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (k : Fin (2 * (r.len.1 + 1) + 1)) (hk3 : k.1 < 3) :
    (stkResDepth1Prefix r).template.isPlaced ⟨k.1, by dsimp only [stkResDepth1Prefix]; omega⟩ =
      r.template.isPlaced k :=
  stkP3_isPlaced_stkResDepth1Prefix_eq r ⟨k.1, by dsimp only [stkResDepth1Prefix]; omega⟩

lemma stkP3_isPlaced_midSlot_eq {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) (t : Fin m) :
    T.isPlaced (midSlot t) = T.midPlaced t := by
  unfold Band3PathTemplateRes.isPlaced
  rw [dif_pos (by simp [midSlot])]
  congr 1; exact Fin.ext (by simp [midSlot]; omega)

lemma stkP3_card_stkGeoRealizationsRes_depth1_le_stkResDepth1Geo
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    let r₀ := stkResDepth1Prefix r
    ((stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r₀).card : ℝ) ≤
      stkResDepth1Geo hn R0 M_dir RB2 hm D₀ M_stk r := by
  intro r₀
  unfold stkResDepth1Geo band3CollinearPairs
  have hInj : Set.InjOn (fun f : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => (f ⟨1, by omega⟩, f ⟨2, by omega⟩))
      (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r₀ : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
    have hR1 := (stkP3_mem_stkGeoRealizationsRes_iff.mp (Finset.mem_coe.mp hf₁)).2.1
    have hR2 := (stkP3_mem_stkGeoRealizationsRes_iff.mp (Finset.mem_coe.mp hf₂)).2.1
    funext i
    rcases (by have hi := i.2; dsimp only [r₀, stkResDepth1Prefix] at hi; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
    · rw [show i = spineSlot (0 : Fin (r₀.len.1 + 2)) from Fin.ext (by simp only [spineSlot, Fin.val_zero]; omega)]
      exact hR1.trans hR2.symm
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact congrArg Prod.fst hEq
    · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]; exact congrArg Prod.snd hEq
  have hImg : (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r₀).image (fun f => (f ⟨1, by omega⟩, f ⟨2, by omega⟩)) ⊆
      (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩) ×ˢ
        band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).filter fun wz =>
        r.root ≠ wz.1 ∧ r.root ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
        Collinear (toZ r.root) (toZ wz.1) (toZ wz.2) ∧
        RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (r.root.1 : ℤ), (wz.1.2 : ℤ) - (r.root.2 : ℤ))) := by
    intro wz hwz; rcases Finset.mem_image.mp hwz with ⟨f, hf, rfl⟩
    rcases stkP3_mem_stkGeoRealizationsRes_iff.mp hf with ⟨hInjF, hRoot, hReg, _, hT, _⟩
    have hT0 := hT 0; rw [Fin.castSucc_zero, hRoot] at hT0
    have hRootR : f (spineSlot (0 : Fin (r₀.len.1 + 2))) = r.root := hRoot
    have hR1 : r.root ≠ f ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hInjF (hRootR.trans h)); simp only [spineSlot, Fin.val_zero] at this; omega
    have hR2 : r.root ≠ f ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hInjF (hRootR.trans h)); simp only [spineSlot, Fin.val_zero] at this; omega
    have h12 : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hInjF h); dsimp only at this; omega
    have hCol : Collinear (toZ r.root) (toZ (f ⟨1, by omega⟩)) (toZ (f ⟨2, by omega⟩)) := by
      have hc := hT0.1
      rw [show midSlot (0 : Fin (r₀.len.1 + 1)) = ⟨1, by omega⟩ from Fin.ext (by simp [midSlot]),
          show spineSlot (0 : Fin (r₀.len.1 + 1)).succ = ⟨2, by omega⟩ from Fin.ext (by simp [spineSlot])] at hc
      exact hc
    have hHt2 : RB2 < bdyLineHeight (r.root, f ⟨2, by omega⟩) := by
      have hh := hT0.2
      rw [show spineSlot (0 : Fin (r₀.len.1 + 1)).succ = ⟨2, by omega⟩ from Fin.ext (by simp [spineSlot])] at hh
      exact hh
    have hHt1 : RB2 < rInfVec (primVec (((f ⟨1, by omega⟩).1.1 : ℤ) - (r.root.1.1 : ℤ), ((f ⟨1, by omega⟩).2.1 : ℤ) - (r.root.2.1 : ℤ))) := by
      change RB2 < bdyLineHeight (r.root, f ⟨1, by omega⟩)
      rw [bdyLineHeight_eq_of_collinear_ne hR1 hR2 hCol]; exact hHt2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa [r₀, stkResDepth1Prefix] using hReg ⟨1, by omega⟩ (by dsimp only; omega),
      by simpa [r₀, stkResDepth1Prefix] using hReg ⟨2, by omega⟩ (by dsimp only; omega)⟩,
      hR1, hR2, h12, hCol, hHt1⟩
  rw [← Finset.card_image_of_injOn hInj]; exact_mod_cast Finset.card_le_card hImg

/-- Helper: if `u ≠ v`, `a ≠ m`, `Collinear u v a`, `Collinear u v m`, and `Collinear a m b`, then `Collinear u v b`! -/
lemma stkP3_stk_collinear_replace_end {u v a m b : ℤ × ℤ} (huv : u ≠ v) (ham : a ≠ m)
    (h1 : Collinear u v a) (h2 : Collinear u v m) (h3 : Collinear a m b) : Collinear u v b := by
  have hUam : Collinear a m u := (collinear_symm_123 (collinear_trans_of_ne huv h1 h2)).2.2.2.1
  have hVam : Collinear a m v := (collinear_symm_123 (collinear_trans_of_ne huv.symm (collinear_symm_123 h1).1 (collinear_symm_123 h2).1)).2.2.2.1
  by_cases hau : a = u
  · subst hau; exact collinear_trans_of_ne ham hVam h3
  · have hAuv : Collinear a u v := collinear_trans_of_ne ham hUam hVam
    have hAub : Collinear a u b := collinear_trans_of_ne ham hUam h3
    exact collinear_trans_of_ne (Ne.symm hau) (collinear_symm_123 hAuv).1 (collinear_symm_123 hAub).1

end NoThreeInLine.Closure
