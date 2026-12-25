import NoThreeInLine.Closure.ConcreteStkDriftPart2

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

set_option maxHeartbeats 2300000 in
/-- After removing the first triple, the remaining open and placed weights give
a product whose scale is bounded by that of the original path. -/
lemma stkCreate_prefix_scale_le {n M_dir RB2 m_micro D₀ : ℕ} (hn : 0 < n)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) (j : ℕ) :
  let p := certScheduleBaseActual
  let r₀ := stkResDepth1Prefix r
  let L := r.len.1
  let P_tail : Finset (Fin L) := Finset.univ.filter fun t => r.template.midPlaced ⟨t.1 + 1, by have := t.2; omega⟩ = true
  let reg_tail : Fin (2 * L + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 + i.1, by have := i.2; omega⟩
  stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j *
    (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i)
    ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p r₀ L P_tail reg_tail
  have hProdSplit :
      ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
       (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) =
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
    let e0 : Fin (2 * (r₀.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
      ⟨fun i => ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eT : Fin (2 * L + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
      ⟨fun i => ⟨2 + i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    -- Rewrite the RHS as product over `{i | i.1 ≠ 0}` of `if isPlaced i then 1/n else qSl(i)`!
    let wtR : Fin (2 * (r.len.1 + 1) + 1) → ℝ := fun i =>
      if r.template.isPlaced i = true then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
    have hAllR : (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0), wtR i := by
      have hDisjPO : Disjoint r.template.nonRootPlacedSlots r.template.nonRootOpenSlots :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          rw [ha] at hb; cases hb
      have hUnPO : r.template.nonRootPlacedSlots ∪ r.template.nonRootOpenSlots =
          Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0) := by
        ext i; simp only [Finset.mem_union, Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        cases r.template.isPlaced i <;> simp
      rw [← hUnPO, Finset.prod_union hDisjPO]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by dsimp [wtR]; rw [if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]
      · refine Finset.prod_congr rfl fun i hi => by dsimp [wtR]; rw [if_neg (by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]; decide)]
    have hAll0 : (∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))) =
        ∏ i ∈ (Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0, wtR i := by
      rw [Finset.prod_map]
      have hDisj0 : Disjoint r₀.template.nonRootPlacedSlots r₀.template.nonRootOpenSlots :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          rw [ha] at hb; cases hb
      have hUn0 : r₀.template.nonRootPlacedSlots ∪ r₀.template.nonRootOpenSlots = Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0) := by
        ext i; simp only [Finset.mem_union, Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        cases r₀.template.isPlaced i <;> simp
      rw [← hUn0, Finset.prod_union hDisj0]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by
          have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hP' : r.template.isPlaced (e0 i) = true := by
            change r.template.isPlaced ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ = true
            unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢
            by_cases hOdd : i.1 % 2 = 1
            · rw [dif_pos hOdd] at hP ⊢
              rw [show (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)]
              exact hP
            · rw [dif_neg hOdd] at hP; cases hP
          dsimp [wtR]; rw [if_pos hP']
      · refine Finset.prod_congr rfl fun i hi => by
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hO' : r.template.isPlaced (e0 i) = false := by
            change r.template.isPlaced ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ = false
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢
            by_cases hOdd : i.1 % 2 = 1
            · rw [dif_pos hOdd] at hO ⊢
              rw [show (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)]
              exact hO
            · rw [dif_neg hOdd]
          dsimp [wtR]; rw [if_neg (by rw [hO']; decide)]; rfl
    have hAllT : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin L))).map eT, wtR i := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 := (Finset.mem_filter.mp hi).2.1
      change slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i = wtR ⟨2 + i.1, by have := i.2; omega⟩
      unfold slotWtAt; dsimp only [wtR, reg_tail]
      by_cases hIn : ∃ t ∈ P_tail, i = midSlot t
      · rw [if_pos hIn]; rcases hIn with ⟨t, ht, rfl⟩
        have hP : r.template.isPlaced ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ = true := by
          unfold Band3PathTemplateRes.isPlaced
          simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega]
          exact (Finset.mem_filter.mp ht).2
        rw [if_pos hP]
      · rw [if_neg hIn]
        have hO : r.template.isPlaced ⟨2 + i.1, by have := i.2; omega⟩ = false := by
          unfold Band3PathTemplateRes.isPlaced; dsimp only
          by_cases hOdd : (2 + i.1) % 2 = 1
          · rw [dif_pos hOdd]
            cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
            · rfl
            · exfalso; exact hIn ⟨⟨i.1 / 2, by have := i.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
                Fin.ext (by simp [midSlot]; omega)⟩
          · rw [dif_neg hOdd]
        rw [if_neg (by rw [hO]; decide)]
    have hPartAll : Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0) =
        (Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0 ∪ (walkFreeSlots (∅ : Finset (Fin L))).map eT := by
      ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, walkFreeSlots,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · intro hi0
        by_cases hLt3 : i.1 < 3
        · exact Or.inl ⟨⟨i.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩, hi0, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.1 - 2, by have := i.2; dsimp only [L]; omega⟩, show i.1 - 2 ≠ 0 by omega, Fin.ext (by change 2 + (i.1 - 2) = i.1; omega)⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ha
        · change 2 + a.1 ≠ 0; omega
    have hDisjAll : Disjoint ((Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0)
        ((walkFreeSlots (∅ : Finset (Fin L))).map eT) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb, hEq⟩
      have hEqV := congrArg Fin.val hEq; change 2 + b.1 = a.1 at hEqV
      have hb0 := (Finset.mem_filter.mp hb).2.1; have ha3 : a.1 < 3 := a.2; omega
    rw [hAllR, hAll0, hAllT, hPartAll, Finset.prod_union hDisjAll]

  have hEnvLe :
      (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ)^2 * Real.log (n : ℝ))^L ≤
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
    by_cases hZero : r.len.val = 0
    · have hGe : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card =
          (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card := by
        rw [stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r₀ rfl,
          stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r hZero]
        <;> rfl
      have hFl : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ =
          stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
        unfold stkResGeoFloor StkResIdx.pathLen
        have hlen : r₀.len.val = r.len.val := hZero.symm
        exact congrArg (fun l : ℕ =>
          if (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight then
            egloScaleB n m_micro * Real.log (n : ℝ) * ((n : ℝ)^2 * Real.log (n : ℝ))^l
          else ((n : ℝ)^2 * Real.log (n : ℝ))^(l + 1)) hlen

      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl,
        stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r hZero,hFl,hGe,
        show L = 0 from hZero,pow_zero,mul_one]
    have hEnvEq : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L =
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      have hCard0 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) =
          stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResDepth1Geo
        exact_mod_cast stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r₀ rfl
      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl, hCard0]
      unfold stkResGeoEnv stkResGeoFloor StkResIdx.pathLen
      rw [if_neg (by omega : r.len.1 ≠ 0)]
      have hLen0 : r₀.len.1 = 0 := rfl
      dsimp only [L]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hLen0, pow_zero, mul_one]; ring
      · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
    rw [hEnvEq]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hw : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ)/(n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hfin := mul_le_mul_of_nonneg_right hEnvLe hw
  unfold stkResVScale
  rw [← hProdSplit] at hfin
  rw [mul_assoc _ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)), ← hProdSplit]
  exact (le_of_eq (by ring)).trans hfin

/-- Pinning a placed midpoint removes exactly its factor 1/n from the free product. -/
lemma stkCreate_walk_prod {n M R m d j L : ℕ} (hn : 0 < n)
    (U : Finset (Fin L)) (reg : Fin (2 * L + 1) → Band3RegionRes certScheduleBaseActual.R0 M m d)
    (t : Fin L) (ht : t ∈ U) :
    (1 / (n : ℝ)) * (∏ i ∈ walkFreeSlots {t}, slotWtAt hn M R j m d L U reg i) =
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M R j m d L U reg i := by
  have he : walkFreeSlots {t} = (walkFreeSlots (∅ : Finset (Fin L))).erase (midSlot t) := by
    ext i
    simp only [walkFreeSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,
      Finset.mem_singleton,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,forall_eq]
    exact and_comm
  have hm : midSlot t ∈ walkFreeSlots (∅ : Finset (Fin L)) := by simp [walkFreeSlots,midSlot]
  have hv : slotWtAt hn M R j m d L U reg (midSlot t) = 1 / (n : ℝ) := by
    unfold slotWtAt; rw [if_pos ⟨t,ht,rfl⟩]
  rw [he,← hv,Finset.mul_prod_erase _ _ hm]

end NoThreeInLine.Closure
