import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics
import NoThreeInLine.Closure.ConcreteStkDriftOuterSuffix

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 16000000 in
lemma stkP3_stkRes_outer_edgeA1_le_p3
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hMax : r.len.1 + 1 = certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r)
    (hSaveMicro : (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ))
    (hLiveSuf : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin (certScheduleBaseActual.Mstk - 1))),
      ¬ (∃ t ∈ (Finset.univ.filter fun t : Fin (certScheduleBaseActual.Mstk - 1) => (stkResOuterSufTpl r hMax).midPlaced t = true), i = midSlot t) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell ((stkResOuterSufTpl r hMax).region i)) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell ((stkResOuterSufTpl r hMax).region i)))
    (hNQGeRB2 : ∀ (i : Fin (2 * (certScheduleBaseActual.Mstk - 1) + 1)), 1 ≤ i.1 →
      ¬ (∃ t ∈ (Finset.univ.filter fun t : Fin (certScheduleBaseActual.Mstk - 1) => (stkResOuterSufTpl r hMax).midPlaced t = true), i = midSlot t) →
      (RB2 : ℝ) ≤ (n : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 j (band3RegionResCell ((stkResOuterSufTpl r hMax).region i)))
    (a₀ : Fin n × Fin n) (ha0NotPl : a₀ ∉ st.placed)
    (u₀ : Fin n × Fin n) (t : Fin (certScheduleBaseActual.Mstk - 1)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let L : ℕ := p.Mstk - 1
    let T_suf := stkResOuterSufTpl r hMax
    let P_suf : Finset (Fin L) := Finset.univ.filter fun t => T_suf.midPlaced t = true
    let W_act := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L a₀ T_suf.region).filter fun f_s =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_suf i (f_s i)
    let sufSlotProd : ℝ := ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region i
    ((W_act.filter fun f_s =>
        bdyLineHeight (u₀, f_s (midSlot t)) ≤ p.R0 ∨
        bdyLineHeight (u₀, f_s (spineSlot t.succ)) ≤ p.R0).card : ℝ) ≤
      ((128 + 3 * (D : ℝ) * C_w) * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) *
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd := by
  intro p hn D C_w L T_suf P_suf W_act sufSlotProd
  have hMstkGe : 186 ≤ p.Mstk := by have := p.Maux_ge_60; have : p.Mstk = 3 * p.Maux + 6 := rfl; omega
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hCall := card_macro_walk_edgePred_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    (show 0 ≤ 128 + 3 * (D : ℝ) * C_w by positivity) (by positivity : 0 ≤ 1 / (RB2 : ℝ))
    hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy L a₀ ha0NotPl P_suf T_suf.region t hLiveSuf
    (fun _ pr => bdyLineHeight (u₀, pr.1) ≤ p.R0 ∨ bdyLineHeight (u₀, pr.2) ≤ p.R0)
    (fun a haNotPl => by
      -- Bound edge pairs `(pr.1, pr.2)` at triple `t` hitting `bdyLineHeight (u₀, pr.i) ≤ R0`:
      set E_all := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_suf (midSlot t) pr.1 ∧
        pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (midSlot t)) ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t.succ)) ∧
        (bdyLineHeight (u₀, pr.1) ≤ p.R0 ∨ bdyLineHeight (u₀, pr.2) ≤ p.R0)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr =>
        stkP3_finset_mem_filter_mk_p3 (stkP3_finset_mem_filter_val_p3 hpr) : _ ≤ E_all.card)) ?_
      set wt1 := slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region (midSlot t)
      set wt2 := slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region (spineSlot t.succ)
      have hWt1NN : 0 ≤ wt1 := by
        dsimp [wt1]; unfold slotWtAt; split_ifs
        · exact div_nonneg zero_le_one hnPos.le
        · exact (concreteQSlCell_pos hn M_dir RB2 j _).le
      have hWt2Eq : wt2 = concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t.succ))) := by
        dsimp [wt2]; unfold slotWtAt; rw [if_neg (by rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)]
      have hWt2NN : 0 ≤ wt2 := by rw [hWt2Eq]; exact (concreteQSlCell_pos hn M_dir RB2 j _).le
      have hMac1 : (T_suf.region (midSlot t)).1.isRight = false := by
        have hLft := (hGood.1 ⟨2 + (midSlot t).1, by have := (midSlot t).2; dsimp [StkResIdx.pathLen]; omega⟩ (by simp [midSlot]; omega)).1
        change (r.template.region ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩).1.isLeft = true at hLft
        dsimp only [T_suf, stkResOuterSufTpl]
        cases hR : (r.template.region ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩).1 <;> simp [hR] at hLft ⊢
      have hMac2 : (T_suf.region (spineSlot t.succ)).1.isRight = false := by
        have hLft := (hGood.1 ⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; dsimp [StkResIdx.pathLen]; omega⟩ (by simp [spineSlot]; omega)).1
        change (r.template.region ⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩).1.isLeft = true at hLft
        dsimp only [T_suf, stkResOuterSufTpl]
        cases hR : (r.template.region ⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩).1 <;> simp [hR] at hLft ⊢
      have hLive2 := hLiveSuf (spineSlot t.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
      have hNQ2 := hNQGeRB2 (spineSlot t.succ) (by simp [spineSlot]; omega) (by rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
      -- Split `E_all` into point hits (`pr.1 = u₀ ∨ pr.2 = u₀`) + `D` Band-1 line hits:
      have hSubU : E_all ⊆ (E_all.filter fun pr => pr.1 = u₀ ∨ pr.2 = u₀) ∪
          (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
            E_all.filter fun pr =>
              pr.1 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept ∨
              pr.2 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept := by
        intro pr hpr
        rcases (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.2 with h1 | h2
        · by_cases hEq : pr.1 = u₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, Or.inl hEq⟩)
          · obtain ⟨d, hd⟩ := exists_band1Dir_of_bdyLineHeight_le p.R0_pos (Ne.symm hEq) h1
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_filter.mpr ⟨hpr, Or.inl hd⟩⟩)
        · by_cases hEq : pr.2 = u₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, Or.inr hEq⟩)
          · obtain ⟨d, hd⟩ := exists_band1Dir_of_bdyLineHeight_le p.R0_pos (Ne.symm hEq) h2
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_filter.mpr ⟨hpr, Or.inr hd⟩⟩)
      -- (1) Point hit `≤ 128 * (1 / RB2) * (n² ln n) * wt1 * wt2`:
      have hPtBd : ((E_all.filter fun pr => pr.1 = u₀ ∨ pr.2 = u₀).card : ℝ) ≤
          128 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
        have hP1 : ((E_all.filter fun pr => pr.1 = u₀).card : ℝ) ≤ 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
          by_cases hE : (E_all.filter fun pr => pr.1 = u₀) = ∅
          · rw [hE, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (by positivity) hWt1NN) hWt2NN
          · obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
            have hP0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr₀).1).2
            have hU0 : pr₀.1 = u₀ := (Finset.mem_filter.mp hpr₀).2
            have hau : a ≠ u₀ := fun h => hP0.1 (hU0.trans h.symm)
            have hHtU : RB2 < rInfVec (primVec ((u₀.1.1 : ℤ) - (a.1.1 : ℤ), (u₀.2.1 : ℤ) - (a.2.1 : ℤ))) := by
              have hEq := bdyLineHeight_eq_of_collinear_ne hau hP0.2.1.symm (by have hC := hP0.2.2.2.1; rw [hU0] at hC; exact hC)
              change RB2 < bdyLineHeight (a, u₀); rw [hEq]; exact hP0.2.2.2.2.1
            have hInj2 : Set.InjOn Prod.snd (↑(E_all.filter fun pr => pr.1 = u₀) : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext (hp₁.2.trans hp₂.2.symm) hEq
            have hImg2 : (E_all.filter fun pr => pr.1 = u₀).image Prod.snd ⊆
                st.openSet ∩ primLinePts a u₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t.succ)) := by
              intro v hv; rcases Finset.mem_image.mp hv with ⟨pr, hpr, rfl⟩
              have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).2
              have hU : pr.1 = u₀ := (Finset.mem_filter.mp hpr).2
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hP.2.2.2.2.2.2.2.1).1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hU] using hP.2.2.2.1⟩⟩,
                (Finset.mem_inter.mp hP.2.2.2.2.2.2.2.1).2⟩
            have hOB := (open_primLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy hau hHtU (T_suf.region (spineSlot t.succ)) hLive2.1 hLive2.2).1
            rw [if_neg (by simp [hMac2])] at hOB
            have hC : ((E_all.filter fun pr => pr.1 = u₀).card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wt2 := by
              rw [← Finset.card_image_of_injOn hInj2, hWt2Eq]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg2)) hOB
            have hScale : 64 * ((n : ℝ) / (RB2 : ℝ)) ≤ 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 := by
              dsimp [wt1]; unfold slotWtAt; split_ifs with hInP
              · have hEq : 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) =
                    (64 * ((n : ℝ) / (RB2 : ℝ))) * Real.log (n : ℝ) := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
                rw [hEq]; exact le_mul_of_one_le_right (by positivity) hLogGe1
              · have hNQ1 := hNQGeRB2 (midSlot t) (by simp [midSlot]) hInP
                have hM := mul_le_mul_of_nonneg_left (le_trans hRB2Ge1 hNQ1) (show 0 ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) by positivity)
                have hLog1 : (64 * ((n : ℝ) / (RB2 : ℝ))) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t)))) * 1 ≤
                    (64 * ((n : ℝ) / (RB2 : ℝ))) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t)))) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hLogGe1 (mul_nonneg (by positivity) (mul_nonneg hnPos.le (concreteQSlCell_pos hn M_dir RB2 j _).le))
                have hEq2 : (64 * ((n : ℝ) / (RB2 : ℝ))) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t)))) * Real.log (n : ℝ) =
                    64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t))) := by ring
                linarith only [hM, hLog1, hEq2]
            calc _ ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wt2 := hC
              _ ≤ _ := mul_le_mul_of_nonneg_right hScale hWt2NN
        have hP2 : ((E_all.filter fun pr => pr.2 = u₀).card : ℝ) ≤ 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
          by_cases hE : (E_all.filter fun pr => pr.2 = u₀) = ∅
          · rw [hE, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (by positivity) hWt1NN) hWt2NN
          · obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
            have hP0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr₀).1).2
            have hU0 : pr₀.2 = u₀ := (Finset.mem_filter.mp hpr₀).2
            have hau : a ≠ u₀ := fun h => hP0.2.1 (hU0.trans h.symm)
            have hHtU : RB2 < rInfVec (primVec ((u₀.1.1 : ℤ) - (a.1.1 : ℤ), (u₀.2.1 : ℤ) - (a.2.1 : ℤ))) := by
              rw [← hU0]; exact hP0.2.2.2.2.1
            have hInj1 : Set.InjOn Prod.fst (↑(E_all.filter fun pr => pr.2 = u₀) : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext hEq (hp₁.2.trans hp₂.2.symm)
            by_cases hInP : t ∈ P_suf
            · have hImg1 : (E_all.filter fun pr => pr.2 = u₀).image Prod.fst ⊆ st.placed ∩ primLinePts a u₀ := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨pr, hpr, rfl⟩
                have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).2
                have hU : pr.2 = u₀ := (Finset.mem_filter.mp hpr).2
                have hAct := hP.2.2.2.2.2.1; unfold IsSlotActiveAt at hAct; rw [if_pos ⟨t, hInP, rfl⟩] at hAct
                exact Finset.mem_inter.mpr ⟨hAct, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hU] using (collinear_symm_123 hP.2.2.2.1).2.1⟩⟩
              have hC : ((E_all.filter fun pr => pr.2 = u₀).card : ℝ) ≤ 2 := by
                rw [← Finset.card_image_of_injOn hInj1]
                exact_mod_cast le_trans (Finset.card_le_card hImg1) (card_placed_inter_primLinePts_le_two hInv hau)
              have hWt1Eq : wt1 = 1 / (n : ℝ) := by dsimp [wt1]; unfold slotWtAt; rw [if_pos ⟨t, hInP, rfl⟩]
              rw [hWt1Eq, hWt2Eq]
              have hOne : (1 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t.succ))) := by
                have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) *
                    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t.succ))) =
                    (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t.succ)))) / (RB2 : ℝ)) * Real.log (n : ℝ) := by
                  field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
                rw [hEq]; exact one_le_mul_of_one_le_of_one_le ((one_le_div hRB2Pos).mpr hNQ2) hLogGe1
              have h64 := mul_le_mul_of_nonneg_left hOne (by norm_num : (0 : ℝ) ≤ 64)
              linarith only [hC, h64]
            · have hNotM : ¬ ∃ t' ∈ P_suf, midSlot t = midSlot t' := fun ⟨t', ht', hEq⟩ =>
                hInP (by have : t = t' := Fin.ext (by have := congrArg Fin.val hEq; simp [midSlot] at this; omega); rwa [this])
              have hLive1 := hLiveSuf (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotM
              have hImg1 : (E_all.filter fun pr => pr.2 = u₀).image Prod.fst ⊆
                  st.openSet ∩ primLinePts a u₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (midSlot t)) := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨pr, hpr, rfl⟩
                have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).2
                have hU : pr.2 = u₀ := (Finset.mem_filter.mp hpr).2
                have hAct := hP.2.2.2.2.2.1; unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hU] using (collinear_symm_123 hP.2.2.2.1).2.1⟩⟩, hP.2.2.2.2.2.2.1⟩
              have hOB := (open_primLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
                hMomMicro hMomBdy hau hHtU (T_suf.region (midSlot t)) hLive1.1 hLive1.2).1
              rw [if_neg (by simp [hMac1])] at hOB
              have hWt1Eq : wt1 = concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t))) := by
                dsimp [wt1]; unfold slotWtAt; rw [if_neg hNotM]
              have hC : ((E_all.filter fun pr => pr.2 = u₀).card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wt1 := by
                rw [← Finset.card_image_of_injOn hInj1, hWt1Eq]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg1)) hOB
              rw [hWt2Eq]
              have h64NN : 0 ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wt1 := mul_nonneg (by positivity) hWt1NN
              have hNQNN : 0 ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t.succ))) :=
                mul_nonneg hnPos.le (concreteQSlCell_pos hn M_dir RB2 j _).le
              have hM := mul_le_mul_of_nonneg_left (le_trans hRB2Ge1 hNQ2) h64NN
              have hL1 := mul_le_mul_of_nonneg_left hLogGe1 (mul_nonneg h64NN hNQNN)
              exact le_trans hC (le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) (le_trans hL1 (le_of_eq (by ring))))))
        have hU : ((E_all.filter fun pr => pr.1 = u₀ ∨ pr.2 = u₀).card : ℝ) ≤
            ((E_all.filter fun pr => pr.1 = u₀).card : ℝ) + ((E_all.filter fun pr => pr.2 = u₀).card : ℝ) := by
          have hS : (E_all.filter fun pr => pr.1 = u₀ ∨ pr.2 = u₀) ⊆ (E_all.filter fun pr => pr.1 = u₀) ∪ (E_all.filter fun pr => pr.2 = u₀) := by
            intro x hx; rcases Finset.mem_filter.mp hx with ⟨h1, h2 | h2⟩ <;>
              [exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2⟩); exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2⟩)]
          exact_mod_cast le_trans (Finset.card_le_card hS) (Finset.card_union_le _ _)
        have hEqP : 128 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 =
            64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 +
            64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by ring
        linarith only [hU, hP1, hP2, hEqP]
      -- (2) Each Band-1 line hit `≤ 3 * C_w * (1 / RB2) * (n² ln n) * wt1 * wt2` via `card_stkBase_band1_pin_le`:
      have hB1Bd : ∀ d : PaperBand1DirIdx p.R0,
          ((E_all.filter fun pr =>
              pr.1 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept ∨
              pr.2 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept).card : ℝ) ≤
            3 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := fun d => by
        let l := band1LineOfPtDir d u₀
        let U_a : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk :=
          { root := a
            len := ⟨0, by omega⟩
            template :=
              { midPlaced := fun _ => T_suf.midPlaced t
                region := fun i => if i.1 = 0 then T_suf.region (spineSlot t.castSucc) else if i.1 = 1 then T_suf.region (midSlot t) else T_suf.region (spineSlot t.succ)
                sig := fun _ _ => false } }
        let P_Ua : Finset (Fin U_a.pathLen) := if T_suf.midPlaced t = true then {⟨0, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩} else ∅
        have hUFl : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk U_a = (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
          unfold stkResGeoFloor; dsimp only [U_a, StkResIdx.pathLen]
          rw [if_neg (by simp [hMac1, hMac2])]; simp
        have hProdU : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin U_a.pathLen)),
              slotWtAt hn M_dir RB2 j m_micro D₀ U_a.pathLen P_Ua U_a.template.region i) = wt1 * wt2 := by
          have hFS : walkFreeSlots (∅ : Finset (Fin U_a.pathLen)) =
              ({⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩, ⟨2, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩} : Finset (Fin (2 * U_a.pathLen + 1))) := by
            ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton]
            rcases (by have hi2 := i.2; dsimp only [U_a, StkResIdx.pathLen] at hi2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
            · constructor
              · intro h; exact (h h0).elim
              · rintro (h | h) <;> (have := congrArg Fin.val h; dsimp only at this; omega)
            · simp [h1, Fin.ext_iff]
            · simp [h2, Fin.ext_iff]
          rw [hFS, Finset.prod_pair (Fin.ne_of_val_ne (by dsimp only; omega))]
          have hEx2 : ¬ ∃ k' ∈ P_Ua, (⟨2, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ : Fin (2 * U_a.pathLen + 1)) = midSlot k' := by
            rintro ⟨k', _, hEq⟩; have := congrArg Fin.val hEq; dsimp only [midSlot] at this; omega
          have hExSp : ¬ ∃ t' ∈ P_suf, spineSlot t.succ = midSlot t' := by
            rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega
          dsimp only [wt1, wt2, slotWtAt]
          rw [if_neg hEx2, if_neg hExSp]
          cases hPl : T_suf.midPlaced t with
          | false =>
            have hNoU : ¬ ∃ k' ∈ P_Ua, (⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ : Fin (2 * U_a.pathLen + 1)) = midSlot k' := by
              rintro ⟨k', hk', _⟩; simp [P_Ua, hPl] at hk'
            have hNoS : ¬ ∃ t' ∈ P_suf, midSlot t = midSlot t' := by
              rintro ⟨t', ht', hEq⟩
              have htt : t = t' := Fin.ext (by have := congrArg Fin.val hEq; simp [midSlot] at this; omega)
              rw [← htt] at ht'; simp [P_suf, hPl] at ht'
            rw [if_neg hNoU, if_neg hNoS]; dsimp only [U_a]; simp
          | true =>
            have hYesU : ∃ k' ∈ P_Ua, (⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ : Fin (2 * U_a.pathLen + 1)) = midSlot k' :=
              ⟨⟨0, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩, by simp [P_Ua, hPl], Fin.ext (by simp [midSlot])⟩
            have hYesS : ∃ t' ∈ P_suf, midSlot t = midSlot t' :=
              ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, rfl⟩
            rw [if_pos hYesU, if_pos hYesS]; dsimp only [U_a]; simp
        have hLiveU : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin U_a.pathLen)), ¬ (∃ k' ∈ P_Ua, i = midSlot k') →
            paperRefinedCellIsLive p.R0 (band3RegionResCell (U_a.template.region i)) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (U_a.template.region i)) := fun i hi hiOp => by
          have hi0 := (Finset.mem_filter.mp hi).2.1
          rcases (by have hi2 := i.2; dsimp only [U_a, StkResIdx.pathLen] at hi2; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · have hE : i = ⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ := Fin.ext h1
            have hPlF : T_suf.midPlaced t = false := by
              by_contra hT; cases hM' : T_suf.midPlaced t
              · exact hT hM'
              · exact hiOp ⟨⟨0, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩, by simp [P_Ua, hM'], Fin.ext (by simp [midSlot]; exact h1)⟩
            have hNotP : ¬ ∃ t' ∈ P_suf, midSlot t = midSlot t' := fun ⟨t', ht', hEq⟩ => by
              have : t = t' := Fin.ext (by have := congrArg Fin.val hEq; simp [midSlot] at this; omega)
              rw [← this] at ht'; simp [P_suf, hPlF] at ht'
            rw [hE]; simpa [U_a] using hLiveSuf (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotP
          · have hE : i = ⟨2, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ := Fin.ext h2; rw [hE]; simpa [U_a] using hLive2
        have hOpSide : ∀ (s : Fin (2 * U_a.pathLen + 1)), s.1 ≠ 0 → ¬ (∃ k' ∈ P_Ua, s = midSlot k') →
            ((E_all.filter fun pr => (if s.1 = 1 then pr.1 else pr.2) ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
              C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := fun s hs0 hsOp => by
          have hB1 := card_stkBase_band1_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
            hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy U_a haNotPl P_Ua s hs0 hsOp hLiveU l
          dsimp only at hB1
          rw [hUFl, hProdU, show max 64 C_stk1 ^ U_a.pathLen = max 64 C_stk1 from pow_one _] at hB1
          let emb : (Fin n × Fin n) × (Fin n × Fin n) → (Fin (2 * (U_a.len.1 + 1) + 1) → Fin n × Fin n) :=
            fun pr k => if k.1 = 0 then a else if k.1 = 1 then pr.1 else pr.2
          have hInjE : Set.InjOn emb (E_all.filter fun pr => (if s.1 = 1 then pr.1 else pr.2) ∈ latticeLinePts d.1 l.toLatticeIntercept : Set _) :=
            fun p₁ _ p₂ _ hEq => Prod.ext (by simpa [emb] using congrFun hEq ⟨1, by dsimp only [U_a]; omega⟩) (by simpa [emb] using congrFun hEq ⟨2, by dsimp only [U_a]; omega⟩)
          have hImgE : (E_all.filter fun pr => (if s.1 = 1 then pr.1 else pr.2) ∈ latticeLinePts d.1 l.toLatticeIntercept).image emb ⊆
              (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U_a).filter fun f =>
                (∀ i ∈ walkFreeSlots (∅ : Finset (Fin U_a.pathLen)), IsSlotActiveAt st P_Ua i (f i)) ∧
                f s ∈ latticeLinePts l.dir l.toLatticeIntercept := by
            intro f hf; rcases Finset.mem_image.mp hf with ⟨pr, hpr, rfl⟩
            rcases Finset.mem_filter.mp hpr with ⟨hE, hMemL⟩
            rcases (Finset.mem_filter.mp hE).2 with ⟨h1a, h2a, h12, hCol, hHt, hAct1, hReg1, hOpReg2, _⟩
            have hGtPair : ∀ {u v : Fin n × Fin n}, u ≠ v → u ≠ a ∨ v ≠ a → Collinear (toZ a) (toZ pr.1) (toZ pr.2) →
                (u = a ∨ u = pr.1 ∨ u = pr.2) → (v = a ∨ v = pr.1 ∨ v = pr.2) → p.R0 < bdyLineHeight (u, v) := by
              intro u v huv _ _ hu hv
              have hEqH : bdyLineHeight (u, v) = bdyLineHeight (a, pr.2) := by
                rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                · exact (huv rfl).elim
                · exact bdyLineHeight_eq_of_collinear_ne h1a.symm h2a.symm hCol
                · rfl
                · rw [bdyLineHeight_symm]; exact bdyLineHeight_eq_of_collinear_ne h1a.symm h2a.symm hCol
                · exact (huv rfl).elim
                · have h1 := bdyLineHeight_eq_of_collinear_ne h12 h1a (collinear_symm_123 hCol).2.2.2.1
                  rw [h1, bdyLineHeight_symm]; exact bdyLineHeight_eq_of_collinear_ne h1a.symm h2a.symm hCol
                · rw [bdyLineHeight_symm]
                · rw [bdyLineHeight_symm]
                  have h1 := bdyLineHeight_eq_of_collinear_ne h12 h1a (collinear_symm_123 hCol).2.2.2.1
                  rw [h1, bdyLineHeight_symm]; exact bdyLineHeight_eq_of_collinear_ne h1a.symm h2a.symm hCol
                · exact (huv rfl).elim
              rw [hEqH]; exact lt_of_le_of_lt hR0RB2 hHt
            refine Finset.mem_filter.mpr ⟨stkP3_mem_stkGeoRealizationsRes_iff.mpr ⟨?_, rfl, ?_, ?_, ?_, fun t₁ t₂ hNe => (hNe (Fin.ext (by have ht1 := t₁.2; have ht2 := t₂.2; dsimp only [U_a] at ht1 ht2; omega))).elim⟩, ?_, ?_⟩
            · intro i₁ i₂ hEq; dsimp [emb] at hEq
              rcases (by have hi1 := i₁.2; dsimp only [U_a] at hi1; omega : i₁.1 = 0 ∨ i₁.1 = 1 ∨ i₁.1 = 2) with h1 | h1 | h1 <;>
                rcases (by have hi2 := i₂.2; dsimp only [U_a] at hi2; omega : i₂.1 = 0 ∨ i₂.1 = 1 ∨ i₂.1 = 2) with h2 | h2 | h2 <;>
                simp [h1, h2] at hEq
              · exact Fin.ext (by omega)
              · exact (h1a hEq.symm).elim
              · exact (h2a hEq.symm).elim
              · exact (h1a hEq).elim
              · exact Fin.ext (by omega)
              · exact (h12 hEq).elim
              · exact (h2a hEq).elim
              · exact (h12 hEq.symm).elim
              · exact Fin.ext (by omega)
            · intro i hi0; dsimp [emb, U_a]
              rcases (by have hi2 := i.2; dsimp only [U_a] at hi2; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
              · simp [h1]; exact hReg1
              · simp [h2]; exact (Finset.mem_inter.mp hOpReg2).2
            · intro i₁ i₂ hNe; dsimp only [emb]
              have hNeP : emb pr i₁ ≠ emb pr i₂ := by
                intro hEq; dsimp [emb] at hEq
                rcases (by have hi1 := i₁.2; dsimp only [U_a] at hi1; omega : i₁.1 = 0 ∨ i₁.1 = 1 ∨ i₁.1 = 2) with h1 | h1 | h1 <;>
                  rcases (by have hi2 := i₂.2; dsimp only [U_a] at hi2; omega : i₂.1 = 0 ∨ i₂.1 = 1 ∨ i₂.1 = 2) with h2 | h2 | h2 <;>
                  simp [h1, h2] at hEq
                · exact hNe (Fin.ext (by omega))
                · exact h1a hEq.symm
                · exact h2a hEq.symm
                · exact h1a hEq
                · exact hNe (Fin.ext (by omega))
                · exact h12 hEq
                · exact h2a hEq
                · exact h12 hEq.symm
                · exact hNe (Fin.ext (by omega))
              refine hGtPair hNeP (Or.elim (Classical.em (emb pr i₁ = a)) (fun h => Or.inr (fun h2 => hNeP (h.trans h2.symm))) (fun h => Or.inl h)) hCol ?_ ?_
              · split_ifs <;> tauto
              · split_ifs <;> tauto
            · intro k
              rw [show k = ⟨0, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ from Fin.ext (by have hk2 := k.2; dsimp only [U_a, StkResIdx.pathLen] at hk2 ⊢; omega)]
              simpa [emb, spineSlot, midSlot] using ⟨hCol, hHt⟩
            · intro i hi
              have hi0 := (Finset.mem_filter.mp hi).2.1
              rcases (by have hi2 := i.2; dsimp only [U_a, StkResIdx.pathLen] at hi2; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
              · have hE : i = ⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ := Fin.ext h1; rw [hE]
                dsimp [emb]; unfold IsSlotActiveAt at hAct1 ⊢
                cases hPl : T_suf.midPlaced t with
                | false =>
                  have hN1 : ¬ ∃ t' ∈ P_suf, midSlot t = midSlot t' := by
                    rintro ⟨t', ht', hEq⟩
                    have htt : t = t' := Fin.ext (by have := congrArg Fin.val hEq; dsimp only [midSlot] at this; omega)
                    rw [← htt] at ht'; simp [P_suf, hPl] at ht'
                  have hN2 : ¬ ∃ k' ∈ P_Ua, (⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ : Fin (2 * U_a.pathLen + 1)) = midSlot k' := by
                    rintro ⟨k', hk', _⟩; simp [P_Ua, hPl] at hk'
                  rw [if_neg hN1] at hAct1; rw [if_neg hN2]; exact hAct1
                | true =>
                  have hY1 : ∃ t' ∈ P_suf, midSlot t = midSlot t' := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, rfl⟩
                  have hY2 : ∃ k' ∈ P_Ua, (⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ : Fin (2 * U_a.pathLen + 1)) = midSlot k' :=
                    ⟨⟨0, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩, by simp [P_Ua, hPl], Fin.ext (by simp [midSlot])⟩
                  rw [if_pos hY1] at hAct1; rw [if_pos hY2]; exact hAct1
              · have hE : i = ⟨2, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ := Fin.ext h2; rw [hE]
                dsimp [emb]; unfold IsSlotActiveAt; rw [if_neg (by rintro ⟨k', _, hEq⟩; have := congrArg Fin.val hEq; dsimp only [midSlot] at this; omega)]
                exact (Finset.mem_inter.mp hOpReg2).1
            · have hsVal : s.1 = 1 ∨ s.1 = 2 := by have hs2 := s.2; dsimp only [U_a, StkResIdx.pathLen] at hs2; omega
              dsimp [emb]; rw [if_neg hs0]; simpa [l, band1LineOfPtDir_dir] using hMemL
          rw [← Finset.card_image_of_injOn hInjE]
          have hStep := le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf =>
            stkP3_finset_mem_filter_mk_p3 (stkP3_finset_mem_filter_val_p3 (hImgE hf)))) hB1
          have hM := mul_le_mul_of_nonneg_right hSaveMicro
            (mul_nonneg (mul_nonneg (by linarith only [hCw64] : (0 : ℝ) ≤ C_w) (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ))) (mul_nonneg hWt1NN hWt2NN))
          exact le_trans hStep (le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring))))
        have hSide2 : ((E_all.filter fun pr => pr.2 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
            C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
          simpa only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using
            hOpSide ⟨2, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ (by dsimp only; omega)
              (by rintro ⟨k', _, hEq⟩; have := congrArg Fin.val hEq; dsimp only [midSlot] at this; omega)
        have hSide1 : ((E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
            2 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
          cases hPl : T_suf.midPlaced t with
          | false =>
            have h1 : ((E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
                C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := by
              simpa only [↓reduceIte] using
                hOpSide ⟨1, by dsimp only [U_a, StkResIdx.pathLen]; omega⟩ (by dsimp only; omega) (by rintro ⟨k', hk', _⟩; simp [P_Ua, hPl] at hk')
            have hNN : 0 ≤ C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 := mul_nonneg (mul_nonneg (by positivity) hWt1NN) hWt2NN
            linarith only [h1, hNN]
          | true =>
            let S_pl := st.placed ∩ latticeLinePts d.1 l.toLatticeIntercept
            have hSPlLe2 : S_pl.card ≤ 2 := by
              by_contra hGt; push Not at hGt
              obtain ⟨T, hTSub, hT3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hGt)
              rw [Finset.card_eq_three] at hT3; rcases hT3 with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
              have hm1 := Finset.mem_inter.mp (hTSub (by simp : p₁ ∈ ({p₁, p₂, p₃} : Finset _)))
              have hm2 := Finset.mem_inter.mp (hTSub (by simp : p₂ ∈ ({p₁, p₂, p₃} : Finset _)))
              have hm3 := Finset.mem_inter.mp (hTSub (by simp : p₃ ∈ ({p₁, p₂, p₃} : Finset _)))
              exact hInv.1 p₁ hm1.1 p₂ hm2.1 p₃ hm3.1 h12 h23 h13
                (collinear_of_mem_latticeLinePts (paperBand1DirIdx_ne_zero d) hm1.2 hm2.2 hm3.2)
            let F1 := E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept
            have hMaps1 : ∀ pr ∈ F1, pr.1 ∈ S_pl := fun pr hpr => by
              rcases Finset.mem_filter.mp hpr with ⟨hE, hL⟩
              have hAct := (Finset.mem_filter.mp hE).2.2.2.2.2.2.1
              unfold IsSlotActiveAt at hAct; rw [if_pos ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, rfl⟩] at hAct
              exact Finset.mem_inter.mpr ⟨hAct, hL⟩
            have hFib1 : ∀ u ∈ S_pl, ((F1.filter fun pr => pr.1 = u).card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wt2 := fun u _ => by
              by_cases hE : (F1.filter fun pr => pr.1 = u) = ∅
              · rw [hE, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (by positivity) hWt2NN
              · obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
                have hP0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr₀).1).1).2
                have hU0 : pr₀.1 = u := (Finset.mem_filter.mp hpr₀).2
                have hau : a ≠ u := fun h => hP0.1 (hU0.trans h.symm)
                have hHtU : RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (a.1.1 : ℤ), (u.2.1 : ℤ) - (a.2.1 : ℤ))) := by
                  change RB2 < bdyLineHeight (a, u)
                  rw [bdyLineHeight_eq_of_collinear_ne hau hP0.2.1.symm (by have hC := hP0.2.2.2.1; rw [hU0] at hC; exact hC)]; exact hP0.2.2.2.2.1
                have hInj2 : Set.InjOn Prod.snd (↑(F1.filter fun pr => pr.1 = u) : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
                  intro p₁ hp₁ p₂ hp₂ hEq
                  rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
                  exact Prod.ext (hp₁.2.trans hp₂.2.symm) hEq
                have hImg2 : (F1.filter fun pr => pr.1 = u).image Prod.snd ⊆
                    st.openSet ∩ primLinePts a u ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t.succ)) := by
                  intro v hv; rcases Finset.mem_image.mp hv with ⟨pr, hpr, rfl⟩
                  have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1).2
                  have hU : pr.1 = u := (Finset.mem_filter.mp hpr).2
                  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hP.2.2.2.2.2.2.2.1).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hU] using hP.2.2.2.1⟩⟩,
                    (Finset.mem_inter.mp hP.2.2.2.2.2.2.2.1).2⟩
                have hOB := (open_primLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
                  hMomMicro hMomBdy hau hHtU (T_suf.region (spineSlot t.succ)) hLive2.1 hLive2.2).1
                rw [if_neg (by simp [hMac2])] at hOB
                rw [← Finset.card_image_of_injOn hInj2, hWt2Eq]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg2)) hOB
            have hDec : (F1.card : ℝ) = ∑ u ∈ S_pl, ((F1.filter fun pr => pr.1 = u).card : ℝ) := by
              exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hMaps1)
            have hWt1Eq : wt1 = 1 / (n : ℝ) := by dsimp [wt1]; unfold slotWtAt; rw [if_pos ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, rfl⟩]
            have hC : (F1.card : ℝ) ≤ 128 * ((n : ℝ) / (RB2 : ℝ)) * wt2 := by
              rw [hDec]
              calc _ ≤ (S_pl.card : ℝ) * (64 * ((n : ℝ) / (RB2 : ℝ)) * wt2) := by
                      calc _ ≤ ∑ _u ∈ S_pl, _ := Finset.sum_le_sum hFib1
                        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 2 * (64 * ((n : ℝ) / (RB2 : ℝ)) * wt2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hSPlLe2) (mul_nonneg (by positivity) hWt2NN)
                _ = _ := by ring
            rw [hWt1Eq]
            have hEq : 2 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * wt2 =
                (2 * C_w * ((n : ℝ) / (RB2 : ℝ)) * wt2) * Real.log (n : ℝ) := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
            have hQNN : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * wt2 := mul_nonneg (by positivity) hWt2NN
            dsimp only [F1] at hC; rw [hEq]
            have hM1 : 128 * (((n : ℝ) / (RB2 : ℝ)) * wt2) ≤ 2 * C_w * (((n : ℝ) / (RB2 : ℝ)) * wt2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hCw64]) hQNN
            have hM2 : 2 * C_w * (((n : ℝ) / (RB2 : ℝ)) * wt2) ≤ (2 * C_w * (((n : ℝ) / (RB2 : ℝ)) * wt2)) * Real.log (n : ℝ) :=
              le_mul_of_one_le_right (mul_nonneg (by linarith only [hCw64]) hQNN) hLogGe1
            exact le_trans hC (le_trans (le_of_eq (by ring)) (le_trans hM1 (le_trans hM2 (le_of_eq (by ring)))))
        have hU : ((E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept ∨ pr.2 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
            ((E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) +
            ((E_all.filter fun pr => pr.2 ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) := by
          have hS : (E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept ∨ pr.2 ∈ latticeLinePts d.1 l.toLatticeIntercept) ⊆
              (E_all.filter fun pr => pr.1 ∈ latticeLinePts d.1 l.toLatticeIntercept) ∪ (E_all.filter fun pr => pr.2 ∈ latticeLinePts d.1 l.toLatticeIntercept) := by
            intro x hx; rcases Finset.mem_filter.mp hx with ⟨h1, h2 | h2⟩ <;>
              [exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2⟩); exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2⟩)]
          exact_mod_cast le_trans (Finset.card_le_card hS) (Finset.card_union_le _ _)
        linarith only [hU, hSide1, hSide2]
      have hAll : (E_all.card : ℝ) ≤ ((E_all.filter fun pr => pr.1 = u₀ ∨ pr.2 = u₀).card : ℝ) +
          ∑ d : PaperBand1DirIdx p.R0, ((E_all.filter fun pr =>
            pr.1 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept ∨
            pr.2 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubU) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add le_rfl Finset.card_biUnion_le))
      have hSumD : (∑ d : PaperBand1DirIdx p.R0, ((E_all.filter fun pr =>
            pr.1 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept ∨
            pr.2 ∈ latticeLinePts d.1 (band1LineOfPtDir d u₀).toLatticeIntercept).card : ℝ)) ≤
          (D : ℝ) * (3 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2) := by
        calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, _ := Finset.sum_le_sum fun d _ => hB1Bd d
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hEqD : (128 + 3 * (D : ℝ) * C_w) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 =
          128 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2 +
          (D : ℝ) * (3 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wt1 * wt2) := by ring
      linarith only [hAll, hPtBd, hSumD, hEqD])
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f_s hf_s => by
    have h1 := stkP3_finset_mem_filter_val_p3 hf_s
    have h2 := stkP3_finset_mem_filter_val_p3 h1.1
    exact stkP3_finset_mem_filter_mk_p3 ⟨h2.1, h2.2, h1.2⟩)) hCall

end NoThreeInLine.Closure
