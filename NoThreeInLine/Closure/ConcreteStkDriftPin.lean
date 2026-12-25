import NoThreeInLine.Closure.ConcreteStkDriftPeel
import NoThreeInLine.Closure.ConcreteStkDriftFirst

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

private lemma cre_filter_val {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ @Finset.filter α p dp s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p dp s a).mp h

private lemma cre_filter_mk {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p dp s :=
  (@Finset.mem_filter α p dp s a).mpr h

lemma stkCre_isPlaced {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (i : Fin (2 * ((stkResDepth1Prefix r).len.1 + 1) + 1)) :
    (stkResDepth1Prefix r).template.isPlaced i =
      r.template.isPlaced ⟨i.1, by have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; omega⟩ := by
  unfold Band3PathTemplateRes.isPlaced; dsimp only [stkResDepth1Prefix]
  by_cases hOdd : i.1 % 2 = 1
  · rw [dif_pos hOdd, dif_pos hOdd]
    congr 1; apply Fin.ext; have hi := i.2; dsimp only [stkResDepth1Prefix] at hi; dsimp only; omega
  · rw [dif_neg hOdd, dif_neg hOdd]

private lemma stkCreate_constant {A C m R : ℝ} (ha : 1 ≤ A) (hc : 1 ≤ C)
    (hm : 1 ≤ m) (hr : 0 ≤ R) (b : Prop) [Decidable b] :
    (if b then 64 * (m/R) else A*C) * (if b then 1 else 1/R) ≤ 64 * A * C * (m/R) := by
  have h1 := one_le_mul_of_one_le_of_one_le ha hc
  have h0 := zero_le_one.trans h1
  split_ifs
  · rw [mul_one]
    have h := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 64) h1
    exact mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) (div_nonneg (zero_le_one.trans hm) hr)
  · exact mul_le_mul (by rw [mul_assoc]; exact le_mul_of_one_le_left h0 (by norm_num))
      (div_le_div_of_nonneg_right hm hr) (one_div_nonneg.mpr hr) (by rw [mul_assoc]; positivity)

set_option maxHeartbeats 6800000 in
/-- A fixed newly placed point costs at most m/R on this scale. For the
first triple the micro endpoint is counted on its line. For a later
triple the suffix walk has exactly one fixed midpoint. -/
theorem stkRes_sharp_cre_pin_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_stk_all : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll1 : 1 ≤ C_stk_all)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j st)
    (hD1AllSig : ∀ σ : Fin 3 → Band1StateSig certScheduleBaseActual.R0,
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        ((stkResDepth1Prefix r).withTemplate ⟨(stkResDepth1Prefix r).template.midPlaced, (stkResDepth1Prefix r).template.region, σ⟩) st ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (stkResDepth1Prefix r) j)
    (j_mid : Fin (r.len.1 + 1)) (hPlJ : r.template.midPlaced j_mid = true)
    (hLiveMid : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))))
    (w : Fin n × Fin n) (hwO : w ∈ st.openSet) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let F_cre := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet) ∧
      f (midSlot j_mid) = w
    (F_cre.card : ℝ) ≤
      64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn D C_w F_cre
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)

  have hCstkAll : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll1
  have hCw0 : 0 ≤ C_w := zero_le_one.trans hCwGe1
  have hm1 : (1 : ℝ) ≤ m_micro := by exact_mod_cast hm
  have hLog0 := zero_le_one.trans hLogGe1
  let r₀ := stkResDepth1Prefix r
  let L := r.len.1
  let P_tail : Finset (Fin L) := Finset.univ.filter fun t => r.template.midPlaced ⟨t.1 + 1, by have := t.2; omega⟩ = true
  let reg_tail : Fin (2 * L + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 + i.1, by have := i.2; omega⟩
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hLiveTail : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ t ∈ P_tail, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail i)) := fun i hi hNP => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    refine hLiveOp ⟨2 + i.1, by have := i.2; omega⟩ (by
      simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, show 2 + i.1 ≠ 0 by omega⟩
      unfold Band3PathTemplateRes.isPlaced; dsimp only
      by_cases hOdd : (2 + i.1) % 2 = 1
      · rw [dif_pos hOdd]
        cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
        · rfl
        · exfalso; exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
            Fin.ext (by simp [midSlot]; omega)⟩
      · rw [dif_neg hOdd])
  let proj0 : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩
  let projT : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * L + 1) → Fin n × Fin n) := fun f i => f ⟨2 + i.1, by have := i.2; omega⟩

  let F₀ := F_cre.image proj0
  have hGeo0 : ∀ f ∈ F_cre, proj0 f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ := by
    intro f hf
    have hfG := (Finset.mem_filter.mp hf).1
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hRg, hB1, hTr, _⟩
    unfold stkGeoRealizationsRes
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
      hRt, fun i hi0 => hRg ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0,
      fun a b hab => hB1 _ _ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
      fun t => by rw [show t = ⟨0, by omega⟩ from Fin.ext (by dsimp; have ht := t.2; dsimp [r₀, stkResDepth1Prefix] at ht; omega)]; exact hTr ⟨0, by omega⟩,
      fun t₁ t₂ hne => absurd (Fin.ext (by have h1 := t₁.2; have h2 := t₂.2; dsimp [r₀, stkResDepth1Prefix] at h1 h2; omega : t₁.1 = t₂.1)) hne⟩
  have hEnd : ∀ g ∈ F₀, g ⟨2,by omega⟩ ∈ st.openSet := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp hf).2.2.1 ⟨2,by omega⟩ (by
      simp [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Band3PathTemplateRes.isPlaced])
  let B : ℝ := if j_mid.val = 0 then 64 * ((m_micro : ℝ)/(RB2 : ℝ)) else (2 : ℝ)^(3*D) * C_stk_all
  let E : ℝ := if j_mid.val = 0 then 1 else 1/(RB2 : ℝ)
  have hB : (F₀.card : ℝ) ≤ B * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
    dsimp only [B]
    by_cases hz : j_mid.val = 0
    · rw [if_pos hz]
      have h0 : j_mid = ⟨0,Nat.zero_lt_succ _⟩ := Fin.ext hz
      have hp : r.template.midPlaced ⟨0,Nat.zero_lt_succ _⟩ = true := h0 ▸ hPlJ
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
        (stkCreate_first_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hDisj hHS hQSlLo hMomMicro hMomBdy r hGood hNotRet hp w)
      intro g hg
      have he := hEnd g hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      have hw := (Finset.mem_filter.mp hf).2.2.2
      rw [h0] at hw
      exact cre_filter_mk ⟨hGeo0 f hf,he,hw⟩
    rw [if_neg hz]
    have hSub : F₀ ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r₀.len.1+1)+1) → Band1StateSig p.R0 =>
        stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region,σ⟩) st := by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨_,hPl,hOp,_⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (proj0 f i), Finset.mem_univ _,
        cre_filter_mk ⟨hGeo0 f hf, ?_, ?_⟩⟩
      · intro i hi0 hp
        have hi : i.val < 3 := i.isLt
        let k : Fin (2*(r.len.val+1)+1) := ⟨i.val,by omega⟩
        have hne : k ≠ midSlot j_mid := by
          intro eq
          have hval : i.val = 2*j_mid.val+1 := congrArg Fin.val eq
          omega
        refine hPl k (Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi0⟩⟩)
        exact (stkCre_isPlaced r i).symm.trans hp
      · intro i hi0 ho
        have hi : i.val < 3 := i.isLt
        refine ⟨hOp ⟨i.val,by omega⟩ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi0⟩),rfl⟩
        exact (stkCre_isPlaced r i).symm.trans ho
    have hSum : (F₀.card : ℝ) ≤ ∑ σ : Fin (2 * (r₀.len.1+1)+1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩) st := by
      simp_rw [stkResRawCount_eq_card_validSet]
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hCardS : ((Fintype.card (Fin (2 * (r₀.len.1+1)+1) → Band1StateSig p.R0) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * D) := by
      rw [Fintype.card_fun, Fintype.card_fin,show 2*(r₀.len.1+1)+1 = 3 from rfl]
      have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
      rw [hSig, ← pow_mul, mul_comm]; push_cast <;> rfl
    calc (F₀.card : ℝ) ≤ ∑ _σ : Fin (2 * (r₀.len.1+1)+1) → Band1StateSig p.R0, C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hD1AllSig σ)
      _ = ((Fintype.card (Fin (2 * (r₀.len.1+1)+1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [hCardS]; ring

  let S : Finset (Fin L) := Finset.univ.filter fun t => t.val + 1 = j_mid.val
  have hGeoT : ∀ f ∈ F_cre, projT f ∈ geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (proj0 f ⟨2,by omega⟩) reg_tail := by
    intro f hf
    have hfG := (Finset.mem_filter.mp hf).1
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hRg, _, hTr, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), rfl,
      fun i hi0 => hRg ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega),
      fun t => by
        have hT := hTr ⟨t.1 + 1, by have := t.2; omega⟩
        have e1 : (⟨2 + (spineSlot t.castSucc).1, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            midSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)) := Fin.ext (by simp [midSlot]; omega)
        have e3 : (⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3]; exact hT,
      fun j₁ j₂ hne => by
        have hD := hDist ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have e1 : (⟨2 + (spineSlot j₁.castSucc).1, by have := (spineSlot j₁.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (spineSlot j₁.succ).1, by have := (spineSlot j₁.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        have e3 : (⟨2 + (spineSlot j₂.castSucc).1, by have := (spineSlot j₂.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e4 : (⟨2 + (spineSlot j₂.succ).1, by have := (spineSlot j₂.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3, e4]; exact hD⟩
  have hAct : ∀ f ∈ F_cre, ∀ i ∈ walkFreeSlots S, IsSlotActiveAt st P_tail i (projT f i) := by
    intro f hf i hi
    obtain ⟨_,hpl,hop,_⟩ := Finset.mem_filter.mp hf
    have hPl : ∀ x : Fin (2*(r.len.val+1)+1), x.val ≠ 0 → r.template.isPlaced x = true →
        x ≠ midSlot j_mid → f x ∈ st.placed := fun x hx hp hne =>
      hpl x (Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hx⟩⟩)
    have hOp : ∀ x : Fin (2*(r.len.val+1)+1), x.val ≠ 0 → r.template.isPlaced x = false →
        f x ∈ st.openSet := fun x hx ho => hop x (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,hx⟩)
    have hi0 := (Finset.mem_filter.mp hi).2.1
    unfold IsSlotActiveAt; split_ifs with hIn
    · rcases hIn with ⟨t, ht, rfl⟩
      exact hPl ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ (show 2 + (midSlot t).1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced
        simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega]
        exact (Finset.mem_filter.mp ht).2) (by
        intro eq
        have hv : 2 + (2*t.val+1) = 2*j_mid.val+1 := congrArg Fin.val eq
        exact (Finset.mem_filter.mp hi).2.2 t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩) rfl)
    · exact hOp ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced; dsimp only
        by_cases hOdd : (2 + i.1) % 2 = 1
        · rw [dif_pos hOdd]
          cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
          · rfl
          · exfalso; exact hIn ⟨⟨i.1 / 2, by have := i.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
              Fin.ext (by simp [midSlot]; omega)⟩
        · rw [dif_neg hOdd])
  have hInjTail : ∀ g₀ : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n, Set.InjOn projT (F_cre.filter fun f => proj0 f = g₀ : Set _) := fun g₀ f₁ hf₁ f₂ hf₂ hEq => by
    have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
    funext i
    by_cases hLt3 : i.1 < 3
    · exact congrFun (hP1.trans hP2.symm) ⟨i.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩
    · have := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩; dsimp [projT] at this
      convert this using 2 <;> exact Fin.ext (by dsimp; omega)

  let W := ((n : ℝ)^2 * Real.log (n : ℝ))^L *
    (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i)
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hLog0) _)
    (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
  have hE : 0 ≤ E := by dsimp only [E]; split <;> positivity
  have hFib : ∀ g ∈ F₀, ((F_cre.filter fun f => proj0 f = g).card : ℝ) ≤ C_w^L * E * W := by
    intro g hg
    have hne : g ⟨2,by omega⟩ ∉ st.placed := Finset.disjoint_left.mp hDisj (hEnd g hg)
    have hs := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy L (g ⟨2,by omega⟩) hne P_tail S reg_tail
      (fun i hi => hLiveTail i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩)) (fun _ => w)
    rw [← Finset.card_image_of_injOn (hInjTail g)]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hs.trans_eq ?_)
    · intro x hx
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hfF,hgEq⟩ := Finset.mem_filter.mp hf
      have hG := hGeoT f hfF
      rw [hgEq] at hG
      refine cre_filter_mk ⟨hG,hAct f hfF,fun t ht => ?_⟩
      have hv := (Finset.mem_filter.mp ht).2
      have he : (⟨2 + (midSlot t).val, by have := (midSlot t).isLt; omega⟩ : Fin (2*(r.len.val+1)+1)) =
          midSlot j_mid := Fin.ext (by dsimp [midSlot]; omega)
      exact (congrArg f he).trans (Finset.mem_filter.mp hfF).2.2.2
    · dsimp only [W,E]
      by_cases hz : j_mid.val = 0
      · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
          Nat.succ_ne_zero _ ((Finset.mem_filter.mp ht).2.trans hz)
        rw [hS,if_pos hz,Finset.card_empty,pow_zero,pow_zero,div_one]
        <;> ring
      · let t : Fin L := ⟨j_mid.val-1,by have := j_mid.isLt; dsimp only [L]; omega⟩
        have he : t.val + 1 = j_mid.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
        have hS : S = {t} := by
          ext u; simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by omega),fun h => h.symm ▸ he⟩
        have ht : t ∈ P_tail := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          exact (congrArg r.template.midPlaced (Fin.ext he)).trans hPlJ
        rw [hS,if_neg hz,Finset.card_singleton,pow_one,pow_one,← stkCreate_walk_prod hn P_tail reg_tail t ht]
        <;> ring
  have hDec : (F_cre.card : ℝ) = ∑ g ∈ F₀, ((F_cre.filter fun f => proj0 f = g).card : ℝ) := by
    have hx : F_cre.card = ∑ g ∈ F₀, (F_cre.filter fun f => proj0 f = g).card :=
      Finset.card_eq_sum_card_fiberwise (f := proj0) (s := F_cre) (t := F₀)
        (fun f hf => Finset.mem_image_of_mem _ hf)
    exact_mod_cast hx
  have hV0 := (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r₀ j).le
  have hNorm : B*E ≤ 64*(2:ℝ)^(3*D)*C_stk_all*((m_micro:ℝ)/(RB2:ℝ)) :=
    stkCreate_constant (one_le_pow₀ (by norm_num)) hCstkAll1 hm1 hRB2Pos.le _
  have hVL : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j * W ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
    stkCreate_prefix_scale_le hn hR0RB2 hm r j
  have hBNN : 0 ≤ B := by dsimp only [B]; split <;> positivity
  have hPowLe : C_w ^ L ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (le_of_lt r.len.isLt)
  rw [hDec]
  refine (Finset.sum_le_sum hFib).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hB (mul_nonneg (mul_nonneg (pow_nonneg hCw0 _) hE) hW)).trans ?_
  have hfinish := mul_le_mul
    (mul_le_mul hNorm hPowLe (pow_nonneg hCw0 _) (by positivity))
    hVL (mul_nonneg hV0 hW) (by positivity)
  exact (le_of_eq (by ring)).trans (hfinish.trans_eq (by ring))

end NoThreeInLine.Closure
