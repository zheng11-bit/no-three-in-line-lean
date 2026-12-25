import NoThreeInLine.Closure.ConcreteConSeqCore

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

private lemma isSlotActiveAt_congr {n R0 m₁ m₂ : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n R0)}
    {P₁ : Finset (Fin m₁)} {P₂ : Finset (Fin m₂)}
    {i₁ : Fin (2 * m₁ + 1)} {i₂ : Fin (2 * m₂ + 1)} {x : Fin n × Fin n}
    (h : (∃ j ∈ P₁, i₁ = midSlot j) ↔ (∃ j ∈ P₂, i₂ = midSlot j))
    (hA : IsSlotActiveAt st P₂ i₂ x) : IsSlotActiveAt st P₁ i₁ x := by
  unfold IsSlotActiveAt at hA ⊢
  by_cases hM : ∃ j ∈ P₁, i₁ = midSlot j
  · rw [if_pos hM]; rw [if_pos (h.mp hM)] at hA; exact hA
  · rw [if_neg hM]; rw [if_neg (mt h.mpr hM)] at hA; exact hA

set_option maxHeartbeats 3200000 in
theorem con_base_pinned_slot_expect_le
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k_eval m₁ : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k_eval c)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    {α : Type*} [Fintype α] [DecidableEq α]
    (coordOf : (w : SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁) →
      seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win w → α)
    (hCoordInj : ∀ {w₁ w₂} (h₁ : _) (h₂ : _), coordOf w₁ h₁ = coordOf w₂ h₂ → w₁ = w₂)
    {m_l1 : ℕ}
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (Base Base' : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r)
    (hSub' : Base' ⊆ Base)
    {M_pin : ℝ} (hMpin0 : 0 ≤ M_pin)
    (hCard' : (Base'.card : ℝ) ≤ M_pin * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅,
        slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i)
    (pCoord : α → ℝ) (hp0 : ∀ a, 0 ≤ pCoord a)
    {K_fac : ℝ} (hKfac1 : 1 ≤ K_fac)
    (hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win),
      x ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pCoord (coordOf (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
    (hWitSum : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), f ∈ Base →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let l := band1LineOfPtDir (s1Dir e) (f (s1Slot e))
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
    {B_inv : ℝ} (hBinv1 : 1 ≤ B_inv)
    (hInvProd :
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv)) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let candWit : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let pairAct : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
        Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop := fun fw =>
      (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter pairAct
    let edgeOf : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
        Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset α := fun fw =>
      if hU : (Finset.univ : Finset α).Nonempty then
        (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h else hU.choose) ∪
        ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
          (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then
              coordOf (fw.2 e) h else hU.choose)
      else ∅
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (∑ fw ∈ I_base.filter (fun fw => fw.1 ∈ Base'), ∏ a ∈ edgeOf fw, pCoord a) ≤
      (M_pin * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_inv) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
  intro p spec candWit pairAct I_base edgeOf S1 P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hPfacPos : 0 < P_fac :=
    mul_pos (Finset.prod_pos fun i hi => hInvProd.1 i hi) (Finset.prod_pos fun e he => hInvProd.2.1 e he)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot] <;> omega
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hT, Fin.ext (by dsimp [midSlot]; omega)⟩
      · cases hT
    · rintro ⟨j, hjT, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT
  have hInjS1 : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) := fun a b h =>
    hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
  have hS1ImgSub : (Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) ⊆ S1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
  have hPNewPlusMl1 : P_new.card + m_l1 ≤ q.Mfac := by
    have hFac := conRes_fac_le_Mfac q hQD hMHi r
    have hPN : P_new.card ≤ r.template.placedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hM1 : m_l1 ≤ r.freeState1Count := by
      have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
      rw [← hEq]
      calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
              rw [Finset.card_image_of_injective _ hInjS1, Finset.card_univ, Fintype.card_fin]
        _ ≤ S1.card := Finset.card_le_card hS1ImgSub
    omega
  have hPtNeWit : ∀ fw ∈ I_base, ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun fw hfw j hj e hEq => by
    have hfG := hBaseSub (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    have hwMem := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1) e
    rw [← hEq] at hwMem
    rcases Finset.mem_union.mp hwMem with hR | hV
    · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩; rw [Sum.inl.inj hxEq] at hx
      have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
        rw [← h, Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at this
        rw [(Finset.mem_filter.mp this).2] at hF; cases hF
      exact conGeo_band1Line_ne_of_ne hn hm r hfG hSlotNe (fun ⟨h1, _⟩ => hMidNP j h1) (s1Dir e)
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
    · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
  have hPerF : ∀ f ∈ Base',
      (∑ fw ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a) ≤
        (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := fun f hf' => by
    have hfB : f ∈ Base := hSub' hf'
    have hfG := hBaseSub hfB; have hInjF := (Finset.mem_filter.mp hfG).2.1; have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
    set cPt : ℝ := ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
      concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))
    have hcPt0 : 0 ≤ cPt := Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
    by_cases hFibEmp : (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f) = ∅
    · rw [hFibEmp, Finset.sum_empty]
      exact mul_nonneg hcPt0 (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
    · obtain ⟨fw₁, hfw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFibEmp
      let actCand : Fin m_l1 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun e =>
        (candWit f e).filter (seqGridWitActive spec st₀ A_win)
      have h1Mem : ∀ e : Fin m_l1, fw₁.2 e ∈ actCand e := fun e => by
        rcases Finset.mem_filter.mp hfw₁ with ⟨h1, hEq⟩; have hI := (Finset.mem_filter.mp h1).1
        exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e; rwa [hEq] at this,
          (Finset.mem_filter.mp hI).2.2 e⟩
      let proj : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
          ((e : Fin m_l1) → {w // w ∈ actCand e}) := fun fw e =>
        if h : fw ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f) then
          ⟨fw.2 e, by
            rcases Finset.mem_filter.mp h with ⟨h1, hEq⟩; have hI := (Finset.mem_filter.mp h1).1
            exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e; rwa [hEq] at this,
              (Finset.mem_filter.mp hI).2.2 e⟩⟩
        else ⟨fw₁.2 e, h1Mem e⟩
      have hProjInj : Set.InjOn proj ((I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f)) := fun a ha b hb hEq => by
        have ha' : a ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f) := ha
        have hb' : b ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f) := hb
        refine Sigma.ext ((Finset.mem_filter.mp ha').2.trans (Finset.mem_filter.mp hb').2.symm) (heq_of_eq ?_)
        funext e; have hE := congrArg (fun g => (g e).1) hEq; dsimp only [proj] at hE; rwa [dif_pos ha', dif_pos hb'] at hE
      have hTermLe : ∀ fw ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f),
          (∏ a ∈ edgeOf fw, pCoord a) ≤
            cPt * ∏ e : Fin m_l1, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨h1, hEq⟩; have hI := (Finset.mem_filter.mp h1).1
        rcases (Finset.mem_filter.mp hI).2 with ⟨hPAct, hWAct⟩
        have hInjW := (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).2
        by_cases hU : (Finset.univ : Finset α).Nonempty
        · let imgP := P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct j.1 j.2)
          let imgE := (Finset.univ : Finset (Fin m_l1)).image fun e => coordOf (fw.2 e) (hWAct e)
          have hEdEq : edgeOf fw = imgP ∪ imgE := by
            ext a; dsimp only [edgeOf]; rw [dif_pos hU]
            simp only [Finset.mem_union, imgP, imgE, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩); left; rw [dif_pos hj]; exact ⟨j, rfl⟩; right; rw [dif_pos he]; exact ⟨e, rfl⟩
            · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩); left; exact ⟨j, hPAct j.1 j.2, by rw [dif_pos (hPAct j.1 j.2)]⟩; right; exact ⟨e, hWAct e, by rw [dif_pos (hWAct e)]⟩
          have hDisjPE : Disjoint imgP imgE := Finset.disjoint_left.mpr fun a h1' h2' => by
            rcases Finset.mem_image.mp h1' with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨e, _, hEq'⟩
            exact hPtNeWit fw hI j.1 j.2 e (hCoordInj _ _ hEq').symm
          rw [hEdEq, Finset.prod_union hDisjPE,
              Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hInjF (by rw [← hEq]; exact Sum.inl.inj (hCoordInj _ _ h))))),
              Finset.prod_image (fun a _ b _ h => hInjW (hCoordInj _ _ h))]
          have hP1 : (∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1))) (hPAct j.1 j.2))) ≤ cPt := by
            dsimp only [cPt]; rw [← Finset.prod_attach P_new]
            refine Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ =>
              hPtFac j.1 j.2 (fw.1 (midSlot j.1)) (hPAct j.1 j.2)
                (by rw [hEq]; exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
          have hE2 : (∏ e : Fin m_l1, pCoord (coordOf (fw.2 e) (hWAct e))) =
              ∏ e : Fin m_l1, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) :=
            Finset.prod_congr rfl fun e _ => by
              have hEq' : (proj fw e).1 = fw.2 e := by dsimp only [proj]; rw [dif_pos hfw]
              congr 1; exact coordOf_congr coordOf _ _ hEq'.symm
          rw [hE2]; exact mul_le_mul_of_nonneg_right hP1 (Finset.prod_nonneg fun _ _ => hp0 _)
        · have hEd0 : edgeOf fw = ∅ := by dsimp only [edgeOf]; rw [dif_neg hU]
          have hPN0 : P_new = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
            hU ⟨coordOf (Sum.inl (fw.1 (midSlot j))) (hPAct j hj), Finset.mem_univ _⟩
          have hM0 : m_l1 = 0 := by
            by_contra hPos; have h0 : 0 < m_l1 := Nat.pos_of_ne_zero hPos
            exact hU ⟨coordOf (fw.2 ⟨0, h0⟩) (hWAct ⟨0, h0⟩), Finset.mem_univ _⟩
          rw [hEd0, Finset.prod_empty]; dsimp only [cPt]; rw [hPN0, Finset.prod_empty, one_mul]; subst hM0; simp
      calc ∑ fw ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a
          ≤ cPt * ∑ fw ∈ (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f),
              ∏ e : Fin m_l1, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hTermLe
        _ = cPt * ∑ g ∈ ((I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f)).image proj,
              ∏ e : Fin m_l1, pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
            rw [Finset.sum_image (fun a ha b hb h => hProjInj ha hb h)]
        _ ≤ cPt * ∑ g ∈ (Finset.univ : Finset ((e : Fin m_l1) → {w // w ∈ actCand e})),
              ∏ e : Fin m_l1, pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)) hcPt0
            intro g _; exact Finset.mem_univ g
        _ = cPt * ∏ e : Fin m_l1, ∑ w ∈ (actCand e).attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by
            congr 1
            exact (Fintype.prod_sum (fun (e : Fin m_l1) (w : {w // w ∈ actCand e}) =>
              pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2))).symm
        _ ≤ cPt * ∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hp0 _) fun e _ => hWitSum e f hfB) hcPt0
  have hFree0 : (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
      ((1 / (n : ℝ)) ^ P_old.card) *
      (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
      (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
    have hPartW : conFreeSlots r ∅ = (P_old.image (midSlot (m := r.pathLen))) ∪ (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) := by
      ext i; simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hiNP; by_cases hPl : r.template.isPlaced i = true
        · unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · let j : Fin r.pathLen := ⟨i.1 / 2, by have := i.2; omega⟩
            have hiEq : i = midSlot j := Fin.ext (by dsimp [midSlot, j]; omega)
            have hjU : j ∈ P_old ∪ P_new := by rw [hPartP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
            rcases Finset.mem_union.mp hjU with hjO | hjN
            · exact Or.inl ⟨j, hjO, hiEq.symm⟩
            · exact Or.inr (Or.inr ⟨j, hjN, hiEq.symm⟩)
          · cases hPl
        · exact Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hPl, hiNP⟩)
      · rintro (⟨j, _, rfl⟩ | ⟨_, hiNP⟩ | ⟨j, _, rfl⟩); exact hMidNP j; exact hiNP; exact hMidNP j
    have hD1 : Disjoint (P_old.image (midSlot (m := r.pathLen))) (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨j, hjO, rfl⟩
        rcases Finset.mem_union.mp h2 with hOp | hN
        · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hOp).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
          have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
        · rcases Finset.mem_image.mp hN with ⟨j', hjN, hEq⟩; exact Finset.disjoint_left.mp hDisjP hjO (hMidInj hEq ▸ hjN)
    have hD2 : Disjoint r.freeOpenSlots (P_new.image (midSlot (m := r.pathLen))) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        rcases Finset.mem_image.mp h2 with ⟨j, hjN, rfl⟩
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hjN; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
    rw [hPartW, Finset.prod_union hD1, Finset.prod_union hD2,
        Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_image (fun a _ b _ h => hMidInj h)]
    have h1 : (∏ j ∈ P_old, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) = (1 / (n : ℝ)) ^ P_old.card := by
      rw [Finset.prod_congr rfl (fun j hj => by unfold slotWtAt; rw [if_pos ⟨j, hj, rfl⟩]), Finset.prod_const]
    have h2 : (∏ i ∈ r.freeOpenSlots, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
        ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) :=
      Finset.prod_congr rfl fun i hi => by
        unfold slotWtAt; rw [if_neg]; rintro ⟨j, hjO, rfl⟩
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
    have h3 : (∏ j ∈ P_new, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) =
        ∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
      Finset.prod_congr rfl fun j hj => by
        unfold slotWtAt; rw [if_neg]; rintro ⟨j', hjO, hEq⟩; exact Finset.disjoint_left.mp hDisjP (hMidInj hEq ▸ hjO) hj
    rw [h1, h2, h3]; ring
  let S1_keep := (Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))
  have hInvUse := hInvProd.2.2 (P_old.image (midSlot (m := r.pathLen))) (S1 \ S1_keep)
    (by rw [hPlEq]; exact Finset.image_subset_image Finset.subset_union_left) Finset.sdiff_subset
  have hKeepLe : (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ e : Fin m_l1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) ≤ P_fac * B_inv := by
    have hEqS : (∏ e : Fin m_l1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
        ∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 := by
      dsimp only [S1_keep]; rw [Finset.prod_image (fun a _ b _ h => hInjS1 h)]
    have hPlSpl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) =
        (∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) := by
      rw [hPlEq, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_union hDisjP]
    have hSSpl : (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
        (∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) *
        (∏ e ∈ S1 \ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS1ImgSub]
    have hOPos : 0 < ∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) :=
      Finset.prod_pos fun j hj => hInvProd.1 (midSlot j) (by rw [hPlEq]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hj))
    have hSPos : 0 < ∏ e ∈ S1 \ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 :=
      Finset.prod_pos fun e he => hInvProd.2.1 e (Finset.sdiff_subset he)
    rw [hEqS, show (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
          (∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
        P_fac * ((∏ i ∈ P_old.image (midSlot (m := r.pathLen)), 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1 \ S1_keep, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)) by
        dsimp only [P_fac]; rw [hPlSpl, hSSpl, Finset.prod_image (fun a _ b _ h => hMidInj h),
          Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_const_one]
        have hC : ∀ a b c d : ℝ, a ≠ 0 → d ≠ 0 → b * c = (a * b * (c * d)) * ((1 / a) * (1 / d)) := fun a b c d ha hd => by
          calc b * c = (b * c) * ((a * (1 / a)) * (d * (1 / d))) := by rw [mul_one_div_cancel ha, mul_one_div_cancel hd, mul_one, mul_one]
            _ = (a * b * (c * d)) * ((1 / a) * (1 / d)) := by ring
        exact hC _ _ _ _ hOPos.ne' hSPos.ne']
    exact mul_le_mul_of_nonneg_left hInvUse hPfacPos.le
  have hQOp : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
      (2 : ℝ) ^ (2 * p.Mstk + 1) *
        ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
    calc _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
            have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
      _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hProdCancel : (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) =
      (K_fac ^ P_new.card) * ((1 / (n : ℝ)) ^ P_new.card) *
        ∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := by
    rw [← Finset.prod_mul_distrib]
    have hC : ∀ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) *
          (K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) =
        K_fac * (1 / (n : ℝ)) * concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := fun j _ => by
      have hQp : 0 < concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := Real.exp_pos _
      rw [mul_div_cancel₀ _ hQp.ne', div_eq_mul_inv, one_div]; ring
    rw [Finset.prod_congr rfl hC, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hPlPow : ((1 / (n : ℝ)) ^ P_old.card) * ((1 / (n : ℝ)) ^ P_new.card) =
      ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := by
    rw [← pow_add, Finset.prod_const, hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]
  have hKPow : (K_fac ^ P_new.card) * (K_fac ^ m_l1) ≤ K_fac ^ q.Mfac := by
    rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 hPNewPlusMl1
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hCovF : I_base.filter (fun fw => fw.1 ∈ Base') ⊆
      Base'.biUnion fun f => (I_base.filter (fun fw => fw.1 ∈ Base')).filter (fun fw => fw.1 = f) :=
    fun fw hfw => Finset.mem_biUnion.mpr ⟨fw.1, (Finset.mem_filter.mp hfw).2, Finset.mem_filter.mpr ⟨hfw, rfl⟩⟩
  have hProdAllNN : 0 ≤ (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
        concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
      (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
  calc ∑ fw ∈ I_base.filter (fun fw => fw.1 ∈ Base'), ∏ a ∈ edgeOf fw, pCoord a
      ≤ (Base'.card : ℝ) *
          ((∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
           (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovF fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        refine le_trans (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        calc _ ≤ ∑ _f ∈ Base', _ := Finset.sum_le_sum hPerF
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M_pin * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) * _ :=
        mul_le_mul_of_nonneg_right hCard' hProdAllNN
    _ = M_pin * ((K_fac ^ P_new.card) * (K_fac ^ m_l1)) *
          ((∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
           (∏ e : Fin m_l1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) *
          (conResGeoFloor r *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) := by
        rw [hFree0, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hR1 : ∀ a b c d e f g : ℝ, (a * b * (c * d * e)) * (f * g) = a * b * c * d * (e * f) * g :=
          fun _ _ _ _ _ _ _ => by ring
        have hR2 : ∀ a b c d e f g h i : ℝ, a * b * c * d * (e * f * g) * (h * i) = a * (e * h) * (g * i) * (b * (c * f) * d) :=
          fun _ _ _ _ _ _ _ _ _ => by ring
        calc _ = M_pin * conResGeoFloor r * ((1 / (n : ℝ)) ^ P_old.card) *
              (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
              ((∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
               (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                 concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) *
              (K_fac ^ m_l1 * ∏ e : Fin m_l1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) :=
                hR1 _ _ _ _ _ _ _
          _ = _ := by rw [hProdCancel, ← hPlPow]; exact hR2 _ _ _ _ _ _ _ _ _
    _ ≤ M_pin * (K_fac ^ q.Mfac) * (P_fac * B_inv) *
          ((2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
        have hM2 : conResGeoFloor r *
              (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
            (2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
          unfold conResVScale
          have hFlLe : conResGeoFloor r ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r :=
            le_add_of_nonneg_left (Nat.cast_nonneg _)
          have hP1n0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) :=
            Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
          have hQ0Op : 0 ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) :=
            Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          have hStep := mul_le_mul (mul_le_mul_of_nonneg_right hFlLe hP1n0) hQOp hQ0Op
            (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hP1n0)
          have hRM2 : ∀ a b c d : ℝ, (a * b) * (c * d) = c * (a * b * d) := fun _ _ _ _ => by ring
          exact hStep.trans_eq (hRM2 _ _ _ _)
        have hP1n0' : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) :=
          Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
        have hQ0Op' : 0 ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) :=
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        have hA1 := mul_le_mul (mul_le_mul_of_nonneg_left hKPow hMpin0) hKeepLe
          (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
            (Finset.prod_nonneg fun e _ => (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le))
          (mul_nonneg hMpin0 (pow_nonneg (le_trans zero_le_one hKfac1) _))
        exact mul_le_mul hA1 hM2 (mul_nonneg (mul_nonneg hFl0 hP1n0') hQ0Op')
          (mul_nonneg (mul_nonneg hMpin0 (pow_nonneg (le_trans zero_le_one hKfac1) _)) (mul_nonneg hPfacPos.le (le_trans zero_le_one hBinv1)))
    _ = _ := by
        have hRF : ∀ a b c d e f : ℝ, a * b * (c * d) * (e * f) = (a * e * b * d) * (c * f) := fun _ _ _ _ _ _ => by ring
        exact hRF _ _ _ _ _ _

set_option maxHeartbeats 3200000 in
/-- **SINGLE-WITNESS COLLAPSE HELPER AT `k₀ = 0` FOR `ConResIdx` (`con_base_singleWit_collapse_le`)**:
    Whenever `k₀ = 0` (`P_old = ∅`, `Base ⊆ conResGeo r`) and `I_sub ⊆ I_base` uniquely determines
    `fw.2 e₀ = Sum.inl x` from `(fw.1, fw.2|_{erase e₀})`, collapses `e₀` to `B_pt / n`, yielding
    `2^{2 M_stk + 1} * K_fac^{q.Mfac} * (B_pt / n) * B_inv * (P_fac * conResVScale r k_eval)`! -/
theorem con_base_singleWit_collapse_le
    {n M_dir RB2 R_bdy m_micro D₀ M k_eval m₁ : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 0 c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k_eval c)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    {α : Type*} [Fintype α] [DecidableEq α]
    (coordOf : (w : SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁) →
      seqGridWitActive (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) A_win w → α)
    (hCoordInj : ∀ {w₁ w₂} (h₁ : _) (h₂ : _), coordOf w₁ h₁ = coordOf w₂ h₂ → w₁ = w₂)
    {m_l1 : ℕ}
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r)
    (pCoord : α → ℝ) (hp0 : ∀ a, 0 ≤ pCoord a)
    {K_fac B_pt : ℝ} (hKfac1 : 1 ≤ K_fac) (hBpt0 : 0 ≤ B_pt)
    (hPtMax : ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) A_win),
      pCoord (coordOf (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
    (hPtFac : ∀ (j : Fin r.pathLen), r.template.midPlaced j = true → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) A_win),
      x ∈ paperRefinedCellPts (by omega) certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pCoord (coordOf (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
    (hWitSum : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), f ∈ Base →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)
      let l := band1LineOfPtDir (s1Dir e) (f (s1Slot e))
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
    {B_inv : ℝ} (hBinv1 : 1 ≤ B_inv)
    (hInvProd :
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv))
    (e₀ : Fin m_l1)
    (I_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
      Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁))
    (hSubBase : I_sub ⊆ ((Base.sigma fun f => distinctWitTuples (fun e =>
        seqGridCandWit (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) m₁
          (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun fw =>
      (∀ j ∈ Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true),
        fw.1 (midSlot j) ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
          (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) A_win (fw.2 e))))
    (hRealE0 : ∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x)
    (hUniqE0 : ∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 →
      (∀ e : Fin m_l1, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st₀ := initFullState n (PaperBand1LineIdx n p.R0)
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true
    let edgeOf : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
        Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset α := fun fw =>
      if hU : (Finset.univ : Finset α).Nonempty then
        (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h else hU.choose) ∪
        ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
          (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then
              coordOf (fw.2 e) h else hU.choose)
      else ∅
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (∑ fw ∈ I_sub, ∏ a ∈ edgeOf fw, pCoord a) ≤
      (((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * (B_pt / (n : ℝ)) * B_inv) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
  intro hn p spec st₀ P_new edgeOf S1 P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPfacPos : 0 < P_fac :=
    mul_pos (Finset.prod_pos fun i hi => hInvProd.1 i hi) (Finset.prod_pos fun e he => hInvProd.2.1 e he)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot] <;> omega
  have hPlEq : r.template.placedSlots = P_new.image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, P_new, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hT, Fin.ext (by dsimp [midSlot]; omega)⟩
      · cases hT
    · rintro ⟨j, hjT, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT
  have hInjS1 : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) := fun a b h =>
    hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
  have hS1ImgSub : (Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) ⊆ S1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
  have hPNewPlusMl1 : P_new.card + (m_l1 - 1) ≤ q.Mfac := by
    have hFac := conRes_fac_le_Mfac q hQD hMHi r
    have hPN : P_new.card = r.template.placedSlots.card := by rw [hPlEq, Finset.card_image_of_injective _ hMidInj]
    have hM1 : m_l1 ≤ r.freeState1Count := by
      have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
      rw [← hEq]
      calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
              rw [Finset.card_image_of_injective _ hInjS1, Finset.card_univ, Fintype.card_fin]
        _ ≤ S1.card := Finset.card_le_card hS1ImgSub
    omega
  set candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
    seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
  set I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
    (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
  have hPtNeWit : ∀ fw ∈ I_base, ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun fw hfw j hj e hEq => by
    have hfG := hBaseSub (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    have hwMem := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1) e
    rw [← hEq] at hwMem
    rcases Finset.mem_union.mp hwMem with hR | hV
    · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩; rw [Sum.inl.inj hxEq] at hx
      have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
        rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2] at hF; cases hF
      exact conGeo_band1Line_ne_of_ne hn hm r hfG hSlotNe (fun ⟨h1, _⟩ => hMidNP j h1) (s1Dir e)
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
    · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
  let E_rest : Finset (Fin m_l1) := Finset.univ.erase e₀
  have hPerF : ∀ f ∈ Base,
      (∑ fw ∈ I_sub.filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a) ≤
        ((B_pt / (n : ℝ)) * ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
        (∏ e ∈ E_rest, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := fun f hfB => by
    have hfG := hBaseSub hfB; have hInjF := (Finset.mem_filter.mp hfG).2.1; have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
    set cPt : ℝ := (B_pt / (n : ℝ)) * ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))
    have hcPt0 : 0 ≤ cPt := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
    by_cases hFibEmp : I_sub.filter (fun fw => fw.1 = f) = ∅
    · rw [hFibEmp, Finset.sum_empty]
      exact mul_nonneg hcPt0 (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
    · obtain ⟨fw₁, hfw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFibEmp
      let actCand : Fin m_l1 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun e =>
        (candWit f e).filter (seqGridWitActive spec st₀ A_win)
      have h1Mem : ∀ e : Fin m_l1, fw₁.2 e ∈ actCand e := fun e => by
        rcases Finset.mem_filter.mp hfw₁ with ⟨h1, hEq⟩; have hI := hSubBase h1
        exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e; rwa [hEq] at this,
          (Finset.mem_filter.mp hI).2.2 e⟩
      let proj : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
          ((e : {e : Fin m_l1 // e ∈ E_rest}) → {w // w ∈ actCand e.1}) := fun fw e =>
        if h : fw ∈ I_sub.filter (fun fw => fw.1 = f) then
          ⟨fw.2 e.1, by
            rcases Finset.mem_filter.mp h with ⟨h1, hEq⟩; have hI := hSubBase h1
            exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e.1; rwa [hEq] at this,
              (Finset.mem_filter.mp hI).2.2 e.1⟩⟩
        else ⟨fw₁.2 e.1, h1Mem e.1⟩
      have hProjInj : Set.InjOn proj (I_sub.filter (fun fw => fw.1 = f)) := fun a ha b hb hEq => by
        have ha' : a ∈ I_sub.filter (fun fw => fw.1 = f) := ha
        have hb' : b ∈ I_sub.filter (fun fw => fw.1 = f) := hb
        have haS := (Finset.mem_filter.mp ha').1; have haF := (Finset.mem_filter.mp ha').2
        have hbS := (Finset.mem_filter.mp hb').1; have hbF := (Finset.mem_filter.mp hb').2
        have hOther : ∀ e : Fin m_l1, e ≠ e₀ → a.2 e = b.2 e := fun e hne => by
          have heR : e ∈ E_rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          have hE := congrArg (fun g => (g ⟨e, heR⟩).1) hEq; dsimp only [proj] at hE; rwa [dif_pos ha', dif_pos hb'] at hE
        refine Sigma.ext (haF.trans hbF.symm) (heq_of_eq ?_)
        funext e; by_cases he : e = e₀
        · subst he; exact hUniqE0 a haS b hbS (haF.trans hbF.symm) hOther
        · exact hOther e he
      have hTermLe : ∀ fw ∈ I_sub.filter (fun fw => fw.1 = f),
          (∏ a ∈ edgeOf fw, pCoord a) ≤
            cPt * ∏ e : {e : Fin m_l1 // e ∈ E_rest}, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hS, hEq⟩; have hI := hSubBase hS
        rcases (Finset.mem_filter.mp hI).2 with ⟨hPAct, hWAct⟩
        have hInjW := (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).2
        have hU : (Finset.univ : Finset α).Nonempty := ⟨coordOf (fw.2 e₀) (hWAct e₀), Finset.mem_univ _⟩
        let imgP := P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct j.1 j.2)
        let imgE := (Finset.univ : Finset (Fin m_l1)).image fun e => coordOf (fw.2 e) (hWAct e)
        have hEdEq : edgeOf fw = imgP ∪ imgE := by
          ext a; dsimp only [edgeOf]; rw [dif_pos hU]
          simp only [Finset.mem_union, imgP, imgE, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩); left; rw [dif_pos hj]; exact ⟨j, rfl⟩; right; rw [dif_pos he]; exact ⟨e, rfl⟩
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩); left; exact ⟨j, hPAct j.1 j.2, by rw [dif_pos (hPAct j.1 j.2)]⟩; right; exact ⟨e, hWAct e, by rw [dif_pos (hWAct e)]⟩
        have hDisjPE : Disjoint imgP imgE := Finset.disjoint_left.mpr fun a h1' h2' => by
          rcases Finset.mem_image.mp h1' with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨e, _, hEq'⟩
          exact hPtNeWit fw hI j.1 j.2 e (hCoordInj _ _ hEq').symm
        rw [hEdEq, Finset.prod_union hDisjPE,
            Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hInjF (by rw [← hEq]; exact Sum.inl.inj (hCoordInj _ _ h))))),
            Finset.prod_image (fun a _ b _ h => hInjW (hCoordInj _ _ h)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
        have hE0Le : pCoord (coordOf (fw.2 e₀) (hWAct e₀)) ≤ B_pt / (n : ℝ) := by
          rcases hRealE0 fw hS with ⟨x, hxEq⟩
          have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := by have := hWAct e₀; rwa [hxEq] at this
          have hC : coordOf (fw.2 e₀) (hWAct e₀) = coordOf (Sum.inl x) hxA := coordOf_congr coordOf _ _ hxEq
          rw [hC]; exact hPtMax x hxA
        have hP1 : (∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1))) (hPAct j.1 j.2))) ≤
            ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
          rw [← Finset.prod_attach P_new]
          refine Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ =>
            hPtFac j.1 (Finset.mem_filter.mp j.2).2 (fw.1 (midSlot j.1)) (hPAct j.1 j.2)
              (by rw [hEq]; exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
        have hE2 : (∏ e ∈ E_rest, pCoord (coordOf (fw.2 e) (hWAct e))) =
            ∏ e : {e : Fin m_l1 // e ∈ E_rest}, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
          rw [← Finset.prod_coe_sort E_rest (fun e => pCoord (coordOf (fw.2 e) (hWAct e)))]
          refine Finset.prod_congr rfl fun e _ => by
            have hEq' : (proj fw e).1 = fw.2 e.1 := by dsimp only [proj]; rw [dif_pos hfw]
            congr 1; exact coordOf_congr coordOf _ _ hEq'.symm
        rw [show (∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1))) (hPAct j.1 j.2))) *
              (pCoord (coordOf (fw.2 e₀) (hWAct e₀)) * ∏ e ∈ E_rest, pCoord (coordOf (fw.2 e) (hWAct e))) =
            (pCoord (coordOf (fw.2 e₀) (hWAct e₀)) * ∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1))) (hPAct j.1 j.2))) *
              ∏ e ∈ E_rest, pCoord (coordOf (fw.2 e) (hWAct e)) by ring, hE2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hE0Le hP1 (Finset.prod_nonneg fun _ _ => hp0 _) (by positivity))
          (Finset.prod_nonneg fun _ _ => hp0 _)
      calc ∑ fw ∈ I_sub.filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a
          ≤ cPt * ∑ fw ∈ I_sub.filter (fun fw => fw.1 = f),
              ∏ e : {e : Fin m_l1 // e ∈ E_rest}, pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hTermLe
        _ = cPt * ∑ g ∈ (I_sub.filter (fun fw => fw.1 = f)).image proj,
              ∏ e : {e : Fin m_l1 // e ∈ E_rest}, pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
            rw [Finset.sum_image (fun a ha b hb h => hProjInj ha hb h)]
        _ ≤ cPt * ∑ g ∈ (Finset.univ : Finset ((e : {e : Fin m_l1 // e ∈ E_rest}) → {w // w ∈ actCand e.1})),
              ∏ e : {e : Fin m_l1 // e ∈ E_rest}, pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)) hcPt0
            intro g _; exact Finset.mem_univ g
        _ = cPt * ∏ e : {e : Fin m_l1 // e ∈ E_rest}, ∑ w ∈ (actCand e.1).attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by
            congr 1
            exact (Fintype.prod_sum (fun (e : {e : Fin m_l1 // e ∈ E_rest}) (w : {w // w ∈ actCand e.1}) =>
              pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2))).symm
        _ ≤ cPt * ∏ e : {e : Fin m_l1 // e ∈ E_rest}, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e.1))) (s1Dir e.1) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hp0 _) fun e _ => hWitSum e.1 f hfB) hcPt0
        _ = cPt * ∏ e ∈ E_rest, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := by
            rw [Finset.prod_coe_sort E_rest (fun e => K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))]
  let S1_keep := E_rest.image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))
  have hS1KSub : S1_keep ⊆ S1 := Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ _)) hS1ImgSub
  have hInvUse := hInvProd.2.2 ∅ (S1 \ S1_keep) (Finset.empty_subset _) Finset.sdiff_subset
  rw [Finset.prod_empty, one_mul] at hInvUse
  have hKeepLe : (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ e ∈ E_rest, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) ≤ P_fac * B_inv := by
    have hEqS : (∏ e ∈ E_rest, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
        ∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 := by
      dsimp only [S1_keep]; rw [Finset.prod_image (fun a _ b _ h => hInjS1 h)]
    have hPlEqP : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) =
        ∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := by
      rw [hPlEq, Finset.prod_image (fun a _ b _ h => hMidInj h)]
    have hSSpl : (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
        (∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) *
        (∏ e ∈ S1 \ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS1KSub]
    have hSPos : 0 < ∏ e ∈ S1 \ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 :=
      Finset.prod_pos fun e he => hInvProd.2.1 e (Finset.sdiff_subset he)
    rw [hEqS, show (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
          (∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
        P_fac * (∏ e ∈ S1 \ S1_keep, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) by
        dsimp only [P_fac]; rw [hPlEqP, hSSpl, Finset.prod_div_distrib, Finset.prod_const_one]
        have hC : ∀ b c d : ℝ, d ≠ 0 → b * c = (b * (c * d)) * (1 / d) := fun b c d hd => by
          calc b * c = (b * c) * (d * (1 / d)) := by rw [mul_one_div_cancel hd, mul_one]
            _ = (b * (c * d)) * (1 / d) := by ring
        exact hC _ _ _ hSPos.ne']
    exact mul_le_mul_of_nonneg_left hInvUse hPfacPos.le
  have hQOp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) *
      ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
    have hQ0 : ∀ c, concreteQSlCell hn M_dir RB2 0 c = 1 := fun c =>
      concreteQSlCell_zero_eq_one hn M_dir RB2 c
    calc (1 : ℝ) = ∏ _i ∈ r.freeOpenSlots, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
            have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
            rw [hQ0, mul_one] at hW; linarith only [hW]
      _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hBaseCard : (Base.card : ℝ) ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    linarith [show (Base.card : ℝ) ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) from Nat.cast_le.mpr (Finset.card_le_card hBaseSub)]
  have hKPow : (K_fac ^ P_new.card) * (K_fac ^ E_rest.card) ≤ K_fac ^ q.Mfac := by
    have hEc : E_rest.card = m_l1 - 1 := by dsimp [E_rest]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hEc, ← pow_add]; exact pow_le_pow_right₀ hKfac1 hPNewPlusMl1
  have hCovF : I_sub ⊆ Base.biUnion fun f => I_sub.filter (fun fw => fw.1 = f) := fun fw hfw =>
    Finset.mem_biUnion.mpr ⟨fw.1, (Finset.mem_sigma.mp (Finset.mem_filter.mp (hSubBase hfw)).1).1, Finset.mem_filter.mpr ⟨hfw, rfl⟩⟩
  calc ∑ fw ∈ I_sub, ∏ a ∈ edgeOf fw, pCoord a
      ≤ (Base.card : ℝ) * (((B_pt / (n : ℝ)) * ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
          (∏ e ∈ E_rest, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovF fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        refine le_trans (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        calc _ ≤ ∑ _f ∈ Base, _ := Finset.sum_le_sum hPerF
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((K_fac ^ P_new.card) * (K_fac ^ E_rest.card)) * (B_pt / (n : ℝ)) *
          ((∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
           (∏ e ∈ E_rest, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) *
          ((Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * 1) := by
        have hP : (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) =
            K_fac ^ P_new.card * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
              ∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := by
          have hRw : ∀ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) =
              K_fac * (1 / (n : ℝ)) * concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := fun _ _ => by ring
          rw [Finset.prod_congr rfl hRw, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
              Finset.prod_const, hPlEq, Finset.card_image_of_injective _ hMidInj]
        rw [hP, Finset.prod_mul_distrib, Finset.prod_const (b := K_fac)]; ring
    _ ≤ (K_fac ^ q.Mfac) * (B_pt / (n : ℝ)) * (P_fac * B_inv) *
          (((2 : ℝ) ^ (2 * p.Mstk + 1)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
        have hM1 := mul_le_mul (mul_le_mul_of_nonneg_right hKPow (by positivity : 0 ≤ B_pt / (n : ℝ))) hKeepLe
          (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
            (Finset.prod_nonneg fun e _ => (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le))
          (by positivity)
        have hM2 : (Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * 1 ≤
            ((2 : ℝ) ^ (2 * p.Mstk + 1)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
          unfold conResVScale
          have hGe0 : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
            have hF0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
            linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]
          have hP1n0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
          have hS := mul_le_mul (mul_le_mul_of_nonneg_right hBaseCard hP1n0) hQOp zero_le_one (mul_nonneg hGe0 hP1n0)
          linarith only [hS]
        have hP1n0' : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
        have hA := mul_le_mul hM1 hM2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP1n0') zero_le_one) (by positivity)
        exact (le_of_eq (by ring)).trans (hA.trans_eq (by ring))
    _ = _ := by ring

/-- Helper: construct the right sub-`ConResIdx` of `r : ConResIdx ... M` after splitting at spine vertex `s`
    (`1 ≤ s`, `L := r.pathLen - s`, `p.Maux ≤ L`), using `.tier0` on `tier0`/`tier1` and reversed `.tier1` on `tier2`! -/
private lemma mem_conFreeSlots_empty {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (i : Fin (2 * r.pathLen + 1)) :
    i ∈ conFreeSlots r ∅ ↔ ¬ r.isPinnedSlot i :=
  ⟨fun h => ((@Finset.mem_filter _ _ _ _ _).mp h).2.1,
   fun h => (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _, h, fun _ h' => (Finset.notMem_empty _ h').elim⟩⟩

private abbrev conResRightSubTier {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (s : ℕ) : ℕ :=
  match r with | .tier2 _ _ _ => (r.pathLen - s) + 1 | _ => r.pathLen - s

private abbrev conResLeftSubTier {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (s : ℕ) : ℕ :=
  match r with | .tier0 _ _ _ => s | _ => s + 1

private def conResRightSub {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (s : ℕ) (hs : s ≤ r.pathLen)
    (P_old : Finset (Fin r.pathLen)) (x_L : Fin n × Fin n) :
    ConResIdx n R0 M_dir m_micro D₀ (conResRightSubTier r s) :=
  match r with
  | .tier0 _ z T =>
    let L := M - s
    let T_R : Band3PathTemplateRes R0 M_dir m_micro D₀ L :=
      { midPlaced := fun j => decide ((⟨s + j.1, by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin M) ∈ P_old)
        region := fun i => T.region ⟨2 * s + i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨2 * s + i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier0 x_L z T_R
  | .tier1 _ z T =>
    let L := (M - 1) - s
    let T_R : Band3PathTemplateRes R0 M_dir m_micro D₀ L :=
      { midPlaced := fun j => decide ((⟨s + j.1, by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin (M - 1)) ∈ P_old)
        region := fun i => T.region ⟨2 * s + i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨2 * s + i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier0 x_L z T_R
  | .tier2 _ L₂ T =>
    let L := (M - 2) - s
    let T_Rrev : Band3PathTemplateRes R0 M_dir m_micro D₀ ((L + 1) - 1) :=
      { midPlaced := fun j => decide ((⟨s + (L - 1 - j.1), by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin (M - 2)) ∈ P_old)
        region := fun i => T.region ⟨2 * (M - 2) - i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨2 * (M - 2) - i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier1 L₂ x_L T_Rrev

private def conResIsTier2 {n R0 M_dir m_micro D₀ M : ℕ} : ConResIdx n R0 M_dir m_micro D₀ M → Bool
  | .tier2 _ _ _ => true
  | _ => false

private lemma card_cast_le_of_forall_notMem {α : Type*} {S : Finset α} {B : ℝ}
    (hE : ∀ x ∈ S, False) (hB : 0 ≤ B) : (S.card : ℝ) ≤ B := by
  rw [Finset.eq_empty_iff_forall_notMem.mpr hE, Finset.card_empty, Nat.cast_zero]; exact hB

set_option maxHeartbeats 2400000 in
/-- **PREFIX-SPLIT COUNTING ENGINE FOR `ConResIdx` (`card_conBase_prefixSplit_le`)**:
    Splits any `r : ConResIdx ... M` at spine vertex `s` (`1 ≤ s`, `p.Maux ≤ r.pathLen - s`) into a left
    walk `g : Fin (2 * s + 1) → Fin n × Fin n` and a right sub-`ConResIdx` `r_R` of tier `M_R ∈ [p.Maux, M - 1]`.
    Combines ANY left-walk bound `C_L` and ANY right sub-`ConResIdx` bound `C_R` with **ZERO `n^{+0.005 ε₀}` loss**! -/
private theorem card_conBase_prefixSplit_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_L C_R : ℝ} (hCL0 : 0 ≤ C_L) (hCR0 : 0 ≤ C_R)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (s : ℕ) (hs1 : 1 ≤ s) (hsR : certScheduleBaseActual.Maux ≤ r.pathLen - s)
    (P_f : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop) [DecidablePred P_f]
    (P_L : (Fin (2 * s + 1) → Fin n × Fin n) → Prop) [DecidablePred P_L]
    (P_R : (Fin (2 * s + 1) → Fin n × Fin n) →
      (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → Prop) [∀ g, DecidablePred (P_R g)]
    (hSplitP : ∀ f ∈ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      (fun f => (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f),
      let g : Fin (2 * s + 1) → Fin n × Fin n := fun i => f ⟨i.1, by have := certScheduleBaseActual.Maux_ge_60; have := i.2; omega⟩
      let hFwd : Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n := fun i => f ⟨2 * s + i.1, by have := certScheduleBaseActual.Maux_ge_60; have hi2 := i.2; omega⟩
      let hRev : Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n := fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
      let h : Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n := if conResIsTier2 r then hRev else hFwd
      P_L g ∧ P_R g h)
    (hLeftBd : ∀ x₀ : Fin n × Fin n, x₀ ∉ st.placed →
      let hn : 0 < n := by omega
      let P_Lold : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := certScheduleBaseActual.Maux_ge_60; have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regL : Fin (2 * s + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
        fun i => r.template.region ⟨i.1, by have := certScheduleBaseActual.Maux_ge_60; have := i.2; omega⟩
      (((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ s x₀ regL).filter fun g =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_Lold i (g i)) ∧ P_L g).card : ℝ) ≤
        C_L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i)
    (hRightBd : ∀ (x₀ : Fin n × Fin n), x₀ ∉ st.placed →
      let hn : 0 < n := by omega
      let P_Lold : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := certScheduleBaseActual.Maux_ge_60; have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regL : Fin (2 * s + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
        fun i => r.template.region ⟨i.1, by have := certScheduleBaseActual.Maux_ge_60; have := i.2; omega⟩
      ∀ g ∈ (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ s x₀ regL).filter (fun g =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_Lold i (g i)) ∧ P_L g),
        let x_L := g (spineSlot (Fin.last s))
        let rR := conResRightSub r s (by have := certScheduleBaseActual.Maux_ge_60; omega) P_old x_L
        let P_Rold : Finset (Fin rR.pathLen) := (Finset.univ : Finset (Fin rR.pathLen)).filter fun j => rR.template.midPlaced j = true
        (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
            (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
            P_R g (fun i => h ⟨i.1, by have := certScheduleBaseActual.Maux_ge_60; have hi2 := i.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hsR ⊢ <;> omega⟩)).card : ℝ) ≤
          C_R * conResGeoFloor rR *
            ∏ i ∈ conFreeSlots rR ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR.pathLen P_Rold rR.template.region i) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f).card : ℝ) ≤
      (192 * C_L * C_R) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hSLe : s + 60 ≤ r.pathLen := by have h60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60; omega
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith only [hn8])
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hBdyCard128 : ∀ (L : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L)
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀) →
      (((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).card : ℝ)) ≤
        192 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := fun L hVal reg₀ hL1 hL2 => by
    exact open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
      hVal reg₀ hL1 hL2
  let P_Lold : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
  let regL : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1, by have := i.2; omega⟩
  let leftOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  have hIffL : ∀ i : Fin (2 * s + 1), (∃ j ∈ P_Lold, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * r.pathLen + 1)) = midSlot j) := fun i => by
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
    · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  -- Fiber bound for ANY fixed starting point `x₀ ∉ st.placed`!
  have hPerX0 : ∀ x₀ : Fin n × Fin n, x₀ ∉ st.placed →
      let rR_of := fun x_L => conResRightSub r s (by omega) P_old x_L
      ((F.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = x₀).card : ℝ) ≤
        (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor (rR_of x₀)) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
           (∏ i ∈ conFreeSlots (rR_of x₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rR_of x₀).pathLen
              (Finset.univ.filter fun j => (rR_of x₀).template.midPlaced j = true) (rR_of x₀).template.region i)) := by
    intro x₀ hx0 rR_of
    set Fx := F.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = x₀
    set G_L := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s x₀ regL).filter fun g =>
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_Lold i (g i)) ∧ P_L g
    have hGLSub : Fx ⊆ G_L.biUnion fun g => Fx.filter fun f => leftOf f = g := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, hfx0⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨leftOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [leftOf] at this; omega),
        hfx0, fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ (by cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hSLe ⊢ <;> have := i.2 <;> omega),
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        fun i hi => by
          have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
          have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hSLe ⊢ <;> have := i.2 <;> omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          exact isSlotActiveAt_congr (hIffL i) hA,
        (hSplitP f hfF).1⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    have hFibG : ∀ g ∈ G_L, ((Fx.filter fun f => leftOf f = g).card : ℝ) ≤
        C_R * conResGeoFloor (rR_of x₀) *
          ∏ i ∈ conFreeSlots (rR_of x₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rR_of x₀).pathLen
            (Finset.univ.filter fun j => (rR_of x₀).template.midPlaced j = true) (rR_of x₀).template.region i := fun g hg => by
      set x_L := g (spineSlot (Fin.last s))
      let rR := conResRightSub r s (by omega) P_old x_L
      let P_Rold : Finset (Fin rR.pathLen) := Finset.univ.filter fun j => rR.template.midPlaced j = true
      have hFlEq : conResGeoFloor rR = conResGeoFloor (rR_of x₀) := by cases r <;> rfl
      have hProdEq : (∏ i ∈ conFreeSlots rR ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR.pathLen P_Rold rR.template.region i) =
          ∏ i ∈ conFreeSlots (rR_of x₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rR_of x₀).pathLen
            (Finset.univ.filter fun j => (rR_of x₀).template.midPlaced j = true) (rR_of x₀).template.region i := by cases r <;> rfl
      rw [← hFlEq, ← hProdEq]
      refine le_trans ?_ (hRightBd x₀ hx0 g hg)
      have hCard : (Fx.filter fun f => leftOf f = g).card ≤
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
            (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
            P_R g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hSLe ⊢ <;> omega⟩)).card := by
        cases r with
        | tier0 v z T =>
          have hPL : (ConResIdx.tier0 v z T).pathLen = M := rfl
          have hRLenR : rR.pathLen = M - s := rfl
          let toR : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * (M - s) + 1) → Fin n × Fin n) :=
            fun f i => f ⟨2 * s + i.1, by have := i.2; omega⟩
          refine Finset.card_le_card_of_injOn toR (fun f hf => ?_) (fun f₁ h1 f₂ h2 hEq => ?_)
          · rcases Finset.mem_filter.mp hf with ⟨hfX, hfL⟩
            have hfF := (Finset.mem_filter.mp hfX).1
            rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
            have hxLEq : f ⟨2 * s, by omega⟩ = x_L := by have := congrFun hfL (spineSlot (Fin.last s)); simpa [leftOf, spineSlot, x_L] using this
            have hSub : toR f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR := by
              dsimp only [conResGeo, band3GeoRealizationsRes, rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen]
              refine (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _,
                fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toR] at this; omega),
                ⟨fun hEq => by have := congrArg Fin.val (hInj (hxLEq.trans (hEq.trans hBdy.2.2.symm))); dsimp [spineSlot] at this; omega,
                 by simpa [toR, spineSlot] using hxLEq,
                 by have hI : (⟨2 * s + (spineSlot (Fin.last (M - s))).1, by have := (spineSlot (Fin.last (M - s))).2; omega⟩ : Fin (2 * M + 1)) = spineSlot (Fin.last M) := Fin.ext (by simp only [spineSlot, Fin.val_last]; omega)
                    dsimp only [toR, conResRightSubTier]; rw [hI]; exact hBdy.2.2⟩,
                fun i hi => hReg ⟨2 * s + i.1, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at hi ⊢; omega),
                fun i₁ i₂ hne _ => hR0 ⟨2 * s + i₁.1, by have := i₁.2; omega⟩ ⟨2 * s + i₂.1, by have := i₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (fun hPin => by rcases hPin with ⟨h1, h2⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk] at h1 h2; exact hne (Fin.ext (by omega))),
                fun j => by
                  have hT := hTrip ⟨s + j.1, by have := j.2; omega⟩
                  have hA : toR f (spineSlot j.castSucc) = f (spineSlot (Fin.castSucc ⟨s + j.1, by have := j.2; omega⟩)) := congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc]; omega))
                  have hM' : toR f (midSlot j) = f (midSlot ⟨s + j.1, by have := j.2; omega⟩) := congrArg f (Fin.ext (by simp only [toR, midSlot]; omega))
                  have hB : toR f (spineSlot j.succ) = f (spineSlot (Fin.succ ⟨s + j.1, by have := j.2; omega⟩)) := congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_succ]; omega))
                  rw [hA, hM', hB]; exact hT,
                fun j₁ j₂ hne => by
                  have hD := hDist ⟨s + j₁.1, by have := j₁.2; omega⟩ ⟨s + j₂.1, by have := j₂.2; omega⟩
                    (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  have hS1 : ∀ j : Fin (M - s), toR f (spineSlot j.castSucc) = f (spineSlot (Fin.castSucc ⟨s + j.1, by have := j.2; omega⟩)) ∧
                      toR f (spineSlot j.succ) = f (spineSlot (Fin.succ ⟨s + j.1, by have := j.2; omega⟩)) := fun j =>
                    ⟨congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc]; omega)), congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_succ]; omega))⟩
                  rw [(hS1 j₁).1, (hS1 j₁).2, (hS1 j₂).1, (hS1 j₂).2]; exact hD⟩
            refine Finset.mem_filter.mpr ⟨hSub, fun i hi => ?_, by have hP := (hSplitP f hfF).2; dsimp only [leftOf] at hfL; rw [hfL] at hP; simp only [conResIsTier2, Bool.false_eq_true, ↓reduceIte] at hP; exact hP⟩
            have hiNP : ¬ rR.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
            have hA := hfAct ⟨2 * s + i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at hiNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            have hIff : (∃ j ∈ P_Rold, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * s + i.1, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact ⟨⟨s + j.1, by have := j.2; omega⟩, hj', Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
                exact ⟨⟨j.1 - s, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
            exact isSlotActiveAt_congr hIff hA
          · have hL1 := (Finset.mem_filter.mp h1).2; have hL2 := (Finset.mem_filter.mp h2).2
            funext i; by_cases hlt : i.1 < 2 * s + 1
            · have := congrFun (hL1.trans hL2.symm) ⟨i.1, hlt⟩; simpa [leftOf] using this
            · have := congrFun hEq ⟨i.1 - 2 * s, by have := i.2; omega⟩; dsimp only [toR] at this
              have hIdx : (⟨2 * s + (i.1 - 2 * s), by have := i.2; omega⟩ : Fin (2 * M + 1)) = i := Fin.ext (by change 2 * s + (i.1 - 2 * s) = i.1; omega)
              rwa [hIdx] at this
        | tier1 L₁ z T =>
          have hPL : (ConResIdx.tier1 L₁ z T).pathLen = M - 1 := rfl
          have hRLenR : rR.pathLen = M - 1 - s := rfl
          let toR : (Fin (2 * (M - 1) + 1) → Fin n × Fin n) → (Fin (2 * ((M - 1) - s) + 1) → Fin n × Fin n) :=
            fun f i => f ⟨2 * s + i.1, by have := i.2; omega⟩
          refine Finset.card_le_card_of_injOn toR (fun f hf => ?_) (fun f₁ h1 f₂ h2 hEq => ?_)
          · rcases Finset.mem_filter.mp hf with ⟨hfX, hfL⟩
            have hfF := (Finset.mem_filter.mp hfX).1
            rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
            have hxLEq : f ⟨2 * s, by omega⟩ = x_L := by have := congrFun hfL (spineSlot (Fin.last s)); simpa [leftOf, spineSlot, x_L] using this
            have hSub : toR f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR := by
              dsimp only [conResGeo, band3GeoRealizationsRes, rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen]
              refine (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _,
                fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toR] at this; omega),
                ⟨fun hEq => by have := congrArg Fin.val (hInj (hxLEq.trans (hEq.trans hBdy.2.2.1.symm))); dsimp [spineSlot] at this; omega,
                 by simpa [toR, spineSlot] using hxLEq,
                 by have hI : (⟨2 * s + (spineSlot (Fin.last ((M - 1) - s))).1, by have := (spineSlot (Fin.last ((M - 1) - s))).2; omega⟩ : Fin (2 * (M - 1) + 1)) = spineSlot (Fin.last (M - 1)) := Fin.ext (by simp only [spineSlot, Fin.val_last]; omega)
                    dsimp only [toR, conResRightSubTier]; rw [hI]; exact hBdy.2.2.1⟩,
                fun i hi => hReg ⟨2 * s + i.1, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at hi ⊢; omega),
                fun i₁ i₂ hne _ => hR0 ⟨2 * s + i₁.1, by have := i₁.2; omega⟩ ⟨2 * s + i₂.1, by have := i₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (fun hPin => by rcases hPin with ⟨h1, h2⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk] at h1 h2; exact hne (Fin.ext (by omega))),
                fun j => by
                  have hT := hTrip ⟨s + j.1, by have := j.2; omega⟩
                  have hA : toR f (spineSlot j.castSucc) = f (spineSlot (Fin.castSucc ⟨s + j.1, by have := j.2; omega⟩)) := congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc]; omega))
                  have hM' : toR f (midSlot j) = f (midSlot ⟨s + j.1, by have := j.2; omega⟩) := congrArg f (Fin.ext (by simp only [toR, midSlot]; omega))
                  have hB : toR f (spineSlot j.succ) = f (spineSlot (Fin.succ ⟨s + j.1, by have := j.2; omega⟩)) := congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_succ]; omega))
                  rw [hA, hM', hB]; exact hT,
                fun j₁ j₂ hne => by
                  have hD := hDist ⟨s + j₁.1, by have := j₁.2; omega⟩ ⟨s + j₂.1, by have := j₂.2; omega⟩
                    (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  have hS1 : ∀ j : Fin ((M - 1) - s), toR f (spineSlot j.castSucc) = f (spineSlot (Fin.castSucc ⟨s + j.1, by have := j.2; omega⟩)) ∧
                      toR f (spineSlot j.succ) = f (spineSlot (Fin.succ ⟨s + j.1, by have := j.2; omega⟩)) := fun j =>
                    ⟨congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc]; omega)), congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_succ]; omega))⟩
                  rw [(hS1 j₁).1, (hS1 j₁).2, (hS1 j₂).1, (hS1 j₂).2]; exact hD⟩
            refine Finset.mem_filter.mpr ⟨hSub, fun i hi => ?_, by have hP := (hSplitP f hfF).2; dsimp only [leftOf] at hfL; rw [hfL] at hP; simp only [conResIsTier2, Bool.false_eq_true, ↓reduceIte] at hP; exact hP⟩
            have hiNP : ¬ rR.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
            have hA := hfAct ⟨2 * s + i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at hiNP ⊢; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            have hIff : (∃ j ∈ P_Rold, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * s + i.1, by have := i.2; omega⟩ : Fin (2 * (M - 1) + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact ⟨⟨s + j.1, by have := j.2; omega⟩, hj', Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
                exact ⟨⟨j.1 - s, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
            exact isSlotActiveAt_congr hIff hA
          · have hL1 := (Finset.mem_filter.mp h1).2; have hL2 := (Finset.mem_filter.mp h2).2
            funext i; by_cases hlt : i.1 < 2 * s + 1
            · have := congrFun (hL1.trans hL2.symm) ⟨i.1, hlt⟩; simpa [leftOf] using this
            · have := congrFun hEq ⟨i.1 - 2 * s, by have := i.2; omega⟩; dsimp only [toR] at this
              have hIdx : (⟨2 * s + (i.1 - 2 * s), by have := i.2; omega⟩ : Fin (2 * (M - 1) + 1)) = i := Fin.ext (by change 2 * s + (i.1 - 2 * s) = i.1; omega)
              rwa [hIdx] at this
        | tier2 L₁ L₂ T =>
          have hPL : (ConResIdx.tier2 L₁ L₂ T).pathLen = M - 2 := rfl
          let L := (M - 2) - s
          have hLDef : L = (M - 2) - s := rfl
          have hRLenR : rR.pathLen = L := rfl
          let toR : (Fin (2 * (M - 2) + 1) → Fin n × Fin n) → (Fin (2 * ((L + 1) - 1) + 1) → Fin n × Fin n) :=
            fun f i => f ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
          refine Finset.card_le_card_of_injOn toR (fun f hf => ?_) (fun f₁ h1 f₂ h2 hEq => ?_)
          · rcases Finset.mem_filter.mp hf with ⟨hfX, hfL⟩
            have hfF := (Finset.mem_filter.mp hfX).1
            rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
            rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
            have hxLEq : f ⟨2 * s, by omega⟩ = x_L := by have := congrFun hfL (spineSlot (Fin.last s)); simpa [leftOf, spineSlot, x_L] using this
            have hSub : toR f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR := by
              dsimp only [conResGeo, band3GeoRealizationsRes, rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen]
              refine (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _,
              fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toR] at this; have := i₁.2; have := i₂.2; omega),
              ⟨hBdy.2.1,
               by have hI : (⟨2 * (M - 2) - (spineSlot (0 : Fin (((L + 1) - 1) + 1))).1, by have := (spineSlot (0 : Fin (((L + 1) - 1) + 1))).2; omega⟩ : Fin (2 * (M - 2) + 1)) = spineSlot (Fin.last (M - 2)) :=
                    Fin.ext (by simp only [spineSlot, Fin.val_zero, Fin.val_last, Fin.val_mk]; omega)
                  dsimp only [toR]; rw [hI]; exact hBdy.2.2.2.1,
               by have hI : (⟨2 * (M - 2) - (spineSlot (Fin.last ((L + 1) - 1))).1, by have := (spineSlot (Fin.last ((L + 1) - 1))).2; omega⟩ : Fin (2 * (M - 2) + 1)) = ⟨2 * s, by omega⟩ :=
                    Fin.ext (by simp only [spineSlot, Fin.val_last, Fin.val_mk]; dsimp only [L]; omega)
                  dsimp only [toR]; rw [hI]; exact hxLEq,
               fun j => by
                 dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at j ⊢
                 have hD := (hBdy.2.2.2.2 ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩).2
                 rintro ⟨hA, hB⟩; apply hD
                 have hI1 : (⟨2 * (M - 2) - (spineSlot j.succ).1, by have := (spineSlot j.succ).2; omega⟩ : Fin (2 * (M - 2) + 1)) =
                     spineSlot (Fin.castSucc ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩) :=
                   Fin.ext (by simp only [spineSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; have := j.2; dsimp only [L] at *; omega)
                 have hI2 : (⟨2 * (M - 2) - (spineSlot j.castSucc).1, by have := (spineSlot j.castSucc).2; omega⟩ : Fin (2 * (M - 2) + 1)) =
                     spineSlot (Fin.succ ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩) :=
                   Fin.ext (by simp only [spineSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; have := j.2; dsimp only [L] at *; omega)
                 dsimp only [toR] at hA hB; rw [hI1] at hB; rw [hI2] at hA; exact ⟨hB, hA⟩⟩,
              fun i _ => hReg ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ (by simp [ConResIdx.isPinnedSlot]),
              fun i₁ i₂ hne _ => hR0 ⟨2 * (M - 2) - i₁.1, by have := i₁.2; omega⟩ ⟨2 * (M - 2) - i₂.1, by have := i₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := i₁.2; have := i₂.2; omega)))
                (fun hPin => by rcases hPin with ⟨h1, _⟩; simp only [ConResIdx.isPinnedSlot] at h1),
              fun j => by
                have hT := hTrip ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩
                have hA : toR f (spineSlot j.castSucc) = f (spineSlot (Fin.succ ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩)) :=
                  congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc, Fin.val_succ, L]; have := j.2; omega))
                have hM' : toR f (midSlot j) = f (midSlot ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩) :=
                  congrArg f (Fin.ext (by simp only [toR, midSlot, L]; have := j.2; omega))
                have hB : toR f (spineSlot j.succ) = f (spineSlot (Fin.castSucc ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩)) :=
                  congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc, Fin.val_succ, L]; have := j.2; omega))
                rw [hA, hM', hB]; exact ⟨(collinear_symm_123 hT.1).2.2.1, by rw [bdyLineHeight_symm]; exact hT.2⟩,
              fun j₁ j₂ hne => by
                have hD := hDist ⟨(M - 2) - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨(M - 2) - 1 - j₂.1, by have := j₂.2; omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
                have hS1 : ∀ j : Fin ((L + 1) - 1), toR f (spineSlot j.castSucc) = f (spineSlot (Fin.succ ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩)) ∧
                    toR f (spineSlot j.succ) = f (spineSlot (Fin.castSucc ⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩)) := fun j =>
                  ⟨congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc, Fin.val_succ, L]; have := j.2; omega)), congrArg f (Fin.ext (by simp only [toR, spineSlot, Fin.val_castSucc, Fin.val_succ, L]; have := j.2; omega))⟩
                rw [(hS1 j₁).1, (hS1 j₁).2, (hS1 j₂).1, (hS1 j₂).2]
                rcases hD with hD1 | hD2
                · exact Or.inr fun h => hD1 (collinear_symm_123 h).1
                · exact Or.inl fun h => hD2 (collinear_symm_123 h).1⟩
            refine Finset.mem_filter.mpr ⟨hSub, fun i hi => ?_, by have hP := (hSplitP f hfF).2; dsimp only [leftOf] at hfL; rw [hfL] at hP; simp only [conResIsTier2, ↓reduceIte] at hP; exact hP⟩
            have hA := hfAct ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            have hIff : (∃ j ∈ P_Rold, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ : Fin (2 * (M - 2) + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact ⟨⟨s + (L - 1 - j.1), by have := j.2; omega⟩, hj', Fin.ext (by dsimp [midSlot, L]; have := j.2; omega)⟩
              · rintro ⟨j, hj, hEq⟩
                have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
                refine ⟨⟨(M - 2) - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩
                simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]
                exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk, L]; have := j.2; omega))) hj
            exact isSlotActiveAt_congr hIff hA
          · have hL1 := (Finset.mem_filter.mp h1).2; have hL2 := (Finset.mem_filter.mp h2).2
            funext i; by_cases hlt : i.1 < 2 * s + 1
            · have := congrFun (hL1.trans hL2.symm) ⟨i.1, hlt⟩; simpa [leftOf] using this
            · have := congrFun hEq ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩; dsimp only [toR] at this
              have hIdx : (⟨2 * (M - 2) - (2 * (M - 2) - i.1), by have := i.2; omega⟩ : Fin (2 * (M - 2) + 1)) = i := Fin.ext (by change 2 * (M - 2) - (2 * (M - 2) - i.1) = i.1; have := i.2; omega)
              rwa [hIdx] at this
      exact_mod_cast hCard
    have hRHS0 : 0 ≤ C_R * conResGeoFloor (rR_of x₀) *
        ∏ i ∈ conFreeSlots (rR_of x₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rR_of x₀).pathLen
          (Finset.univ.filter fun j => (rR_of x₀).template.midPlaced j = true) (rR_of x₀).template.region i := by
      have hFR0 : 0 ≤ conResGeoFloor (rR_of x₀) := by cases r <;> unfold rR_of conResRightSub conResGeoFloor <;> positivity
      exact mul_nonneg (mul_nonneg hCR0 hFR0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hSum : (Fx.card : ℝ) ≤ (G_L.card : ℝ) * (C_R * conResGeoFloor (rR_of x₀) *
        ∏ i ∈ conFreeSlots (rR_of x₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rR_of x₀).pathLen
          (Finset.univ.filter fun j => (rR_of x₀).template.midPlaced j = true) (rR_of x₀).template.region i) := by
      have hU : (Fx.card : ℝ) ≤ ∑ g ∈ G_L, ((Fx.filter fun f => leftOf f = g).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hGLSub) Finset.card_biUnion_le
      calc (Fx.card : ℝ) ≤ ∑ g ∈ G_L, ((Fx.filter fun f => leftOf f = g).card : ℝ) := hU
        _ ≤ ∑ _g ∈ G_L, _ := Finset.sum_le_sum hFibG
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (Fx.card : ℝ) ≤ (C_L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) * _ :=
          le_trans hSum (mul_le_mul_of_nonneg_right (hLeftBd x₀ hx0) hRHS0)
      _ = _ := by ring
  -- Combine `hPerX0` across the 3 tiers (`tier0` fixed `v`, `tier1`/`tier2` sum `x₀ ∈ bdyLinePts L₁`)!
  cases r with
  | tier0 v z T =>
    have hPL : (ConResIdx.tier0 v z T).pathLen = M := rfl
    have hEqF : F = F.filter fun f => f (spineSlot (0 : Fin (M + 1))) = v := by
      ext f; simp only [Finset.mem_filter]
      exact ⟨fun hf => ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2.1⟩, fun hf => hf.1⟩
    rw [hEqF]
    have hP := hPerX0 v hBdyLive.1
    have hFl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor (conResRightSub (ConResIdx.tier0 v z T) s (by omega) P_old v) =
        conResGeoFloor (ConResIdx.tier0 v z T) := by
      dsimp only [conResRightSub, conResRightSubTier, ConResIdx.pathLen, conResGeoFloor]
      have hExp : s + (M - s - 2) = M - 2 := by dsimp [ConResIdx.pathLen] at hsR; omega
      rw [← hExp, pow_add]; ring
    let rR0 := conResRightSub (ConResIdx.tier0 v z T) s (by omega) P_old v
    have hProd : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
        (∏ i ∈ conFreeSlots rR0 ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen
            (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
      let fL : Fin (2 * s + 1) → Fin (2 * M + 1) := fun i => ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hsR; omega⟩
      let fR : Fin (2 * rR0.pathLen + 1) → Fin (2 * M + 1) := fun i => ⟨2 * s + i.1, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hsR; omega⟩
      have hEL : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffL i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fL, regL, ConResIdx.template]
          by_cases hM : ∃ j ∈ P_Lold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hER : (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i) =
          ∏ i ∈ (conFreeSlots rR0 ∅).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffR : (∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fR i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨s + j.1, by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR; omega⟩, hj', Fin.ext (by dsimp [fR, midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [fR, midSlot] at this; omega
            exact ⟨⟨j.1 - s, by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 ⊢; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq]; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [fR, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffR.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffR.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier0 v z T) ∅ : Finset (Fin (2 * M + 1))) =
          (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro hiL; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hiL
          by_cases h1 : i.1 < 2 * s + 1
          · exact Or.inl ⟨⟨i.1, h1⟩, hiL.1, Fin.ext rfl⟩
          · refine Or.inr ⟨⟨i.1 - 2 * s, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hsR ⊢; omega⟩, ?_, Fin.ext (by dsimp [fR]; omega)⟩
            simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, Fin.val_mk, not_or]; omega
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, fL, Fin.val_mk, not_or]; have := x.2; dsimp [ConResIdx.pathLen] at hsR; omega
          · simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, Fin.val_mk, not_or] at hx ⊢; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin s))).image fL) ((conFreeSlots rR0 ∅).image fR) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hy0 : y.1 ≠ 0 := by have h1 := (mem_conFreeSlots_empty rR0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, not_or] at h1; exact h1.1
          have := congrArg Fin.val hEq; dsimp [fL, fR] at this; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i)
          = ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = _ := by rw [Finset.prod_union hD, ← hEL, ← hER]
    change ((F.filter fun f => f (spineSlot (0 : Fin (M + 1))) = v).card : ℝ) ≤
      (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor (conResRightSub (ConResIdx.tier0 v z T) s (by omega) P_old v)) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅,
           slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen
             (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i)) at hP
    rw [hFl, hProd] at hP
    have hNN : 0 ≤ (C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) hFl0) hWProd0
    have hEq : (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i =
        192 * ((C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) := by ring
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i
    exact le_trans hP (by rw [hEq]; linarith only [hNN])
  | tier1 L₁ z T =>
    have hPL : (ConResIdx.tier1 L₁ z T).pathLen = M - 1 := rfl
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    set A₁ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 1) + 1))))
    have hL0 := hLive (spineSlot (0 : Fin ((M - 1) + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hA1Card := hBdyCard128 L₁ hVal1 (T.region (spineSlot (0 : Fin ((M - 1) + 1)))) hL0.1 hL0.2
    have hSubA : F ⊆ A₁.biUnion fun x₀ => F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = x₀ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
      have h0Op : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet :=
        (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
      exact Finset.mem_biUnion.mpr ⟨f (spineSlot 0), Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.1⟩,
        hReg _ (by simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen]; omega)⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    let rR0 := conResRightSub (ConResIdx.tier1 L₁ z T) s (by omega) P_old (⟨0, hn⟩, ⟨0, hn⟩)
    have hFl : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) =
        96 * conResGeoFloor (ConResIdx.tier1 L₁ z T) := by
      dsimp only [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, conResGeoFloor]
      have hExp : s + ((M - 1) - s - 2) = M - 3 := by dsimp [ConResIdx.pathLen] at hsR; omega
      rw [← hExp, pow_add]; ring
    have hProd : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen
            (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i)) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      let fL : Fin (2 * s + 1) → Fin (2 * (M - 1) + 1) := fun i => ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hsR; omega⟩
      let fR : Fin (2 * rR0.pathLen + 1) → Fin (2 * (M - 1) + 1) := fun i => ⟨2 * s + i.1, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hsR; omega⟩
      have hEL : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffL i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fL, regL, ConResIdx.template]
          by_cases hM : ∃ j ∈ P_Lold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hER : (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i) =
          ∏ i ∈ (conFreeSlots rR0 ∅).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffR : (∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fR i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨s + j.1, by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR; omega⟩, hj', Fin.ext (by dsimp [fR, midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [fR, midSlot] at this; omega
            exact ⟨⟨j.1 - s, by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 ⊢; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq]; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [fR, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffR.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffR.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier1 L₁ z T) ∅ : Finset (Fin (2 * (M - 1) + 1))) = insert (spineSlot (0 : Fin ((M - 1) + 1)))
          ((walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro hiL; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hiL
          by_cases h0 : i.1 = 0; exact Or.inl (Fin.ext (by simp only [spineSlot, Fin.val_zero]; exact h0))
          right; by_cases h1 : i.1 < 2 * s + 1
          · exact Or.inl ⟨⟨i.1, h1⟩, h0, Fin.ext rfl⟩
          · refine Or.inr ⟨⟨i.1 - 2 * s, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hsR ⊢; omega⟩, ?_, Fin.ext (by dsimp [fR]; omega)⟩
            simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, Fin.val_mk, not_or]; omega
        · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, spineSlot, Fin.val_zero]; dsimp [ConResIdx.pathLen] at hsR; omega
          · simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, fL, Fin.val_mk]; have := x.2; dsimp [ConResIdx.pathLen] at hsR; omega
          · simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, Fin.val_mk, not_or] at hx ⊢; omega
      have hNM0 : spineSlot (0 : Fin ((M - 1) + 1)) ∉ (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR := by
        simp only [Finset.mem_union, Finset.mem_image, walkFreeSlots, mem_conFreeSlots_empty, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        rintro (⟨x, hx0, hEq⟩ | ⟨x, hx, hEq⟩)
        · have hV := congrArg Fin.val hEq; dsimp [fL, spineSlot] at hV; omega
        · have hV := congrArg Fin.val hEq; simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, not_or] at hx; dsimp [fR, spineSlot] at hV; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin s))).image fL) ((conFreeSlots rR0 ∅).image fR) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hy0 : y.1 ≠ 0 := by have h1 := (mem_conFreeSlots_empty rR0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, not_or] at h1; exact h1.1
          have := congrArg Fin.val hEq; dsimp [fL, fR] at this; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i)
          = ∏ i ∈ insert (spineSlot (0 : Fin ((M - 1) + 1))) ((walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR),
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (spineSlot (0 : Fin ((M - 1) + 1))) *
              ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR,
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := Finset.prod_insert hNM0
        _ = _ := by rw [Finset.prod_union hD, slotWtAt_spineSlot, ← hEL, ← hER]
    have hRHS0 : 0 ≤ (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) (mul_nonneg (by positivity) (by unfold rR0 conResRightSub conResGeoFloor; positivity)))
        (mul_nonneg (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    have hSum : (F.card : ℝ) ≤ (A₁.card : ℝ) * ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) := by
      have hU : (F.card : ℝ) ≤ ∑ x₀ ∈ A₁, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = x₀).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
      calc (F.card : ℝ) ≤ ∑ x₀ ∈ A₁, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 1) + 1))) = x₀).card : ℝ) := hU
        _ ≤ ∑ _x₀ ∈ A₁, ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
             (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) :=
          Finset.sum_le_sum fun x₀ hx₀ => (hPerX0 x₀ (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hx₀).1).1)).trans_eq (by dsimp only [rR0]; rfl)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hStep := le_trans hSum (mul_le_mul_of_nonneg_right hA1Card hRHS0)
    have hRe : (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
        ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
           (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) =
        (C_L * C_R) * (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0)) *
        (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
           (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) := by ring
    rw [hRe, hFl, hProd] at hStep
    have hNN : 0 ≤ (C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) hFl0) hWProd0
    have hEq2 : (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i =
        192 * ((C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
    have hEq1 : (C_L * C_R) * (96 * conResGeoFloor (ConResIdx.tier1 L₁ z T)) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i =
        96 * ((C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
    rw [hEq1] at hStep
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i
    rw [hEq2]; linarith only [hStep, hNN]
  | tier2 L₁ L₂ T =>
    have hPL : (ConResIdx.tier2 L₁ L₂ T).pathLen = M - 2 := rfl
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    set A₁ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (0 : Fin ((M - 2) + 1))))
    have hL0 := hLive (spineSlot (0 : Fin ((M - 2) + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hA1Card := hBdyCard128 L₁ hVal1 (T.region (spineSlot (0 : Fin ((M - 2) + 1)))) hL0.1 hL0.2
    have hSubA : F ⊆ A₁.biUnion fun x₀ => F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = x₀ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
      have h0Op : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ st.openSet :=
        (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
      exact Finset.mem_biUnion.mpr ⟨f (spineSlot 0), Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.2.1⟩,
        hReg _ (by simp [ConResIdx.isPinnedSlot])⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    let L := (M - 2) - s
    let rR0 := conResRightSub (ConResIdx.tier2 L₁ L₂ T) s (by omega) P_old (⟨0, hn⟩, ⟨0, hn⟩)
    have hFl : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) =
        192 * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) := by
      dsimp only [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, conResGeoFloor]
      have hExp : s + ((L + 1) - 3) = M - 4 := by dsimp [L, ConResIdx.pathLen] at hsR ⊢; omega
      have hDivEq : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) =
          ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) := by
        rw [div_mul_div_comm]; congr 1; ring
      calc 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
              ((2 * (n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ((L + 1) - 3)))
          = 192 * ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ((L + 1) - 3))) := by rw [hDivEq]; ring
        _ = _ := by rw [← pow_add, hExp]
    have hProd : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen
            (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i)) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
      let fL : Fin (2 * s + 1) → Fin (2 * (M - 2) + 1) := fun i => ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hsR; omega⟩
      let fR : Fin (2 * rR0.pathLen + 1) → Fin (2 * (M - 2) + 1) := fun i => ⟨2 * (M - 2) - i.1, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, L] at hi2; omega⟩
      have hEL : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffL i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fL, regL, ConResIdx.template]
          by_cases hM : ∃ j ∈ P_Lold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hER : (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i) =
          ∏ i ∈ (conFreeSlots rR0 ∅).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; have ha2 := a.2; have hb2 := b.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, L] at ha2 hb2; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffR : (∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fR i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨s + (L - 1 - j.1), by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, L] at hj2 ⊢; omega⟩, hj',
              Fin.ext (by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, midSlot, L] at hj2 ⊢; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, midSlot, L] at this hi2; omega
            refine ⟨⟨(M - 2) - 1 - j.1, by have hj2 := j.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, L] at hj2 ⊢; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Fin.ext (by have := congrArg Fin.val hEq; have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, midSlot, L] at this hi2 ⊢; omega)⟩
            simp only [rR0, conResRightSub, ConResIdx.template, decide_eq_true_eq]; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk, L]; have := j.2; omega))) hj
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rR0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffR.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffR.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅ : Finset (Fin (2 * (M - 2) + 1))) = insert (spineSlot (0 : Fin ((M - 2) + 1)))
          ((walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro _; by_cases h0 : i.1 = 0; exact Or.inl (Fin.ext (by simp only [spineSlot, Fin.val_zero]; exact h0))
          right; by_cases h1 : i.1 < 2 * s + 1
          · exact Or.inl ⟨⟨i.1, h1⟩, h0, Fin.ext rfl⟩
          · refine Or.inr ⟨⟨2 * (M - 2) - i.1, by have hi2 := i.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, L] at hi2 ⊢; omega⟩, ?_, Fin.ext (by dsimp [fR]; have := i.2; omega)⟩
            simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, Fin.val_mk]; dsimp [L]; have := i.2; omega
        · intro _; simp only [ConResIdx.isPinnedSlot, not_false_eq_true]
      have hNM0 : spineSlot (0 : Fin ((M - 2) + 1)) ∉ (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR := by
        simp only [Finset.mem_union, Finset.mem_image, walkFreeSlots, mem_conFreeSlots_empty, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        rintro (⟨x, hx0, hEq⟩ | ⟨x, hx, hEq⟩)
        · have hV := congrArg Fin.val hEq; dsimp [fL, spineSlot] at hV; omega
        · have hV := congrArg Fin.val hEq; have hx2 := x.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fR, spineSlot, L] at hV hx2 hsR; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin s))).image fL) ((conFreeSlots rR0 ∅).image fR) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hyL : y.1 ≠ 2 * ((L + 1) - 1) := by have h1 := (mem_conFreeSlots_empty rR0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at h1; exact h1
          have := congrArg Fin.val hEq; have hy2 := y.2; dsimp [rR0, conResRightSub, conResRightSubTier, ConResIdx.pathLen, fL, fR, L] at this hy2; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i)
          = ∏ i ∈ insert (spineSlot (0 : Fin ((M - 2) + 1))) ((walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR),
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (0 : Fin ((M - 2) + 1))) *
              ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ (conFreeSlots rR0 ∅).image fR,
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := Finset.prod_insert hNM0
        _ = _ := by rw [Finset.prod_union hD, slotWtAt_spineSlot, ← hEL, ← hER]
    have hRHS0 : 0 ≤ (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) (mul_nonneg (by positivity) (by unfold rR0 conResRightSub conResGeoFloor; positivity)))
        (mul_nonneg (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    have hSum : (F.card : ℝ) ≤ (A₁.card : ℝ) * ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
         (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) := by
      have hU : (F.card : ℝ) ≤ ∑ x₀ ∈ A₁, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = x₀).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
      calc (F.card : ℝ) ≤ ∑ x₀ ∈ A₁, ((F.filter fun f => f (spineSlot (0 : Fin ((M - 2) + 1))) = x₀).card : ℝ) := hU
        _ ≤ ∑ _x₀ ∈ A₁, ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
             (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) :=
          Finset.sum_le_sum fun x₀ hx₀ => (hPerX0 x₀ (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hx₀).1).1)).trans_eq (by dsimp only [rR0]; rfl)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hStep := le_trans hSum (mul_le_mul_of_nonneg_right hA1Card hRHS0)
    have hRe : (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0)))) *
        ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
           (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) =
        (C_L * C_R) * (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * conResGeoFloor rR0)) *
        (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot 0))) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_Lold regL i) *
           (∏ i ∈ conFreeSlots rR0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR0.pathLen (Finset.univ.filter fun j => rR0.template.midPlaced j = true) rR0.template.region i))) := by ring
    rw [hRe, hFl, hProd] at hStep
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i
    exact hStep.trans_eq (by ring)

/-- Helper: construct the left sub-`ConResIdx` of `r : ConResIdx ... M` after splitting at spine vertex `s`
    (`p.Maux ≤ s`, `s + 1 ≤ r.pathLen`), using `.tier0` on `tier0` and `.tier1` on `tier1`/`tier2` (no reversal!). -/
private def conResLeftSub {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) (s : ℕ) (hs : s ≤ r.pathLen)
    (P_old : Finset (Fin r.pathLen)) (x_R : Fin n × Fin n) :
    ConResIdx n R0 M_dir m_micro D₀ (conResLeftSubTier r s) :=
  match r with
  | .tier0 v _ T =>
    let T_L : Band3PathTemplateRes R0 M_dir m_micro D₀ s :=
      { midPlaced := fun j => decide ((⟨j.1, by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin M) ∈ P_old)
        region := fun i => T.region ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier0 v x_R T_L
  | .tier1 L₁ _ T =>
    let T_L : Band3PathTemplateRes R0 M_dir m_micro D₀ ((s + 1) - 1) :=
      { midPlaced := fun j => decide ((⟨j.1, by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin (M - 1)) ∈ P_old)
        region := fun i => T.region ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier1 L₁ x_R T_L
  | .tier2 L₁ _ T =>
    let T_L : Band3PathTemplateRes R0 M_dir m_micro D₀ ((s + 1) - 1) :=
      { midPlaced := fun j => decide ((⟨j.1, by have := j.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ : Fin (M - 2)) ∈ P_old)
        region := fun i => T.region ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩
        sig := fun i => T.sig ⟨i.1, by have := i.2; dsimp [ConResIdx.pathLen] at hs; omega⟩ }
    .tier1 L₁ x_R T_L

set_option maxHeartbeats 2400000 in
/-- **SUFFIX-SPLIT COUNTING ENGINE FOR `ConResIdx` (`card_conBase_suffixSplit_le`)**:
    Splits any `r : ConResIdx ... M` at spine vertex `s` (`p.Maux ≤ s`, `s + 1 ≤ r.pathLen`) into a
    reversed right walk `g_R : Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n` and a left sub-`ConResIdx`
    `r_L` of tier `M_L ∈ [p.Maux, M - 1]`. ZERO `n^{+0.005 ε₀}` loss! -/
private theorem card_conBase_suffixSplit_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_L C_R : ℝ} (hCL0 : 0 ≤ C_L) (hCR0 : 0 ≤ C_R)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (s : ℕ) (hsL : certScheduleBaseActual.Maux ≤ s) (hsR : s + 1 ≤ r.pathLen)
    (P_f : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop) [DecidablePred P_f]
    (P_R : (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → Prop) [DecidablePred P_R]
    (P_L : (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) →
      (Fin (2 * s + 1) → Fin n × Fin n) → Prop) [∀ g, DecidablePred (P_L g)]
    (hSplitP : ∀ f ∈ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      (fun f => (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f),
      let gR : Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n := fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
      let hL : Fin (2 * s + 1) → Fin n × Fin n := fun i => f ⟨i.1, by have := i.2; omega⟩
      P_R gR ∧ P_L gR hL)
    (hRightBd : ∀ b₀ : Fin n × Fin n, b₀ ∉ st.placed →
      let hn : 0 < n := by omega
      let R := r.pathLen - s
      let P_Rold : Finset (Fin R) := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regR : Fin (2 * R + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
        fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
      (((geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ R b₀ regR).filter fun g =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin R)), IsSlotActiveAt st P_Rold i (g i)) ∧ P_R g).card : ℝ) ≤
        C_R * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i)
    (hLeftBd : ∀ (b₀ : Fin n × Fin n), b₀ ∉ st.placed →
      let hn : 0 < n := by omega
      let R := r.pathLen - s
      let P_Rold : Finset (Fin R) := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regR : Fin (2 * R + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀ :=
        fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
      ∀ g ∈ (geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ R b₀ regR).filter (fun g =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin R)), IsSlotActiveAt st P_Rold i (g i)) ∧ P_R g),
        let x_R := g (spineSlot (Fin.last R))
        let rL := conResLeftSub r s (by omega) P_old x_R
        let P_Lold : Finset (Fin rL.pathLen) := (Finset.univ : Finset (Fin rL.pathLen)).filter fun j => rL.template.midPlaced j = true
        (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
            (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧
            P_L g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)).card : ℝ) ≤
          C_L * conResGeoFloor rL *
            ∏ i ∈ conFreeSlots rL ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL.pathLen P_Lold rL.template.region i) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f).card : ℝ) ≤
      (192 * C_L * C_R) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hS60 : 60 ≤ s := le_trans certScheduleBaseActual.Maux_ge_60 hsL
  let R := r.pathLen - s
  have hRDef : R = r.pathLen - s := rfl
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ P_f f
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  by_cases hFEmp : F = ∅
  · rw [hFEmp, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  have hBdyCard128 : ∀ (L : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L)
      (reg₀ : Band3RegionRes p.R0 M_dir m_micro D₀),
      paperRefinedCellIsLive p.R0 (band3RegionResCell reg₀) →
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg₀) →
      (((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).card : ℝ)) ≤
        192 * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := fun L hVal reg₀ hL1 hL2 => by
    exact open_bdyLinePts_inter_region_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
      hVal reg₀ hL1 hL2
  let P_Rold : Finset (Fin R) := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
  let regR : Fin (2 * R + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
  let rightRevOf : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * R + 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
  have hIffR : ∀ i : Fin (2 * R + 1), (∃ j ∈ P_Rold, i = midSlot j) ↔
      (∃ j ∈ P_old, (⟨2 * r.pathLen - i.1, by have := i.2; omega⟩ : Fin (2 * r.pathLen + 1)) = midSlot j) := fun i => by
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
    · rintro ⟨j, hj, hEq⟩; have hjGe : s ≤ j.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      refine ⟨⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩
      convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)
  have hPerB0 : ∀ b₀ : Fin n × Fin n, b₀ ∉ st.placed →
      let rL_of := fun x_R => conResLeftSub r s (by omega) P_old x_R
      ((F.filter fun f => f (spineSlot (Fin.last r.pathLen)) = b₀).card : ℝ) ≤
        (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor (rL_of b₀)) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
           (∏ i ∈ conFreeSlots (rL_of b₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rL_of b₀).pathLen
              (Finset.univ.filter fun j => (rL_of b₀).template.midPlaced j = true) (rL_of b₀).template.region i)) := by
    intro b₀ hb0 rL_of
    set Fb := F.filter fun f => f (spineSlot (Fin.last r.pathLen)) = b₀
    set G_R := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ R b₀ regR).filter fun g =>
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin R)), IsSlotActiveAt st P_Rold i (g i)) ∧ P_R g
    have hSlotNP : ∀ (k_i : ℕ) (hk0 : k_i ≠ 0) (hk2 : k_i < 2 * (r.pathLen - s) + 1) (hLt : 2 * r.pathLen - k_i < 2 * r.pathLen + 1),
        ¬ r.isPinnedSlot ⟨2 * r.pathLen - k_i, hLt⟩ := by
      intro k_i hk0 hk2 hLt
      cases r <;> simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk, not_false_eq_true] at hk2 hsR ⊢ <;> omega
    have hGRSub : Fb ⊆ G_R.biUnion fun g => Fb.filter fun f => rightRevOf f = g := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, hfb0⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨rightRevOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [rightRevOf] at this; have := i₁.2; have := i₂.2; omega),
        by simpa [rightRevOf, spineSlot] using hfb0,
        fun i hi0 => hReg ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩ (hSlotNP i.1 hi0 i.2 (by have := i.2; omega)),
        fun j => by
          have hT := hTrip ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩
          have hA : rightRevOf f (spineSlot j.castSucc) = f (spineSlot (Fin.succ ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩)) :=
            congrArg f (Fin.ext (by simp only [rightRevOf, spineSlot, Fin.val_castSucc, Fin.val_succ]; have := j.2; omega))
          have hM' : rightRevOf f (midSlot j) = f (midSlot ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩) :=
            congrArg f (Fin.ext (by simp only [rightRevOf, midSlot]; have := j.2; omega))
          have hB : rightRevOf f (spineSlot j.succ) = f (spineSlot (Fin.castSucc ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩)) :=
            congrArg f (Fin.ext (by simp only [rightRevOf, spineSlot, Fin.val_castSucc, Fin.val_succ]; have := j.2; omega))
          rw [hA, hM', hB]; exact ⟨(collinear_symm_123 hT.1).2.2.1, by rw [bdyLineHeight_symm]; exact hT.2⟩,
        fun j₁ j₂ hne => by
          have hD := hDist ⟨r.pathLen - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨r.pathLen - 1 - j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
          have hS1 : ∀ j : Fin R, rightRevOf f (spineSlot j.castSucc) = f (spineSlot (Fin.succ ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩)) ∧
              rightRevOf f (spineSlot j.succ) = f (spineSlot (Fin.castSucc ⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩)) := fun j =>
            ⟨congrArg f (Fin.ext (by simp only [rightRevOf, spineSlot, Fin.val_castSucc, Fin.val_succ]; have := j.2; omega)), congrArg f (Fin.ext (by simp only [rightRevOf, spineSlot, Fin.val_castSucc, Fin.val_succ]; have := j.2; omega))⟩
          rw [(hS1 j₁).1, (hS1 j₁).2, (hS1 j₂).1, (hS1 j₂).2]
          rcases hD with hD1 | hD2
          · exact Or.inr fun h => hD1 (collinear_symm_123 h).1
          · exact Or.inl fun h => hD2 (collinear_symm_123 h).1⟩,
        fun i hi => by
          have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
          have hA := hfAct ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hSlotNP i.1 hi0 i.2 (by have := i.2; omega),
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          exact isSlotActiveAt_congr (hIffR i) hA,
        (hSplitP f hfF).1⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    have hFibG : ∀ g ∈ G_R, ((Fb.filter fun f => rightRevOf f = g).card : ℝ) ≤
        C_L * conResGeoFloor (rL_of b₀) *
          ∏ i ∈ conFreeSlots (rL_of b₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rL_of b₀).pathLen
            (Finset.univ.filter fun j => (rL_of b₀).template.midPlaced j = true) (rL_of b₀).template.region i := fun g hg => by
      set x_R := g (spineSlot (Fin.last R))
      let rL := conResLeftSub r s (by omega) P_old x_R
      let P_Lold : Finset (Fin rL.pathLen) := Finset.univ.filter fun j => rL.template.midPlaced j = true
      have hFlEq : conResGeoFloor rL = conResGeoFloor (rL_of b₀) := by cases r <;> rfl
      have hProdEq : (∏ i ∈ conFreeSlots rL ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL.pathLen P_Lold rL.template.region i) =
          ∏ i ∈ conFreeSlots (rL_of b₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rL_of b₀).pathLen
            (Finset.univ.filter fun j => (rL_of b₀).template.midPlaced j = true) (rL_of b₀).template.region i := by cases r <;> rfl
      rw [← hFlEq, ← hProdEq]
      refine le_trans ?_ (hLeftBd b₀ hb0 g hg)
      let toL : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Fin (2 * rL.pathLen + 1) → Fin n × Fin n) :=
        fun f i => f ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 hsR hS60 ⊢ <;> omega⟩
      have hCard : (Fb.filter fun f => rightRevOf f = g).card ≤
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
            (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧
            P_L g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)).card := by
        refine Finset.card_le_card_of_injOn toL (fun f hf => ?_) (fun f₁ h1 f₂ h2 hEq => ?_)
        · rcases Finset.mem_filter.mp hf with ⟨hfB, hfR⟩
          have hfF := (Finset.mem_filter.mp hfB).1
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
          have hxREq : f ⟨2 * s, by omega⟩ = x_R := by
            have := congrFun hfR (spineSlot (Fin.last R)); dsimp only [rightRevOf] at this
            dsimp only [x_R]; rw [← this]; exact congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_last, R]; omega))
          have hLenEq : rL.pathLen = s := by cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] <;> omega
          have hSubG : toL f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL := by
            cases r with
            | tier0 v z T =>
              have hPL : (ConResIdx.tier0 v z T).pathLen = M := rfl
              have hsR' : s + 1 ≤ M := hsR
              dsimp only [conResGeo, band3GeoRealizationsRes]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _,
                fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toL] at this; omega),
                ⟨fun hEq => by have := congrArg Fin.val (hInj (hBdy.2.1.trans (hEq.trans hxREq.symm))); dsimp [spineSlot] at this; omega,
                 hBdy.2.1, hxREq⟩,
                fun i hi => hReg ⟨i.1, by have hi2 : i.1 < 2 * s + 1 := (by simpa [hLenEq] using i.2); omega⟩ (by have hi2 : i.1 < 2 * s + 1 := (by simpa [hLenEq] using i.2); simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub, conResLeftSubTier] at hi ⊢; omega),
                fun i₁ i₂ hne _ => hR0 ⟨i₁.1, by have hi1 : i₁.1 < 2 * s + 1 := (by simpa [hLenEq] using i₁.2); omega⟩ ⟨i₂.1, by have hi2 : i₂.1 < 2 * s + 1 := (by simpa [hLenEq] using i₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (fun hPin => by rcases hPin with ⟨h1, h2⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk] at h1 h2; have hi1 : i₁.1 < 2 * s + 1 := (by simpa [hLenEq] using i₁.2); have hi2 : i₂.1 < 2 * s + 1 := (by simpa [hLenEq] using i₂.2); exact hne (Fin.ext (by omega))),
                fun j => hTrip ⟨j.1, by have hj2 : j.1 < s := (by simpa [hLenEq] using j.2); omega⟩,
                fun j₁ j₂ hne => hDist ⟨j₁.1, by have hj1 : j₁.1 < s := (by simpa [hLenEq] using j₁.2); omega⟩ ⟨j₂.1, by have hj2 : j₂.1 < s := (by simpa [hLenEq] using j₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
            | tier1 L₁ z T =>
              have hPL : (ConResIdx.tier1 L₁ z T).pathLen = M - 1 := rfl
              have hsR' : s + 1 ≤ M - 1 := hsR
              dsimp only [conResGeo, band3GeoRealizationsRes]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _,
                fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toL] at this; omega),
                ⟨hBdy.1, hBdy.2.1, by dsimp only [toL]; rw [← hxREq]; exact congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_last, rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen]; omega)),
                 fun j => hBdy.2.2.2 ⟨j.1, by have hj2 : j.1 < s := (by simpa [hLenEq] using j.2); omega⟩⟩,
                fun i hi => hReg ⟨i.1, by have hi2 : i.1 < 2 * s + 1 := (by simpa [hLenEq] using i.2); omega⟩ (by have hi2 : i.1 < 2 * s + 1 := (by simpa [hLenEq] using i.2); simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub, conResLeftSubTier] at hi ⊢; omega),
                fun i₁ i₂ hne _ => hR0 ⟨i₁.1, by have hi1 : i₁.1 < 2 * s + 1 := (by simpa [hLenEq] using i₁.2); omega⟩ ⟨i₂.1, by have hi2 : i₂.1 < 2 * s + 1 := (by simpa [hLenEq] using i₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (fun hPin => by rcases hPin with ⟨h1, _⟩; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk] at h1; have hi1 : i₁.1 < 2 * s + 1 := (by simpa [hLenEq] using i₁.2); omega),
                fun j => hTrip ⟨j.1, by have hj2 : j.1 < s := (by simpa [hLenEq] using j.2); omega⟩,
                fun j₁ j₂ hne => hDist ⟨j₁.1, by have hj1 : j₁.1 < s := (by simpa [hLenEq] using j₁.2); omega⟩ ⟨j₂.1, by have hj2 : j₂.1 < s := (by simpa [hLenEq] using j₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
            | tier2 L₁ L₂ T =>
              have hPL : (ConResIdx.tier2 L₁ L₂ T).pathLen = M - 2 := rfl
              have hsR' : s + 1 ≤ M - 2 := hsR
              dsimp only [conResGeo, band3GeoRealizationsRes]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _,
                fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [toL] at this; omega),
                ⟨hBdy.1, hBdy.2.2.1, by dsimp only [toL]; rw [← hxREq]; exact congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_last, rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen]; omega)),
                 fun j => (hBdy.2.2.2.2 ⟨j.1, by have hj2 : j.1 < s := (by simpa [hLenEq] using j.2); omega⟩).1⟩,
                fun i _ => hReg ⟨i.1, by have hi2 : i.1 < 2 * s + 1 := (by simpa [hLenEq] using i.2); omega⟩ (by simp [ConResIdx.isPinnedSlot]),
                fun i₁ i₂ hne _ => hR0 ⟨i₁.1, by have hi1 : i₁.1 < 2 * s + 1 := (by simpa [hLenEq] using i₁.2); omega⟩ ⟨i₂.1, by have hi2 : i₂.1 < 2 * s + 1 := (by simpa [hLenEq] using i₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (fun hPin => by rcases hPin with ⟨h1, _⟩; simp only [ConResIdx.isPinnedSlot] at h1),
                fun j => hTrip ⟨j.1, by have hj2 : j.1 < s := (by simpa [hLenEq] using j.2); omega⟩,
                fun j₁ j₂ hne => hDist ⟨j₁.1, by have hj1 : j₁.1 < s := (by simpa [hLenEq] using j₁.2); omega⟩ ⟨j₂.1, by have hj2 : j₂.1 < s := (by simpa [hLenEq] using j₂.2); omega⟩
                  (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
          refine Finset.mem_filter.mpr ⟨hSubG, fun i hi => ?_, by have hP := (hSplitP f hfF).2; dsimp only [rightRevOf] at hfR; rw [hfR] at hP; exact hP⟩
          have hiNP : ¬ rL.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
          have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have hi2 := i.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub, conResLeftSubTier] at hiNP hi2 hsR ⊢ <;> omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ j ∈ P_Lold, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * r.pathLen + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2
              refine ⟨⟨j.1, by have := j.2; omega⟩, ?_, Fin.ext rfl⟩
              cases r <;> simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq] at hj' <;> exact hj'
            · rintro ⟨j, hj, hEq⟩; have hjLt : j.1 < rL.pathLen := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
              refine ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
              cases r <;> (simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj)
          exact isSlotActiveAt_congr hIff hA
        · have hR1 := (Finset.mem_filter.mp h1).2; have hR2 := (Finset.mem_filter.mp h2).2
          have hLenEq : rL.pathLen = s := by cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] <;> omega
          funext i; by_cases hlt : i.1 < 2 * s + 1
          · have := congrFun hEq ⟨i.1, by omega⟩; simpa [toL] using this
          · have := congrFun (hR1.trans hR2.symm) ⟨2 * r.pathLen - i.1, by have := i.2; dsimp [R]; omega⟩
            dsimp only [rightRevOf] at this
            have hIdx : (⟨2 * r.pathLen - (2 * r.pathLen - i.1), by have := i.2; omega⟩ : Fin (2 * r.pathLen + 1)) = i := Fin.ext (by change 2 * r.pathLen - (2 * r.pathLen - i.1) = i.1; have := i.2; omega)
            rwa [hIdx] at this
      exact_mod_cast hCard
    have hRHS0 : 0 ≤ C_L * conResGeoFloor (rL_of b₀) *
        ∏ i ∈ conFreeSlots (rL_of b₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rL_of b₀).pathLen
          (Finset.univ.filter fun j => (rL_of b₀).template.midPlaced j = true) (rL_of b₀).template.region i := by
      have hFL0 : 0 ≤ conResGeoFloor (rL_of b₀) := by cases r <;> unfold rL_of conResLeftSub conResGeoFloor <;> positivity
      exact mul_nonneg (mul_nonneg hCL0 hFL0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hSum : (Fb.card : ℝ) ≤ (G_R.card : ℝ) * (C_L * conResGeoFloor (rL_of b₀) *
        ∏ i ∈ conFreeSlots (rL_of b₀) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (rL_of b₀).pathLen
          (Finset.univ.filter fun j => (rL_of b₀).template.midPlaced j = true) (rL_of b₀).template.region i) := by
      have hU : (Fb.card : ℝ) ≤ ∑ g ∈ G_R, ((Fb.filter fun f => rightRevOf f = g).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hGRSub) Finset.card_biUnion_le
      calc (Fb.card : ℝ) ≤ ∑ g ∈ G_R, ((Fb.filter fun f => rightRevOf f = g).card : ℝ) := hU
        _ ≤ ∑ _g ∈ G_R, _ := Finset.sum_le_sum hFibG
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (Fb.card : ℝ) ≤ (C_R * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) * _ :=
          le_trans hSum (mul_le_mul_of_nonneg_right (hRightBd b₀ hb0) hRHS0)
      _ = _ := by ring
  cases r with
  | tier0 v z T =>
    have hPL : (ConResIdx.tier0 v z T).pathLen = M := rfl
    have hsR' : s + 1 ≤ M := hsR
    have hEqF : F = F.filter fun f => f (spineSlot (Fin.last M)) = z := by
      ext f; simp only [Finset.mem_filter]
      exact ⟨fun hf => ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2.2⟩, fun hf => hf.1⟩
    rw [hEqF]
    have hP := hPerB0 z hBdyLive.2
    have hFl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor (conResLeftSub (ConResIdx.tier0 v z T) s (by omega) P_old z) =
        conResGeoFloor (ConResIdx.tier0 v z T) := by
      dsimp only [conResLeftSub, conResLeftSubTier, conResGeoFloor, R, ConResIdx.pathLen]
      have hExp : (M - s) + (s - 2) = M - 2 := by omega
      rw [← hExp, pow_add]; ring
    let rL0 := conResLeftSub (ConResIdx.tier0 v z T) s (by omega) P_old z
    have hProd : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
        (∏ i ∈ conFreeSlots rL0 ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen
            (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
      let fR : Fin (2 * R + 1) → Fin (2 * M + 1) := fun i => ⟨2 * M - i.1, by have := i.2; omega⟩
      let fL : Fin (2 * rL0.pathLen + 1) → Fin (2 * M + 1) := fun i => ⟨i.1, by have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 hsR; omega⟩
      have hER : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; have := a.2; have := b.2; dsimp [R] at *; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffR i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fR, regR, ConResIdx.template, ConResIdx.pathLen]
          by_cases hM : ∃ j ∈ P_Rold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hEL : (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i) =
          ∏ i ∈ (conFreeSlots rL0 ∅).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffL : (∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fL i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨j.1, by have hj2 := j.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hj2 hsR; omega⟩, hj', Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjLt : j.1 < rL0.pathLen := by have := congrArg Fin.val hEq; have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, midSlot] at this hi2 ⊢; omega
            exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffL.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffL.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier0 v z T) ∅ : Finset (Fin (2 * M + 1))) =
          (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro hiL; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, not_or] at hiL
          by_cases h1 : i.1 < 2 * s
          · refine Or.inr ⟨⟨i.1, by dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, Fin.val_mk, not_or]; omega
          · exact Or.inl ⟨⟨2 * M - i.1, by have hi2 := i.2; dsimp [R, ConResIdx.pathLen] at *; omega⟩, by simp only [Fin.val_mk]; have := i.2; omega, Fin.ext (by dsimp [fR]; have := i.2; omega)⟩
        · rintro (⟨x, hx0, rfl⟩ | ⟨x, hx, rfl⟩)
          · simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, fR, Fin.val_mk, not_or]; have := x.2; dsimp [R, ConResIdx.pathLen] at *; omega
          · simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, Fin.val_mk, not_or] at hx ⊢; have := x.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at this hsR; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin R))).image fR) ((conFreeSlots rL0 ∅).image fL) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hyL : y.1 ≠ 2 * s := by have h1 := (mem_conFreeSlots_empty rL0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, not_or] at h1; exact h1.2
          have := congrArg Fin.val hEq; have hy2 := y.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, fR, R] at this hy2; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i)
          = ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = _ := by rw [Finset.prod_union hD, ← hER, ← hEL]
    change ((F.filter fun f => f (spineSlot (Fin.last M)) = z).card : ℝ) ≤
      (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor (conResLeftSub (ConResIdx.tier0 v z T) s (by omega) P_old z)) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
         (∏ i ∈ conFreeSlots rL0 ∅,
           slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen
             (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i)) at hP
    rw [hFl, hProd] at hP
    have hNN : 0 ≤ (C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) hFl0) hWProd0
    have hEq : (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i =
        192 * ((C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i) := by ring
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier0 v z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i
    exact le_trans hP (by rw [hEq]; linarith only [hNN])
  | tier1 L₁ z T =>
    have hPL : (ConResIdx.tier1 L₁ z T).pathLen = M - 1 := rfl
    have hsR' : s + 1 ≤ M - 1 := hsR
    have hEqF : F = F.filter fun f => f (spineSlot (Fin.last (M - 1))) = z := by
      ext f; simp only [Finset.mem_filter]
      exact ⟨fun hf => ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.1.2.2.1⟩, fun hf => hf.1⟩
    rw [hEqF]
    have hP := hPerB0 z hBdyLive.2
    have hFl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor (conResLeftSub (ConResIdx.tier1 L₁ z T) s (by omega) P_old z) =
        conResGeoFloor (ConResIdx.tier1 L₁ z T) := by
      dsimp only [conResLeftSub, conResLeftSubTier, conResGeoFloor, R, ConResIdx.pathLen]
      have hExp : (M - 1 - s) + ((s + 1) - 3) = M - 3 := by omega
      rw [← hExp, pow_add]; ring
    let rL0 := conResLeftSub (ConResIdx.tier1 L₁ z T) s (by omega) P_old z
    have hProd : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
        (∏ i ∈ conFreeSlots rL0 ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen
            (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      let fR : Fin (2 * R + 1) → Fin (2 * (M - 1) + 1) := fun i => ⟨2 * (M - 1) - i.1, by have := i.2; omega⟩
      let fL : Fin (2 * rL0.pathLen + 1) → Fin (2 * (M - 1) + 1) := fun i => ⟨i.1, by have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 hsR; omega⟩
      have hER : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; have := a.2; have := b.2; dsimp [R] at *; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffR i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fR, regR, ConResIdx.template, ConResIdx.pathLen]
          by_cases hM : ∃ j ∈ P_Rold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hEL : (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i) =
          ∏ i ∈ (conFreeSlots rL0 ∅).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffL : (∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fL i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨j.1, by have hj2 := j.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hj2 hsR; omega⟩, hj', Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjLt : j.1 < rL0.pathLen := by have := congrArg Fin.val hEq; have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, midSlot] at this hi2 ⊢; omega
            exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffL.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffL.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier1 L₁ z T) ∅ : Finset (Fin (2 * (M - 1) + 1))) =
          (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro hiL; simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hiL
          by_cases h1 : i.1 < 2 * s
          · refine Or.inr ⟨⟨i.1, by dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, Fin.val_mk]; omega
          · exact Or.inl ⟨⟨2 * (M - 1) - i.1, by have hi2 := i.2; dsimp [R, ConResIdx.pathLen] at *; omega⟩, by simp only [Fin.val_mk]; have := i.2; omega, Fin.ext (by dsimp [fR]; have := i.2; omega)⟩
        · rintro (⟨x, hx0, rfl⟩ | ⟨x, hx, rfl⟩)
          · simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, fR, Fin.val_mk]; have := x.2; dsimp [R, ConResIdx.pathLen] at *; omega
          · simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, Fin.val_mk] at hx ⊢; have := x.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at this hsR; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin R))).image fR) ((conFreeSlots rL0 ∅).image fL) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hyL : y.1 ≠ 2 * ((s + 1) - 1) := by have h1 := (mem_conFreeSlots_empty rL0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at h1; exact h1
          have := congrArg Fin.val hEq; have hy2 := y.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, fR, R] at this hy2; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i)
          = ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = _ := by rw [Finset.prod_union hD, ← hER, ← hEL]
    change ((F.filter fun f => f (spineSlot (Fin.last (M - 1))) = z).card : ℝ) ≤
      (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor (conResLeftSub (ConResIdx.tier1 L₁ z T) s (by omega) P_old z)) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
         (∏ i ∈ conFreeSlots rL0 ∅,
           slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen
             (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i)) at hP
    rw [hFl, hProd] at hP
    have hNN : 0 ≤ (C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) hFl0) hWProd0
    have hEq2 : (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i =
        192 * ((C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier1 L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i
    rw [hEq2]; linarith only [hP, hNN]
  | tier2 L₁ L₂ T =>
    have hPL : (ConResIdx.tier2 L₁ L₂ T).pathLen = M - 2 := rfl
    have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.2.1
    set A₂ := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region (spineSlot (Fin.last (M - 2))))
    have hLL := hLive (spineSlot (Fin.last (M - 2))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
    have hA2Card := hBdyCard128 L₂ hVal2 (T.region (spineSlot (Fin.last (M - 2)))) hLL.1 hLL.2
    have hSubA : F ⊆ A₂.biUnion fun b₀ => F.filter fun f => f (spineSlot (Fin.last (M - 2))) = b₀ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
      have hLOp : f (spineSlot (Fin.last (M - 2))) ∈ st.openSet :=
        (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [ConResIdx.isPinnedSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
      exact Finset.mem_biUnion.mpr ⟨f (spineSlot (Fin.last (M - 2))), Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hLOp, hBdy.2.2.2.1⟩,
        hReg _ (by simp [ConResIdx.isPinnedSlot])⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    let rL0 := conResLeftSub (ConResIdx.tier2 L₁ L₂ T) s (by omega) P_old (⟨0, hn⟩, ⟨0, hn⟩)
    have hFl : 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0) =
        192 * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) := by
      have hsR' : s + 1 ≤ M - 2 := hsR
      dsimp only [rL0, conResLeftSub, conResLeftSubTier, conResGeoFloor, R, ConResIdx.pathLen]
      have hExp : (M - 2 - s) + ((s + 1) - 3) = M - 4 := by omega
      have hDivEq : (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) =
          (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) := by
        rw [div_mul_div_comm]; congr 1; ring
      calc 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2 - s) *
              ((2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ((s + 1) - 3)))
          = 192 * ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
              500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2 - s) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ ((s + 1) - 3))) := by rw [hDivEq]; ring
        _ = _ := by rw [← pow_add, hExp]
    have hProd : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
         (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen
            (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i)) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
      let fR : Fin (2 * R + 1) → Fin (2 * (M - 2) + 1) := fun i => ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
      let fL : Fin (2 * rL0.pathLen + 1) → Fin (2 * (M - 2) + 1) := fun i => ⟨i.1, by have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 hsR; omega⟩
      have hER : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; have := a.2; have := b.2; dsimp [R] at *; omega))]
        refine Finset.prod_congr rfl fun i _ => by
          have hIff := hIffR i; dsimp only [ConResIdx.pathLen] at hIff
          unfold slotWtAt; dsimp only [fR, regR, ConResIdx.template, ConResIdx.pathLen]
          by_cases hM : ∃ j ∈ P_Rold, i = midSlot j
          · rw [if_pos hM, if_pos (hIff.mp hM)]
          · rw [if_neg hM, if_neg (mt hIff.mpr hM)]
      have hEL : (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i) =
          ∏ i ∈ (conFreeSlots rL0 ∅).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIffL : (∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j) ↔ (∃ j ∈ P_old, fL i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; have hj' := (Finset.mem_filter.mp hj).2; simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq] at hj'
            exact ⟨⟨j.1, by have hj2 := j.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hj2 hsR; omega⟩, hj', Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjLt : j.1 < rL0.pathLen := by have := congrArg Fin.val hEq; have hi2 := i.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, midSlot] at this hi2 ⊢; omega
            exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL0, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt
        by_cases hM : ∃ j ∈ Finset.univ.filter (fun j => rL0.template.midPlaced j = true), i = midSlot j
        · rw [if_pos hM]; exact (if_pos (hIffL.mp hM)).symm
        · rw [if_neg hM]; exact (if_neg (mt hIffL.mpr hM)).symm
      have hU : (conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅ : Finset (Fin (2 * (M - 2) + 1))) = insert (spineSlot (Fin.last (M - 2)))
          ((walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_conFreeSlots_empty, walkFreeSlots, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        constructor
        · intro _; by_cases hEnd : i.1 = 2 * (M - 2); exact Or.inl (Fin.ext (by simp only [spineSlot, Fin.val_last]; exact hEnd))
          right; by_cases h1 : i.1 < 2 * s
          · refine Or.inr ⟨⟨i.1, by dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, Fin.val_mk]; omega
          · exact Or.inl ⟨⟨2 * (M - 2) - i.1, by have hi2 := i.2; dsimp [R, ConResIdx.pathLen] at *; omega⟩, by simp only [Fin.val_mk]; have := i.2; omega, Fin.ext (by dsimp [fR]; have := i.2; omega)⟩
        · intro _; simp only [ConResIdx.isPinnedSlot, not_false_eq_true]
      have hNML : spineSlot (Fin.last (M - 2)) ∉ (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL := by
        simp only [Finset.mem_union, Finset.mem_image, walkFreeSlots, mem_conFreeSlots_empty, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        rintro (⟨x, hx0, hEq⟩ | ⟨x, hx, hEq⟩)
        · have hV := congrArg Fin.val hEq; dsimp [fR, spineSlot, Fin.val_last] at hV; have := x.2; omega
        · have hV := congrArg Fin.val hEq; have hx2 := x.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, spineSlot, Fin.val_last] at hV hx2 hsR; omega
      have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin R))).image fR) ((conFreeSlots rL0 ∅).image fL) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hEq⟩
          have hyL : y.1 ≠ 2 * ((s + 1) - 1) := by have h1 := (mem_conFreeSlots_empty rL0 y).mp hy; simp only [ConResIdx.isPinnedSlot, rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at h1; exact h1
          have := congrArg Fin.val hEq; have hy2 := y.2; dsimp [rL0, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, fL, fR, R] at this hy2; have := x.2; omega
      symm
      calc (∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i)
          = ∏ i ∈ insert (spineSlot (Fin.last (M - 2))) ((walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL),
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := Finset.prod_congr hU fun _ _ => rfl
        _ = slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region (spineSlot (Fin.last (M - 2))) *
              ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin R))).image fR ∪ (conFreeSlots rL0 ∅).image fL,
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := Finset.prod_insert hNML
        _ = _ := by rw [Finset.prod_union hD, slotWtAt_spineSlot, ← hER, ← hEL]
    have hRHS0 : 0 ≤ (C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
         (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hCR0) (mul_nonneg (by positivity) (by unfold rL0 conResLeftSub conResGeoFloor; positivity)))
        (mul_nonneg (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    have hSum : (F.card : ℝ) ≤ (A₂.card : ℝ) * ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0) *
        ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
         (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i))) := by
      have hU : (F.card : ℝ) ≤ ∑ b₀ ∈ A₂, ((F.filter fun f => f (spineSlot (Fin.last (M - 2))) = b₀).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
      calc (F.card : ℝ) ≤ ∑ b₀ ∈ A₂, ((F.filter fun f => f (spineSlot (Fin.last (M - 2))) = b₀).card : ℝ) := hU
        _ ≤ ∑ _b₀ ∈ A₂, ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
             (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i))) :=
          Finset.sum_le_sum fun b₀ hb₀ => (hPerB0 b₀ (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp hb₀).1).1)).trans_eq (by dsimp only [rL0]; rfl)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hStep := le_trans hSum (mul_le_mul_of_nonneg_right hA2Card hRHS0)
    have hRe : (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2)))))) *
        ((C_L * C_R) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
           (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i))) =
        (C_L * C_R) * (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R * conResGeoFloor rL0)) *
        (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (Fin.last (M - 2))))) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin R)), slotWtAt hn M_dir RB2 k m_micro D₀ R P_Rold regR i) *
           (∏ i ∈ conFreeSlots rL0 ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL0.pathLen (Finset.univ.filter fun j => rL0.template.midPlaced j = true) rL0.template.region i))) := by ring
    rw [hRe, hFl, hProd] at hStep
    change _ ≤ (192 * C_L * C_R) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i
    exact hStep.trans_eq (by ring)

/-- Helper: bound a rooted walk of length `s + 1` whose LAST triple `(g (midSlot last), g (spineSlot last))`
    satisfies a prefix-dependent edge predicate `edgePred g_prev pr`! -/
private lemma card_walk_lastEdgePred_le {n M_dir RB2 R_bdy m_micro D₀ k s : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_edge save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCedge0 : 0 ≤ C_edge) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a₀ : Fin n × Fin n) (ha0 : a₀ ∉ st.placed)
    (P_old : Finset (Fin (s + 1)))
    (reg : Fin (2 * (s + 1) + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin (s + 1))), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (edgePred : (Fin (2 * s + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop)
    [∀ g, DecidablePred (edgePred g)]
    (hEdgeBd :
      let hn : 0 < n := by omega
      let p := certScheduleBaseActual
      let P_pre : Finset (Fin s) := Finset.univ.filter fun j => j.castSucc ∈ P_old
      let regPre : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨i.1, by have := i.2; omega⟩
      ∀ g ∈ geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a₀ regPre,
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_pre i (g i)) →
        (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          let a := g (spineSlot (Fin.last s))
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          IsSlotActiveAt st P_old (midSlot (Fin.last s)) pr.1 ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (midSlot (Fin.last s))) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (spineSlot (Fin.last (s + 1)))) ∧
          edgePred g pr).card : ℝ) ≤
          C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
            slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1)))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let C_w : ℝ := max 64 C_stk1
    (((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ (s + 1) a₀ reg).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin (s + 1))), IsSlotActiveAt st P_old i (f i)) ∧
        edgePred (fun i => f ⟨i.1, by have := i.2; omega⟩) (f (midSlot (Fin.last s)), f (spineSlot (Fin.last (s + 1))))).card : ℝ) ≤
      (C_edge * C_w ^ s) * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (s + 1) *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin (s + 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg i := by
  intro hn p C_w
  let P_pre : Finset (Fin s) := Finset.univ.filter fun j => j.castSucc ∈ P_old
  let regPre : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨i.1, by have := i.2; omega⟩
  let preOf : (Fin (2 * (s + 1) + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) := fun f i => f ⟨i.1, by have := i.2; omega⟩
  have hIffP : ∀ i : Fin (2 * s + 1), (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (s + 1) + 1)) = midSlot j) := fun i => by
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
    · rintro ⟨j, hj, hEq⟩; have hjLt : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
      exact ⟨⟨j.1, hjLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext rfl⟩,
        Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
  set F := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ (s + 1) a₀ reg).filter fun f =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin (s + 1))), IsSlotActiveAt st P_old i (f i)) ∧
    edgePred (preOf f) (f (midSlot (Fin.last s)), f (spineSlot (Fin.last (s + 1))))
  set G_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a₀ regPre).filter fun g =>
    ∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_pre i (g i)
  have hCov : F ⊆ G_pre.biUnion fun g => F.filter fun f => preOf f = g := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hReg, hTrip, hDist⟩
    refine Finset.mem_biUnion.mpr ⟨preOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp [preOf] at this; omega),
      hRt, fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ hi0,
      fun j => hTrip j.castSucc, fun j₁ j₂ hne => hDist j₁.castSucc j₂.castSucc (fun h => hne (Fin.castSucc_injective _ h))⟩,
      fun i hi => by
        have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hA ⊢; dsimp only [preOf]; simpa only [hIffP i] using hA⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  have hFib : ∀ g ∈ G_pre, ((F.filter fun f => preOf f = g).card : ℝ) ≤
      C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1))) := fun g hg => by
    rcases Finset.mem_filter.mp hg with ⟨hgG, hgAct⟩
    refine le_trans ?_ (hEdgeBd g hgG hgAct)
    have hInjP : Set.InjOn (fun f : Fin (2 * (s + 1) + 1) → Fin n × Fin n => (f (midSlot (Fin.last s)), f (spineSlot (Fin.last (s + 1)))))
        ((F.filter fun f => preOf f = g) : Set _) := fun f₁ h1 f₂ h2 hEq => by
      have hP1 := (Finset.mem_filter.mp h1).2; have hP2 := (Finset.mem_filter.mp h2).2
      funext i; by_cases hlt : i.1 < 2 * s + 1
      · have := congrFun (hP1.trans hP2.symm) ⟨i.1, hlt⟩; simpa [preOf] using this
      · by_cases hM : i.1 = 2 * s + 1
        · have hiM : i = midSlot (Fin.last s) := Fin.ext (by dsimp [midSlot]; omega)
          rw [hiM]; exact congrArg Prod.fst hEq
        · have hiE : i = spineSlot (Fin.last (s + 1)) := Fin.ext (by dsimp [spineSlot]; have := i.2; omega)
          rw [hiE]; exact congrArg Prod.snd hEq
    have hImgSub : ((F.filter fun f => preOf f = g).image fun f => (f (midSlot (Fin.last s)), f (spineSlot (Fin.last (s + 1))))) ⊆
        (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun pr =>
          let a := g (spineSlot (Fin.last s))
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          IsSlotActiveAt st P_old (midSlot (Fin.last s)) pr.1 ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (midSlot (Fin.last s))) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (spineSlot (Fin.last (s + 1)))) ∧
          edgePred g pr) := fun pr hpr => by
      rcases Finset.mem_image.mp hpr with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfF, hfP⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hTrip, _⟩
      have haEq : f (spineSlot (Fin.last s).castSucc) = g (spineSlot (Fin.last s)) := by
        have := congrFun hfP (spineSlot (Fin.last s)); simpa [preOf, spineSlot] using this
      have hT := hTrip (Fin.last s); rw [haEq] at hT
      have h1a : f (midSlot (Fin.last s)) ≠ g (spineSlot (Fin.last s)) := fun h => by
        have := congrArg Fin.val (hInj (h.trans haEq.symm)); dsimp [midSlot, spineSlot] at this; omega
      have h2a : f (spineSlot (Fin.last (s + 1))) ≠ g (spineSlot (Fin.last s)) := fun h => by
        have := congrArg Fin.val (hInj (h.trans haEq.symm)); dsimp [spineSlot] at this; omega
      have h12 : f (midSlot (Fin.last s)) ≠ f (spineSlot (Fin.last (s + 1))) := fun h => by
        have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega
      have hActM := hfAct (midSlot (Fin.last s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hActE : f (spineSlot (Fin.last (s + 1))) ∈ st.openSet :=
        (isSlotActiveAt_spineSlot st P_old (Fin.last (s + 1)) _).mp
          (hfAct _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1a, h2a, h12, hT.1, hT.2, hActM,
        hReg (midSlot (Fin.last s)) (by simp [midSlot]), Finset.mem_inter.mpr ⟨hActE, hReg (spineSlot (Fin.last (s + 1))) (by simp [spineSlot])⟩, hfP ▸ hfE⟩
    exact_mod_cast (by rw [← Finset.card_image_of_injOn hInjP]; exact Finset.card_le_card hImgSub)
  have hPreBd : (G_pre.card : ℝ) ≤ (C_w ^ s) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_pre regPre i := by
    have hW := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
      s a₀ ha0 P_pre ∅ regPre (fun i hi hNP => hLive ⟨i.1, by have := i.2; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (mt (hIffP i).mpr hNP)) (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
    simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW
  have hProdSpl : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_pre regPre i) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1))) =
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin (s + 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg i := by
    let fP : Fin (2 * s + 1) → Fin (2 * (s + 1) + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    have hEP : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_pre regPre i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fP, slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg i := by
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fP] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => by unfold slotWtAt; simp only [hIffP i, regPre, fP]
    have hU : walkFreeSlots (∅ : Finset (Fin (s + 1))) = insert (spineSlot (Fin.last (s + 1)))
        (insert (midSlot (Fin.last s)) ((walkFreeSlots (∅ : Finset (Fin s))).image fP)) := by
      ext i; simp only [walkFreeSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, spineSlot, midSlot, Fin.val_last, fP, Fin.ext_iff]
      constructor
      · intro hi0; by_cases hE : i.1 = 2 * (s + 1); exact Or.inl hE
        by_cases hM : i.1 = 2 * s + 1; exact Or.inr (Or.inl hM)
        exact Or.inr (Or.inr ⟨⟨i.1, by have := i.2; omega⟩, hi0, rfl⟩)
      · rintro (hE | hM | ⟨x, hx0, hEq⟩) <;> omega
    have hNM1 : spineSlot (Fin.last (s + 1)) ∉ insert (midSlot (Fin.last s)) ((walkFreeSlots (∅ : Finset (Fin s))).image fP) := by
      simp only [Finset.mem_insert, Finset.mem_image, spineSlot, midSlot, Fin.val_last, fP, Fin.ext_iff]
      rintro (h | ⟨x, _, h⟩); omega; have := x.2; omega
    have hNM2 : midSlot (Fin.last s) ∉ (walkFreeSlots (∅ : Finset (Fin s))).image fP := by
      simp only [Finset.mem_image, midSlot, Fin.val_last, fP, Fin.ext_iff]; rintro ⟨x, _, h⟩; have := x.2; omega
    rw [hU, Finset.prod_insert hNM1, Finset.prod_insert hNM2, ← hEP]; ring
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hRHS0 : 0 ≤ C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1))) :=
    mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
  have hSum : (F.card : ℝ) ≤ (G_pre.card : ℝ) * (C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1)))) := by
    have hU : (F.card : ℝ) ≤ ∑ g ∈ G_pre, ((F.filter fun f => preOf f = g).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hCov) Finset.card_biUnion_le
    calc (F.card : ℝ) ≤ ∑ g ∈ G_pre, ((F.filter fun f => preOf f = g).card : ℝ) := hU
      _ ≤ ∑ _g ∈ G_pre, _ := Finset.sum_le_sum hFib
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (F.card : ℝ) ≤ ((C_w ^ s) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_pre regPre i) * _ :=
        le_trans hSum (mul_le_mul_of_nonneg_right hPreBd hRHS0)
    _ = (C_edge * C_w ^ s) * save * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_pre regPre i) *
           slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (midSlot (Fin.last s)) *
           slotWtAt hn M_dir RB2 k m_micro D₀ (s + 1) P_old reg (spineSlot (Fin.last (s + 1)))) := by ring
    _ = _ := by rw [← pow_succ, hProdSpl]

set_option maxHeartbeats 2400000 in
/-- **LEFT-HALF EDGE-PREDICATE ENGINE FOR `ConResIdx` (`card_conBase_edgePred_left_le`)**:
    For ANY edge `jStar` with `p.Maux ≤ r.pathLen - (jStar.1 + 1)`, combines `card_conBase_prefixSplit_le`,
    `card_walk_lastEdgePred_le`, and `card_conRes_unpinned_le_of_conTierBound` (ZERO `n^{+0.005 ε₀}` loss)! -/
private theorem card_conBase_edgePred_left_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con C_edge save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hCedge0 : 0 ≤ C_edge) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < M →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (jStar : Fin r.pathLen) (hjR : certScheduleBaseActual.Maux ≤ r.pathLen - (jStar.1 + 1))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (edgePred : (Fin (2 * jStar.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop)
    [∀ g, DecidablePred (edgePred g)]
    (hEdgeBd :
      let hn : 0 < n := by omega
      let p := certScheduleBaseActual
      let P_pre : Finset (Fin jStar.1) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regPre : Fin (2 * jStar.1 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1, by have := i.2; have := jStar.2; omega⟩
      ∀ x₀ : Fin n × Fin n, x₀ ∉ st.placed →
        ∀ g ∈ geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jStar.1 x₀ regPre,
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin jStar.1)), IsSlotActiveAt st P_pre i (g i)) →
          (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            let a := g (spineSlot (Fin.last jStar.1))
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧
            IsSlotActiveAt st P_old (midSlot jStar) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jStar)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jStar.succ)) ∧
            edgePred g pr).card : ℝ) ≤
            C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jStar) *
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jStar.succ)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        edgePred (fun i => f ⟨i.1, by have := i.2; have := jStar.2; omega⟩) (f (midSlot jStar), f (spineSlot jStar.succ))).card : ℝ) ≤
      (192 * C_prev * C_edge * C_w ^ p.Mstk) * save * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hjLe : (jStar.1 + 1) + 60 ≤ r.pathLen := by omega
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCwPow : C_w ^ jStar.1 ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] at jStar ⊢ <;> have := jStar.2 <;> omega)
  have hCprevMono : ∀ M' : ℕ, M' ≤ M → (2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1) ≤ C_prev := fun M' hLe =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (le_trans hLe hMHi)]) (by positivity) (by positivity)
  have hMain := card_conBase_prefixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
    (C_L := C_edge * C_w ^ jStar.1 * save) (C_R := C_prev) (by positivity) (by dsimp [C_prev]; positivity)
    hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive (jStar.1 + 1) (by omega) hjR
    (fun f => edgePred (fun i => f ⟨i.1, by have := i.2; have := jStar.2; omega⟩) (f (midSlot jStar), f (spineSlot jStar.succ)))
    (fun g => edgePred (fun i => g ⟨i.1, by have := i.2; omega⟩) (g (midSlot (Fin.last jStar.1)), g (spineSlot (Fin.last (jStar.1 + 1)))))
    (fun _ _ => True)
    (fun f hf => ⟨by
      have hP := (Finset.mem_filter.mp hf).2.2
      have h1 : f ⟨(midSlot (Fin.last jStar.1)).1, by have := (midSlot (Fin.last jStar.1)).2; have := jStar.2; omega⟩ = f (midSlot jStar) :=
        congrArg f (Fin.ext (by dsimp [midSlot]))
      have h2 : f ⟨(spineSlot (Fin.last (jStar.1 + 1))).1, by have := (spineSlot (Fin.last (jStar.1 + 1))).2; have := jStar.2; omega⟩ = f (spineSlot jStar.succ) :=
        congrArg f (Fin.ext (by dsimp [spineSlot]))
      simpa only [h1, h2] using hP, trivial⟩)
    (fun x₀ hx0 => by
      have hW := card_walk_lastEdgePred_le (s := jStar.1) (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCedge0 hSave0
        hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy x₀ hx0
        (Finset.univ.filter fun j : Fin (jStar.1 + 1) => (⟨j.1, by have := j.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old)
        (fun i => r.template.region ⟨i.1, by have := i.2; have := jStar.2; omega⟩)
        (fun i hi hNP => hLive ⟨i.1, by have := i.2; have := jStar.2; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; have hi2 : i.1 < 2 * (jStar.1 + 1) + 1 := i.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hi2 hjLe ⊢ <;> omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
        edgePred (fun g hgG hgAct => by
          have hPeq : (Finset.univ.filter fun j : Fin jStar.1 => j.castSucc ∈ Finset.univ.filter (fun j' : Fin (jStar.1 + 1) =>
              (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old)) =
              Finset.univ.filter fun j : Fin jStar.1 => (⟨j.1, by have := j.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old := by ext j; simp
          have hIffMid : (∃ j ∈ Finset.univ.filter (fun j' : Fin (jStar.1 + 1) => (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old),
              midSlot (Fin.last jStar.1) = midSlot j) ↔ (∃ j ∈ P_old, midSlot jStar = midSlot j) := by
            constructor
            · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := j.2; have := jStar.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have hjE : j.1 = jStar.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
              exact ⟨Fin.last jStar.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext hjE.symm⟩, rfl⟩
          have hIffEnd : (∃ j ∈ Finset.univ.filter (fun j' : Fin (jStar.1 + 1) => (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old),
              spineSlot (Fin.last (jStar.1 + 1)) = midSlot j) ↔ (∃ j ∈ P_old, spineSlot jStar.succ = midSlot j) := by
            constructor <;> (rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hE := hEdgeBd x₀ hx0 g hgG (hPeq ▸ hgAct)
          have hEqAct : ∀ p1, IsSlotActiveAt st (Finset.univ.filter fun j' : Fin (jStar.1 + 1) => (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old) (midSlot (Fin.last jStar.1)) p1 ↔
              IsSlotActiveAt st P_old (midSlot jStar) p1 := fun _ => by unfold IsSlotActiveAt; simp only [hIffMid]
          have hEqWt1 : slotWtAt hn M_dir RB2 k m_micro D₀ (jStar.1 + 1)
              (Finset.univ.filter fun j' : Fin (jStar.1 + 1) => (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old)
              (fun i => r.template.region ⟨i.1, by have := i.2; have := jStar.2; omega⟩) (midSlot (Fin.last jStar.1)) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jStar) := by unfold slotWtAt; simp only [hIffMid]; rfl
          have hEqWt2 : slotWtAt hn M_dir RB2 k m_micro D₀ (jStar.1 + 1)
              (Finset.univ.filter fun j' : Fin (jStar.1 + 1) => (⟨j'.1, by have := j'.2; have := jStar.2; omega⟩ : Fin r.pathLen) ∈ P_old)
              (fun i => r.template.region ⟨i.1, by have := i.2; have := jStar.2; omega⟩) (spineSlot (Fin.last (jStar.1 + 1))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jStar.succ) := by unfold slotWtAt; simp only [hIffEnd]; rfl
          have hRegMid : r.template.region ⟨(midSlot (Fin.last jStar.1)).1, by have := (midSlot (Fin.last jStar.1)).2; have := jStar.2; omega⟩ =
              r.template.region (midSlot jStar) := congrArg r.template.region (Fin.ext (by dsimp [midSlot]))
          have hRegEnd : r.template.region ⟨(spineSlot (Fin.last (jStar.1 + 1))).1, by have := (spineSlot (Fin.last (jStar.1 + 1))).2; have := jStar.2; omega⟩ =
              r.template.region (spineSlot jStar.succ) := congrArg r.template.region (Fin.ext (by dsimp [spineSlot]))
          rw [hEqWt1, hEqWt2, hRegMid, hRegEnd]; simpa only [hEqAct] using hE)
      simpa only [mul_assoc] using hW)
    (fun x₀ _ g hg => by
      set x_L := g (spineSlot (Fin.last (jStar.1 + 1)))
      have hxLOp : x_L ∈ st.openSet := (isSlotActiveAt_spineSlot st _ (Fin.last (jStar.1 + 1)) _).mp
        ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last (jStar.1 + 1)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
      have hxLNP : x_L ∉ st.placed := Finset.disjoint_left.mp hDisj hxLOp
      set rR := conResRightSub r (jStar.1 + 1) (by omega) P_old x_L
      set P_Rold : Finset (Fin rR.pathLen) := Finset.univ.filter fun j => rR.template.midPlaced j = true
      have hMRBounds : p.Maux ≤ conResRightSubTier r (jStar.1 + 1) ∧
          conResRightSubTier r (jStar.1 + 1) < M := by
        cases r <;> dsimp [conResRightSubTier, ConResIdx.pathLen, p] at hjR hjLe ⊢ <;> omega
      have hBdyR : match rR with
          | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
          | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
          | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
        cases r with
        | tier0 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩
        | tier1 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩
        | tier2 _ _ _ => exact ⟨hBdyLive.2, hxLNP⟩
      have hLiveR : ∀ i ∈ conFreeSlots rR ∅, ¬ (∃ j ∈ P_Rold, i = midSlot j) →
          paperRefinedCellIsLive p.R0 (band3RegionResCell (rR.template.region i)) ∧
          k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rR.template.region i)) := fun i hi hNP => by
        cases r with
        | tier0 v z T =>
          change (jStar.1 + 1) + 60 ≤ M at hjLe
          refine hLive ⟨2 * (jStar.1 + 1) + i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - (jStar.1 + 1), by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
        | tier1 L₁ z T =>
          change (jStar.1 + 1) + 60 ≤ M - 1 at hjLe
          refine hLive ⟨2 * (jStar.1 + 1) + i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - (jStar.1 + 1), by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
        | tier2 L₁ L₂ T =>
          change (jStar.1 + 1) + 60 ≤ M - 2 at hjLe
          refine hLive ⟨2 * (M - 2) - i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot],
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨(M - 2) - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; have hi2 := i.2; have hj2 := j.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen, midSlot, Fin.val_mk] at hV hi2 hj2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩)
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm hMRBounds.1 (le_trans hMRBounds.2.le hMHi)
        hCcon (hConAux _ hMRBounds.1 hMRBounds.2) rR (by cases r; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hBdyLive.2, hxLNP⟩) P_Rold hLiveR
      have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
      simpa only [and_true] using le_trans hU (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCprevMono _ hMRBounds.2.le) hFlR0)
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  refine le_trans hMain ?_
  have hCLe : 192 * (C_edge * C_w ^ jStar.1 * save) * C_prev ≤ (192 * C_prev * C_edge * C_w ^ p.Mstk) * save := by
    have hM := mul_le_mul_of_nonneg_left hCwPow (show 0 ≤ 192 * C_prev * C_edge * save by dsimp [C_prev]; positivity)
    exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hFl0) hWP0

set_option maxHeartbeats 2400000 in
/-- **RIGHT-HALF EDGE-PREDICATE ENGINE FOR `ConResIdx` (`card_conBase_edgePred_right_le`)**:
    For ANY edge `jStar` with `p.Maux ≤ jStar.1`, combines `card_conBase_suffixSplit_le`,
    `card_walk_lastEdgePred_le` (on the reversed suffix walk), and `card_conRes_unpinned_le_of_conTierBound`! -/
private theorem card_conBase_edgePred_right_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con C_edge save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hCedge0 : 0 ≤ C_edge) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < M →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (jStar : Fin r.pathLen) (hjL : certScheduleBaseActual.Maux ≤ jStar.1)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (edgePred : (Fin (2 * (r.pathLen - 1 - jStar.1) + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop)
    [∀ g, DecidablePred (edgePred g)]
    (hEdgeBd :
      let hn : 0 < n := by omega
      let p := certScheduleBaseActual
      let sR := r.pathLen - 1 - jStar.1
      let P_suf : Finset (Fin sR) := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
      let regSuf : Fin (2 * sR + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
      ∀ b₀ : Fin n × Fin n, b₀ ∉ st.placed →
        ∀ g ∈ geoWalkFamily hn p.R0 M_dir RB2 hm D₀ sR b₀ regSuf,
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin sR)), IsSlotActiveAt st P_suf i (g i)) →
          (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            let a := g (spineSlot (Fin.last sR))
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧
            IsSlotActiveAt st P_old (midSlot jStar) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jStar)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jStar.castSucc)) ∧
            edgePred g pr).card : ℝ) ≤
            C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jStar) *
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jStar.castSucc)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let sR := r.pathLen - 1 - jStar.1
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        edgePred (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jStar), f (spineSlot jStar.castSucc))).card : ℝ) ≤
      (192 * C_prev * C_edge * C_w ^ p.Mstk) * save * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev sR
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hj60 : 60 ≤ jStar.1 := le_trans hMaux60 hjL
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCwPow : C_w ^ sR ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [sR, p]; cases r <;> dsimp [ConResIdx.pathLen] at jStar ⊢ <;> have := jStar.2 <;> omega)
  have hCprevMono : ∀ M' : ℕ, M' ≤ M → (2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1) ≤ C_prev := fun M' hLe =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (le_trans hLe hMHi)]) (by positivity) (by positivity)
  have hREq : r.pathLen - jStar.1 = sR + 1 := by dsimp [sR]; have := jStar.2; omega
  have hMain := card_conBase_suffixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
    (C_L := C_prev) (C_R := C_edge * C_w ^ sR * save) (by dsimp [C_prev]; positivity) (by positivity)
    hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive jStar.1 hjL (by have := jStar.2; omega)
    (fun f => edgePred (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jStar), f (spineSlot jStar.castSucc)))
    (fun g => edgePred (fun i => g ⟨i.1, by have := i.2; omega⟩) (g ⟨2 * sR + 1, by omega⟩, g ⟨2 * (sR + 1), by omega⟩))
    (fun _ _ => True)
    (fun f hf => ⟨by
      have hP := (Finset.mem_filter.mp hf).2.2
      have h1 : f ⟨2 * r.pathLen - (2 * sR + 1), by dsimp [sR]; have := jStar.2; omega⟩ = f (midSlot jStar) :=
        congrArg f (Fin.ext (by dsimp [midSlot, sR]; have := jStar.2; omega))
      have h2 : f ⟨2 * r.pathLen - 2 * (sR + 1), by dsimp [sR]; have := jStar.2; omega⟩ = f (spineSlot jStar.castSucc) :=
        congrArg f (Fin.ext (by dsimp [spineSlot, sR]; have := jStar.2; omega))
      simpa only [h1, h2] using hP, trivial⟩)
    (fun b₀ hb0 => by
      let P_w : Finset (Fin (sR + 1)) := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; dsimp [sR] at *; omega⟩ : Fin r.pathLen) ∈ P_old
      let regW : Fin (2 * (sR + 1) + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; dsimp [sR] at *; omega⟩
      have hW := card_walk_lastEdgePred_le (s := sR) (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCedge0 hSave0
        hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy b₀ hb0 P_w regW
        (fun i hi hNP => hLive ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hiNe0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hj2 := jStar.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, sR] at hi2 hj2 ⊢ <;> omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨r.pathLen - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot, sR] at this ⊢; have := i.2; have := j.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp; have := j.2; omega)⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot, sR] at this ⊢; have := i.2; have := j.2; omega)⟩))
        edgePred (fun g hgG hgAct => by
          have hPeq : (Finset.univ.filter fun j : Fin sR => j.castSucc ∈ P_w) =
              Finset.univ.filter fun j : Fin sR => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old := by ext j; simp [P_w]
          have hIffMid : (∃ j ∈ P_w, midSlot (Fin.last sR) = midSlot j) ↔ (∃ j ∈ P_old, midSlot jStar = midSlot j) := by
            constructor
            · rintro ⟨j, hj, hEq⟩; have hjE : j.1 = sR := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
              exact ⟨⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot, sR] at *; have := jStar.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have hjE : j.1 = jStar.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
              exact ⟨Fin.last sR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj using 1; exact Fin.ext (by dsimp [sR]; have := jStar.2; omega)⟩, rfl⟩
          have hIffEnd : (∃ j ∈ P_w, spineSlot (Fin.last (sR + 1)) = midSlot j) ↔ (∃ j ∈ P_old, spineSlot jStar.castSucc = midSlot j) := by
            constructor <;> (rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hS : sR + 1 + jStar.1 = r.pathLen := by rw [← hREq]; exact Nat.sub_add_cancel (le_of_lt jStar.2)
          have hRegMid : regW (midSlot (Fin.last sR)) = r.template.region (midSlot jStar) :=
            congrArg r.template.region (Fin.ext (by
              change 2 * r.pathLen - (2 * sR + 1) = 2 * jStar.1 + 1
              exact Nat.sub_eq_of_eq_add ((congrArg (2 * ·) hS.symm).trans (by ring))))
          have hRegEnd : regW (spineSlot (Fin.last (sR + 1))) = r.template.region (spineSlot jStar.castSucc) :=
            congrArg r.template.region (Fin.ext (by
              change 2 * r.pathLen - 2 * (sR + 1) = 2 * jStar.1
              exact Nat.sub_eq_of_eq_add ((congrArg (2 * ·) hS.symm).trans (by ring))))
          have hEqAct : ∀ p1, IsSlotActiveAt st P_w (midSlot (Fin.last sR)) p1 ↔ IsSlotActiveAt st P_old (midSlot jStar) p1 := fun _ => by unfold IsSlotActiveAt; simp only [hIffMid]
          have hEqWt1 : slotWtAt hn M_dir RB2 k m_micro D₀ (sR + 1) P_w regW (midSlot (Fin.last sR)) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jStar) := by unfold slotWtAt; simp only [hIffMid, hRegMid]
          have hEqWt2 : slotWtAt hn M_dir RB2 k m_micro D₀ (sR + 1) P_w regW (spineSlot (Fin.last (sR + 1))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jStar.castSucc) := by unfold slotWtAt; simp only [hIffEnd, hRegEnd]
          have hE := hEdgeBd b₀ hb0 g hgG (hPeq ▸ hgAct)
          rw [hEqWt1, hEqWt2, hRegMid, hRegEnd]; simpa only [hEqAct] using hE)
      have hCastW : ∀ (R' : ℕ) (hEq : sR + 1 = R') (hLe : R' ≤ r.pathLen)
          (P_R' : (Fin (2 * R' + 1) → Fin n × Fin n) → Prop) [DecidablePred P_R']
          (hEqP : ∀ (g : Fin (2 * R' + 1) → Fin n × Fin n),
            P_R' g ↔ edgePred (fun i => g ⟨i.1, by have := i.2; omega⟩) (g ⟨2 * sR + 1, by omega⟩, g ⟨2 * (sR + 1), by omega⟩)),
          let P_Rold' : Finset (Fin R') := Finset.univ.filter fun j => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old
          let regR' : Fin (2 * R' + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
          (((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ R' b₀ regR').filter fun g =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin R')), IsSlotActiveAt st P_Rold' i (g i)) ∧ P_R' g).card : ℝ) ≤
            (C_edge * C_w ^ sR * save) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ R' *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin R')), slotWtAt hn M_dir RB2 k m_micro D₀ R' P_Rold' regR' i := by
        rintro _ rfl hLe P_R' _ hEqP
        have hMidEq : (⟨2 * sR + 1, by omega⟩ : Fin (2 * (sR + 1) + 1)) = midSlot (Fin.last sR) := Fin.ext (by simp [midSlot])
        have hSpEq : (⟨2 * (sR + 1), by omega⟩ : Fin (2 * (sR + 1) + 1)) = spineSlot (Fin.last (sR + 1)) := Fin.ext (by simp [spineSlot])
        have hFiltEq : ((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ (sR + 1) b₀ regW).filter fun g =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin (sR + 1))), IsSlotActiveAt st P_w i (g i)) ∧ P_R' g) =
            ((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ (sR + 1) b₀ regW).filter fun g =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin (sR + 1))), IsSlotActiveAt st P_w i (g i)) ∧
              edgePred (fun i => g ⟨i.1, by have := i.2; omega⟩) (g (midSlot (Fin.last sR)), g (spineSlot (Fin.last (sR + 1))))) := by
          ext g; simp only [Finset.mem_filter]; exact and_congr_right fun _ => and_congr_right fun _ => by rw [hEqP, hMidEq, hSpEq]
        change (((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ (sR + 1) b₀ regW).filter fun g =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin (sR + 1))), IsSlotActiveAt st P_w i (g i)) ∧ P_R' g).card : ℝ) ≤ _
        rw [hFiltEq]; simpa only [mul_assoc] using hW
      exact hCastW (r.pathLen - jStar.1) hREq.symm (Nat.sub_le _ _) _ (fun _ => Iff.rfl))
    (fun b₀ _ g hg => by
      set x_R := g (spineSlot (Fin.last (r.pathLen - jStar.1)))
      have hxROp : x_R ∈ st.openSet := (isSlotActiveAt_spineSlot st _ (Fin.last (r.pathLen - jStar.1)) _).mp
        ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last (r.pathLen - jStar.1)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩))
      have hxRNP : x_R ∉ st.placed := Finset.disjoint_left.mp hDisj hxROp
      set rL := conResLeftSub r jStar.1 (by omega) P_old x_R
      set P_Lold : Finset (Fin rL.pathLen) := Finset.univ.filter fun j => rL.template.midPlaced j = true
      have hMLBounds : p.Maux ≤ conResLeftSubTier r jStar.1 ∧
          conResLeftSubTier r jStar.1 < M := by
        cases r <;> dsimp [conResLeftSubTier, ConResIdx.pathLen, p] at jStar hjL ⊢ <;> have := jStar.2 <;> omega
      have hBdyL : match rL with
          | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
          | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
          | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
        cases r with
        | tier0 _ _ _ => exact ⟨hBdyLive.1, hxRNP⟩
        | tier1 _ _ _ => exact ⟨hBdyLive.1, hxRNP⟩
        | tier2 _ _ _ => exact ⟨hBdyLive.1, hxRNP⟩
      have hLiveL : ∀ i ∈ conFreeSlots rL ∅, ¬ (∃ j ∈ P_Lold, i = midSlot j) →
          paperRefinedCellIsLive p.R0 (band3RegionResCell (rL.template.region i)) ∧
          k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rL.template.region i)) := fun i hi hNP => by
        cases r with
        | tier0 v z T =>
          have hi2 : i.1 < 2 * jStar.1 + 1 := by simpa [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] using i.2
          have hj2 : jStar.1 < M := jStar.2
          refine hLive ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hi).2.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub] at this ⊢; omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
        | tier1 L₁ z T =>
          have hi2 : i.1 < 2 * jStar.1 + 1 := by simpa [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] using i.2
          have hj2 : jStar.1 < M - 1 := jStar.2
          refine hLive ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hi).2.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub] at this ⊢; omega,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
        | tier2 L₁ L₂ T =>
          have hi2 : i.1 < 2 * jStar.1 + 1 := by simpa [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] using i.2
          have hj2 : jStar.1 < M - 2 := jStar.2
          refine hLive ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot],
            fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm hMLBounds.1 (le_trans hMLBounds.2.le hMHi)
        hCcon (hConAux _ hMLBounds.1 hMLBounds.2) rL (by cases r <;> exact ⟨hBdyLive.1, hxRNP⟩) P_Lold hLiveL
      have hFlL0 : 0 ≤ conResGeoFloor rL := by cases r <;> unfold rL conResLeftSub conResGeoFloor <;> positivity
      simpa only [and_true] using le_trans hU (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCprevMono _ hMLBounds.2.le) hFlL0)
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)))
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  refine le_trans hMain ?_
  have hCLe : 192 * C_prev * (C_edge * C_w ^ sR * save) ≤ (192 * C_prev * C_edge * C_w ^ p.Mstk) * save := by
    have hM := mul_le_mul_of_nonneg_left hCwPow (show 0 ≤ 192 * C_prev * C_edge * save by dsimp [C_prev]; positivity)
    exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hFl0) hWP0

/-- Helper 1: 1-triple bound for `pr.1 ∈ primLinePts u₁ u₂` OR `pr.2 ∈ primLinePts u₁ u₂` with arbitrary `plMid : Bool`! -/
private lemma card_triple_anyLine_pair_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a u₁ u₂ : Fin n × Fin n) (hu12 : u₁ ≠ u₂) (pinFirst plMid : Bool)
    (hPinNotPl : pinFirst = true → plMid = false)
    (reg1 reg2 : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive1 : plMid = false → paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg1) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg1))
    (hLive2 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg2) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg2)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let w1 : ℝ := if plMid then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)
    let w2 : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧
        (if plMid then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
        pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        (if pinFirst then pr.1 ∈ primLinePts u₁ u₂ else pr.2 ∈ primLinePts u₁ u₂)).card : ℝ)) ≤
      4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * w1 * w2 := by
  intro hn p w1 w2
  cases pinFirst with
  | true =>
    have hPlF : plMid = false := hPinNotPl rfl
    subst hPlF
    have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          (if false then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if true then pr.1 ∈ primLinePts u₁ u₂ else pr.2 ∈ primLinePts u₁ u₂)) ⊆
        (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ primLinePts u₁ u₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          (if false then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 := fun pr hpr => by
      rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, hCol, hGt, hAct, hR1, hR2, hOn⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hAct hOn ⊢
      have hEqH : bdyLineHeight (a, pr.1) = bdyLineHeight (a, pr.2) := by unfold bdyLineHeight; exact primVec_collinear_rInfVec_eq h1 h2 hCol
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hCol, hEqH.symm ▸ hGt,
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct, hOn⟩, hR1⟩, (Finset.mem_inter.mp hR2).1, (Finset.mem_inter.mp hR2).2⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
      (card_triple_anyLine_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hInv hHS hPreExt hQSlLo hMomMicro hMomBdy
        a u₁ u₂ hu12 false reg1 reg2 (hLive1 rfl) (fun _ => hLive2))
  | false =>
    have hSwap : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          (if plMid then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if false then pr.1 ∈ primLinePts u₁ u₂ else pr.2 ∈ primLinePts u₁ u₂)).card ≤
        ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ primLinePts u₁ u₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if plMid then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1).card :=
      Finset.card_le_card_of_injOn Prod.swap (fun pr hpr => by
        rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, hCol, hGt, hAct, hR1, hR2, hOn⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hOn
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3.symm, (collinear_symm_123 hCol).2.1, hGt,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hR2).1, hOn⟩, (Finset.mem_inter.mp hR2).2⟩, hAct, hR1⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
    have hT := card_triple_anyLine_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hInv hHS hPreExt hQSlLo hMomMicro hMomBdy
      a u₁ u₂ hu12 plMid reg2 reg1 hLive2 hLive1
    refine le_trans (Nat.cast_le.mpr hSwap) (by linarith only [hT])

/-- Helper 2: 1-triple bound for `pr.1 ∈ geometricBlocked` OR `pr.2 ∈ geometricBlocked`! -/
private lemma card_triple_geomBlocked_pair_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a w₁ : Fin n × Fin n) (haw : a ≠ w₁) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (pinFirst plMid : Bool) (hPinNotPl : pinFirst = true → plMid = false)
    (reg1 reg2 : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive1 : plMid = false → paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg1) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg1))
    (hLive2 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg2) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg2)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let w1 : ℝ := if plMid then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)
    let w2 : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧
        (if plMid then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
        pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        (if pinFirst then pr.1 ≠ w₁ ∧ pr.1 ∈ geometricBlocked st.placed w₁
         else pr.2 ≠ w₁ ∧ pr.2 ∈ geometricBlocked st.placed w₁)).card : ℝ)) ≤
      C_gbAll * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * w1 * w2 := by
  intro hn p st D K_ref C_gbAll w1 w2
  cases pinFirst with
  | true =>
    have hPlF : plMid = false := hPinNotPl rfl
    subst hPlF
    have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          (if false then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if true then pr.1 ≠ w₁ ∧ pr.1 ∈ geometricBlocked st.placed w₁ else pr.2 ≠ w₁ ∧ pr.2 ∈ geometricBlocked st.placed w₁)) ⊆
        (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          (if false then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 := fun pr hpr => by
      rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, hCol, hGt, hAct, hR1, hR2, hOn⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hAct hOn ⊢
      have hEqH : bdyLineHeight (a, pr.1) = bdyLineHeight (a, pr.2) := by unfold bdyLineHeight; exact primVec_collinear_rInfVec_eq h1 h2 hCol
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hOn.1, hCol, hEqH.symm ▸ hGt,
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct, hOn.2⟩, hR1⟩, (Finset.mem_inter.mp hR2).1, (Finset.mem_inter.mp hR2).2⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
      (card_triple_geomBlocked_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hkN hInv hHS hPreExt hNotHaz
        hQSlLo hMomMicro hMomBdy a w₁ haw hw1NotPl false reg1 reg2 (hLive1 rfl) (fun _ => hLive2))
  | false =>
    have hSwap : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          (if plMid then pr.1 ∈ st.placed else pr.1 ∈ st.openSet) ∧
          pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if false then pr.1 ≠ w₁ ∧ pr.1 ∈ geometricBlocked st.placed w₁ else pr.2 ≠ w₁ ∧ pr.2 ∈ geometricBlocked st.placed w₁)).card ≤
        ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
          (if plMid then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1).card :=
      Finset.card_le_card_of_injOn Prod.swap (fun pr hpr => by
        rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, hCol, hGt, hAct, hR1, hR2, hOn⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hOn
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3.symm, hOn.1, (collinear_symm_123 hCol).2.1, hGt,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hR2).1, hOn.2⟩, (Finset.mem_inter.mp hR2).2⟩, hAct, hR1⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
    have hT := card_triple_geomBlocked_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hkN hInv hHS hPreExt hNotHaz
      hQSlLo hMomMicro hMomBdy a w₁ haw hw1NotPl plMid reg2 reg1 hLive2 hLive1
    refine le_trans (Nat.cast_le.mpr hSwap) (by linarith only [hT])

/-- Helper 3: 1-triple bound for an open edge carrying an extra `u ∈ st.placed` (`hStk1.2` + `open_primLinePts_inter_region_le`)! -/
private lemma card_triple_sameEdge_placed_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a : Fin n × Fin n) (haNotPl : a ∉ st.placed)
    (reg1 reg2 : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive1 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg1) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg1))
    (hLive2 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg2) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg2)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧
        pr.1 ∈ st.openSet ∧ pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        ∃ u ∈ st.placed, u ≠ a ∧ u ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ u) (Process.toZ pr.2)).card : ℝ)) ≤
      (64 * (K_ref : ℝ) * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) := by
  intro hn p K_ref
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  set S_edge := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
    pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
    RB2 < bdyLineHeight (a, pr.2) ∧ pr.1 ∈ st.openSet ∧ pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
    pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
    ∃ u ∈ st.placed, u ≠ a ∧ u ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ u) (Process.toZ pr.2)
  have hSubU : S_edge ⊆ (paperRefinedCellFinset p.R0 M_dir).biUnion fun c_u =>
      ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun ub =>
        ub.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u ∧
        ub.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        a ≠ ub.1 ∧ a ≠ ub.2 ∧ ub.1 ≠ ub.2 ∧ Collinear (Process.toZ a) (Process.toZ ub.1) (Process.toZ ub.2) ∧
        RB2 < bdyLineHeight (a, ub.1)).biUnion fun ub =>
      ((st.openSet ∩ primLinePts a ub.1 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1).image fun midPt => (midPt, ub.2)) := fun pr hpr => by
    rcases (Finset.mem_filter.mp hpr).2 with ⟨_, h2a, _, hCol12, hGt2, h1Op, hReg1, h2In, u, huPl, hua, hu2, hColU⟩
    let c_u := paperRefinedCellOfPt hn p.R0 M_dir u
    have hEqH : bdyLineHeight (a, u) = bdyLineHeight (a, pr.2) := by unfold bdyLineHeight; exact primVec_collinear_rInfVec_eq hua h2a hColU
    have hColAU1 : Collinear (Process.toZ a) (Process.toZ u) (Process.toZ pr.1) :=
      collinear_trans_of_ne (fun h => h2a (toZ_injective h).symm) (collinear_symm_123 hColU).2.1 (collinear_symm_123 hCol12).2.1
    exact Finset.mem_biUnion.mpr ⟨c_u, paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u, Finset.mem_biUnion.mpr ⟨(u, pr.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨huPl, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩,
        h2In, hua.symm, h2a.symm, hu2, hColU, hEqH ▸ hGt2⟩,
      Finset.mem_image.mpr ⟨pr.1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1Op, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAU1⟩⟩, hReg1⟩, rfl⟩⟩⟩
  have hPerCell : ∀ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun ub =>
        ub.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u ∧
        ub.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        a ≠ ub.1 ∧ a ≠ ub.2 ∧ ub.1 ≠ ub.2 ∧ Collinear (Process.toZ a) (Process.toZ ub.1) (Process.toZ ub.2) ∧
        RB2 < bdyLineHeight (a, ub.1)).biUnion fun ub =>
        ((st.openSet ∩ primLinePts a ub.1 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1).image fun midPt => (midPt, ub.2))).card : ℝ) ≤
        (64 * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) := fun c_u hc_u => by
    set Pairs := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun ub =>
      ub.1 ∈ st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u ∧ ub.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
      a ≠ ub.1 ∧ a ≠ ub.2 ∧ ub.1 ≠ ub.2 ∧ Collinear (Process.toZ a) (Process.toZ ub.1) (Process.toZ ub.2) ∧ RB2 < bdyLineHeight (a, ub.1)
    have hPairCard : (Pairs.card : ℝ) ≤ C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) := by
      have hSubP : Pairs ⊆ ((st.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u) ×ˢ (st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2)).filter fun ub =>
          a ≠ ub.1 ∧ a ≠ ub.2 ∧ ub.1 ≠ ub.2 ∧ Collinear (Process.toZ a) (Process.toZ ub.1) (Process.toZ ub.2) ∧ RB2 < bdyLineHeight (a, ub.1) := fun ub hub => by
        rcases (Finset.mem_filter.mp hub).2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4, h5, h6, h7⟩
      have hStk1B := hStk1.2 a haNotPl c_u hc_u reg2 hLive2.1 hLive2.2
      unfold band3CollinearPairs at hStk1B
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubP)) hStk1B
    have hLinePer : ∀ ub ∈ Pairs, (((st.openSet ∩ primLinePts a ub.1 ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1).image fun midPt => (midPt, ub.2)).card : ℝ) ≤
        64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) := fun ub hub => by
      rcases (Finset.mem_filter.mp hub).2 with ⟨_, _, hau, _, _, _, hGt⟩
      have hL := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy hau hGt reg1 hLive1.1 hLive1.2).1
      refine le_trans (Nat.cast_le.mpr Finset.card_image_le) (le_trans hL ?_)
      split_ifs
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnPos.le hRB2Pos (by have : (1 : ℝ) ≤ (m_micro : ℝ) := (by exact_mod_cast hm); nlinarith)) (by norm_num)) (Real.exp_pos _).le
      · exact le_rfl
    calc _ ≤ (Pairs.card : ℝ) * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) := by
          refine le_trans (le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) (by push_cast; exact Finset.sum_le_sum hLinePer)) (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2)) *
          (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) := mul_le_mul_of_nonneg_right hPairCard (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = _ := by have hnNe : (n : ℝ) ≠ 0 := hnPos.ne'; have hN : ((1 : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hnNe; rw [show (C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2)) * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) = (64 * C_stk1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) * ((1 / (n : ℝ)) * (n : ℝ)) by ring, hN, mul_one]
  calc (S_edge.card : ℝ) ≤ ∑ c_u ∈ paperRefinedCellFinset p.R0 M_dir, _ := by
        exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
    _ ≤ ∑ _c_u ∈ paperRefinedCellFinset p.R0 M_dir, _ := Finset.sum_le_sum hPerCell
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Helper 4: 1-triple bound for BOTH `pr.1, pr.2 ∈ primLinePts a w₁` (`a ≠ w₁`, saves `1 / RB2` via `hHS` twice)! -/
private lemma card_triple_bothOnLine_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a w₁ : Fin n × Fin n) (haw1 : a ≠ w₁)
    (reg1 reg2 : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive1 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg1) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg1))
    (hLive2 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg2) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg2)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧
        pr.1 ∈ st.openSet ∧ pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
        pr.1 ∈ primLinePts a w₁ ∧ pr.2 ∈ primLinePts a w₁).card : ℝ)) ≤
      4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) := by
  intro hn p
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  by_cases hGt : RB2 < bdyLineHeight (a, w₁)
  · have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧ pr.1 ∈ st.openSet ∧ pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧ pr.1 ∈ primLinePts a w₁ ∧ pr.2 ∈ primLinePts a w₁) ⊆
        (st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1) ×ˢ
        (st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2) := fun pr hpr => by
      rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, _, _, h1Op, hR1, hR2, h1On, h2On⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1Op, h1On⟩, hR1⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hR2).1, h2On⟩, (Finset.mem_inter.mp hR2).2⟩⟩
    have hDrop : ∀ (reg : Band3RegionRes p.R0 M_dir m_micro D₀),
        paperRefinedCellIsLive p.R0 (band3RegionResCell reg) → k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg) →
        (((st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ)) ≤
          64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) := fun reg hL1 hL2 => by
      have hL := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy haw1 hGt reg hL1 hL2).1
      refine le_trans hL ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnPos.le hRB2Pos (by have : (1 : ℝ) ≤ (m_micro : ℝ) := (by exact_mod_cast hm); nlinarith)) (by norm_num)) (Real.exp_pos _).le
      · exact le_rfl
    have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
    calc _ ≤ (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) *
          (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2)) :=
          le_trans (by have := Finset.card_le_card hSub; rw [Finset.card_product] at this; exact_mod_cast this)
            (mul_le_mul (hDrop reg1 hLive1.1 hLive1.2) (hDrop reg2 hLive2.1 hLive2.2) (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
      _ ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) := by
          have hInvSq : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            rw [div_pow, one_div, inv_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hRB2Pos) hRB2Pos]
            have h1 : (n : ℝ) ^ 2 * (RB2 : ℝ) ≤ (n : ℝ) ^ 2 * (RB2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
            have h2 : (n : ℝ) ^ 2 * (RB2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) * (RB2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hLogGe1) (sq_nonneg _)
            linarith
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvSq (by norm_num : (0 : ℝ) ≤ 4096)) (mul_nonneg (concreteQSlCell_pos hn M_dir RB2 k (band3RegionResCell reg1)).le (concreteQSlCell_pos hn M_dir RB2 k (band3RegionResCell reg2)).le)
          exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
  · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧ pr.1 ∈ st.openSet ∧ pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ reg1 ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧ pr.1 ∈ primLinePts a w₁ ∧ pr.2 ∈ primLinePts a w₁) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
      rcases (Finset.mem_filter.mp hpr).2 with ⟨_, h2a, _, _, hGt2, _, _, _, _, h2On⟩
      have hEqH : bdyLineHeight (a, pr.2) = bdyLineHeight (a, w₁) := by unfold bdyLineHeight; exact primVec_collinear_rInfVec_eq h2a haw1.symm (collinear_symm_123 (Finset.mem_filter.mp h2On).2).2.1
      omega
    rw [hEmp, Finset.card_empty, Nat.cast_zero]
    have h1 := (concreteQSlCell_pos hn M_dir RB2 k (band3RegionResCell reg1)).le
    have h2 := (concreteQSlCell_pos hn M_dir RB2 k (band3RegionResCell reg2)).le; positivity

/-- Part 0 of `IsConBaseBad`: a `P_new` midpoint lands on a boundary line `L₁` or `L₂` of `r`.
    Excluded from `Base_good` so every `f ∈ Base_good` satisfies `hw1NotBdy` / `hwNotBdy` automatically! -/
def IsConBaseBadPart0 {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_new : Finset (Fin r.pathLen))
    (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) : Prop :=
  match r with
  | .tier0 _ _ _ => False
  | .tier1 L₁ _ _ => ∃ j ∈ P_new, f (midSlot j) ∈ bdyLinePts L₁
  | .tier2 L₁ L₂ _ => ∃ j ∈ P_new, f (midSlot j) ∈ bdyLinePts L₁ ∨ f (midSlot j) ∈ bdyLinePts L₂

noncomputable instance instDecidableIsConBaseBadPart0 {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_new : Finset (Fin r.pathLen)) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) :
    Decidable (IsConBaseBadPart0 r P_new f) := by
  unfold IsConBaseBadPart0; cases r <;> infer_instance

/-- Static bad-base predicate for `ConResIdx` lower sandwich (`Part 0` boundary-line hit for `P_new`,
    `Part 1` internal `D3^{ext}` collision, `Part 2` internal `D4` collision). -/
def IsConBaseBad {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (P_new : Finset (Fin r.pathLen))
    (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) : Prop :=
  IsConBaseBadPart0 r P_new f ∨
  (∃ j ∈ P_new, ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ midSlot j ∧
    ∃ u ∈ st.placed, u ≠ f i ∧ u ≠ f (midSlot j) ∧
      Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i))) ∨
  (∃ j₁ ∈ P_new, ∃ j₂ ∈ P_new, j₁ ≠ j₂ ∧
    ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ midSlot j₁ ∧ i ≠ midSlot j₂ ∧
      Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f (midSlot j₂))) (Process.toZ (f i)))

noncomputable instance instDecidableIsConBaseBad {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (P_new : Finset (Fin r.pathLen)) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) :
    Decidable (IsConBaseBad r st P_new f) := by
  unfold IsConBaseBad; infer_instance


set_option maxHeartbeats 4000000 in
/-- **COLLINEAR-PAIR PINNING FOR `ConResIdx` AT `M = p.Mstk` (`card_conBase_colPair_pin_le`)**:
    For `j₁ ∈ P_new` (`¬ IsConBaseBadPart0 r P_new f`), `i₂ ∈ r.freeOpenSlots ∪ P_new.image midSlot` (`i₂ ≠ midSlot j₁`),
    and `w₂` not equal to any fixed endpoint of `r`, bounds `f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (f (midSlot j₁)) (f i₂) w₂`
    by `C_col * (1 / RB2) * conResGeoFloor r * ∏ slotWtAt` with **ZERO `n^{+0.005 ε₀}` loss**! -/
private theorem card_conBase_colPair_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (j₁ : Fin r.pathLen) (hj1 : j₁ ∈ P_new)
    (i₂ : Fin (2 * r.pathLen + 1)) (hi2Free : i₂ ∈ conFreeSlots r ∅)
    (hi2Open : ¬ (∃ j ∈ P_old, i₂ = midSlot j)) (hi2Ne : i₂ ≠ midSlot j₁)
    (w₂ : Fin n × Fin n)
    (hw2Excl : match r with
      | .tier0 v z _ => w₂ ≠ v ∧ w₂ ≠ z
      | .tier1 _ z _ => w₂ ≠ z
      | .tier2 _ _ _ => True) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_col : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        ¬ IsConBaseBadPart0 r P_new f ∧
        f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧
        Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂)).card : ℝ) ≤
      C_col * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev C_col
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hmGe : 3 * p.Maux + 4 ≤ r.pathLen := hrLen
  have hmLe : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMHi' : M ≤ p.Mstk := hMHi
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans zero_le_one hCwGe1
  have hCwM0 : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0 _
  have hCwM1 : (1 : ℝ) ≤ C_w ^ p.Mstk := one_le_pow₀ hCwGe1
  have hCprev0 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hBr0 : 0 ≤ C_prev * 3 + 3 * C_w ^ p.Mstk := add_nonneg (mul_nonneg hCprev0 (by norm_num)) (mul_nonneg (by norm_num) hCwM0)
  have hInvRB20 : 0 ≤ 1 / (RB2 : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hRHS0 : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := mul_nonneg (mul_nonneg hInvRB20 hFl0) hWP0
  have hCprevMono : ∀ M' : ℕ, M' ≤ p.Mstk → (2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1) ≤ C_prev := fun M' hLe =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hLe])
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
      (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hj1NotO : j₁ ∉ P_old := fun hO => Finset.disjoint_left.mp hDisjP hO hj1
  have hi1Free : midSlot j₁ ∈ conFreeSlots r ∅ := (mem_conFreeSlots_empty r _).mpr
    (by cases r <;> simp only [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen, not_false_eq_true] <;> omega)
  have hi1Open : ¬ (∃ j ∈ P_old, midSlot j₁ = midSlot j) := fun ⟨j, hj, hEq⟩ => hj1NotO (hMidInj hEq ▸ hj)
  -- Exact-point pinning helper via `card_conBase_lowLine_pin_le` (saves `n^{-0.76 ε₀} ≤ 1 / RB2`)!
  have hExactPtPin : ∀ iP ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, iP = midSlot j) →
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iP = w₂).card : ℝ) ≤
        (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := fun iP hiPF hiPO => by
    let w₂' : Fin n × Fin n := (⟨if w₂.1.1 + 1 < n then w₂.1.1 + 1 else w₂.1.1 - 1, by split_ifs <;> have := w₂.1.2 <;> omega⟩, w₂.2)
    have hwNe : w₂ ≠ w₂' := fun h => by
      have := congrArg (fun p : Fin n × Fin n => p.1.1) h; dsimp [w₂'] at this; split_ifs at this <;> omega
    have hwLow : bdyLineHeight (w₂, w₂') ≤ RB2 := by
      have hDx : Int.natAbs ((w₂'.1 : ℤ) - (w₂.1 : ℤ)) = 1 := by dsimp [w₂']; split_ifs <;> omega
      have hDy : Int.natAbs ((w₂'.2 : ℤ) - (w₂.2 : ℤ)) = 0 := by dsimp [w₂']; omega
      have hGcd : gcdVec ((w₂'.1 : ℤ) - (w₂.1 : ℤ), (w₂'.2 : ℤ) - (w₂.2 : ℤ)) = 1 := by
        unfold gcdVec; rw [hDx, hDy]; norm_num
      have hPv : rInfVec (primVec ((w₂'.1 : ℤ) - (w₂.1 : ℤ), (w₂'.2 : ℤ) - (w₂.2 : ℤ))) ≤ 1 := by
        unfold rInfVec primVec; dsimp only; rw [hGcd]; simp [hDx, hDy]
      unfold bdyLineHeight; exact le_trans hPv hRB2
    have hLowPin := card_conBase_lowLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRbdyHi (by omega) hMHi
      hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt (hConAux (M - 1) (by omega) (by omega))
      hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old iP hiPF hiPO hLive w₂ w₂' hwNe hwLow
    have hSaveLe : (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
      rw [le_div_iff₀ hRB2Pos]
      calc (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (RB2 : ℝ)
          ≤ (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
            mul_le_mul_of_nonneg_left hRB2Bound (by positivity)
        _ = (n : ℝ) ^ (-(57 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
        _ = 1 := Real.rpow_zero _
    have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iP = w₂) ⊆
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iP ∈ primLinePts w₂ w₂') := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hG, hA, hEq⟩
      exact Finset.mem_filter.mpr ⟨hG, hA, hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩⟩
    have hCM : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) ≤ C_prev := hCprevMono M hMHi
    have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMHi
    have hCLe : 16384 * (((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)) * 3 + 3 * C_w ^ M) ≤
        16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) := by linarith only [hCM, hCwM]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hLowPin ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hCLe hSaveLe (Real.rpow_nonneg hnPos.le _) (mul_nonneg (by norm_num) hBr0)) hFl0) hWP0
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    ¬ IsConBaseBadPart0 r P_new f ∧ f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧
    Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂)
  -- Order `{midSlot j₁, i₂}` as `aIdx < bIdx`:
  set aIdx : Fin (2 * r.pathLen + 1) := min (midSlot j₁) i₂
  set bIdx : Fin (2 * r.pathLen + 1) := max (midSlot j₁) i₂
  have habLt : aIdx.1 < bIdx.1 := by
    have hNe : midSlot j₁ ≠ i₂ := hi2Ne.symm
    have hLt : min (midSlot j₁) i₂ < max (midSlot j₁) i₂ := by
      rcases lt_or_gt_of_ne hNe with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    exact hLt
  have haOpen : ¬ (∃ j ∈ P_old, aIdx = midSlot j) := by
    dsimp [aIdx]; rcases min_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Open; exact hi2Open
  have hbOpen : ¬ (∃ j ∈ P_old, bIdx = midSlot j) := by
    dsimp [bIdx]; rcases max_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Open; exact hi2Open
  have haFree : aIdx ∈ conFreeSlots r ∅ := by
    dsimp [aIdx]; rcases min_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Free; exact hi2Free
  have hbFree : bIdx ∈ conFreeSlots r ∅ := by
    dsimp [bIdx]; rcases max_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Free; exact hi2Free
  have hFColAB : ∀ f ∈ F, f aIdx ≠ w₂ ∧ f bIdx ≠ w₂ ∧
      Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ w₂) := fun f hf => by
    rcases (Finset.mem_filter.mp hf).2 with ⟨_, _, h1, h2, hC⟩
    by_cases hLe : midSlot j₁ ≤ i₂
    · simp only [aIdx, bIdx, min_eq_left hLe, max_eq_right hLe]; exact ⟨h1, h2, hC⟩
    · simp only [aIdx, bIdx, min_eq_right (le_of_not_ge hLe), max_eq_left (le_of_not_ge hLe)]
      exact ⟨h2, h1, (collinear_symm_123 hC).1⟩
  let jB : Fin r.pathLen := ⟨(bIdx.1 - 1) / 2, by have := bIdx.2; omega⟩
  let jA : Fin r.pathLen := ⟨aIdx.1 / 2, by have := bIdx.2; omega⟩
  by_cases hLeft : p.Maux ≤ r.pathLen - (jB.1 + 1)
  · -- CASE 1: `jB` is in the left half (`card_conBase_edgePred_left_le`)!
    by_cases hStrict : aIdx.1 < 2 * jB.1 + 1
    · have hPinFirst : bIdx = midSlot jB ∨ bIdx = spineSlot jB.succ := by
        by_cases hOdd : bIdx.1 % 2 = 1
        · exact Or.inl (Fin.ext (by dsimp [midSlot, jB]; omega))
        · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jB]; omega))
      let pinF : Bool := decide (bIdx = midSlot jB)
      let edgeP : (Fin (2 * jB.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let u := g ⟨aIdx.1, hStrict⟩
        u ≠ w₂ ∧ (if pinF then pr.1 ∈ primLinePts u w₂ else pr.2 ∈ primLinePts u w₂)
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨i.1, by have := i.2; have := jB.2; omega⟩) (f (midSlot jB), f (spineSlot jB.succ)) := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hG, hA, _⟩
        rcases hFColAB f hf with ⟨haW, _, hCol⟩
        refine Finset.mem_filter.mpr ⟨hG, hA, haW, ?_⟩
        dsimp only [pinF]
        rcases hPinFirst with hEq | hEq
        · rw [if_pos (decide_eq_true hEq)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.1⟩
        · have hNeM : bIdx ≠ midSlot jB := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
          rw [if_neg (by simp [hNeM])]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.1⟩
      have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jB hLeft hLive edgeP
        (fun x₀ _ g _ _ => by
          by_cases huW : g ⟨aIdx.1, hStrict⟩ = w₂
          · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                let a := g (spineSlot (Fin.last jB.1))
                pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
                RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_old (midSlot jB) pr.1 ∧
                pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jB)) ∧
                pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jB.succ)) ∧
                edgeP g pr) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr; exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.2.1 huW
            rw [hEmp, Finset.card_empty, Nat.cast_zero]
            have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
            exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
          · have hPlIff : (∃ j ∈ P_old, midSlot jB = midSlot j) ↔ jB ∈ P_old :=
              ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jB, h, rfl⟩⟩
            have hPinNotPl : pinF = true → decide (jB ∈ P_old) = false := fun hT => by
              have hEq : bIdx = midSlot jB := of_decide_eq_true hT
              exact decide_eq_false fun hIn => hbOpen ⟨jB, hIn, hEq⟩
            have hL1 : decide (jB ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jB))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jB))) := fun hF =>
              hLive (midSlot jB) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
            have hL2 : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (spineSlot jB.succ))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (spineSlot jB.succ))) :=
              hLive (spineSlot jB.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjLt : jB.1 + 1 < r.pathLen := (by omega); cases r <;> simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
            have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
              hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last jB.1))) (g ⟨aIdx.1, hStrict⟩) w₂ huW
              pinF (decide (jB ∈ P_old)) hPinNotPl (r.template.region (midSlot jB)) (r.template.region (spineSlot jB.succ)) hL1 hL2
            have hW1 : (if decide (jB ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jB)))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jB) := by
              unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
            have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jB.succ))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jB.succ) := by
              unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
            dsimp only at hT; rw [hW1, hW2] at hT
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
            rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, _, hPin⟩
            unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
      have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_col := by dsimp only [C_col]; linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3145728) hBr0) hCwM0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
    · -- Subcase 1b (`aIdx = midSlot jB`, `bIdx = spineSlot jB.succ`): split on `f (spineSlot jB.castSucc) = w₂` vs `≠ w₂`!
      have haEqM : aIdx = midSlot jB := Fin.ext (by dsimp [midSlot, jB] at hStrict ⊢; omega)
      have hbEqS : bIdx = spineSlot jB.succ := Fin.ext (by simp only [spineSlot, Fin.val_succ, jB] at hStrict ⊢; have := bIdx.2; omega)
      have hjBNotO : jB ∉ P_old := fun hO => haOpen ⟨jB, hO, haEqM⟩
      set F_eq := F.filter fun f => f (spineSlot jB.castSucc) = w₂
      set F_ne := F.filter fun f => f (spineSlot jB.castSucc) ≠ w₂
      have hSplit : (F.card : ℝ) ≤ (F_eq.card : ℝ) + (F_ne.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card fun f hf => by
          by_cases h : f (spineSlot jB.castSucc) = w₂
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h⟩)) (Finset.card_union_le _ _)
      have hEqBd : (F_eq.card : ℝ) ≤ (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
        by_cases hFr : spineSlot jB.castSucc ∈ conFreeSlots r ∅
        · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_))
            (hExactPtPin (spineSlot jB.castSucc) hFr (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega))
          rcases Finset.mem_filter.mp hf with ⟨hfF, hEq⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfF).1, (Finset.mem_filter.mp hfF).2.1, hEq⟩
        · have hEmp : F_eq = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨hfF, hEq⟩
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hPin : r.isPinnedSlot (spineSlot jB.castSucc) := of_not_not (mt (mem_conFreeSlots_empty r _).mpr hFr)
            have hV : (spineSlot jB.castSucc).1 = 2 * jB.1 := rfl
            cases r with
            | tier0 v z T =>
              have hj0 : jB.1 = 0 := by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hPin; rw [hV] at hPin; have hj2 := jB.2; dsimp only [ConResIdx.pathLen] at hj2; omega
              have hS0 : spineSlot jB.castSucc = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simp [spineSlot, hj0])
              rw [hS0, hG.2.1.2.1] at hEq; exact hw2Excl.1 hEq.symm
            | tier1 L₁ z T =>
              dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hPin; rw [hV] at hPin; have hj2 := jB.2; dsimp only [ConResIdx.pathLen] at hj2; omega
            | tier2 L₁ L₂ T =>
              exact hPin
          rw [hEmp, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20) hFl0) hWP0
      have hNeBd : (F_ne.card : ℝ) ≤ (192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
        let edgeP : (Fin (2 * jB.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
          let a := g (spineSlot (Fin.last jB.1))
          a ≠ w₂ ∧ pr.1 ∈ primLinePts a w₂ ∧ pr.2 ∈ primLinePts a w₂
        have hSub : F_ne ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            edgeP (fun i => f ⟨i.1, by have := i.2; have := jB.2; omega⟩) (f (midSlot jB), f (spineSlot jB.succ)) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfF, hNeA⟩
          rcases Finset.mem_filter.mp hfF with ⟨hG, hA, _⟩
          rcases hFColAB f hfF with ⟨_, _, hCol⟩
          rw [haEqM, hbEqS] at hCol
          have hInj := (Finset.mem_filter.mp hG).2.1
          have hT := ((Finset.mem_filter.mp hG).2.2.2.2.2.1 jB).1
          have hMSNe : f (midSlot jB) ≠ f (spineSlot jB.succ) := fun h => by
            have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega
          have hColAW1 : Collinear (Process.toZ (f (spineSlot jB.castSucc))) (Process.toZ w₂) (Process.toZ (f (midSlot jB))) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hMSNe (toZ_injective h))
              (collinear_symm_123 hT).2.2.2.1 hCol)).2.2.2.1
          have hColAW2 : Collinear (Process.toZ (f (spineSlot jB.castSucc))) (Process.toZ w₂) (Process.toZ (f (spineSlot jB.succ))) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hMSNe (toZ_injective h).symm)
              (collinear_symm_123 hT).2.2.1 (collinear_symm_123 hCol).1)).2.2.2.1
          have hSpEq : (⟨(spineSlot (Fin.last jB.1)).1, by have := jB.2; dsimp [spineSlot]; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jB.castSucc :=
            Fin.ext (by simp [spineSlot])
          exact Finset.mem_filter.mpr ⟨hG, hA, by simpa [edgeP, hSpEq] using ⟨hNeA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAW1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAW2⟩⟩⟩
        have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
          hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jB hLeft hLive edgeP
          (fun x₀ _ g _ _ => by
            by_cases haW : g (spineSlot (Fin.last jB.1)) = w₂
            · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                  let a := g (spineSlot (Fin.last jB.1))
                  pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
                  RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_old (midSlot jB) pr.1 ∧
                  pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jB)) ∧
                  pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jB.succ)) ∧
                  edgeP g pr) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr; exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.2.1 haW
              rw [hEmp, Finset.card_empty, Nat.cast_zero]
              have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
              exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
            · have hNotM : ¬ (∃ j ∈ P_old, midSlot jB = midSlot j) := fun ⟨j, hj, hEq⟩ => hjBNotO (hMidInj hEq ▸ hj)
              have hL1 := hLive (midSlot jB) (haEqM ▸ haFree) hNotM
              have hL2 := hLive (spineSlot jB.succ) (hbEqS ▸ hbFree) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
              have hT := card_triple_bothOnLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
                (g (spineSlot (Fin.last jB.1))) w₂ haW (r.template.region (midSlot jB)) (r.template.region (spineSlot jB.succ)) hL1 hL2
              have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jB))) =
                  slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jB) := by unfold slotWtAt; rw [if_neg hNotM]
              have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jB.succ))) =
                  slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jB.succ) := by
                unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
              dsimp only at hT; rw [hW1, hW2] at hT
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
              rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, _, hP1, hP2⟩
              unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩)
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hBd
      have hC : 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) + 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_col := by
        dsimp only [C_col]
        have h1 : (C_prev * 3 + 3 * C_w ^ p.Mstk) ≤ (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk := le_mul_of_one_le_right hBr0 hCwM1
        linarith only [h1, hBr0]
      have hM := mul_le_mul_of_nonneg_right hC hRHS0; linarith only [hSplit, hEqBd, hNeBd, hM]
  · by_cases hRight : p.Maux ≤ jA.1
    · -- CASE 2: `jA` is in the right half (`card_conBase_edgePred_right_le`)!
      set sR := r.pathLen - 1 - jA.1
      by_cases hStrict : 2 * jA.1 + 1 < bIdx.1
      · have hPinFirst : aIdx = midSlot jA ∨ aIdx = spineSlot jA.castSucc := by
          by_cases hOdd : aIdx.1 % 2 = 1
          · exact Or.inl (Fin.ext (by dsimp [midSlot, jA]; omega))
          · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jA]; omega))
        let pinF : Bool := decide (aIdx = midSlot jA)
        let bRev : Fin (2 * sR + 1) := ⟨2 * r.pathLen - bIdx.1, by have := bIdx.2; dsimp [sR]; omega⟩
        let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
          let u := g bRev
          u ≠ w₂ ∧ (if pinF then pr.1 ∈ primLinePts u w₂ else pr.2 ∈ primLinePts u w₂)
        have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jA), f (spineSlot jA.castSucc)) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hG, hA, _⟩
          rcases hFColAB f hf with ⟨_, hbW, hCol⟩
          have hBRev : (⟨2 * r.pathLen - bRev.1, by have := bRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = bIdx := Fin.ext (by dsimp [bRev]; have := bIdx.2; omega)
          refine Finset.mem_filter.mpr ⟨hG, hA, by simpa [edgeP, hBRev] using hbW, ?_⟩
          dsimp only [edgeP, pinF]; rw [hBRev]
          rcases hPinFirst with hEq | hEq
          · rw [if_pos (decide_eq_true hEq)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.2.2.1⟩
          · have hNeM : aIdx ≠ midSlot jA := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
            rw [if_neg (by simp [hNeM])]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.2.2.1⟩
        have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
          hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jA hRight hLive edgeP
          (fun b₀ _ g _ _ => by
            by_cases huW : g bRev = w₂
            · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                  let a := g (spineSlot (Fin.last sR))
                  pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
                  RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_old (midSlot jA) pr.1 ∧
                  pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jA)) ∧
                  pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jA.castSucc)) ∧
                  edgeP g pr) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr; exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.2.1 huW
              rw [hEmp, Finset.card_empty, Nat.cast_zero]
              have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
              exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
            · have hPlIff : (∃ j ∈ P_old, midSlot jA = midSlot j) ↔ jA ∈ P_old :=
                ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jA, h, rfl⟩⟩
              have hPinNotPl : pinF = true → decide (jA ∈ P_old) = false := fun hT => by
                have hEq : aIdx = midSlot jA := of_decide_eq_true hT
                exact decide_eq_false fun hIn => haOpen ⟨jA, hIn, hEq⟩
              have hL1 : decide (jA ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jA))) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jA))) := fun hF =>
                hLive (midSlot jA) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
              have hL2 : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) :=
                hLive (spineSlot jA.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjGt : 0 < jA.1 := (by omega); have hjLt : jA.1 < r.pathLen := jA.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                  (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
              have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
                hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last sR))) (g bRev) w₂ huW
                pinF (decide (jA ∈ P_old)) hPinNotPl (r.template.region (midSlot jA)) (r.template.region (spineSlot jA.castSucc)) hL1 hL2
              have hW1 : (if decide (jA ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jA)))) =
                  slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jA) := by
                unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
              have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) =
                  slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jA.castSucc) := by
                unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
              dsimp only at hT; rw [hW1, hW2] at hT
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
              rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, _, hPin⟩
              unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
        have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_col := by dsimp only [C_col]; linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3145728) hBr0) hCwM0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
      · -- Subcase 2b (`aIdx = spineSlot jA.castSucc`, `bIdx = midSlot jA`): split on `f (spineSlot jA.succ) = w₂` vs `≠ w₂`!
        have haEqS : aIdx = spineSlot jA.castSucc := Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jA] at hStrict ⊢; omega)
        have hbEqM : bIdx = midSlot jA := Fin.ext (by dsimp [midSlot, jA] at hStrict ⊢; omega)
        have hjANotO : jA ∉ P_old := fun hO => hbOpen ⟨jA, hO, hbEqM⟩
        set F_eq := F.filter fun f => f (spineSlot jA.succ) = w₂
        set F_ne := F.filter fun f => f (spineSlot jA.succ) ≠ w₂
        have hSplit : (F.card : ℝ) ≤ (F_eq.card : ℝ) + (F_ne.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card fun f hf => by
            by_cases h : f (spineSlot jA.succ) = w₂
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h⟩)) (Finset.card_union_le _ _)
        have hEqBd : (F_eq.card : ℝ) ≤ (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          by_cases hFr : spineSlot jA.succ ∈ conFreeSlots r ∅
          · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_))
              (hExactPtPin (spineSlot jA.succ) hFr (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega))
            rcases Finset.mem_filter.mp hf with ⟨hfF, hEq⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfF).1, (Finset.mem_filter.mp hfF).2.1, hEq⟩
          · have hEmp : F_eq = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
              rcases Finset.mem_filter.mp hf with ⟨hfF, hEq⟩
              have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
              cases r with
              | tier0 v z T =>
                have hjL : jA.1 + 1 = M := by simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, Fin.val_succ] at hFr; have := jA.2; omega
                have hSL : spineSlot jA.succ = spineSlot (Fin.last M) := Fin.ext (by simp [spineSlot, hjL])
                rw [hSL, hG.2.1.2.2] at hEq; exact hw2Excl.2 hEq.symm
              | tier1 L₁ z T =>
                have hjL : jA.1 + 1 = M - 1 := by simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, Fin.val_succ] at hFr; have := jA.2; omega
                have hSL : spineSlot jA.succ = spineSlot (Fin.last (M - 1)) := Fin.ext (by simp [spineSlot, hjL])
                rw [hSL, hG.2.1.2.2.1] at hEq; exact hw2Excl hEq.symm
              | tier2 L₁ L₂ T =>
                simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot] at hFr
            rw [hEmp, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20) hFl0) hWP0
        have hNeBd : (F_ne.card : ℝ) ≤ (192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
            let a := g (spineSlot (Fin.last sR))
            a ≠ w₂ ∧ pr.1 ∈ primLinePts a w₂ ∧ pr.2 ∈ primLinePts a w₂
          have hSub : F_ne ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
              (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
              edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jA), f (spineSlot jA.castSucc)) := fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨hfF, hNeA⟩
            rcases Finset.mem_filter.mp hfF with ⟨hG, hA, _⟩
            rcases hFColAB f hfF with ⟨_, _, hCol⟩
            rw [haEqS, hbEqM] at hCol
            have hInj := (Finset.mem_filter.mp hG).2.1
            have hT := ((Finset.mem_filter.mp hG).2.2.2.2.2.1 jA).1
            have hSMNe : f (spineSlot jA.castSucc) ≠ f (midSlot jA) := fun h => by
              have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega
            have hColAW1 : Collinear (Process.toZ (f (spineSlot jA.succ))) (Process.toZ w₂) (Process.toZ (f (midSlot jA))) :=
              (collinear_symm_123 (collinear_trans_of_ne (fun h => hSMNe (toZ_injective h).symm)
                (collinear_symm_123 hT).1 (collinear_symm_123 hCol).1)).2.2.2.1
            have hColAW2 : Collinear (Process.toZ (f (spineSlot jA.succ))) (Process.toZ w₂) (Process.toZ (f (spineSlot jA.castSucc))) :=
              (collinear_symm_123 (collinear_trans_of_ne (fun h => hSMNe (toZ_injective h)) hT hCol)).2.2.2.1
            have hSpEq : (⟨2 * r.pathLen - (spineSlot (Fin.last sR)).1, by dsimp [spineSlot, sR]; have := jA.2; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jA.succ :=
              Fin.ext (by simp [spineSlot, sR]; have := jA.2; omega)
            exact Finset.mem_filter.mpr ⟨hG, hA, by simpa [edgeP, hSpEq] using ⟨hNeA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAW1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAW2⟩⟩⟩
          have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
            hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
            hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jA hRight hLive edgeP
            (fun b₀ _ g _ _ => by
              by_cases haW : g (spineSlot (Fin.last sR)) = w₂
              · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                    let a := g (spineSlot (Fin.last sR))
                    pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
                    RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_old (midSlot jA) pr.1 ∧
                    pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jA)) ∧
                    pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jA.castSucc)) ∧
                    edgeP g pr) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr; exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.2.1 haW
                rw [hEmp, Finset.card_empty, Nat.cast_zero]
                have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
                exact mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le
              · have hNotM : ¬ (∃ j ∈ P_old, midSlot jA = midSlot j) := fun ⟨j, hj, hEq⟩ => hjANotO (hMidInj hEq ▸ hj)
                have hL1 := hLive (midSlot jA) (hbEqM ▸ hbFree) hNotM
                have hL2 := hLive (spineSlot jA.castSucc) (haEqS ▸ haFree) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
                have hT := card_triple_bothOnLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
                  (g (spineSlot (Fin.last sR))) w₂ haW (r.template.region (midSlot jA)) (r.template.region (spineSlot jA.castSucc)) hL1 hL2
                have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jA))) =
                    slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jA) := by unfold slotWtAt; rw [if_neg hNotM]
                have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) =
                    slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jA.castSucc) := by
                  unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
                dsimp only at hT; rw [hW1, hW2] at hT
                refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
                rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, _, hP1, hP2⟩
                unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩)
          exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hBd
        have hC : 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) + 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_col := by
          dsimp only [C_col]
          have h1 : (C_prev * 3 + 3 * C_w ^ p.Mstk) ≤ (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk := le_mul_of_one_le_right hBr0 hCwM1
          linarith only [h1, hBr0]
        have hM := mul_le_mul_of_nonneg_right hC hRHS0; linarith only [hSplit, hEqBd, hNeBd, hM]
    · -- CASE 3 (GAP CASE): `jA.1 < p.Maux` and `r.pathLen - (jB.1 + 1) < p.Maux` → `card_conBase_prefixSplit_le` at `s = jA.1 + 1`!
      have hjALt : jA.1 < p.Maux := by omega
      have hjBGt : r.pathLen - (jB.1 + 1) < p.Maux := by omega
      have hbGe : 2 * (jA.1 + 1) < bIdx.1 := by dsimp [jB] at hjBGt; omega
      set s := jA.1 + 1
      have hs1 : 1 ≤ s := by dsimp [s]; omega
      have hsR : p.Maux + 1 ≤ r.pathLen - s := by dsimp [s]; omega
      have haInL : aIdx.1 < 2 * s + 1 := by dsimp [s, jA]; omega
      have hbInR : 2 * s < bIdx.1 := by dsimp [s]; exact hbGe
      let iR : Fin (2 * (r.pathLen - s) + 1) := if conResIsTier2 r then
        ⟨2 * r.pathLen - bIdx.1, by have := bIdx.2; omega⟩
      else ⟨bIdx.1 - 2 * s, by have := bIdx.2; omega⟩
      let P_R : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → Prop := fun g h =>
        let u := g ⟨aIdx.1, haInL⟩
        u ≠ w₂ ∧ (match r with | .tier2 _ L₂ _ => ¬ (u ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂) | _ => True) ∧
        h iR ∈ primLinePts u w₂
      have hSplitP : ∀ f ∈ F, True ∧ P_R (fun i => f ⟨i.1, by have := i.2; omega⟩)
          (if conResIsTier2 r then fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩
            else fun i => f ⟨2 * s + i.1, by have := i.2; omega⟩) := fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨_, hNB0, _, _, _⟩
        rcases hFColAB f hf with ⟨haW, _, hCol⟩
        refine ⟨trivial, haW, ?_, ?_⟩
        · cases r with
          | tier0 _ _ _ => trivial
          | tier1 _ _ _ => trivial
          | tier2 L₁ L₂ T =>
            rintro ⟨huL2, hwL2⟩
            have hj1L2 : f (midSlot j₁) ∈ bdyLinePts L₂ := by
              by_cases hEq1 : aIdx = midSlot j₁
              · exact hEq1 ▸ huL2
              · have hEq2 : bIdx = midSlot j₁ := by
                  dsimp [aIdx, bIdx] at hEq1 ⊢; rcases min_choice (midSlot j₁) i₂ with h | h
                  · exact (hEq1 h).elim
                  · rcases max_choice (midSlot j₁) i₂ with h' | h'
                    · exact h'
                    · exfalso; exact hi2Ne (by have := le_antisymm (h ▸ min_le_left _ _) (h' ▸ le_max_left _ _); exact this)
                exact mem_primLinePts_of_collinear_two haW huL2 hwL2 (hEq2 ▸ (collinear_symm_123 hCol).2.1)
            exact hNB0 ⟨j₁, hj1, Or.inr hj1L2⟩
        · cases r with
          | tier0 v z T =>
            dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hB : (⟨2 * s + (bIdx.1 - 2 * s), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega⟩ : Fin (2 * M + 1)) = bIdx :=
              Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hbInR; omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hB]; exact (collinear_symm_123 hCol).2.1⟩
          | tier1 L₁ z T =>
            dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hB : (⟨2 * s + (bIdx.1 - 2 * s), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega⟩ : Fin (2 * (M - 1) + 1)) = bIdx :=
              Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hbInR; omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hB]; exact (collinear_symm_123 hCol).2.1⟩
          | tier2 L₁ L₂ T =>
            dsimp only [iR, conResIsTier2, ConResIdx.pathLen]; simp only [↓reduceIte]
            have hB : (⟨2 * (M - 2) - (2 * (M - 2) - bIdx.1), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 ⊢; omega⟩ : Fin (2 * (M - 2) + 1)) = bIdx :=
              Fin.ext (by dsimp only [Fin.val_mk]; have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2; omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hB]; exact (collinear_symm_123 hCol).2.1⟩
      have hBd := card_conBase_prefixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        (C_L := C_w ^ s) (C_R := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)))
        (pow_nonneg hCw0 _) (mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20) hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive s hs1 (by omega)
        (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂))
        (fun _ => True) P_R hSplitP
        (fun x₀ hx0 => by
          have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
            s x₀ hx0 (Finset.univ.filter fun j : Fin s => (⟨j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old) ∅
            (fun i => r.template.region ⟨i.1, by have := i.2; omega⟩)
            (fun i hi hNP => hLive ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hi2 hsR ⊢ <;> omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩)
              (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
            (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
          simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW)
        (fun x₀ _ g hg => by
          set x_L := g (spineSlot (Fin.last s))
          have hxLOp : x_L ∈ st.openSet := (isSlotActiveAt_spineSlot st _ (Fin.last s) _).mp
            ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩))
          have hxLNP : x_L ∉ st.placed := Finset.disjoint_left.mp hDisj hxLOp
          set rR := conResRightSub r s (by omega) P_old x_L
          set P_Rold : Finset (Fin rR.pathLen) := Finset.univ.filter fun j => rR.template.midPlaced j = true
          set u := g ⟨aIdx.1, haInL⟩
          by_cases hOk : u ≠ w₂ ∧ (match r with | .tier2 _ L₂ _ => ¬ (u ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂) | _ => True)
          · have hMRBounds : p.Maux + 1 ≤ conResRightSubTier r s ∧
                conResRightSubTier r s < p.Mstk := by
              cases r <;> dsimp [conResRightSubTier, ConResIdx.pathLen] at hsR hmLe hMHi' ⊢ <;> omega
            let iR' : Fin (2 * rR.pathLen + 1) := ⟨iR.1, by have hiR2 := iR.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hiR2 ⊢ <;> omega⟩
            have hiRFree : iR' ∈ conFreeSlots rR ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by cases r with
                | tier0 v z T =>
                  have hbL : bIdx.1 ≠ 2 * M := fun h => (Finset.mem_filter.mp hbFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                  simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hbInR; omega
                | tier1 L₁ z T =>
                  have hbL : bIdx.1 ≠ 2 * (M - 1) := fun h => (Finset.mem_filter.mp hbFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                  simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hbInR; omega
                | tier2 L₁ L₂ T =>
                  simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, ↓reduceIte, Fin.val_mk]; have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega,
              fun _ h => (Finset.notMem_empty _ h).elim⟩
            have hiROpen : ¬ (∃ j ∈ P_Rold, iR' = midSlot j) := by
              rintro ⟨j, hj, hEq⟩; have hj' := (Finset.mem_filter.mp hj).2
              cases r with
              | tier0 v z T =>
                have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hbInR
                simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact hbOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                  Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
              | tier1 L₁ z T =>
                have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hbInR
                simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact hbOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                  Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
              | tier2 L₁ L₂ T =>
                have hj2 := j.2; have hb2 := bIdx.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hb2 hsR hbInR
                simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                exact hbOpen ⟨⟨s + ((M - 2 - s) - 1 - j.1), by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                  Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, ↓reduceIte, midSlot, ConResIdx.pathLen, Fin.val_mk] at hV ⊢; omega)⟩
            have hBdyR : match rR with
                | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
                | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
                | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
              cases r with
              | tier0 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩
              | tier1 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩
              | tier2 _ _ _ => exact ⟨hBdyLive.2, hxLNP⟩
            have hLiveR : ∀ i ∈ conFreeSlots rR ∅, ¬ (∃ j ∈ P_Rold, i = midSlot j) →
                paperRefinedCellIsLive p.R0 (band3RegionResCell (rR.template.region i)) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rR.template.region i)) := fun i hi hNP => by
              cases r with
              | tier0 v z T =>
                refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                  fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                    Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
              | tier1 L₁ z T =>
                refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                  fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                    Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
              | tier2 L₁ L₂ T =>
                refine hLive ⟨2 * (M - 2) - i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot],
                  fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨(M - 2) - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; have hi2 := i.2; have hj2 := j.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen, midSlot, Fin.val_mk] at hV hi2 hj2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                    Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩)
            have hwNB : match rR with
                | .tier0 _ _ _ => True
                | .tier1 L₁ _ _ => ¬ (u ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁)
                | .tier2 L₁ L₂ _ => ¬ (u ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁) ∧ ¬ (u ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂) := by
              cases r <;> exact hOk.2
            have hPinR := card_conBase_anyLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
              hMRBounds.1 hMRBounds.2.le hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt
              (hConAux _ (by dsimp only [p] at hMRBounds; omega) (by dsimp only [p] at hMRBounds; omega)) hQSlLo hMomMicro hMomBdy rR (by cases r; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hBdyLive.2, hxLNP⟩) P_Rold iR' hiRFree hiROpen hLiveR u w₂ hOk.1 (by cases r <;> exact hOk.2)
            have hSubR : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                  (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
                  P_R g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)) ⊆
                ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                  (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧ h iR' ∈ primLinePts u w₂) := fun h hh => by
              rcases Finset.mem_filter.mp hh with ⟨hG, hA, _, _, hOn⟩
              exact Finset.mem_filter.mpr ⟨hG, hA, hOn⟩
            have hCM : (2 : ℝ) ^ (D * (2 * conResRightSubTier r s + 1)) * C_con *
                (600 * (24 : ℝ) ^ conResRightSubTier r s + 1) ≤ C_prev := hCprevMono _ hMRBounds.2.le
            have hCwM : C_w ^ conResRightSubTier r s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMRBounds.2.le
            have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
            have hWPR0 : 0 ≤ ∏ i ∈ conFreeSlots rR ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR.pathLen P_Rold rR.template.region i :=
              Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubR)) (le_trans hPinR ?_)
            have hCL : 16384 * (((2 : ℝ) ^ (D * (2 * conResRightSubTier r s + 1)) * C_con *
                (600 * (24 : ℝ) ^ conResRightSubTier r s + 1)) * 3 +
                3 * C_w ^ conResRightSubTier r s) ≤ 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) := by linarith only [hCM, hCwM]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (by positivity)) hFlR0) hWPR0
          · refine card_cast_le_of_forall_notMem (fun h hh => by
                rcases (Finset.mem_filter.mp hh).2 with ⟨_, h1, h2, _⟩; exact hOk ⟨h1, h2⟩) ?_
            have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20) hFlR0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      refine le_trans hBd ?_
      have hCwS : C_w ^ s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp [s]; omega)
      have hC : 192 * C_w ^ s * (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) ≤ C_col * (1 / (RB2 : ℝ)) := by
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3145728) hBr0)) hInvRB20
        have h0 : 0 ≤ 786432 * C_prev * C_w ^ p.Mstk * (1 / (RB2 : ℝ)) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCwM0) hInvRB20
        dsimp only [C_col]; linarith only [hM, h0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hFl0) hWP0


set_option maxHeartbeats 8000000 in
/-- Helper for `card_conBase_bad_le` Part 1: single `(j, i)` pair (`j ∈ P_new`, `i ≠ midSlot j`)
    with `¬ IsConBaseBadPart0 r P_new f` and an existing `u ∈ st.placed` collinear with `(f (midSlot j), f i)`. -/
private theorem card_conBase_bad_part1_pair_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k (pref (Fin.last k)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last k)).placed ∧ z ∉ (pref (Fin.last k)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last k)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last k)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (j₁ : Fin r.pathLen) (hj1 : j₁ ∈ P_new)
    (i₂ : Fin (2 * r.pathLen + 1)) (hi2Free : i₂ ∈ conFreeSlots r ∅)
    (hi2Open : ¬ (∃ j ∈ P_old, i₂ = midSlot j)) (hi2Ne : i₂ ≠ midSlot j₁) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_p1 : ℝ := 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
      192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        ¬ IsConBaseBadPart0 r P_new f ∧
        ∃ u ∈ st.placed, u ≠ f i₂ ∧ u ≠ f (midSlot j₁) ∧
          Collinear (Process.toZ u) (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂))).card : ℝ) ≤
      C_p1 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p st D K_ref C_w C_prev C_gbAll C_gbT C_bdy C_p1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hmGe : 3 * p.Maux + 4 ≤ r.pathLen := hrLen
  have hmLe : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMHi' : M ≤ p.Mstk := hMHi
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans zero_le_one hCwGe1
  have hCwM0 : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0 _
  have hInvRB20 : 0 ≤ 1 / (RB2 : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hCprev0 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCgb0 : 0 ≤ C_gbAll := by dsimp [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCgbT0 : 0 ≤ C_gbT := by dsimp [C_gbT]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCbdy0 : 0 ≤ C_bdy := by dsimp [C_bdy]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hK0 : 0 ≤ 64 * (K_ref : ℝ) * C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hj1NotO : j₁ ∉ P_old := fun hO => Finset.disjoint_left.mp hDisjP hO hj1
  have hi1Free : midSlot j₁ ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega,
    fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hi1Open : ¬ (∃ j ∈ P_old, midSlot j₁ = midSlot j) := fun ⟨j, hj, hEq⟩ => hj1NotO (hMidInj hEq ▸ hj)
  have hCprevMono : ∀ M' : ℕ, M' ≤ p.Mstk → (2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1) ≤ C_prev := fun M' hLe =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hLe])
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
      (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    ¬ IsConBaseBadPart0 r P_new f ∧
    ∃ u ∈ st.placed, u ≠ f i₂ ∧ u ≠ f (midSlot j₁) ∧
      Collinear (Process.toZ u) (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂))
  set aIdx : Fin (2 * r.pathLen + 1) := min (midSlot j₁) i₂
  set bIdx : Fin (2 * r.pathLen + 1) := max (midSlot j₁) i₂
  have habLt : aIdx.1 < bIdx.1 := by
    have hNe' : (midSlot j₁).1 ≠ i₂.1 := fun h => hi2Ne (Fin.ext h.symm)
    dsimp [aIdx, bIdx]; omega
  have haOpen : ¬ (∃ j ∈ P_old, aIdx = midSlot j) := by
    dsimp [aIdx]; rcases min_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Open; exact hi2Open
  have hbOpen : ¬ (∃ j ∈ P_old, bIdx = midSlot j) := by
    dsimp [bIdx]; rcases max_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Open; exact hi2Open
  have haFree : aIdx ∈ conFreeSlots r ∅ := by
    dsimp [aIdx]; rcases min_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Free; exact hi2Free
  have hbFree : bIdx ∈ conFreeSlots r ∅ := by
    dsimp [bIdx]; rcases max_choice (midSlot j₁) i₂ with h | h <;> rw [h]; exact hi1Free; exact hi2Free
  have hFColAB : ∀ f ∈ F, ∃ u ∈ st.placed, u ≠ f aIdx ∧ u ≠ f bIdx ∧
      Collinear (Process.toZ u) (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) := fun f hf => by
    rcases (Finset.mem_filter.mp hf).2.2.2 with ⟨u, hu, h2, h1, hC⟩
    by_cases hLe : midSlot j₁ ≤ i₂
    · simp only [aIdx, bIdx, min_eq_left hLe, max_eq_right hLe]; exact ⟨u, hu, h1, h2, hC⟩
    · simp only [aIdx, bIdx, min_eq_right (le_of_not_ge hLe), max_eq_left (le_of_not_ge hLe)]
      exact ⟨u, hu, h2, h1, (collinear_symm_123 hC).2.1⟩
  let jB : Fin r.pathLen := ⟨(bIdx.1 - 1) / 2, by have := bIdx.2; omega⟩
  let jA : Fin r.pathLen := ⟨aIdx.1 / 2, by have := bIdx.2; omega⟩
  have hEdgeSameBd : ∀ (jE : Fin r.pathLen), jE ∉ P_old → (p.Maux ≤ r.pathLen - (jE.1 + 1) ∨ p.Maux ≤ jE.1) →
      (∀ f ∈ F, ∃ u ∈ st.placed, u ≠ f (spineSlot jE.castSucc) ∧ u ≠ f (spineSlot jE.succ) ∧
        Collinear (Process.toZ (f (spineSlot jE.castSucc))) (Process.toZ u) (Process.toZ (f (spineSlot jE.succ)))) →
      (F.card : ℝ) ≤ (192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := fun jE hjENotO hSide hColE => by
    have hNotM : ¬ (∃ j ∈ P_old, midSlot jE = midSlot j) := fun ⟨j, hj, hEq⟩ => hjENotO (hMidInj hEq ▸ hj)
    have hLM : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jE))) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jE))) :=
      hLive (midSlot jE) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotM
    rcases hSide with hL | hR
    · let edgeP : (Fin (2 * jE.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let a := g (spineSlot (Fin.last jE.1))
        ∃ u ∈ st.placed, u ≠ a ∧ u ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ u) (Process.toZ pr.2)
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨i.1, by have := i.2; have := jE.2; omega⟩) (f (midSlot jE), f (spineSlot jE.succ)) := fun f hf => by
        have hSpEq : (⟨(spineSlot (Fin.last jE.1)).1, by have := jE.2; dsimp [spineSlot]; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jE.castSucc := Fin.ext (by simp [spineSlot])
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1, by simpa [edgeP, hSpEq] using hColE f hf⟩
      have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by positivity : (0 : ℝ) ≤ 64 * (K_ref : ℝ) * C_stk1) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jE hL hLive edgeP
        (fun x₀ hx0 g hgG hgAct => by
          have haNP : g (spineSlot (Fin.last jE.1)) ∉ st.placed := by
            by_cases hj0 : jE.1 = 0
            · have hS0 : spineSlot (Fin.last jE.1) = spineSlot 0 := Fin.ext (by simp [spineSlot, hj0])
              rw [hS0, (Finset.mem_filter.mp hgG).2.2.1]; exact hx0
            · exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last jE.1) _).mp
                (hgAct (spineSlot (Fin.last jE.1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot, hj0], fun _ h => (Finset.notMem_empty _ h).elim⟩)))
          have hL2 := hLive (spineSlot jE.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjLt : jE.1 + 1 < r.pathLen := (by omega); cases r <;> simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_sameEdge_placed_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hHS hStk1 hQSlLo hMomMicro hMomBdy
            (g (spineSlot (Fin.last jE.1))) haNP (r.template.region (midSlot jE)) (r.template.region (spineSlot jE.succ)) hLM hL2
          have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jE))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jE) := by unfold slotWtAt; rw [if_neg hNotM]
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jE.succ))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jE.succ) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hU⟩
          unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hU⟩)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hBd
    · set sR := r.pathLen - 1 - jE.1
      let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let a := g (spineSlot (Fin.last sR))
        ∃ u ∈ st.placed, u ≠ a ∧ u ≠ pr.2 ∧ Collinear (Process.toZ a) (Process.toZ u) (Process.toZ pr.2)
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jE), f (spineSlot jE.castSucc)) := fun f hf => by
        rcases hColE f hf with ⟨u, hu, h1, h2, hC⟩
        have hSpEq : (⟨2 * r.pathLen - (spineSlot (Fin.last sR)).1, by dsimp [spineSlot, sR]; have := jE.2; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jE.succ :=
          Fin.ext (by simp [spineSlot, sR]; have := jE.2; omega)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1,
          by dsimp only [edgeP]; rw [hSpEq]; exact ⟨u, hu, h2, h1, (collinear_symm_123 hC).2.2.1⟩⟩
      have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by positivity : (0 : ℝ) ≤ 64 * (K_ref : ℝ) * C_stk1) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jE hR hLive edgeP
        (fun b₀ hb0 g hgG hgAct => by
          have haNP : g (spineSlot (Fin.last sR)) ∉ st.placed := by
            by_cases hs0 : sR = 0
            · have hS0 : spineSlot (Fin.last sR) = spineSlot 0 := Fin.ext (by simp [spineSlot, hs0])
              rw [hS0, (Finset.mem_filter.mp hgG).2.2.1]; exact hb0
            · exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last sR) _).mp
                (hgAct (spineSlot (Fin.last sR)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot, hs0], fun _ h => (Finset.notMem_empty _ h).elim⟩)))
          have hL2 := hLive (spineSlot jE.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjGt : 0 < jE.1 := (by omega); have hjLt : jE.1 < r.pathLen := jE.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_sameEdge_placed_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hHS hStk1 hQSlLo hMomMicro hMomBdy
            (g (spineSlot (Fin.last sR))) haNP (r.template.region (midSlot jE)) (r.template.region (spineSlot jE.castSucc)) hLM hL2
          have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jE))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jE) := by unfold slotWtAt; rw [if_neg hNotM]
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jE.castSucc))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jE.castSucc) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hU⟩
          unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hU⟩)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hBd
  by_cases hLeft : p.Maux ≤ r.pathLen - (jB.1 + 1)
  · -- CASE 1 (`p.Maux ≤ r.pathLen - (jB.1 + 1)`):
    by_cases hStrict : aIdx.1 < 2 * jB.1
    · -- `aIdx` strictly before `spineSlot jB.castSucc` → `card_triple_geomBlocked_pair_le`!
      have hPinFirst : bIdx = midSlot jB ∨ bIdx = spineSlot jB.succ := by
        by_cases hOdd : bIdx.1 % 2 = 1
        · exact Or.inl (Fin.ext (by dsimp [midSlot, jB]; omega))
        · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jB]; omega))
      let pinF : Bool := decide (bIdx = midSlot jB)
      let edgeP : (Fin (2 * jB.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let w₁ := g ⟨aIdx.1, by omega⟩
        if pinF then pr.1 ≠ w₁ ∧ pr.1 ∈ geometricBlocked st.placed w₁ else pr.2 ≠ w₁ ∧ pr.2 ∈ geometricBlocked st.placed w₁
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨i.1, by have := i.2; have := jB.2; omega⟩) (f (midSlot jB), f (spineSlot jB.succ)) := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hG, hA, _⟩
        rcases hFColAB f hf with ⟨u, hu, _, _, hCol⟩
        have hInj := (Finset.mem_filter.mp hG).2.1
        have hNe : f bIdx ≠ f aIdx := fun h => by have := congrArg Fin.val (hInj h); omega
        have hGB : f bIdx ∈ geometricBlocked st.placed (f aIdx) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, hCol⟩⟩
        refine Finset.mem_filter.mpr ⟨hG, hA, ?_⟩
        dsimp only [edgeP, pinF]
        rcases hPinFirst with hEq | hEq
        · rw [if_pos (decide_eq_true hEq)]; exact hEq ▸ ⟨hNe, hGB⟩
        · have hNeM : bIdx ≠ midSlot jB := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
          rw [if_neg (by simp [hNeM])]; exact hEq ▸ ⟨hNe, hGB⟩
      have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon hCgb0 (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jB hLeft hLive edgeP
        (fun x₀ hx0 g hgG hgAct => by
          have haw : g (spineSlot (Fin.last jB.1)) ≠ g ⟨aIdx.1, by omega⟩ := fun h => by
            have := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h); dsimp [spineSlot] at this; omega
          have hwNP : g ⟨aIdx.1, by omega⟩ ∉ st.placed := by
            by_cases ha0 : aIdx.1 = 0
            · have h0 : (⟨aIdx.1, by omega⟩ : Fin (2 * jB.1 + 1)) = spineSlot 0 := Fin.ext (by simp [spineSlot, ha0])
              rw [h0, (Finset.mem_filter.mp hgG).2.2.1]; exact hx0
            · have hA := hgAct ⟨aIdx.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              unfold IsSlotActiveAt at hA
              rw [if_neg (fun ⟨j, hj, hEq⟩ => haOpen ⟨⟨j.1, by have := j.2; have := jB.2; omega⟩, (Finset.mem_filter.mp hj).2,
                Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)] at hA
              exact Finset.disjoint_left.mp hDisj hA
          have hPlIff : (∃ j ∈ P_old, midSlot jB = midSlot j) ↔ jB ∈ P_old := ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jB, h, rfl⟩⟩
          have hPinNotPl : pinF = true → decide (jB ∈ P_old) = false := fun hT => decide_eq_false fun hIn => hbOpen ⟨jB, hIn, of_decide_eq_true hT⟩
          have hL1 : decide (jB ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jB))) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jB))) := fun hF =>
            hLive (midSlot jB) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
          have hL2 := hLive (spineSlot jB.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjLt : jB.1 + 1 < r.pathLen := (by omega); cases r <;> simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_geomBlocked_pair_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hkN
            hInv hHS hPreExt hNotHaz hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last jB.1))) (g ⟨aIdx.1, by omega⟩) haw hwNP
            pinF (decide (jB ∈ P_old)) hPinNotPl (r.template.region (midSlot jB)) (r.template.region (spineSlot jB.succ)) hL1 hL2
          have hW1 : (if decide (jB ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jB)))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jB) := by unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jB.succ))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jB.succ) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hPin⟩
          unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
      have hC : 192 * C_prev * C_gbAll * C_w ^ p.Mstk ≤ C_p1 := by
        dsimp only [C_p1]
        have h1 : 0 ≤ 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hK0) hCwM0
        have h2 : 0 ≤ 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk :=
          mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0) hCwM0))) hCwM0
        have hEq : 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk =
            192 * C_prev * C_gbAll * C_w ^ p.Mstk + 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk := by ring
        rw [hEq]; linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hInvRB20) hFl0) hWP0
    · -- `aIdx` and `bIdx` on the SAME edge `jB` (`jB = j₁ ∈ P_new`, so `jB ∉ P_old`!) → `hEdgeSameBd`!
      have hjBEq : jB = j₁ := by
        have hIn : midSlot j₁ = aIdx ∨ midSlot j₁ = bIdx := by
          dsimp [aIdx, bIdx]; rcases le_total (midSlot j₁) i₂ with h | h
          · exact Or.inl (min_eq_left h).symm
          · exact Or.inr (max_eq_left h).symm
        rcases hIn with h | h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot, jB] at this hStrict ⊢; omega)
      have hSame := hEdgeSameBd jB (hjBEq ▸ hj1NotO) (Or.inl hLeft) (fun f hf => by
        rcases hFColAB f hf with ⟨u, hu, hua, hub, hCol⟩
        have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hInj := hG.1
        have hT := (hG.2.2.2.2.1 jB).1
        have hNeAB : f aIdx ≠ f bIdx := fun h => by have := congrArg Fin.val (hInj h); omega
        have haIn : aIdx = spineSlot jB.castSucc ∨ aIdx = midSlot jB := by
          by_cases h1 : aIdx.1 = 2 * jB.1
          · exact Or.inl (Fin.ext (by simp only [spineSlot, Fin.val_castSucc]; omega))
          · exact Or.inr (Fin.ext (by dsimp [midSlot, jB] at hStrict h1 ⊢; omega))
        have hbIn : bIdx = midSlot jB ∨ bIdx = spineSlot jB.succ := by
          by_cases h1 : bIdx.1 = 2 * jB.1 + 1
          · exact Or.inl (Fin.ext (by dsimp [midSlot]; omega))
          · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, jB] at h1 ⊢; omega))
        have hA1 : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f (spineSlot jB.castSucc))) := by
          rcases haIn with hA | hA
          · rw [hA]; unfold Collinear; ring
          · rcases hbIn with hB | hB
            · have hVa := congrArg Fin.val hA; have hVb := congrArg Fin.val hB; dsimp [midSlot] at hVa hVb; omega
            · rw [hA, hB]; exact (collinear_symm_123 hT).2.2.2.1
        have hA2 : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f (spineSlot jB.succ))) := by
          rcases hbIn with hB | hB
          · rcases haIn with hA | hA
            · rw [hA, hB]; exact hT
            · have hVa := congrArg Fin.val hA; have hVb := congrArg Fin.val hB; dsimp [midSlot] at hVa hVb; omega
          · rw [hB]; unfold Collinear; ring
        have hColABU : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ u) := (collinear_symm_123 hCol).2.2.2.1
        have hU1 := collinear_trans_of_ne (fun h => hNeAB (toZ_injective h)) hColABU hA1
        have hU2 := collinear_trans_of_ne (fun h => hNeAB (toZ_injective h)) hColABU hA2
        have hColU : Collinear (Process.toZ (f (spineSlot jB.castSucc))) (Process.toZ u) (Process.toZ (f (spineSlot jB.succ))) :=
          (collinear_symm_123 (collinear_trans_of_ne (fun h => hua (toZ_injective h)) (collinear_symm_123 hU1).1 (collinear_symm_123 hU2).1)).1
        have huNotS1 : u ≠ f (spineSlot jB.castSucc) := fun hEq => by
          by_cases hFr : spineSlot jB.castSucc ∈ conFreeSlots r ∅
          · have hOp := (isSlotActiveAt_spineSlot st P_old jB.castSucc _).mp ((Finset.mem_filter.mp hf).2.1 _ hFr)
            exact Finset.disjoint_left.mp hDisj hOp (hEq ▸ hu)
          · have hPin : r.isPinnedSlot (spineSlot jB.castSucc) := of_not_not (mt (mem_conFreeSlots_empty r _).mpr hFr)
            have hV : (spineSlot jB.castSucc).1 = 2 * jB.1 := rfl
            cases r with
            | tier0 v z T =>
              have hj0 : jB.1 = 0 := by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hPin; rw [hV] at hPin; have hj2 := jB.2; dsimp only [ConResIdx.pathLen] at hj2; omega
              have hS0 : spineSlot jB.castSucc = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simp [spineSlot, hj0])
              rw [hS0, hG.2.1.2.1] at hEq; exact hBdyLive.1 (hEq ▸ hu)
            | tier1 _ _ _ => dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hPin; rw [hV] at hPin; have hj2 := jB.2; dsimp only [ConResIdx.pathLen] at hj2; omega
            | tier2 _ _ _ => exact hPin
        have huNotS2 : u ≠ f (spineSlot jB.succ) := fun hEq => by
          have hFr : spineSlot jB.succ ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have hjLt : jB.1 + 1 < r.pathLen := (by omega); cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ, not_false_eq_true] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
          exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_old jB.succ _).mp ((Finset.mem_filter.mp hf).2.1 _ hFr)) (hEq ▸ hu)
        exact ⟨u, hu, huNotS1, huNotS2, hColU⟩)
      refine le_trans hSame ?_
      have hC : 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk ≤ C_p1 := by
        dsimp only [C_p1]
        have h1 : 0 ≤ 192 * C_prev * C_gbAll * C_w ^ p.Mstk :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCgb0) hCwM0
        have h2 : 0 ≤ 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk :=
          mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0) hCwM0))) hCwM0
        have hEq : 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk =
            192 * C_prev * C_gbAll * C_w ^ p.Mstk + 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk := by ring
        rw [hEq]; linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hInvRB20) hFl0) hWP0
  · by_cases hRight : p.Maux ≤ jA.1
    · -- CASE 2 (`p.Maux ≤ jA.1`):
      set sR := r.pathLen - 1 - jA.1
      by_cases hStrict : 2 * jA.1 + 2 < bIdx.1
      · have hPinFirst : aIdx = midSlot jA ∨ aIdx = spineSlot jA.castSucc := by
          by_cases hOdd : aIdx.1 % 2 = 1
          · exact Or.inl (Fin.ext (by dsimp [midSlot, jA]; omega))
          · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jA]; omega))
        let pinF : Bool := decide (aIdx = midSlot jA)
        let bRev : Fin (2 * sR + 1) := ⟨2 * r.pathLen - bIdx.1, by have := bIdx.2; dsimp [sR]; omega⟩
        let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
          let w₁ := g bRev
          if pinF then pr.1 ≠ w₁ ∧ pr.1 ∈ geometricBlocked st.placed w₁ else pr.2 ≠ w₁ ∧ pr.2 ∈ geometricBlocked st.placed w₁
        have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jA), f (spineSlot jA.castSucc)) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hG, hA, _⟩
          rcases hFColAB f hf with ⟨u, hu, _, _, hCol⟩
          have hInj := (Finset.mem_filter.mp hG).2.1
          have hNe : f aIdx ≠ f bIdx := fun h => by have := congrArg Fin.val (hInj h); omega
          have hGB : f aIdx ∈ geometricBlocked st.placed (f bIdx) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, (collinear_symm_123 hCol).2.1⟩⟩
          have hBRev : (⟨2 * r.pathLen - bRev.1, by have := bRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = bIdx := Fin.ext (by dsimp [bRev]; have := bIdx.2; omega)
          refine Finset.mem_filter.mpr ⟨hG, hA, ?_⟩
          dsimp only [edgeP, pinF]; rw [hBRev]
          rcases hPinFirst with hEq | hEq
          · rw [if_pos (decide_eq_true hEq)]; exact hEq ▸ ⟨hNe, hGB⟩
          · have hNeM : aIdx ≠ midSlot jA := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
            rw [if_neg (by simp [hNeM])]; exact hEq ▸ ⟨hNe, hGB⟩
        have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          hCstk1 hCcon hCgb0 (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
          hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jA hRight hLive edgeP
          (fun b₀ hb0 g hgG hgAct => by
            have haw : g (spineSlot (Fin.last sR)) ≠ g bRev := fun h => by
              have := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h); dsimp [spineSlot, bRev, sR] at this; omega
            have hwNP : g bRev ∉ st.placed := by
              by_cases hb0' : bRev.1 = 0
              · have h0 : bRev = spineSlot 0 := Fin.ext (by simp [spineSlot, hb0'])
                rw [h0, (Finset.mem_filter.mp hgG).2.2.1]; exact hb0
              · have hA := hgAct bRev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0', fun _ h => (Finset.notMem_empty _ h).elim⟩)
                unfold IsSlotActiveAt at hA
                rw [if_neg (fun ⟨j, hj, hEq⟩ => hbOpen ⟨⟨r.pathLen - 1 - j.1, by have := j.2; dsimp [sR] at *; omega⟩,
                  (Finset.mem_filter.mp hj).2, Fin.ext (by have := congrArg Fin.val hEq; dsimp [bRev, midSlot] at this ⊢; have := bIdx.2; have := j.2; omega)⟩)] at hA
                exact Finset.disjoint_left.mp hDisj hA
            have hPlIff : (∃ j ∈ P_old, midSlot jA = midSlot j) ↔ jA ∈ P_old := ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jA, h, rfl⟩⟩
            have hPinNotPl : pinF = true → decide (jA ∈ P_old) = false := fun hT => decide_eq_false fun hIn => haOpen ⟨jA, hIn, of_decide_eq_true hT⟩
            have hL1 : decide (jA ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jA))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jA))) := fun hF =>
              hLive (midSlot jA) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
            have hL2 := hLive (spineSlot jA.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjGt : 0 < jA.1 := (by omega); have hjLt : jA.1 < r.pathLen := jA.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
            have hT := card_triple_geomBlocked_pair_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hkN
              hInv hHS hPreExt hNotHaz hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last sR))) (g bRev) haw hwNP
              pinF (decide (jA ∈ P_old)) hPinNotPl (r.template.region (midSlot jA)) (r.template.region (spineSlot jA.castSucc)) hL1 hL2
            have hW1 : (if decide (jA ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jA)))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jA) := by unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
            have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jA.castSucc) := by
              unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
            dsimp only at hT; rw [hW1, hW2] at hT
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
            rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hPin⟩
            unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
        have hC : 192 * C_prev * C_gbAll * C_w ^ p.Mstk ≤ C_p1 := by
          dsimp only [C_p1]
          have h1 : 0 ≤ 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hK0) hCwM0
          have h2 : 0 ≤ 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0) hCwM0))) hCwM0
          have hEq : 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk =
              192 * C_prev * C_gbAll * C_w ^ p.Mstk + 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk := by ring
          rw [hEq]; linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hInvRB20) hFl0) hWP0
      · -- `aIdx` and `bIdx` on the SAME edge `jA` (`jA = j₁ ∈ P_new`) → `hEdgeSameBd`!
        have hjAEq : jA = j₁ := by
          have hIn : midSlot j₁ = aIdx ∨ midSlot j₁ = bIdx := by
            dsimp [aIdx, bIdx]; rcases le_total (midSlot j₁) i₂ with h | h
            · exact Or.inl (min_eq_left h).symm
            · exact Or.inr (max_eq_left h).symm
          rcases hIn with h | h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot, jA] at this hStrict ⊢; omega)
        have hSame := hEdgeSameBd jA (hjAEq ▸ hj1NotO) (Or.inr hRight) (fun f hf => by
          rcases hFColAB f hf with ⟨u, hu, hua, hub, hCol⟩
          have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hInj := hG.1
          have hT := (hG.2.2.2.2.1 jA).1
          have hNeAB : f aIdx ≠ f bIdx := fun h => by have := congrArg Fin.val (hInj h); omega
          have haIn : aIdx = spineSlot jA.castSucc ∨ aIdx = midSlot jA := by
            by_cases h1 : aIdx.1 = 2 * jA.1
            · exact Or.inl (Fin.ext (by simp only [spineSlot, Fin.val_castSucc]; omega))
            · exact Or.inr (Fin.ext (by dsimp [midSlot, jA] at hStrict h1 ⊢; omega))
          have hbIn : bIdx = midSlot jA ∨ bIdx = spineSlot jA.succ := by
            by_cases h1 : bIdx.1 = 2 * jA.1 + 1
            · exact Or.inl (Fin.ext (by dsimp [midSlot]; omega))
            · exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, jA] at hStrict h1 ⊢; omega))
          have hA1 : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f (spineSlot jA.castSucc))) := by
            rcases haIn with hA | hA
            · rw [hA]; unfold Collinear; ring
            · rcases hbIn with hB | hB
              · have hVa := congrArg Fin.val hA; have hVb := congrArg Fin.val hB; dsimp [midSlot] at hVa hVb; omega
              · rw [hA, hB]; exact (collinear_symm_123 hT).2.2.2.1
          have hA2 : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f (spineSlot jA.succ))) := by
            rcases hbIn with hB | hB
            · rcases haIn with hA | hA
              · rw [hA, hB]; exact hT
              · have hVa := congrArg Fin.val hA; have hVb := congrArg Fin.val hB; dsimp [midSlot] at hVa hVb; omega
            · rw [hB]; unfold Collinear; ring
          have hColABU : Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ u) := (collinear_symm_123 hCol).2.2.2.1
          have hU1 := collinear_trans_of_ne (fun h => hNeAB (toZ_injective h)) hColABU hA1
          have hU2 := collinear_trans_of_ne (fun h => hNeAB (toZ_injective h)) hColABU hA2
          have hColU : Collinear (Process.toZ (f (spineSlot jA.castSucc))) (Process.toZ u) (Process.toZ (f (spineSlot jA.succ))) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hua (toZ_injective h)) (collinear_symm_123 hU1).1 (collinear_symm_123 hU2).1)).1
          have huNotS1 : u ≠ f (spineSlot jA.castSucc) := fun hEq => by
            have hFr : spineSlot jA.castSucc ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have hjGt : 0 < jA.1 := (by omega); have hjLt : jA.1 < r.pathLen := jA.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩
            exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_old jA.castSucc _).mp ((Finset.mem_filter.mp hf).2.1 _ hFr)) (hEq ▸ hu)
          have huNotS2 : u ≠ f (spineSlot jA.succ) := fun hEq => by
            by_cases hFr : spineSlot jA.succ ∈ conFreeSlots r ∅
            · exact Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st P_old jA.succ _).mp ((Finset.mem_filter.mp hf).2.1 _ hFr)) (hEq ▸ hu)
            · cases r with
              | tier0 v z T =>
                have hjL : jA.1 + 1 = M := by simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, Fin.val_succ] at hFr; have := jA.2; omega
                have hSL : spineSlot jA.succ = spineSlot (Fin.last M) := Fin.ext (by simp [spineSlot, hjL])
                rw [hSL, hG.2.1.2.2] at hEq; exact hBdyLive.2 (hEq ▸ hu)
              | tier1 L₁ z T =>
                have hjL : jA.1 + 1 = M - 1 := by simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, Fin.val_succ] at hFr; have := jA.2; omega
                have hSL : spineSlot jA.succ = spineSlot (Fin.last (M - 1)) := Fin.ext (by simp [spineSlot, hjL])
                rw [hSL, hG.2.1.2.2.1] at hEq; exact hBdyLive.2 (hEq ▸ hu)
              | tier2 _ _ _ => simp [conFreeSlots, ConResIdx.isPinnedSlot, spineSlot] at hFr
          exact ⟨u, hu, huNotS1, huNotS2, hColU⟩)
        refine le_trans hSame ?_
        have hC : 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk ≤ C_p1 := by
          dsimp only [C_p1]
          have h1 : 0 ≤ 192 * C_prev * C_gbAll * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCgb0) hCwM0
          have h2 : 0 ≤ 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0) hCwM0))) hCwM0
          have hEq : 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk =
              192 * C_prev * C_gbAll * C_w ^ p.Mstk + 192 * C_prev * (64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk := by ring
          rw [hEq]; linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hInvRB20) hFl0) hWP0
    · -- CASE 3 (GAP CASE): ALWAYS fix `w₁ = f (midSlot j₁)` in the walk so `¬ IsConBaseBadPart0` guarantees `hw1NotBdy`!
      by_cases hJ1IsA : aIdx = midSlot j₁
      · -- Subcase 3a (`aIdx = midSlot j₁`): `prefixSplit` at `s := j₁.1 + 1`!
        have hj1Lt : j₁.1 < p.Maux := by have := congrArg Fin.val hJ1IsA; dsimp [midSlot, jA] at this hRight ⊢; omega
        have hjBGt : r.pathLen - ((bIdx.1 - 1) / 2 + 1) < p.Maux := by dsimp [jB] at hLeft; omega
        set s := j₁.1 + 1
        have hsR : p.Maux + 1 ≤ r.pathLen - s := by dsimp [s]; omega
        have hbInR : 2 * s < bIdx.1 := by dsimp [s]; omega
        let iR : Fin (2 * (r.pathLen - s) + 1) := if conResIsTier2 r then
          ⟨2 * r.pathLen - bIdx.1, by have := bIdx.2; omega⟩
        else ⟨bIdx.1 - 2 * s, by have := bIdx.2; omega⟩
        let P_R : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → Prop := fun g h =>
          let w₁ := g (midSlot (Fin.last j₁.1))
          (match r with | .tier0 _ z _ => w₁ ≠ z | .tier1 _ z _ => w₁ ≠ z | .tier2 _ L₂ _ => w₁ ∉ bdyLinePts L₂) ∧
          h iR ≠ w₁ ∧ h iR ∈ geometricBlocked st.placed w₁ ∧ ∀ j' : Fin (r.pathLen - s + 1), h (spineSlot j') ≠ w₁
        have hCR0_3a : 0 ≤ 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) :=
          mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg hCgbT0 hCwM0))) hInvRB20
        have hBd := card_conBase_prefixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          (C_L := C_w ^ s) (C_R := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)))
          (pow_nonneg hCw0 _) hCR0_3a hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive s (by dsimp [s]; omega) (by omega)
          (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ ∃ u ∈ st.placed, u ≠ f i₂ ∧ u ≠ f (midSlot j₁) ∧
            Collinear (Process.toZ u) (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)))
          (fun _ => True) P_R
          (fun f hf => by
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hInj := hG.1
            have hNB0 := (Finset.mem_filter.mp hf).2.2.1
            rcases hFColAB f hf with ⟨u, hu, _, _, hCol⟩
            have hMidEq : (⟨(midSlot (Fin.last j₁.1)).1, by dsimp [midSlot, s]; omega⟩ : Fin (2 * r.pathLen + 1)) = midSlot j₁ := Fin.ext (by simp [midSlot])
            refine ⟨trivial, ?_, ?_, ?_, ?_⟩
            · cases r with
              | tier0 v z T =>
                dsimp only; rw [hMidEq]; intro hEq; have := congrArg Fin.val (hInj (hEq.trans hG.2.1.2.2.symm)); dsimp [midSlot, spineSlot] at this; omega
              | tier1 L₁ z T =>
                dsimp only; rw [hMidEq]; intro hEq; have := congrArg Fin.val (hInj (hEq.trans hG.2.1.2.2.1.symm)); dsimp [midSlot, spineSlot] at this; omega
              | tier2 L₁ L₂ T =>
                dsimp only; rw [hMidEq]; intro hL2; exact hNB0 ⟨j₁, hj1, Or.inr hL2⟩
            · cases r
              all_goals
                dsimp only [iR, conResIsTier2]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hMidEq]; intro hEq
                have hV := congrArg Fin.val (hInj hEq); have hb2 := bIdx.2
                dsimp only [midSlot, ConResIdx.pathLen, Fin.val_mk] at hV hb2 hbInR ⊢; omega
            · cases r with
              | tier0 v z T =>
                dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMidEq]
                have hB : (⟨2 * s + (bIdx.1 - 2 * s), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega⟩ : Fin (2 * M + 1)) = bIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hbInR; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, by rw [hB]; exact (hJ1IsA ▸ hCol)⟩⟩
              | tier1 L₁ z T =>
                dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMidEq]
                have hB : (⟨2 * s + (bIdx.1 - 2 * s), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega⟩ : Fin (2 * (M - 1) + 1)) = bIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hbInR; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, by rw [hB]; exact (hJ1IsA ▸ hCol)⟩⟩
              | tier2 L₁ L₂ T =>
                dsimp only [iR, conResIsTier2, ConResIdx.pathLen]; simp only [↓reduceIte]; rw [hMidEq]
                have hB : (⟨2 * (M - 2) - (2 * (M - 2) - bIdx.1), by have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 ⊢; omega⟩ : Fin (2 * (M - 2) + 1)) = bIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, by rw [hB]; exact (hJ1IsA ▸ hCol)⟩⟩
            · intro j'; cases r
              all_goals
                dsimp only [conResIsTier2]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hMidEq]; intro hEq
                have hV := congrArg Fin.val (hInj hEq); have hj'2 := j'.2
                dsimp only [spineSlot, midSlot, ConResIdx.pathLen, Fin.val_mk] at hV hj'2 ⊢; omega)
          (fun x₀ hx0 => by
            have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
              s x₀ hx0 (Finset.univ.filter fun j : Fin s => (⟨j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old) ∅
              (fun i => r.template.region ⟨i.1, by have := i.2; omega⟩)
              (fun i hi hNP => hLive ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hi2 hsR ⊢ <;> omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
              (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
            simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW)
          (fun x₀ _ g hg => by
            set x_L := g (spineSlot (Fin.last s))
            set w₁ := g (midSlot (Fin.last j₁.1))
            have hxLNP : x_L ∉ st.placed := Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last s) _).mp
              ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)))
            have hw1NP : w₁ ∉ st.placed := by
              have hA := (Finset.mem_filter.mp hg).2.1 (midSlot (Fin.last j₁.1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
              unfold IsSlotActiveAt at hA
              rw [if_neg (fun ⟨j, hj, hEq⟩ => hj1NotO (by
                have hjE : j.1 = j₁.1 := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
                exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext hjE.symm)) (Finset.mem_filter.mp hj).2))] at hA
              exact Finset.disjoint_left.mp hDisj hA
            have hw1NeXL : w₁ ≠ x_L := fun h => by
              have := congrArg Fin.val ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1 h); dsimp [midSlot, spineSlot, s] at this; omega
            set rR := conResRightSub r s (by omega) P_old x_L
            set P_Rold : Finset (Fin rR.pathLen) := Finset.univ.filter fun j => rR.template.midPlaced j = true
            by_cases hOk : (match r with | .tier0 _ z _ => w₁ ≠ z | .tier1 _ z _ => w₁ ≠ z | .tier2 _ L₂ _ => w₁ ∉ bdyLinePts L₂)
            · have hMRBounds : p.Maux + 1 ≤ conResRightSubTier r s ∧
                  conResRightSubTier r s < p.Mstk := by
                cases r <;> dsimp [conResRightSubTier, ConResIdx.pathLen] at hsR hmLe hMHi' ⊢ <;> omega
              let iR' : Fin (2 * rR.pathLen + 1) := ⟨iR.1, by have hiR2 := iR.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hiR2 ⊢ <;> omega⟩
              have hiRFree : iR' ∈ conFreeSlots rR ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by cases r with
                  | tier0 v z T =>
                    have hbL : bIdx.1 ≠ 2 * M := fun h => (Finset.mem_filter.mp hbFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hbInR; omega
                  | tier1 L₁ z T =>
                    have hbL : bIdx.1 ≠ 2 * (M - 1) := fun h => (Finset.mem_filter.mp hbFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hbInR; omega
                  | tier2 L₁ L₂ T =>
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, ↓reduceIte, Fin.val_mk]; have hb2 := bIdx.2; dsimp only [ConResIdx.pathLen] at hb2 hbInR ⊢; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩
              have hiROpen : ¬ (∃ j ∈ P_Rold, iR' = midSlot j) := by
                rintro ⟨j, hj, hEq⟩; have hj' := (Finset.mem_filter.mp hj).2
                cases r with
                | tier0 v z T =>
                  have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hbInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hbOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
                | tier1 L₁ z T =>
                  have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hbInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hbOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
                | tier2 L₁ L₂ T =>
                  have hj2 := j.2; have hb2 := bIdx.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hb2 hsR hbInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hbOpen ⟨⟨s + ((M - 2 - s) - 1 - j.1), by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, ↓reduceIte, midSlot, ConResIdx.pathLen, Fin.val_mk] at hV ⊢; omega)⟩
              have hBdyR : match rR with
                  | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
                  | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
                  | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
                cases r with | tier0 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩ | tier1 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩ | tier2 _ _ _ => exact ⟨hBdyLive.2, hxLNP⟩
              have hLiveR : ∀ i ∈ conFreeSlots rR ∅, ¬ (∃ j ∈ P_Rold, i = midSlot j) →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (rR.template.region i)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rR.template.region i)) := fun i hi hNP => by
                cases r with
                | tier0 v z T =>
                  refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
                | tier1 L₁ z T =>
                  refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
                | tier2 L₁ L₂ T =>
                  refine hLive ⟨2 * (M - 2) - i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot],
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨(M - 2) - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; have hi2 := i.2; have hj2 := j.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen, midSlot, Fin.val_mk] at hV hi2 hj2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩)
              have hw1NB : match rR with
                  | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
                  | .tier1 L₁ z _ => (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
                  | .tier2 L₁ L₂ _ => (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂)) := by
                cases r with
                | tier0 _ _ _ => exact ⟨hw1NeXL, hOk⟩
                | tier1 _ _ _ => exact ⟨hw1NeXL, hOk⟩
                | tier2 _ _ _ => exact ⟨fun _ _ h => hOk h.2, hw1NeXL⟩
              have hPinR := card_conBase_geomBlocked_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
                hMRBounds.1 hMRBounds.2.le hCstk1 hCcon hkN hInv hDisj hHS hStk1 hPreExt hNotHaz
                (hConAux _ (by dsimp only [p] at hMRBounds; omega) (by dsimp only [p] at hMRBounds; omega)) hQSlLo hMomMicro hMomBdy hLogRB2 rR (by cases r; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hBdyLive.2, hxLNP⟩) P_Rold iR' hiRFree hiROpen hLiveR w₁ hw1NP (by cases r; exact ⟨hw1NeXL, hOk⟩; exact ⟨hw1NeXL, hOk⟩; exact ⟨fun _ _ h => hOk h.2, hw1NeXL⟩)
              have hSubR : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                    (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
                    P_R g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)) ⊆
                  ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                    (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
                    h iR' ≠ w₁ ∧ h iR' ∈ geometricBlocked st.placed w₁ ∧ ∀ j' : Fin (rR.pathLen + 1), h (spineSlot j') ≠ w₁) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨hG, hA, _, hNe, hGB, hSp⟩
                refine Finset.mem_filter.mpr ⟨hG, hA, hNe, hGB, fun j' => ?_⟩
                cases r <;> exact hSp ⟨j'.1, by have hj'2 := j'.2; dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj'2 ⊢; omega⟩
              have hCM := hCprevMono _ hMRBounds.2.le
              have hCwM : C_w ^ conResRightSubTier r s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMRBounds.2.le
              have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
              have hWPR0 : 0 ≤ ∏ i ∈ conFreeSlots rR ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR.pathLen P_Rold rR.template.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubR)) (le_trans hPinR ?_)
              have hCL : 16384 * (((2 : ℝ) ^ (D * (2 * conResRightSubTier r s + 1)) * C_con *
                  (600 * (24 : ℝ) ^ conResRightSubTier r s + 1)) * (C_bdy + 1) +
                  C_gbT * C_w ^ conResRightSubTier r s) ≤ 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) := by
                have h1 := mul_le_mul_of_nonneg_right hCM (add_nonneg hCbdy0 zero_le_one)
                have h2 := mul_le_mul_of_nonneg_left hCwM hCgbT0; linarith only [h1, h2]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hInvRB20) hFlR0) hWPR0
            · refine card_cast_le_of_forall_notMem (fun h hh =>
                  hOk (Finset.mem_filter.mp hh).2.2.1) ?_
              have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
              exact mul_nonneg (mul_nonneg hCR0_3a hFlR0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        refine le_trans hBd ?_
        have hCwS : C_w ^ s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp [s]; omega)
        have hC : 192 * C_w ^ s * (16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) ≤ C_p1 * (1 / (RB2 : ℝ)) := by
          have hTLe : C_gbT ≤ C_gbAll + 64 * (K_ref : ℝ) * C_stk1 := by dsimp only [C_gbT, C_gbAll]; linarith only [hK0]
          have hBrA0 : 0 ≤ C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk :=
            add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg hCgbT0 hCwM0)
          have hA := mul_le_mul hCwS (add_le_add (le_refl (C_prev * (C_bdy + 1))) (mul_le_mul_of_nonneg_right hTLe hCwM0)) hBrA0 hCwM0
          have h0 : 0 ≤ 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (add_nonneg hCgb0 hK0)) hCwM0
          have hAlg : ∀ (a b c d e r' : ℝ), 0 ≤ d → 0 ≤ r' → a * b ≤ e * c →
              192 * a * (16384 * b * r') ≤ (3145728 * c * e + d) * r' := fun a b c d e r' hd hr h => by
            have h1 : 3145728 * (a * b) ≤ 3145728 * (e * c) + d := by linarith only [h, hd]
            have hEqL : 192 * a * (16384 * b * r') = (3145728 * (a * b)) * r' := by ring
            have hEqR : (3145728 * c * e + d) * r' = (3145728 * (e * c) + d) * r' := by ring
            rw [hEqL, hEqR]; exact mul_le_mul_of_nonneg_right h1 hr
          dsimp only [C_p1]; exact hAlg _ _ _ _ _ _ h0 hInvRB20 hA
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hFl0) hWP0
      · -- Subcase 3b (`bIdx = midSlot j₁`): `suffixSplit` at `s := j₁.1`!
        have hJ1IsB : bIdx = midSlot j₁ := by
          dsimp [aIdx, bIdx] at hJ1IsA ⊢; rcases le_total (midSlot j₁) i₂ with h | h
          · exact (hJ1IsA (min_eq_left h)).elim
          · exact max_eq_left h
        have hjALt : aIdx.1 / 2 < p.Maux := by dsimp [jA] at hRight; omega
        set s := j₁.1
        have hj1Ge : p.Maux + 1 ≤ s := by have := congrArg Fin.val hJ1IsB; dsimp [midSlot, jB, s] at this hLeft ⊢; omega
        have haInL : aIdx.1 < 2 * s := by dsimp [s]; omega
        let wIdx : Fin (2 * (r.pathLen - s) + 1) := ⟨2 * r.pathLen - (midSlot j₁).1, by dsimp [midSlot, s]; have := j₁.2; omega⟩
        let iL : Fin (2 * s + 1) := ⟨aIdx.1, by omega⟩
        let P_L : (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) → Prop := fun g h =>
          let w₁ := g wIdx
          (match r with | .tier0 v _ _ => w₁ ≠ v | .tier1 L₁ _ _ => w₁ ∉ bdyLinePts L₁ | .tier2 L₁ _ _ => w₁ ∉ bdyLinePts L₁) ∧
          h iL ≠ w₁ ∧ h iL ∈ geometricBlocked st.placed w₁ ∧ ∀ j' : Fin (s + 1), h (spineSlot j') ≠ w₁
        have hCL0_3b : 0 ≤ 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) :=
          mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg hCgbT0 hCwM0))) hInvRB20
        have hBd := card_conBase_suffixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          (C_L := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) (C_R := C_w ^ (r.pathLen - s))
          hCL0_3b (pow_nonneg hCw0 _) hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive s (by omega) (by dsimp [s]; have := j₁.2; omega)
          (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ ∃ u ∈ st.placed, u ≠ f i₂ ∧ u ≠ f (midSlot j₁) ∧
            Collinear (Process.toZ u) (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)))
          (fun _ => True) P_L
          (fun f hf => by
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hInj := hG.1
            have hNB0 := (Finset.mem_filter.mp hf).2.2.1
            rcases hFColAB f hf with ⟨u, hu, _, _, hCol⟩
            have hWEq : (⟨2 * r.pathLen - wIdx.1, by have := wIdx.2; omega⟩ : Fin (2 * r.pathLen + 1)) = midSlot j₁ :=
              Fin.ext (by dsimp [wIdx, midSlot]; have := j₁.2; omega)
            refine ⟨trivial, ?_, ?_, ?_, ?_⟩
            · cases r with
              | tier0 v z T => dsimp only; rw [hWEq]; intro hEq; have := congrArg Fin.val (hInj (hEq.trans hG.2.1.2.1.symm)); dsimp [midSlot, spineSlot] at this; omega
              | tier1 L₁ z T => dsimp only; rw [hWEq]; intro hL1; exact hNB0 ⟨j₁, hj1, hL1⟩
              | tier2 L₁ L₂ T => dsimp only; rw [hWEq]; intro hL1; exact hNB0 ⟨j₁, hj1, Or.inl hL1⟩
            · dsimp only [iL]; rw [hWEq]; intro hEq; have := congrArg Fin.val (hInj hEq); dsimp only [midSlot, Fin.val_mk] at this; omega
            · dsimp only [iL]; rw [hWEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, (collinear_symm_123 (hJ1IsB ▸ hCol)).2.1⟩⟩
            · intro j'; dsimp only; rw [hWEq]; intro hEq; have := congrArg Fin.val (hInj hEq); dsimp only [spineSlot, midSlot, Fin.val_mk] at this; omega)
          (fun b₀ hb0 => by
            have hsLt : s < r.pathLen := j₁.2
            have hSlotNP : ∀ (k_i : ℕ) (hk0 : k_i ≠ 0) (hk2 : k_i < 2 * (r.pathLen - s) + 1)
                (hLt : 2 * r.pathLen - k_i < 2 * r.pathLen + 1), ¬ r.isPinnedSlot ⟨2 * r.pathLen - k_i, hLt⟩ := by
              intro k_i hk0 hk2 hLt
              cases r <;> simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk, not_or, not_false_eq_true] at hk2 hj1Ge hsLt ⊢ <;> omega
            have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
              (r.pathLen - s) b₀ hb0 (Finset.univ.filter fun j : Fin (r.pathLen - s) => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old) ∅
              (fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩)
              (fun i hi hNP => hLive ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hSlotNP i.1 (Finset.mem_filter.mp hi).2.1 i.2 (by have := i.2; omega),
                fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨r.pathLen - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hj2 := j.2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩))
              (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
            simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW)
          (fun b₀ _ g hg => by
            set x_R := g (spineSlot (Fin.last (r.pathLen - s)))
            set w₁ := g wIdx
            have hxRNP : x_R ∉ st.placed := Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last (r.pathLen - s)) _).mp
              ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last (r.pathLen - s))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot]; dsimp [s]; have := j₁.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)))
            have hw1NP : w₁ ∉ st.placed := by
              have hA := (Finset.mem_filter.mp hg).2.1 wIdx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [wIdx, midSlot]; have := j₁.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              unfold IsSlotActiveAt at hA
              rw [if_neg (fun ⟨j, hj, hEq⟩ => hj1NotO (by
                have hjE : r.pathLen - 1 - j.1 = j₁.1 := by have := congrArg Fin.val hEq; dsimp [wIdx, midSlot] at this; have := j₁.2; have := j.2; omega
                exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext hjE.symm)) (Finset.mem_filter.mp hj).2))] at hA
              exact Finset.disjoint_left.mp hDisj hA
            have hw1NeXR : w₁ ≠ x_R := fun h => by
              dsimp only [w₁, x_R] at h; have hV := congrArg Fin.val ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1 h); dsimp only [wIdx, midSlot, spineSlot, Fin.val_mk, Fin.val_last] at hV; dsimp only [s] at hV; have := j₁.2; omega
            set rL := conResLeftSub r s (by dsimp [s]; omega) P_old x_R
            set P_Lold : Finset (Fin rL.pathLen) := Finset.univ.filter fun j => rL.template.midPlaced j = true
            by_cases hOk : (match r with | .tier0 v _ _ => w₁ ≠ v | .tier1 L₁ _ _ => w₁ ∉ bdyLinePts L₁ | .tier2 L₁ _ _ => w₁ ∉ bdyLinePts L₁)
            · have hMLBounds : p.Maux + 1 ≤ conResLeftSubTier r s ∧
                  conResLeftSubTier r s < p.Mstk := by
                have hj1_2 := j₁.2
                cases r <;> dsimp [conResLeftSubTier, ConResIdx.pathLen, s] at hj1_2 hj1Ge hmLe hMHi' ⊢ <;> omega
              let iL' : Fin (2 * rL.pathLen + 1) := ⟨aIdx.1, by cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] <;> omega⟩
              have hiLFree : iL' ∈ conFreeSlots rL ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by cases r with
                  | tier0 v z T =>
                    have ha0 : aIdx.1 ≠ 0 := fun h => (Finset.mem_filter.mp haFree).2.1 (by simp [ConResIdx.isPinnedSlot, h])
                    simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk, not_or]; omega
                  | tier1 L₁ z T => simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk]; omega
                  | tier2 L₁ L₂ T => simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk]; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩
              have hiLOpen : ¬ (∃ j ∈ P_Lold, iL' = midSlot j) := by
                rintro ⟨j, hj, hEq⟩; have hj' := (Finset.mem_filter.mp hj).2
                cases r <;> (have hj2 := j.2; have hj1_2 := j₁.2; simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, ConResIdx.template, decide_eq_true_eq, s] at hj2 hj1_2 hj'; exact haOpen ⟨⟨j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj', Fin.ext (by have := congrArg Fin.val hEq; dsimp [iL', midSlot] at this ⊢; omega)⟩)
              have hBdyL : match rL with
                  | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
                  | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
                  | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
                cases r <;> exact ⟨hBdyLive.1, hxRNP⟩
              have hLiveL : ∀ i ∈ conFreeSlots rL ∅, ¬ (∃ j ∈ P_Lold, i = midSlot j) →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (rL.template.region i)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rL.template.region i)) := fun i hi hNP => by
                have hsLt : s < r.pathLen := by dsimp [s]; have := j₁.2; omega
                cases r <;> (
                  have hi2 : i.1 < 2 * s + 1 := (by simpa [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] using i.2);
                  simp only [ConResIdx.pathLen] at hsLt;
                  refine hLive ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub, conResLeftSubTier] at this ⊢ <;> omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
              have hw1NB : match rL with
                  | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
                  | .tier1 L₁ z _ => (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
                  | .tier2 L₁ L₂ _ => (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂)) := by
                cases r with
                | tier0 _ _ _ => exact ⟨hOk, hw1NeXR⟩
                | tier1 _ _ _ => exact ⟨fun _ _ h => hOk h.2, hw1NeXR⟩
                | tier2 _ _ _ => exact ⟨fun _ _ h => hOk h.2, hw1NeXR⟩
              have hPinL := card_conBase_geomBlocked_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
                hMLBounds.1 hMLBounds.2.le hCstk1 hCcon hkN hInv hDisj hHS hStk1 hPreExt hNotHaz
                (hConAux _ (by dsimp only [p] at hMLBounds; omega) (by dsimp only [p] at hMLBounds; omega)) hQSlLo hMomMicro hMomBdy hLogRB2 rL (by cases r <;> exact ⟨hBdyLive.1, hxRNP⟩) P_Lold iL' hiLFree hiLOpen hLiveL w₁ hw1NP (by cases r; exact ⟨hOk, hw1NeXR⟩; exact ⟨fun _ _ h => hOk h.2, hw1NeXR⟩; exact ⟨fun _ _ h => hOk h.2, hw1NeXR⟩)
              have hSubL : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
                    (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧
                    P_L g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)) ⊆
                  ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
                    (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧
                    h iL' ≠ w₁ ∧ h iL' ∈ geometricBlocked st.placed w₁ ∧ ∀ j' : Fin (rL.pathLen + 1), h (spineSlot j') ≠ w₁) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨hG, hA, _, hNe, hGB, hSp⟩
                refine Finset.mem_filter.mpr ⟨hG, hA, hNe, hGB, fun j' => ?_⟩
                cases r <;> exact hSp ⟨j'.1, by have hj'2 := j'.2; dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hj'2 ⊢; omega⟩
              have hCM := hCprevMono _ hMLBounds.2.le
              have hCwM : C_w ^ conResLeftSubTier r s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMLBounds.2.le
              have hFlL0 : 0 ≤ conResGeoFloor rL := by cases r <;> unfold rL conResLeftSub conResGeoFloor <;> positivity
              have hWPL0 : 0 ≤ ∏ i ∈ conFreeSlots rL ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL.pathLen P_Lold rL.template.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubL)) (le_trans hPinL ?_)
              have hCL : 16384 * (((2 : ℝ) ^ (D * (2 * conResLeftSubTier r s + 1)) * C_con *
                  (600 * (24 : ℝ) ^ conResLeftSubTier r s + 1)) * (C_bdy + 1) +
                  C_gbT * C_w ^ conResLeftSubTier r s) ≤ 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) := by
                have h1 := mul_le_mul_of_nonneg_right hCM (add_nonneg hCbdy0 zero_le_one)
                have h2 := mul_le_mul_of_nonneg_left hCwM hCgbT0; linarith only [h1, h2]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hInvRB20) hFlL0) hWPL0
            · refine card_cast_le_of_forall_notMem (fun h hh =>
                  hOk (Finset.mem_filter.mp hh).2.2.1) ?_
              have hFlL0 : 0 ≤ conResGeoFloor rL := by cases r <;> unfold rL conResLeftSub conResGeoFloor <;> positivity
              exact mul_nonneg (mul_nonneg hCL0_3b hFlL0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        refine le_trans hBd ?_
        have hCwS : C_w ^ (r.pathLen - s) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by omega)
        have hC : 192 * (16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * C_w ^ (r.pathLen - s) ≤ C_p1 * (1 / (RB2 : ℝ)) := by
          have hTLe : C_gbT ≤ C_gbAll + 64 * (K_ref : ℝ) * C_stk1 := by dsimp only [C_gbT, C_gbAll]; linarith only [hK0]
          have hBrB0 : 0 ≤ C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk :=
            add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0) hCwM0)
          have hA := mul_le_mul (add_le_add (le_refl (C_prev * (C_bdy + 1))) (mul_le_mul_of_nonneg_right hTLe hCwM0)) hCwS (pow_nonneg hCw0 _) hBrB0
          have h0 : 0 ≤ 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (add_nonneg hCgb0 hK0)) hCwM0
          have hAlg : ∀ (a b c d e r' : ℝ), 0 ≤ d → 0 ≤ r' → b * a ≤ c * e →
              192 * (16384 * b * r') * a ≤ (3145728 * c * e + d) * r' := fun a b c d e r' hd hr h => by
            have h1 : 3145728 * (b * a) ≤ 3145728 * (c * e) + d := by linarith only [h, hd]
            have hEqL : 192 * (16384 * b * r') * a = (3145728 * (b * a)) * r' := by ring
            have hEqR : (3145728 * c * e + d) * r' = (3145728 * (c * e) + d) * r' := by ring
            rw [hEqL, hEqR]; exact mul_le_mul_of_nonneg_right h1 hr
          dsimp only [C_p1]; exact hAlg _ _ _ _ _ _ h0 hInvRB20 hA
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hFl0) hWP0


set_option maxHeartbeats 2400000 in
/-- Helper for `card_conBase_bad_le` Part 2: single sorted triple `aIdx < bIdx < cIdx` of open slots,
    with at least two in `P_new.image midSlot` (hence both odd and avoiding `bdyLinePts L₁ / L₂` under `¬ IsConBaseBadPart0`). -/
private theorem card_conBase_bad_part2_triple_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (aIdx bIdx cIdx : Fin (2 * r.pathLen + 1))
    (hab : aIdx.1 < bIdx.1) (hbc : bIdx.1 < cIdx.1)
    (haFree : aIdx ∈ conFreeSlots r ∅) (hbFree : bIdx ∈ conFreeSlots r ∅) (hcFree : cIdx ∈ conFreeSlots r ∅)
    (haOpen : ¬ (∃ j ∈ P_old, aIdx = midSlot j)) (hbOpen : ¬ (∃ j ∈ P_old, bIdx = midSlot j)) (hcOpen : ¬ (∃ j ∈ P_old, cIdx = midSlot j))
    (hTwoMid : (aIdx ∈ P_new.image (midSlot (m := r.pathLen)) ∧ bIdx ∈ P_new.image (midSlot (m := r.pathLen))) ∨
               (aIdx ∈ P_new.image (midSlot (m := r.pathLen)) ∧ cIdx ∈ P_new.image (midSlot (m := r.pathLen))) ∨
               (bIdx ∈ P_new.image (midSlot (m := r.pathLen)) ∧ cIdx ∈ P_new.image (midSlot (m := r.pathLen)))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_p2 : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        ¬ IsConBaseBadPart0 r P_new f ∧
        Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f cIdx))).card : ℝ) ≤
      C_p2 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev C_p2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hmGe : 3 * p.Maux + 4 ≤ r.pathLen := hrLen
  have hmLe : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMHi' : M ≤ p.Mstk := hMHi
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans zero_le_one hCwGe1
  have hCwM0 : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0 _
  have hInvRB20 : 0 ≤ 1 / (RB2 : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hCprev0 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hBr0 : 0 ≤ C_prev * 3 + 3 * C_w ^ p.Mstk := add_nonneg (mul_nonneg hCprev0 (by norm_num)) (mul_nonneg (by norm_num) hCwM0)
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hCprevMono : ∀ M' : ℕ, M' ≤ p.Mstk → (2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1) ≤ C_prev := fun M' hLe =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hLe])
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
      (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
  have hMidOdd : ∀ x ∈ P_new.image (midSlot (m := r.pathLen)), x.1 % 2 = 1 := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; simp [midSlot]
  set F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
    ¬ IsConBaseBadPart0 r P_new f ∧ Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f cIdx))
  let jC : Fin r.pathLen := ⟨(cIdx.1 - 1) / 2, by have := cIdx.2; omega⟩
  let jA : Fin r.pathLen := ⟨aIdx.1 / 2, by have := cIdx.2; omega⟩
  by_cases hLeft : p.Maux ≤ r.pathLen - (jC.1 + 1)
  · -- CASE 1 (`p.Maux ≤ r.pathLen - (jC.1 + 1)`):
    by_cases hStrict : bIdx.1 < 2 * jC.1 + 1
    · have hPinFirst : cIdx = midSlot jC ∨ cIdx = spineSlot jC.succ := by
        by_cases hOdd : cIdx.1 % 2 = 1; exact Or.inl (Fin.ext (by dsimp [midSlot, jC]; omega))
        exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, jC]; omega))
      let pinF : Bool := decide (cIdx = midSlot jC)
      let edgeP : (Fin (2 * jC.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let u₁ := g ⟨aIdx.1, by omega⟩; let u₂ := g ⟨bIdx.1, hStrict⟩
        if pinF then pr.1 ∈ primLinePts u₁ u₂ else pr.2 ∈ primLinePts u₁ u₂
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨i.1, by have := i.2; have := jC.2; omega⟩) (f (midSlot jC), f (spineSlot jC.succ)) := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hG, hA, _, hCol⟩
        refine Finset.mem_filter.mpr ⟨hG, hA, ?_⟩
        dsimp only [edgeP, pinF]
        rcases hPinFirst with hEq | hEq
        · rw [if_pos (decide_eq_true hEq)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hCol⟩
        · have hNeM : cIdx ≠ midSlot jC := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
          rw [if_neg (by simp [hNeM])]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hCol⟩
      have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jC hLeft hLive edgeP
        (fun x₀ _ g hgG _ => by
          have hu12 : g ⟨aIdx.1, by omega⟩ ≠ g ⟨bIdx.1, hStrict⟩ := fun h => by
            have hV := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h)
            dsimp only at hV; exact Nat.ne_of_lt hab hV
          have hPlIff : (∃ j ∈ P_old, midSlot jC = midSlot j) ↔ jC ∈ P_old := ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jC, h, rfl⟩⟩
          have hPinNotPl : pinF = true → decide (jC ∈ P_old) = false := fun hT => decide_eq_false fun hIn => hcOpen ⟨jC, hIn, of_decide_eq_true hT⟩
          have hL1 : decide (jC ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jC))) ∧
              k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jC))) := fun hF =>
            hLive (midSlot jC) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
          have hL2 := hLive (spineSlot jC.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjLt : jC.1 + 1 < r.pathLen := (by omega); cases r <;> simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
            hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last jC.1))) (g ⟨aIdx.1, by omega⟩) (g ⟨bIdx.1, hStrict⟩) hu12
            pinF (decide (jC ∈ P_old)) hPinNotPl (r.template.region (midSlot jC)) (r.template.region (spineSlot jC.succ)) hL1 hL2
          have hW1 : (if decide (jC ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jC)))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jC) := by unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jC.succ))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jC.succ) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hPin⟩
          unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
      have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_p2 := by dsimp [C_p2]; linarith [show 0 ≤ 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk by positivity]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
    · -- `bIdx = midSlot jC`, `cIdx = spineSlot jC.succ`, so `aIdx` is ODD ⇒ `aIdx.1 < 2 * jC.1`!
      have hbEqM : bIdx = midSlot jC := Fin.ext (by dsimp [midSlot, jC] at hStrict ⊢; omega)
      have hcEqS : cIdx = spineSlot jC.succ := Fin.ext (by simp only [spineSlot, Fin.val_succ, jC] at hStrict ⊢; have := cIdx.2; omega)
      have hcEv : cIdx.1 % 2 = 0 := by rw [hcEqS]; simp [spineSlot]
      have haOdd : aIdx.1 % 2 = 1 := by
        rcases hTwoMid with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hMidOdd _ h1
        · exact hMidOdd _ h1
        · exact absurd (hMidOdd _ h2) (by omega)
      have haLtSp : aIdx.1 < 2 * jC.1 := by have hbM := congrArg Fin.val hbEqM; dsimp [midSlot] at hbM; omega
      have hNotM : ¬ (∃ j ∈ P_old, midSlot jC = midSlot j) := fun h => hbOpen (hbEqM ▸ h)
      let edgeP : (Fin (2 * jC.1 + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
        let a := g (spineSlot (Fin.last jC.1)); let u := g ⟨aIdx.1, by omega⟩
        pr.1 ∈ primLinePts a u ∧ pr.2 ∈ primLinePts a u
      have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          edgeP (fun i => f ⟨i.1, by have := i.2; have := jC.2; omega⟩) (f (midSlot jC), f (spineSlot jC.succ)) := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hG, hA, _, hCol⟩
        rw [hbEqM, hcEqS] at hCol
        have hInj := (Finset.mem_filter.mp hG).2.1
        have hT := ((Finset.mem_filter.mp hG).2.2.2.2.2.1 jC).1
        have hMSNe : f (midSlot jC) ≠ f (spineSlot jC.succ) := fun h => by
          have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega
        have hCol1 : Collinear (Process.toZ (f (spineSlot jC.castSucc))) (Process.toZ (f aIdx)) (Process.toZ (f (midSlot jC))) :=
          (collinear_symm_123 (collinear_trans_of_ne (fun h => hMSNe (toZ_injective h)) (collinear_symm_123 hT).2.2.2.1 (collinear_symm_123 hCol).2.2.2.1)).2.2.2.1
        have hCol2 : Collinear (Process.toZ (f (spineSlot jC.castSucc))) (Process.toZ (f aIdx)) (Process.toZ (f (spineSlot jC.succ))) :=
          (collinear_symm_123 (collinear_trans_of_ne (fun h => hMSNe (toZ_injective h).symm) (collinear_symm_123 hT).2.2.1 (collinear_symm_123 hCol).2.2.1)).2.2.2.1
        have hSpEq : (⟨(spineSlot (Fin.last jC.1)).1, by have := jC.2; dsimp [spineSlot]; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jC.castSucc := Fin.ext (by simp [spineSlot])
        exact Finset.mem_filter.mpr ⟨hG, hA, by simpa [edgeP, hSpEq] using ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol2⟩⟩⟩
      have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jC hLeft hLive edgeP
        (fun x₀ _ g hgG _ => by
          have hau : g (spineSlot (Fin.last jC.1)) ≠ g ⟨aIdx.1, by omega⟩ := fun h => by
            have := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h); dsimp [spineSlot] at this; omega
          have hL1 := hLive (midSlot jC) (hbEqM ▸ hbFree) hNotM
          have hL2 := hLive (spineSlot jC.succ) (hcEqS ▸ hcFree) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_bothOnLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
            (g (spineSlot (Fin.last jC.1))) (g ⟨aIdx.1, by omega⟩) hau (r.template.region (midSlot jC)) (r.template.region (spineSlot jC.succ)) hL1 hL2
          have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jC))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jC) := by unfold slotWtAt; rw [if_neg hNotM]
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jC.succ))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jC.succ) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩
          unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
      have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_p2 := by dsimp [C_p2]; linarith [show 0 ≤ 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk by positivity]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
  · by_cases hRight : p.Maux ≤ jA.1
    · -- CASE 2 (`p.Maux ≤ jA.1`):
      set sR := r.pathLen - 1 - jA.1
      by_cases hStrict : 2 * jA.1 + 1 < bIdx.1
      · have hPinFirst : aIdx = midSlot jA ∨ aIdx = spineSlot jA.castSucc := by
          by_cases hOdd : aIdx.1 % 2 = 1; exact Or.inl (Fin.ext (by dsimp [midSlot, jA]; omega))
          exact Or.inr (Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jA]; omega))
        let pinF : Bool := decide (aIdx = midSlot jA)
        let bRev : Fin (2 * sR + 1) := ⟨2 * r.pathLen - bIdx.1, by have := bIdx.2; dsimp [sR]; omega⟩
        let cRev : Fin (2 * sR + 1) := ⟨2 * r.pathLen - cIdx.1, by have := cIdx.2; dsimp [sR]; omega⟩
        let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
          let u₁ := g bRev; let u₂ := g cRev
          if pinF then pr.1 ∈ primLinePts u₁ u₂ else pr.2 ∈ primLinePts u₁ u₂
        have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jA), f (spineSlot jA.castSucc)) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hG, hA, _, hCol⟩
          have hBR : (⟨2 * r.pathLen - bRev.1, by have := bRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = bIdx := Fin.ext (by dsimp [bRev]; have := bIdx.2; omega)
          have hCR : (⟨2 * r.pathLen - cRev.1, by have := cRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = cIdx := Fin.ext (by dsimp [cRev]; have := cIdx.2; omega)
          refine Finset.mem_filter.mpr ⟨hG, hA, ?_⟩
          dsimp only [edgeP, pinF]; rw [hBR, hCR]
          rcases hPinFirst with hEq | hEq
          · rw [if_pos (decide_eq_true hEq)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.2.2.1⟩
          · have hNeM : aIdx ≠ midSlot jA := fun h => by have := congrArg Fin.val (hEq.symm.trans h); dsimp [spineSlot, midSlot] at this; omega
            rw [if_neg (by simp [hNeM])]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hEq] using (collinear_symm_123 hCol).2.2.2.1⟩
        have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
          hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jA hRight hLive edgeP
          (fun b₀ _ g hgG _ => by
            have hu12 : g bRev ≠ g cRev := fun h => by
              have := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h); dsimp [bRev, cRev] at this; have := cIdx.2; omega
            have hPlIff : (∃ j ∈ P_old, midSlot jA = midSlot j) ↔ jA ∈ P_old := ⟨fun ⟨j, hj, hEq⟩ => hMidInj hEq ▸ hj, fun h => ⟨jA, h, rfl⟩⟩
            have hPinNotPl : pinF = true → decide (jA ∈ P_old) = false := fun hT => decide_eq_false fun hIn => haOpen ⟨jA, hIn, of_decide_eq_true hT⟩
            have hL1 : decide (jA ∈ P_old) = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jA))) ∧
                k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jA))) := fun hF =>
              hLive (midSlot jA) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun h => by rw [hPlIff] at h; exact absurd (decide_eq_true h) (by rw [hF]; decide))
            have hL2 := hLive (spineSlot jA.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjGt : 0 < jA.1 := (by omega); have hjLt : jA.1 < r.pathLen := jA.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
              (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
            have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
              hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last sR))) (g bRev) (g cRev) hu12
              pinF (decide (jA ∈ P_old)) hPinNotPl (r.template.region (midSlot jA)) (r.template.region (spineSlot jA.castSucc)) hL1 hL2
            have hW1 : (if decide (jA ∈ P_old) then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jA)))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jA) := by unfold slotWtAt; simp only [hPlIff, decide_eq_true_eq]
            have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jA.castSucc) := by
              unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
            dsimp only at hT; rw [hW1, hW2] at hT
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
            rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hPin⟩
            unfold IsSlotActiveAt at hAct; simp only [hPlIff] at hAct
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, by simpa [decide_eq_true_eq] using hAct, hR1, hR2, hPin⟩)
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
        have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_p2 := by dsimp [C_p2]; linarith [show 0 ≤ 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
      · -- `aIdx = spineSlot jA.castSucc`, `bIdx = midSlot jA`, so `cIdx` is ODD ⇒ `2 * jA.1 + 2 < cIdx.1`!
        have haEqS : aIdx = spineSlot jA.castSucc := Fin.ext (by simp only [spineSlot, Fin.val_succ, Fin.val_castSucc, jA] at hStrict ⊢; omega)
        have hbEqM : bIdx = midSlot jA := Fin.ext (by dsimp [midSlot, jA] at hStrict ⊢; omega)
        have haEv : aIdx.1 % 2 = 0 := by rw [haEqS]; simp [spineSlot]
        have hcOdd : cIdx.1 % 2 = 1 := by
          rcases hTwoMid with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd (hMidOdd _ h1) (by omega)
          · exact hMidOdd _ h2
          · exact hMidOdd _ h2
        have hcGtSp : 2 * jA.1 + 2 < cIdx.1 := by have hbM := congrArg Fin.val hbEqM; dsimp [midSlot] at hbM; omega
        have hNotM : ¬ (∃ j ∈ P_old, midSlot jA = midSlot j) := fun h => hbOpen (hbEqM ▸ h)
        let cRev : Fin (2 * sR + 1) := ⟨2 * r.pathLen - cIdx.1, by have := cIdx.2; dsimp [sR]; omega⟩
        let edgeP : (Fin (2 * sR + 1) → Fin n × Fin n) → ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun g pr =>
          let a := g (spineSlot (Fin.last sR)); let u := g cRev
          pr.1 ∈ primLinePts a u ∧ pr.2 ∈ primLinePts a u
        have hSub : F ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            edgeP (fun i => f ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩) (f (midSlot jA), f (spineSlot jA.castSucc)) := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hG, hA, _, hCol⟩
          rw [haEqS, hbEqM] at hCol
          have hInj := (Finset.mem_filter.mp hG).2.1
          have hT := ((Finset.mem_filter.mp hG).2.2.2.2.2.1 jA).1
          have hSMNe : f (spineSlot jA.castSucc) ≠ f (midSlot jA) := fun h => by
            have := congrArg Fin.val (hInj h); dsimp [midSlot, spineSlot] at this; omega
          have hCol1 : Collinear (Process.toZ (f (spineSlot jA.succ))) (Process.toZ (f cIdx)) (Process.toZ (f (midSlot jA))) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hSMNe (toZ_injective h).symm) (collinear_symm_123 hT).1 (collinear_symm_123 hCol).1)).2.2.2.1
          have hCol2 : Collinear (Process.toZ (f (spineSlot jA.succ))) (Process.toZ (f cIdx)) (Process.toZ (f (spineSlot jA.castSucc))) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hSMNe (toZ_injective h)) hT hCol)).2.2.2.1
          have hSpEq : (⟨2 * r.pathLen - (spineSlot (Fin.last sR)).1, by dsimp [spineSlot, sR]; have := jA.2; omega⟩ : Fin (2 * r.pathLen + 1)) = spineSlot jA.succ :=
            Fin.ext (by simp [spineSlot, sR]; have := jA.2; omega)
          have hCR : (⟨2 * r.pathLen - cRev.1, by have := cRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = cIdx := Fin.ext (by dsimp [cRev]; have := cIdx.2; omega)
          exact Finset.mem_filter.mpr ⟨hG, hA, by simpa [edgeP, hSpEq, hCR] using ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol2⟩⟩⟩
        have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
          hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old jA hRight hLive edgeP
          (fun b₀ _ g hgG _ => by
            have hau : g (spineSlot (Fin.last sR)) ≠ g cRev := fun h => by
              have := congrArg Fin.val ((Finset.mem_filter.mp hgG).2.1 h); dsimp [spineSlot, cRev, sR] at this; have := cIdx.2; omega
            have hL1 := hLive (midSlot jA) (hbEqM ▸ hbFree) hNotM
            have hL2 := hLive (spineSlot jA.castSucc) (haEqS ▸ haFree) (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
            have hT := card_triple_bothOnLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
              (g (spineSlot (Fin.last sR))) (g cRev) hau (r.template.region (midSlot jA)) (r.template.region (spineSlot jA.castSucc)) hL1 hL2
            have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot jA))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot jA) := by unfold slotWtAt; rw [if_neg hNotM]
            have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot jA.castSucc))) =
                slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot jA.castSucc) := by
              unfold slotWtAt; rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
            dsimp only at hT; rw [hW1, hW2] at hT
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
            rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩
            unfold IsSlotActiveAt at hAct; rw [if_neg hNotM] at hAct
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hP1, hP2⟩)
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (le_trans hBd ?_)
        have hC : 192 * C_prev * 4096 * C_w ^ p.Mstk ≤ C_p2 := by dsimp [C_p2]; linarith [show 0 ≤ 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk by positivity]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hFl0) hWP0
    · -- CASE 3 (GAP CASE): split on `bIdx.1 ≤ r.pathLen` (`prefixSplit` at `bIdx/2 + 1`) vs `r.pathLen < bIdx.1` (`suffixSplit` at `(bIdx - 1)/2`)!
      by_cases hbLo : bIdx.1 ≤ r.pathLen
      · have hjCGt : r.pathLen - ((cIdx.1 - 1) / 2 + 1) < p.Maux := by dsimp [jC] at hLeft; omega
        set s := bIdx.1 / 2 + 1
        have hs1 : 1 ≤ s := by dsimp [s]; omega
        have hsR : p.Maux + 1 ≤ r.pathLen - s := by dsimp [s]; omega
        have hbInL : bIdx.1 < 2 * s := by dsimp [s]; omega
        have hcInR : 2 * s < cIdx.1 := by dsimp [s]; omega
        let iR : Fin (2 * (r.pathLen - s) + 1) := if conResIsTier2 r then
          ⟨2 * r.pathLen - cIdx.1, by have := cIdx.2; omega⟩
        else ⟨cIdx.1 - 2 * s, by have := cIdx.2; omega⟩
        let P_R : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → Prop := fun g h =>
          let u₁ := g ⟨aIdx.1, by omega⟩; let u₂ := g ⟨bIdx.1, by omega⟩
          (match r with | .tier2 _ L₂ _ => ¬ (u₁ ∈ bdyLinePts L₂ ∧ u₂ ∈ bdyLinePts L₂) | _ => True) ∧
          h iR ∈ primLinePts u₁ u₂
        have hCR0_2a : 0 ≤ 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) :=
          mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20
        have hBd := card_conBase_prefixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          (C_L := C_w ^ s) (C_R := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)))
          (pow_nonneg hCw0 _) hCR0_2a hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive s hs1 (by omega)
          (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f cIdx)))
          (fun _ => True) P_R
          (fun f hf => by
            rcases (Finset.mem_filter.mp hf).2 with ⟨_, hNB0, hCol⟩
            refine ⟨trivial, ?_, ?_⟩
            · cases r with
              | tier0 _ _ _ => trivial
              | tier1 _ _ _ => trivial
              | tier2 L₁ L₂ T =>
                rintro ⟨haL2, hbL2⟩
                rcases hTwoMid with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                · rcases Finset.mem_image.mp h1 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inr (hEq ▸ haL2)⟩
                · rcases Finset.mem_image.mp h1 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inr (hEq ▸ haL2)⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inr (hEq ▸ hbL2)⟩
            · cases r with
              | tier0 v z T =>
                dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hC : (⟨2 * s + (cIdx.1 - 2 * s), by have hc2 := cIdx.2; dsimp only [ConResIdx.pathLen] at hc2 hcInR ⊢; omega⟩ : Fin (2 * M + 1)) = cIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hcInR; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hC]; exact hCol⟩
              | tier1 L₁ z T =>
                dsimp only [iR, conResIsTier2]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hC : (⟨2 * s + (cIdx.1 - 2 * s), by have hc2 := cIdx.2; dsimp only [ConResIdx.pathLen] at hc2 hcInR ⊢; omega⟩ : Fin (2 * (M - 1) + 1)) = cIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; dsimp only [ConResIdx.pathLen] at hcInR; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hC]; exact hCol⟩
              | tier2 L₁ L₂ T =>
                dsimp only [iR, conResIsTier2, ConResIdx.pathLen]; simp only [↓reduceIte]
                have hC : (⟨2 * (M - 2) - (2 * (M - 2) - cIdx.1), by have hc2 := cIdx.2; dsimp only [ConResIdx.pathLen] at hc2 ⊢; omega⟩ : Fin (2 * (M - 2) + 1)) = cIdx :=
                  Fin.ext (by dsimp only [Fin.val_mk]; have hc2 := cIdx.2; dsimp only [ConResIdx.pathLen] at hc2; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hC]; exact hCol⟩)
          (fun x₀ hx0 => by
            have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
              s x₀ hx0 (Finset.univ.filter fun j : Fin s => (⟨j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old) ∅
              (fun i => r.template.region ⟨i.1, by have := i.2; omega⟩)
              (fun i hi hNP => hLive ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; cases r <;> simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0 hi2 hsR ⊢ <;> omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
              (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
            simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW)
          (fun x₀ _ g hg => by
            set x_L := g (spineSlot (Fin.last s))
            have hxLNP : x_L ∉ st.placed := Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last s) _).mp
              ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)))
            set rR := conResRightSub r s (by omega) P_old x_L
            set P_Rold : Finset (Fin rR.pathLen) := Finset.univ.filter fun j => rR.template.midPlaced j = true
            set u₁ := g ⟨aIdx.1, by omega⟩; set u₂ := g ⟨bIdx.1, by omega⟩
            have hu12 : u₁ ≠ u₂ := fun h => by dsimp only [u₁, u₂] at h; have hV := congrArg Fin.val ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1 h); dsimp only [Fin.val_mk] at hV; omega
            by_cases hOk : (match r with | .tier2 _ L₂ _ => ¬ (u₁ ∈ bdyLinePts L₂ ∧ u₂ ∈ bdyLinePts L₂) | _ => True)
            · have hMRBounds : p.Maux + 1 ≤ conResRightSubTier r s ∧
                  conResRightSubTier r s < p.Mstk := by
                cases r <;> dsimp [conResRightSubTier, ConResIdx.pathLen] at hsR hmLe hMHi' ⊢ <;> omega
              let iR' : Fin (2 * rR.pathLen + 1) := ⟨iR.1, by have hiR2 := iR.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hiR2 ⊢ <;> omega⟩
              have hiRFree : iR' ∈ conFreeSlots rR ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by cases r with
                  | tier0 v z T =>
                    have hcL : cIdx.1 ≠ 2 * M := fun h => (Finset.mem_filter.mp hcFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hcInR; omega
                  | tier1 L₁ z T =>
                    have hcL : cIdx.1 ≠ 2 * (M - 1) := fun h => (Finset.mem_filter.mp hcFree).2.1 (by simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, h])
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, not_or]; dsimp only [ConResIdx.pathLen] at hcInR; omega
                  | tier2 L₁ L₂ T =>
                    simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iR', iR, conResIsTier2, ↓reduceIte, Fin.val_mk]; have hc2 := cIdx.2; dsimp only [ConResIdx.pathLen] at hc2 hcInR ⊢; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩
              have hiROpen : ¬ (∃ j ∈ P_Rold, iR' = midSlot j) := by
                rintro ⟨j, hj, hEq⟩; have hj' := (Finset.mem_filter.mp hj).2
                cases r with
                | tier0 v z T =>
                  have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hcInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hcOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
                | tier1 L₁ z T =>
                  have hj2 := j.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hsR hcInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hcOpen ⟨⟨s + j.1, by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, Bool.false_eq_true, ↓reduceIte, midSlot, Fin.val_mk] at hV ⊢; omega)⟩
                | tier2 L₁ L₂ T =>
                  have hj2 := j.2; have hc2 := cIdx.2; dsimp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hj2 hc2 hsR hcInR
                  simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq] at hj'
                  exact hcOpen ⟨⟨s + ((M - 2 - s) - 1 - j.1), by dsimp only [ConResIdx.pathLen]; omega⟩, hj',
                    Fin.ext (by have hV := congrArg Fin.val hEq; simp only [iR', iR, conResIsTier2, ↓reduceIte, midSlot, ConResIdx.pathLen, Fin.val_mk] at hV ⊢; omega)⟩
              have hBdyR : match rR with
                  | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
                  | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
                  | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
                cases r with | tier0 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩ | tier1 _ _ _ => exact ⟨hxLNP, hBdyLive.2⟩ | tier2 _ _ _ => exact ⟨hBdyLive.2, hxLNP⟩
              have hLiveR : ∀ i ∈ conFreeSlots rR ∅, ¬ (∃ j ∈ P_Rold, i = midSlot j) →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (rR.template.region i)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rR.template.region i)) := fun i hi hNP => by
                cases r with
                | tier0 v z T =>
                  refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
                | tier1 L₁ z T =>
                  refine hLive ⟨2 * s + i.1, by have hi2 := i.2; have hM1 := hMRBounds.1; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 hM1 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; have hi2 := i.2; have hM1 := hMRBounds.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rR, conResRightSub, conResRightSubTier] at this hi2 hM1 ⊢; omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1 - s, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; simp only [midSlot, Fin.val_mk] at hV; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩)
                | tier2 L₁ L₂ T =>
                  refine hLive ⟨2 * (M - 2) - i.1, by have hi2 := i.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ConResIdx.isPinnedSlot],
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨(M - 2) - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rR, conResRightSub, ConResIdx.template, decide_eq_true_eq]; have hV := congrArg Fin.val hEq; have hi2 := i.2; have hj2 := j.2; simp only [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen, midSlot, Fin.val_mk] at hV hi2 hj2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                      Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩)
              have hwNB : match rR with
                  | .tier0 _ _ _ => True | .tier1 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁)
                  | .tier2 L₁ L₂ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁) ∧ ¬ (u₁ ∈ bdyLinePts L₂ ∧ u₂ ∈ bdyLinePts L₂) := by
                cases r <;> exact hOk
              have hPinR := card_conBase_anyLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
                hMRBounds.1 hMRBounds.2.le hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt
                (hConAux _ (by dsimp only [p] at hMRBounds; omega) (by dsimp only [p] at hMRBounds; omega)) hQSlLo hMomMicro hMomBdy rR (by cases r; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hxLNP, hBdyLive.2⟩; exact ⟨hBdyLive.2, hxLNP⟩) P_Rold iR' hiRFree hiROpen hLiveR u₁ u₂ hu12 (by cases r <;> exact hOk)
              have hSubR : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                    (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧
                    P_R g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rR, conResRightSub, conResRightSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)) ⊆
                  ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rR).filter fun h =>
                    (∀ i ∈ conFreeSlots rR ∅, IsSlotActiveAt st P_Rold i (h i)) ∧ h iR' ∈ primLinePts u₁ u₂) := fun h hh =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.1, (Finset.mem_filter.mp hh).2.2.2⟩
              have hCM := hCprevMono _ hMRBounds.2.le
              have hCwM : C_w ^ conResRightSubTier r s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMRBounds.2.le
              have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
              have hWPR0 : 0 ≤ ∏ i ∈ conFreeSlots rR ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rR.pathLen P_Rold rR.template.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubR)) (le_trans hPinR ?_)
              have hCL : 16384 * (((2 : ℝ) ^ (D * (2 * conResRightSubTier r s + 1)) * C_con *
                  (600 * (24 : ℝ) ^ conResRightSubTier r s + 1)) * 3 +
                  3 * C_w ^ conResRightSubTier r s) ≤ 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) := by linarith only [hCM, hCwM]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (by positivity)) hFlR0) hWPR0
            · refine card_cast_le_of_forall_notMem (fun h hh =>
                  hOk (Finset.mem_filter.mp hh).2.2.1) ?_
              have hFlR0 : 0 ≤ conResGeoFloor rR := by cases r <;> unfold rR conResRightSub conResGeoFloor <;> positivity
              exact mul_nonneg (mul_nonneg hCR0_2a hFlR0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        refine le_trans hBd ?_
        have hCwS : C_w ^ s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp [s]; omega)
        have hC : 192 * C_w ^ s * (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) ≤ C_p2 * (1 / (RB2 : ℝ)) := by
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3145728) hBr0)) hInvRB20
          have h0 : 0 ≤ 786432 * C_prev * C_w ^ p.Mstk * (1 / (RB2 : ℝ)) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCwM0) hInvRB20
          dsimp only [C_p2]; linarith only [hM, h0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hFl0) hWP0
      · -- `r.pathLen < bIdx.1`: `suffixSplit` at `s := (bIdx.1 - 1) / 2`!
        have hjALt : aIdx.1 / 2 < p.Maux := by dsimp [jA] at hRight; omega
        set s := (bIdx.1 - 1) / 2
        have hsGe : p.Maux + 1 ≤ s := by dsimp [s]; omega
        have hs1 : s + 1 ≤ r.pathLen := by dsimp [s]; have := cIdx.2; omega
        have haInL : aIdx.1 < 2 * s := by dsimp [s]; omega
        let bRev : Fin (2 * (r.pathLen - s) + 1) := ⟨2 * r.pathLen - bIdx.1, by dsimp [s]; have := cIdx.2; omega⟩
        let cRev : Fin (2 * (r.pathLen - s) + 1) := ⟨2 * r.pathLen - cIdx.1, by dsimp [s]; have := cIdx.2; omega⟩
        let iL : Fin (2 * s + 1) := ⟨aIdx.1, by omega⟩
        let P_L : (Fin (2 * (r.pathLen - s) + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) → Prop := fun g h =>
          let u₁ := g bRev; let u₂ := g cRev
          (match r with | .tier0 _ _ _ => True | .tier1 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁) | .tier2 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁)) ∧
          h iL ∈ primLinePts u₁ u₂
        have hCL0_2b : 0 ≤ 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) :=
          mul_nonneg (mul_nonneg (by norm_num) hBr0) hInvRB20
        have hBd := card_conBase_suffixSplit_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
          (C_L := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) (C_R := C_w ^ (r.pathLen - s))
          hCL0_2b (pow_nonneg hCw0 _) hDisj hHS hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old hLive s (by omega) hs1
          (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ Collinear (Process.toZ (f aIdx)) (Process.toZ (f bIdx)) (Process.toZ (f cIdx)))
          (fun _ => True) P_L
          (fun f hf => by
            rcases (Finset.mem_filter.mp hf).2 with ⟨_, hNB0, hCol⟩
            have hBR : (⟨2 * r.pathLen - bRev.1, by have := bRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = bIdx := Fin.ext (by dsimp [bRev]; have := bIdx.2; omega)
            have hCR : (⟨2 * r.pathLen - cRev.1, by have := cRev.2; omega⟩ : Fin (2 * r.pathLen + 1)) = cIdx := Fin.ext (by dsimp [cRev]; have := cIdx.2; omega)
            refine ⟨trivial, ?_, ?_⟩
            · cases r with
              | tier0 _ _ _ => trivial
              | tier1 L₁ _ _ =>
                dsimp only; rw [hBR, hCR]; rintro ⟨hbL1, hcL1⟩
                rcases hTwoMid with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, hEq ▸ hbL1⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, hEq ▸ hcL1⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, hEq ▸ hbL1⟩
              | tier2 L₁ _ _ =>
                dsimp only; rw [hBR, hCR]; rintro ⟨hbL1, hcL1⟩
                rcases hTwoMid with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inl (hEq ▸ hbL1)⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inl (hEq ▸ hcL1)⟩
                · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩; exact hNB0 ⟨j, hj, Or.inl (hEq ▸ hbL1)⟩
            · dsimp only [iL]; rw [hBR, hCR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.2.2.1⟩)
          (fun b₀ hb0 => by
            have hSlotNP : ∀ (k_i : ℕ) (hk0 : k_i ≠ 0) (hk2 : k_i < 2 * (r.pathLen - s) + 1)
                (hLt : 2 * r.pathLen - k_i < 2 * r.pathLen + 1), ¬ r.isPinnedSlot ⟨2 * r.pathLen - k_i, hLt⟩ := by
              intro k_i hk0 hk2 hLt
              cases r <;> simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, Fin.val_mk, not_or, not_false_eq_true] at hk2 hsGe hs1 ⊢ <;> omega
            have hW := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
              (r.pathLen - s) b₀ hb0 (Finset.univ.filter fun j : Fin (r.pathLen - s) => (⟨r.pathLen - 1 - j.1, by have := j.2; omega⟩ : Fin r.pathLen) ∈ P_old) ∅
              (fun i => r.template.region ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩)
              (fun i hi hNP => hLive ⟨2 * r.pathLen - i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hSlotNP i.1 (Finset.mem_filter.mp hi).2.1 i.2 (by have := i.2; omega),
                fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨r.pathLen - 1 - j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; have := j.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hj2 := j.2; exact Eq.mpr (congrArg (· ∈ P_old) (Fin.ext (by simp only [Fin.val_mk]; omega))) hj⟩,
                  Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; have := i.2; omega)⟩))
              (fun _ => (⟨0, hn⟩, ⟨0, hn⟩))
            simpa only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hW)
          (fun b₀ _ g hg => by
            set x_R := g (spineSlot (Fin.last (r.pathLen - s)))
            have hxRNP : x_R ∉ st.placed := Finset.disjoint_left.mp hDisj ((isSlotActiveAt_spineSlot st _ (Fin.last (r.pathLen - s)) _).mp
              ((Finset.mem_filter.mp hg).2.1 (spineSlot (Fin.last (r.pathLen - s))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)))
            set rL := conResLeftSub r s (by omega) P_old x_R
            set P_Lold : Finset (Fin rL.pathLen) := Finset.univ.filter fun j => rL.template.midPlaced j = true
            set u₁ := g bRev; set u₂ := g cRev
            have hu12 : u₁ ≠ u₂ := fun h => by have := congrArg Fin.val ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1 h); dsimp [bRev, cRev] at this; have := cIdx.2; omega
            by_cases hOk : (match r with | .tier0 _ _ _ => True | .tier1 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁) | .tier2 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁))
            · have hMLBounds : p.Maux + 1 ≤ conResLeftSubTier r s ∧
                  conResLeftSubTier r s < p.Mstk := by
                cases r <;> dsimp [conResLeftSubTier, ConResIdx.pathLen] at hsGe hs1 hmLe hMHi' ⊢ <;> omega
              let iL' : Fin (2 * rL.pathLen + 1) := ⟨aIdx.1, by cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] <;> omega⟩
              have hiLFree : iL' ∈ conFreeSlots rL ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by cases r with
                  | tier0 v z T =>
                    have ha0 : aIdx.1 ≠ 0 := fun h => (Finset.mem_filter.mp haFree).2.1 (by simp [ConResIdx.isPinnedSlot, h])
                    simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk, not_or]; omega
                  | tier1 _ _ _ => simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk]; omega
                  | tier2 _ _ _ => simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.isPinnedSlot, ConResIdx.pathLen, iL', Fin.val_mk]; omega,
                fun _ h => (Finset.notMem_empty _ h).elim⟩
              have hiLOpen : ¬ (∃ j ∈ P_Lold, iL' = midSlot j) := by
                rintro ⟨j, hj, hEq⟩; have hj' := (Finset.mem_filter.mp hj).2
                cases r <;> (have hj2 := j.2; simp only [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen, ConResIdx.template, decide_eq_true_eq] at hj2 hj' hs1; exact haOpen ⟨⟨j.1, by omega⟩, hj', Fin.ext (by have := congrArg Fin.val hEq; dsimp [iL', midSlot] at this ⊢; omega)⟩)
              have hBdyL : match rL with
                  | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
                  | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
                  | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2 := by
                cases r <;> exact ⟨hBdyLive.1, hxRNP⟩
              have hLiveL : ∀ i ∈ conFreeSlots rL ∅, ¬ (∃ j ∈ P_Lold, i = midSlot j) →
                  paperRefinedCellIsLive p.R0 (band3RegionResCell (rL.template.region i)) ∧
                  k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (rL.template.region i)) := fun i hi hNP => by
                have hsLt : s < r.pathLen := by omega
                cases r <;> (
                  have hi2 : i.1 < 2 * s + 1 := (by simpa [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] using i.2);
                  simp only [ConResIdx.pathLen] at hsLt;
                  refine hLive ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by have := (Finset.mem_filter.mp hi).2.1; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rL, conResLeftSub, conResLeftSubTier] at this ⊢ <;> omega,
                    fun _ h => (Finset.notMem_empty _ h).elim⟩) (fun ⟨j, hj, hEq⟩ => hNP ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [rL, conResLeftSub, ConResIdx.template, decide_eq_true_eq]; exact hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩))
              have hwNB : match rL with
                  | .tier0 _ _ _ => True | .tier1 L₁ _ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁)
                  | .tier2 L₁ L₂ _ => ¬ (u₁ ∈ bdyLinePts L₁ ∧ u₂ ∈ bdyLinePts L₁) ∧ ¬ (u₁ ∈ bdyLinePts L₂ ∧ u₂ ∈ bdyLinePts L₂) := by
                cases r <;> exact hOk
              have hPinL := card_conBase_anyLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
                hMLBounds.1 hMLBounds.2.le hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt
                (hConAux _ (by dsimp only [p] at hMLBounds; omega) (by dsimp only [p] at hMLBounds; omega)) hQSlLo hMomMicro hMomBdy rL (by cases r <;> exact ⟨hBdyLive.1, hxRNP⟩) P_Lold iL' hiLFree hiLOpen hLiveL u₁ u₂ hu12 (by cases r <;> exact hOk)
              have hSubL : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
                    (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧
                    P_L g (fun i => h ⟨i.1, by have hi2 := i.2; cases r <;> dsimp [rL, conResLeftSub, conResLeftSubTier, ConResIdx.pathLen] at hi2 ⊢ <;> omega⟩)) ⊆
                  ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rL).filter fun h =>
                    (∀ i ∈ conFreeSlots rL ∅, IsSlotActiveAt st P_Lold i (h i)) ∧ h iL' ∈ primLinePts u₁ u₂) := fun h hh =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.1, (Finset.mem_filter.mp hh).2.2.2⟩
              have hCM := hCprevMono _ hMLBounds.2.le
              have hCwM : C_w ^ conResLeftSubTier r s ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 hMLBounds.2.le
              have hFlL0 : 0 ≤ conResGeoFloor rL := by cases r <;> unfold rL conResLeftSub conResGeoFloor <;> positivity
              have hWPL0 : 0 ≤ ∏ i ∈ conFreeSlots rL ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rL.pathLen P_Lold rL.template.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubL)) (le_trans hPinL ?_)
              have hCL : 16384 * (((2 : ℝ) ^ (D * (2 * conResLeftSubTier r s + 1)) * C_con *
                  (600 * (24 : ℝ) ^ conResLeftSubTier r s + 1)) * 3 +
                  3 * C_w ^ conResLeftSubTier r s) ≤ 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) := by linarith only [hCM, hCwM]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hInvRB20) hFlL0) hWPL0
            · refine card_cast_le_of_forall_notMem (fun h hh =>
                  hOk (Finset.mem_filter.mp hh).2.2.1) ?_
              have hFlL0 : 0 ≤ conResGeoFloor rL := by cases r <;> unfold rL conResLeftSub conResGeoFloor <;> positivity
              exact mul_nonneg (mul_nonneg hCL0_2b hFlL0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        refine le_trans hBd ?_
        have hCwS : C_w ^ (r.pathLen - s) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by omega)
        have hC : 192 * (16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * C_w ^ (r.pathLen - s) ≤ C_p2 * (1 / (RB2 : ℝ)) := by
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3145728) hBr0)) hInvRB20
          have h0 : 0 ≤ 786432 * C_prev * C_w ^ p.Mstk * (1 / (RB2 : ℝ)) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCwM0) hInvRB20
          dsimp only [C_p2]; linarith only [hM, h0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hFl0) hWP0

set_option maxHeartbeats 2400000 in
/-- **STATIC BAD-BASE REMOVAL BOUND FOR `ConResIdx` AT `M = p.Mstk` (`card_conBase_bad_le`)**:
    Combines Part 0 (`IsConBaseBadPart0`), Part 1 (`card_conBase_bad_part1_pair_le`), and Part 2
    (`card_conBase_bad_part2_triple_le`) into a single `O(1 / RB2)` bound! -/
private theorem card_conBase_bad_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hConAux : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k (pref (Fin.last k)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last k)).placed ∧ z ∉ (pref (Fin.last k)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last k)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last k)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_bad_con : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 *
      (6291456 * (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
        1572864 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1) * C_w ^ p.Mstk)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ IsConBaseBad r st P_new f).card : ℝ) ≤
      C_bad_con * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p st D K_ref C_w C_prev C_gbAll C_bdy C_bad_con
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hmGe : 3 * p.Maux + 4 ≤ r.pathLen := hrLen
  have hmLe : r.pathLen ≤ p.Mstk := by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMHi' : M ≤ p.Mstk := hMHi
  have hCw0_b : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCwM0_b : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0_b _
  have hCprev0 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCgb0 : 0 ≤ C_gbAll := by dsimp [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCbdy0 : 0 ≤ C_bdy := by dsimp [C_bdy]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hK0_b : 0 ≤ 64 * (K_ref : ℝ) * C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hRHS0 : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by positivity
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hSlotInfo : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      i ∈ conFreeSlots r ∅ ∧ ¬ (∃ j ∈ P_old, i = midSlot j) := fun i hi => by
    rcases Finset.mem_union.mp hi with hiOp | hiNew
    · have hiNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hiOp).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNP, fun _ h => (Finset.notMem_empty _ h).elim⟩, fun ⟨j, hjO, hEq⟩ => ?_⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
      rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this
      rw [(Finset.mem_filter.mp this).2] at hF; cases hF
    · rcases Finset.mem_image.mp hiNew with ⟨j, hjN, rfl⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega,
        fun _ h => (Finset.notMem_empty _ h).elim⟩, fun ⟨j', hjO, hEq⟩ => Finset.disjoint_left.mp hDisjP hjO (hMidInj hEq ▸ hjN)⟩
  set BaseA := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)
  set F0 := BaseA.filter fun f => IsConBaseBadPart0 r P_new f
  set F1 := BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
    ∃ j ∈ P_new, ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ midSlot j ∧
      ∃ u ∈ st.placed, u ≠ f i ∧ u ≠ f (midSlot j) ∧ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i))
  set F2 := BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
    ∃ j₁ ∈ P_new, ∃ j₂ ∈ P_new, j₁ ≠ j₂ ∧ ∃ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      i ≠ midSlot j₁ ∧ i ≠ midSlot j₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f (midSlot j₂))) (Process.toZ (f i))
  have hUnion : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ IsConBaseBad r st P_new f) ⊆
      F0 ∪ (F1 ∪ F2) := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hG, hA, hBad⟩
    have hfA : f ∈ BaseA := Finset.mem_filter.mpr ⟨hG, hA⟩
    by_cases h0 : IsConBaseBadPart0 r P_new f
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfA, h0⟩)
    · rcases hBad with h0' | h1 | h2
      · exact (h0 h0').elim
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfA, h0, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfA, h0, h2⟩))
  -- **Part 0 bound**: each `(j, L)` via `card_conBase_edgePred_left_le` / `right_le` + `card_triple_anyLine_pair_le`!
  have hMidLineBd : ∀ (j : Fin r.pathLen) (hj : j ∈ P_new) (L : Band3BdyLineIdx n) (hNe : L.1 ≠ L.2),
      ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L).card : ℝ) ≤
        (192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := fun j hj L hNe => by
    have hjNotO : j ∉ P_old := fun hO => Finset.disjoint_left.mp hDisjP hO hj
    have hPlF : ¬ (∃ j' ∈ P_old, midSlot j = midSlot j') := fun ⟨j', hj', hEq⟩ => hjNotO (hMidInj hEq ▸ hj')
    have hL1 := hLive (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) hPlF
    have hW1 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (midSlot j))) =
        slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (midSlot j) := by unfold slotWtAt; rw [if_neg hPlF]
    by_cases hL : p.Maux ≤ r.pathLen - (j.1 + 1)
    · have hBd := card_conBase_edgePred_left_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old j hL hLive (fun _ pr => pr.1 ∈ bdyLinePts L)
        (fun _ _ g _ _ => by
          have hL2 := hLive (spineSlot j.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjLt : j.1 + 1 < r.pathLen := (by omega); cases r <;> simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_succ] at hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
            hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last j.1))) L.1 L.2 hNe true false (fun _ => rfl)
            (r.template.region (midSlot j)) (r.template.region (spineSlot j.succ)) (fun _ => hL1) hL2
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot j.succ))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot j.succ) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hOn⟩
          unfold IsSlotActiveAt at hAct; rw [if_neg hPlF] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hOn⟩)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hBA, hOn⟩; rcases Finset.mem_filter.mp hBA with ⟨hG, hA⟩
        exact Finset.mem_filter.mpr ⟨hG, hA, hOn⟩)) hBd
    · have hR : p.Maux ≤ j.1 := by omega
      have hBd := card_conBase_edgePred_right_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN (by omega) hMHi
        hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 (fun M' h1 h2 => hConAux M' h1 (lt_of_lt_of_le h2 hMHi)) hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive) P_old j hR hLive (fun _ pr => pr.1 ∈ bdyLinePts L)
        (fun _ _ g _ _ => by
          have hL2 := hLive (spineSlot j.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hjGt : 0 < j.1 := (by omega); have hjLt : j.1 < r.pathLen := j.2; cases r <;> simp only [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen, Fin.val_castSucc, not_false_eq_true] at hjGt hjLt ⊢ <;> omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨j', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
          have hT := card_triple_anyLine_pair_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound
            hInv hHS hPreExt hQSlLo hMomMicro hMomBdy (g (spineSlot (Fin.last (r.pathLen - 1 - j.1)))) L.1 L.2 hNe true false (fun _ => rfl)
            (r.template.region (midSlot j)) (r.template.region (spineSlot j.castSucc)) (fun _ => hL1) hL2
          have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot j.castSucc))) =
              slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region (spineSlot j.castSucc) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨j', _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)]
          dsimp only at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rw [hW1, hW2] at hT
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)) hT
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hAct, hR1, hR2, hOn⟩
          unfold IsSlotActiveAt at hAct; rw [if_neg hPlF] at hAct
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5, hAct, hR1, hR2, hOn⟩)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hBA, hOn⟩; rcases Finset.mem_filter.mp hBA with ⟨hG, hA⟩
        exact Finset.mem_filter.mpr ⟨hG, hA, hOn⟩)) hBd
  have hF0Bd : (F0.card : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (2 * (192 * C_prev * 4096 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
    have hF0Term0 : 0 ≤ (192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (by norm_num)) hCwM0_b) (div_nonneg zero_le_one (Nat.cast_nonneg _))) hFl0) hWP0
    by_cases hE : F0 = ∅
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      have hM2p1 : 0 ≤ 2 * (p.Mstk : ℝ) + 1 := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one
      have hEq0 : (2 * (p.Mstk : ℝ) + 1) * (2 * (192 * C_prev * 4096 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i =
          (2 * (p.Mstk : ℝ) + 1) * 2 * ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
          ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) := by ring
      rw [hEq0]; exact mul_nonneg (mul_nonneg hM2p1 (by norm_num)) hF0Term0
    obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
    have hPNewLe : (P_new.card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by
      have : P_new.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by simp)
      exact_mod_cast (by omega : P_new.card ≤ 2 * p.Mstk + 1)
    cases r with
    | tier0 _ _ _ =>
      have : F0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => (Finset.mem_filter.mp hf).2
      exact (hE this).elim
    | tier1 L₁ z T =>
      have hSub : F0 ⊆ P_new.biUnion fun j => BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₁ := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hBA, j, hj, hOn⟩; exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hBA, hOn⟩⟩
      have hU : (F0.card : ℝ) ≤ ∑ j ∈ P_new, ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₁).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      calc (F0.card : ℝ) ≤ ∑ _j ∈ P_new, (192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor _ * _ :=
            le_trans hU (Finset.sum_le_sum fun j hj => hMidLineBd j hj L₁ hG0.2.1.1.1)
        _ = (P_new.card : ℝ) * ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor _ * _) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h1 := mul_le_mul_of_nonneg_right hPNewLe hF0Term0
            have h2 := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg p.Mstk)) zero_le_one) hF0Term0
            linarith only [h1, h2]
    | tier2 L₁ L₂ T =>
      have hSub : F0 ⊆ (P_new.biUnion fun j => BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₁) ∪
          (P_new.biUnion fun j => BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₂) := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hBA, j, hj, hOn | hOn⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hBA, hOn⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hBA, hOn⟩⟩)
      have hU : (F0.card : ℝ) ≤ (∑ j ∈ P_new, ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₁).card : ℝ)) +
          (∑ j ∈ P_new, ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₂).card : ℝ)) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
      have hS1 : (∑ j ∈ P_new, ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₁).card : ℝ)) ≤
          (P_new.card : ℝ) * ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier2 L₁ L₂ T).pathLen P_old (ConResIdx.tier2 L₁ L₂ T).template.region i) := by
        calc _ ≤ ∑ _j ∈ P_new, ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier2 L₁ L₂ T).pathLen P_old (ConResIdx.tier2 L₁ L₂ T).template.region i) :=
              Finset.sum_le_sum fun j hj => hMidLineBd j hj L₁ hG0.2.1.1.1
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hS2 : (∑ j ∈ P_new, ((BaseA.filter fun f => f (midSlot j) ∈ bdyLinePts L₂).card : ℝ)) ≤
          (P_new.card : ℝ) * ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier2 L₁ L₂ T).pathLen P_old (ConResIdx.tier2 L₁ L₂ T).template.region i) := by
        calc _ ≤ ∑ _j ∈ P_new, ((192 * C_prev * 4096 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier2 L₁ L₂ T) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (ConResIdx.tier2 L₁ L₂ T).pathLen P_old (ConResIdx.tier2 L₁ L₂ T).template.region i) :=
              Finset.sum_le_sum fun j hj => hMidLineBd j hj L₂ hG0.2.1.2.1.1
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right hPNewLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hF0Term0)
      linarith only [hU, hS1, hS2, h1]
  -- **Part 1 bound**: sum `card_conBase_bad_part1_pair_le` over `(j, i) ∈ P_new ×ˢ (freeOpen ∪ P_new.image midSlot)`!
  set C_p1 : ℝ := 3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
    192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk
  have hF1Bd : (F1.card : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 2 * C_p1 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
    let Pairs := (P_new ×ˢ (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)))).filter fun ji => ji.2 ≠ midSlot ji.1
    have hSub : F1 ⊆ Pairs.biUnion fun ji => BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
        ∃ u ∈ st.placed, u ≠ f ji.2 ∧ u ≠ f (midSlot ji.1) ∧ Collinear (Process.toZ u) (Process.toZ (f (midSlot ji.1))) (Process.toZ (f ji.2)) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hBA, hNB0, j, hj, i, hi, hne, hU⟩
      exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hne⟩, Finset.mem_filter.mpr ⟨hBA, hNB0, hU⟩⟩
    have hPairsCard : (Pairs.card : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 2 := by
      have h1 : P_new.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by simp; omega)
      have h2 : (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by simp; omega)
      have h3 : Pairs.card ≤ (2 * p.Mstk + 1) ^ 2 := by
        calc Pairs.card ≤ (P_new ×ˢ (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)))).card := Finset.card_filter_le _ _
          _ = P_new.card * (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card := Finset.card_product _ _
          _ ≤ (2 * p.Mstk + 1) * (2 * p.Mstk + 1) := Nat.mul_le_mul h1 h2
          _ = (2 * p.Mstk + 1) ^ 2 := (sq _).symm
      exact_mod_cast h3
    have hU : (F1.card : ℝ) ≤ ∑ ji ∈ Pairs, ((BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
        ∃ u ∈ st.placed, u ≠ f ji.2 ∧ u ≠ f (midSlot ji.1) ∧ Collinear (Process.toZ u) (Process.toZ (f (midSlot ji.1))) (Process.toZ (f ji.2))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    calc (F1.card : ℝ) ≤ ∑ _ji ∈ Pairs, C_p1 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := le_trans hU (Finset.sum_le_sum fun ji hji => by
          rcases Finset.mem_filter.mp hji with ⟨hP, hne⟩; rcases Finset.mem_product.mp hP with ⟨hj, hi⟩
          rcases hSlotInfo ji.2 hi with ⟨hiF, hiO⟩
          have hP1 := card_conBase_bad_part1_pair_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi hLogRB2 hMLo hMHi
            hCstk1 hCcon hkN hInv hDisj hHS hStk1 hPreExt hNotHaz hConAux hQSlLo hMomMicro hMomBdy r hrLen (by cases r <;> exact hBdyLive)
            P_old P_new hDisjP hLive ji.1 hj ji.2 hiF hiO hne
          exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨hBA, hNB0, hU⟩; rcases Finset.mem_filter.mp hBA with ⟨hG, hA⟩
            exact Finset.mem_filter.mpr ⟨hG, hA, hNB0, hU⟩)) hP1)
      _ = (Pairs.card : ℝ) * (C_p1 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hCp10 : 0 ≤ C_p1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK0_b) hCwM0_b))) hCwM0_b) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (add_nonneg hCgb0 hK0_b)) hCwM0_b)
          have := mul_le_mul_of_nonneg_right hPairsCard (mul_nonneg (mul_nonneg (mul_nonneg hCp10 (div_nonneg zero_le_one (Nat.cast_nonneg RB2))) hFl0) hWP0)
          exact this.trans_eq (by ring)
  -- **Part 2 bound**: sum `card_conBase_bad_part2_triple_le` over `(j₁, j₂, i)`!
  set C_p2 : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
  have hF2Bd : (F2.card : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 3 * C_p2 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
    let Trips := ((P_new ×ˢ P_new) ×ˢ (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)))).filter fun t =>
      t.1.1 ≠ t.1.2 ∧ t.2 ≠ midSlot t.1.1 ∧ t.2 ≠ midSlot t.1.2
    have hSub : F2 ⊆ Trips.biUnion fun t => BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
        Collinear (Process.toZ (f (midSlot t.1.1))) (Process.toZ (f (midSlot t.1.2))) (Process.toZ (f t.2)) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hBA, hNB0, j₁, hj1, j₂, hj2, hne12, i, hi, hne1, hne2, hCol⟩
      exact Finset.mem_biUnion.mpr ⟨((j₁, j₂), i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hj1, hj2⟩, hi⟩, hne12, hne1, hne2⟩,
        Finset.mem_filter.mpr ⟨hBA, hNB0, hCol⟩⟩
    have hTripsCard : (Trips.card : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 3 := by
      have h1 : P_new.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by simp; omega)
      have h2 : (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by simp; omega)
      have h3 : Trips.card ≤ (2 * p.Mstk + 1) ^ 3 := by
        calc Trips.card ≤ ((P_new ×ˢ P_new) ×ˢ (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)))).card := Finset.card_filter_le _ _
          _ = P_new.card * P_new.card * (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card := by rw [Finset.card_product, Finset.card_product]
          _ ≤ (2 * p.Mstk + 1) * (2 * p.Mstk + 1) * (2 * p.Mstk + 1) := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
          _ = (2 * p.Mstk + 1) ^ 3 := by ring
      exact_mod_cast h3
    have hU : (F2.card : ℝ) ≤ ∑ t ∈ Trips, ((BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
        Collinear (Process.toZ (f (midSlot t.1.1))) (Process.toZ (f (midSlot t.1.2))) (Process.toZ (f t.2))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    calc (F2.card : ℝ) ≤ ∑ _t ∈ Trips, C_p2 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := le_trans hU (Finset.sum_le_sum fun t ht => by
          rcases Finset.mem_filter.mp ht with ⟨hP, hne12, hne1, hne2⟩
          rcases Finset.mem_product.mp hP with ⟨hJ, hi⟩; rcases Finset.mem_product.mp hJ with ⟨hj1, hj2⟩
          set s1 := midSlot t.1.1; set s2 := midSlot t.1.2; set s3 := t.2
          have hs1I := hSlotInfo s1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj1))
          have hs2I := hSlotInfo s2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj2))
          have hs3I := hSlotInfo s3 hi
          have hs1M : s1 ∈ P_new.image (midSlot (m := r.pathLen)) := Finset.mem_image_of_mem _ hj1
          have hs2M : s2 ∈ P_new.image (midSlot (m := r.pathLen)) := Finset.mem_image_of_mem _ hj2
          have hs12 : s1 ≠ s2 := fun h => hne12 (hMidInj h)
          have hSort : ∀ (a b c : Fin (2 * r.pathLen + 1)), a.1 < b.1 → b.1 < c.1 →
              a ∈ conFreeSlots r ∅ → b ∈ conFreeSlots r ∅ → c ∈ conFreeSlots r ∅ →
              (¬ ∃ j ∈ P_old, a = midSlot j) → (¬ ∃ j ∈ P_old, b = midSlot j) → (¬ ∃ j ∈ P_old, c = midSlot j) →
              ((a ∈ P_new.image (midSlot (m := r.pathLen)) ∧ b ∈ P_new.image (midSlot (m := r.pathLen))) ∨
               (a ∈ P_new.image (midSlot (m := r.pathLen)) ∧ c ∈ P_new.image (midSlot (m := r.pathLen))) ∨
               (b ∈ P_new.image (midSlot (m := r.pathLen)) ∧ c ∈ P_new.image (midSlot (m := r.pathLen)))) →
              (∀ (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), Collinear (Process.toZ (f s1)) (Process.toZ (f s2)) (Process.toZ (f s3)) →
                Collinear (Process.toZ (f a)) (Process.toZ (f b)) (Process.toZ (f c))) →
              ((BaseA.filter fun f => ¬ IsConBaseBadPart0 r P_new f ∧
                Collinear (Process.toZ (f s1)) (Process.toZ (f s2)) (Process.toZ (f s3))).card : ℝ) ≤
                C_p2 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
                  ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := fun a b c hab hbc haF hbF hcF haO hbO hcO h2M hColImp =>
            le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by
              rcases Finset.mem_filter.mp hf with ⟨hBA, hNB0, hC⟩; rcases Finset.mem_filter.mp hBA with ⟨hG, hA⟩
              exact Finset.mem_filter.mpr ⟨hG, hA, hNB0, hColImp f hC⟩))
              (card_conBase_bad_part2_triple_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi hMLo hMHi
                hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hConAux hQSlLo hMomMicro hMomBdy r hrLen (by cases r <;> exact hBdyLive)
                P_old P_new hLive a b c hab hbc haF hbF hcF haO hbO hcO h2M)
          -- 6 total orderings of `{s1, s2, s3}`:
          rcases lt_or_gt_of_ne hs12 with h12 | h21
          · rcases lt_or_gt_of_ne hne1.symm with h13 | h31
            · rcases lt_or_gt_of_ne hne2.symm with h23 | h32
              · exact hSort s1 s2 s3 h12 h23 hs1I.1 hs2I.1 hs3I.1 hs1I.2 hs2I.2 hs3I.2 (Or.inl ⟨hs1M, hs2M⟩) fun _ h => h
              · exact hSort s1 s3 s2 h13 h32 hs1I.1 hs3I.1 hs2I.1 hs1I.2 hs3I.2 hs2I.2 (Or.inr (Or.inl ⟨hs1M, hs2M⟩)) fun _ h => (collinear_symm_123 h).2.1
            · exact hSort s3 s1 s2 h31 h12 hs3I.1 hs1I.1 hs2I.1 hs3I.2 hs1I.2 hs2I.2 (Or.inr (Or.inr ⟨hs1M, hs2M⟩)) fun _ h => (collinear_symm_123 h).2.2.2.2
          · rcases lt_or_gt_of_ne hne2.symm with h23 | h32
            · rcases lt_or_gt_of_ne hne1.symm with h13 | h31
              · exact hSort s2 s1 s3 h21 h13 hs2I.1 hs1I.1 hs3I.1 hs2I.2 hs1I.2 hs3I.2 (Or.inl ⟨hs2M, hs1M⟩) fun _ h => (collinear_symm_123 h).1
              · exact hSort s2 s3 s1 h23 h31 hs2I.1 hs3I.1 hs1I.1 hs2I.2 hs3I.2 hs1I.2 (Or.inr (Or.inl ⟨hs2M, hs1M⟩)) fun _ h => (collinear_symm_123 h).2.2.2.1
            · exact hSort s3 s2 s1 h32 h21 hs3I.1 hs2I.1 hs1I.1 hs3I.2 hs2I.2 hs1I.2 (Or.inr (Or.inr ⟨hs2M, hs1M⟩)) fun _ h => (collinear_symm_123 h).2.2.1)
      _ = (Trips.card : ℝ) * (C_p2 * (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hCp20 : 0 ≤ C_p2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (by norm_num)) (mul_nonneg (by norm_num) hCwM0_b))) hCwM0_b) (mul_nonneg (mul_nonneg (by norm_num) hCprev0) hCwM0_b)
          have := mul_le_mul_of_nonneg_right hTripsCard (mul_nonneg (mul_nonneg (mul_nonneg hCp20 (div_nonneg zero_le_one (Nat.cast_nonneg RB2))) hFl0) hWP0)
          exact this.trans_eq (by ring)
  -- Combine `F0 + F1 + F2 ≤ C_bad_con * (1 / RB2) * ...`:
  have hTotCard : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ IsConBaseBad r st P_new f).card : ℝ) ≤
      (F0.card : ℝ) + (F1.card : ℝ) + (F2.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hUnion) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast (by omega : _ ≤ F0.card + F1.card + F2.card)
  have hM1 : (1 : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.Mstk]
  have hSq1 : (1 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 2 := by nlinarith only [hM1]
  have hPow13 : 2 * (p.Mstk : ℝ) + 1 ≤ (2 * (p.Mstk : ℝ) + 1) ^ 3 := by nlinarith only [hM1, hSq1]
  have hPow23 : (2 * (p.Mstk : ℝ) + 1) ^ 2 ≤ (2 * (p.Mstk : ℝ) + 1) ^ 3 := by nlinarith only [hM1, hSq1]
  have hConstSum : (2 * (p.Mstk : ℝ) + 1) * (2 * (192 * C_prev * 4096 * C_w ^ p.Mstk)) +
      (2 * (p.Mstk : ℝ) + 1) ^ 2 * C_p1 + (2 * (p.Mstk : ℝ) + 1) ^ 3 * C_p2 ≤ C_bad_con := by
    have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
    have hCw1 : 0 ≤ C_w ^ p.Mstk := pow_nonneg hCw0 _
    have hK1 : 0 ≤ 64 * (K_ref : ℝ) * C_stk1 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1
    have h0 : 0 ≤ 2 * (192 * C_prev * 4096 * C_w ^ p.Mstk) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (by norm_num)) hCw1)
    have h1 : 0 ≤ C_p1 := add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg (add_nonneg hCgb0 hK1) hCw1))) hCw1)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (add_nonneg hCgb0 hK1)) hCw1)
    have hSumInner : 2 * (192 * C_prev * 4096 * C_w ^ p.Mstk) + C_p1 + C_p2 ≤
        6291456 * (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
        1572864 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1) * C_w ^ p.Mstk := by
      dsimp only [C_p1, C_p2]
      have hA : (3145728 * (C_prev * (C_bdy + 1) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk) * C_w ^ p.Mstk) +
          (3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk) ≤
          6291456 * (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk := by
        have hT0 : 0 ≤ (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk :=
          mul_nonneg (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 (by norm_num))) (mul_nonneg (add_nonneg (add_nonneg hCgb0 hK1) (by norm_num)) hCw1)) hCw1
        have hEqA : ∀ a b c d e : ℝ, 3145728 * (a * (b + 1) + (c + d) * e) * e + 3145728 * (a * 3 + 3 * e) * e = 3145728 * ((a * (b + 4) + (c + d + 3) * e) * e) := fun _ _ _ _ _ => by ring
        rw [hEqA]; linarith only [hT0]
      have hB : 2 * (192 * C_prev * 4096 * C_w ^ p.Mstk) + 192 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) * C_w ^ p.Mstk +
          786432 * C_prev * C_w ^ p.Mstk ≤ 1572864 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1) * C_w ^ p.Mstk := by
        have hGbGe1 : (1 : ℝ) ≤ C_gbAll := by dsimp only [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; linarith [show 0 ≤ 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ) by positivity]
        have hPCw0 : 0 ≤ C_prev * C_w ^ p.Mstk := mul_nonneg hCprev0 hCw1
        have hS1 := mul_le_mul_of_nonneg_right (by linarith only [hGbGe1, hK1] : 1572864 + 192 * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1) + 786432 ≤ 1572864 * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1)) hPCw0
        have hEqB1 : ∀ a b c : ℝ, 2 * (192 * a * 4096 * c) + 192 * a * b * c + 786432 * a * c = (1572864 + 192 * b + 786432) * (a * c) := fun _ _ _ => by ring
        have hEqB2 : ∀ a b c : ℝ, 1572864 * a * (b + 1) * c = (1572864 * (b + 1)) * (a * c) := fun _ _ _ => by ring
        rw [hEqB1, hEqB2]; exact hS1
      linarith only [hA, hB]
    have hA1 := mul_le_mul_of_nonneg_right hPow13 h0
    have hA2 := mul_le_mul_of_nonneg_right hPow23 h1
    have hA3 := mul_le_mul_of_nonneg_left hSumInner (pow_nonneg (le_trans zero_le_one hM1) 3)
    dsimp only [C_bad_con]; linarith only [hA1, hA2, hA3]
  have hFin := mul_le_mul_of_nonneg_right hConstSum hRHS0
  linarith only [hTotCard, hF0Bd, hF1Bd, hF2Bd, hFin]


set_option maxHeartbeats 3200000 in
/-- Shared geometric pinning bundle for `conRes_late_lo_discharge` (`M = p.Mstk`):
    converts ALL 7 `card_conBase_*` bounds into `seqGridLoBaseEdge` `partialExpect` bounds via
    `con_base_pinned_slot_expect_le`, using `card_conBase_lowLine_pin_le` (`n^{-0.76 * certEps0}`)
    for ALL THREE of Band-1 line (1), exact point (2), and low-height line (3) so they beat `4 * RB2` in `D34_new`! -/
theorem conRes_lo_pin_bundle
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k m₁ m_l1 : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB219 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hk₀N : k₀ ≤ Nat.floor (certMass * (n : ℝ)))
    {pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv0 : StateInvariant k₀ (pref₀ (Fin.last k₀)).toProcessState)
    (hDisj0 : Disjoint (pref₀ (Fin.last k₀)).openSet (pref₀ (Fin.last k₀)).placed)
    (hHS0 : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k₀ (pref₀ (Fin.last k₀)))
    (hStk1_0 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k₀ (pref₀ (Fin.last k₀)))
    (hPre0 : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k₀ (pref₀ (Fin.last k₀)))
    (hNotHaz0 : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N⟩ pref₀)
    (hConAux0 : ∀ M', certScheduleBaseActual.Maux ≤ M' → M' < certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k₀ (pref₀ (Fin.last k₀)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hBdyLive0 : match r with
      | .tier0 v z _ => v ∉ (pref₀ (Fin.last k₀)).placed ∧ z ∉ (pref₀ (Fin.last k₀)).placed
      | .tier1 L₁ z _ => ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref₀ (Fin.last k₀)).placed
      | .tier2 L₁ L₂ _ => ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref₀ (Fin.last k₀)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt (pref₀ (Fin.last k₀)) P_old i (f i))
    (pLo : Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) m₁ A_win)) → ℝ)
    (hpLo0 : ∀ i, 0 ≤ pLo i)
    {K_fac B_inv : ℝ} (hKfac1 : 1 ≤ K_fac) (hBinv1 : 1 ≤ B_inv)
    (hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) A_win),
      x ∈ paperRefinedCellPts (by omega) certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pLo (loWitCoord (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)) m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
    (hWitSum : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), f ∈ Base →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last k₀)
      let l := band1LineOfPtDir (s1Dir e) (f (s1Slot e))
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
    (hInvProd :
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st₀ := pref₀ (Fin.last k₀)
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_low : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ p.Mstk)
    let C_gbPin : ℝ := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ p.Mstk)
    let C_col : ℝ := 3145728 * (C_prev * 3 + 3 * C_w ^ p.Mstk) * C_w ^ p.Mstk + 786432 * C_prev * C_w ^ p.Mstk
    let C_bad_con : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 *
      (6291456 * (C_prev * (C_bdy + 4) + (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 3) * C_w ^ p.Mstk) * C_w ^ p.Mstk +
        1572864 * C_prev * (C_gbAll + 64 * (K_ref : ℝ) * C_stk1 + 1) * C_w ^ p.Mstk)
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
    let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
    let V : ℝ := P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k
    -- (1) Band-1 line pinning (`saves n^{-0.76 * certEps0}`):
    (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ l : PaperBand1LineIdx n p.R0,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ latticeLinePts l.dir l.toLatticeIntercept),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (2) Exact-point pinning (`saves n^{-0.76 * certEps0}`):
    (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ u : Fin n × Fin n,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i = u),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (3) Low-height line pinning (`saves n^{-0.76 * certEps0}`):
    (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n,
      w₁ ≠ w₂ → bdyLineHeight (w₁, w₂) ≤ RB2 →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (4) Any-line pinning (`saves 1 / RB2`, requiring `hwNotBdy`):
    (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n, w₁ ≠ w₂ →
      (match r with
        | .tier0 _ _ _ => True
        | .tier1 L₁ _ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁)
        | .tier2 L₁ L₂ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁) ∧ ¬ (w₁ ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂)) →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * (1 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (5) Collinear-pair pinning (`saves 1 / RB2`, with `¬ IsConBaseBadPart0` and `w₂ ∉ exclExtra`):
    (∀ j₁ ∈ P_new, ∀ i₂ ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i₂ ≠ midSlot j₁ →
      ∀ w₂ : Fin n × Fin n,
      (match r with | .tier0 v z _ => w₂ ≠ v ∧ w₂ ≠ z | .tier1 _ z _ => w₂ ≠ z | .tier2 _ _ _ => True) →
      (∑ fw ∈ I_base.filter (fun fw => ¬ IsConBaseBadPart0 r P_new fw.1 ∧
          fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧
          Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_col * (1 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (6) `D3^{ext}` geometric-blocking pinning (`saves 1 / RB2`, requiring `hw1NotBdy`):
    (∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ : Fin n × Fin n,
      w₁ ∉ st₀.placed →
      (match r with
        | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
        | .tier1 L₁ z _ => (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
        | .tier2 L₁ L₂ _ =>
            (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧
            (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂))) →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.freeOpenSlots.image fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_gbPin * (1 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (7) Static `IsConBaseBad` removal (`saves 1 / RB2`):
    ((∑ fw ∈ I_base.filter (fun fw => IsConBaseBad r st₀ P_new fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
      C_pin_pref * C_bad_con * (1 / (RB2 : ℝ)) * B_inv * V) := by
  intro hn p D K_ref spec st₀ candWit I_base C_w C_prev C_gbAll C_gbT C_bdy C_low C_gbPin C_col C_bad_con S1 P_fac C_pin_pref V
  have hM60 : 60 ≤ p.Maux := p.Maux_ge_60
  have hMaux60 : 60 ≤ certScheduleBaseActual.Maux := certScheduleBaseActual.Maux_ge_60
  have hMstkEq : p.Mstk = 3 * p.Maux + 6 := rfl
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hSlotInfo : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      i ∈ conFreeSlots r ∅ ∧ ¬ (∃ j ∈ P_old, i = midSlot j) := fun i hi => by
    rcases Finset.mem_union.mp hi with hiOp | hiNew
    · have hiNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hiOp).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNP, fun _ h => (Finset.notMem_empty _ h).elim⟩, fun ⟨j, hjO, hEq⟩ => ?_⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
      rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this
      rw [(Finset.mem_filter.mp this).2] at hF; cases hF
    · rcases Finset.mem_image.mp hiNew with ⟨j, hjN, rfl⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega,
        fun _ h => (Finset.notMem_empty _ h).elim⟩, fun ⟨j', hjO, hEq⟩ => Finset.disjoint_left.mp hDisjP hjO (hMidInj hEq ▸ hjN)⟩
  have hPNewPlusMl1 : P_new.card + m_l1 ≤ q.Mfac := by
    have hInjS1 : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) :=
      fun a b h => hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
    have hMl1Le : m_l1 ≤ S1.card := by
      calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
            rw [Finset.card_image_of_injective _ hInjS1, Finset.card_univ, Fintype.card_fin]
        _ ≤ S1.card := Finset.card_le_card fun _ hx => by
            rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
            exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
    have hPNewLe : P_new.card ≤ r.template.placedSlots.card := by
      have hSub : P_new.image (midSlot (m := r.pathLen)) ⊆ r.template.placedSlots := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hM : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hM).2⟩
      rw [← Finset.card_image_of_injective P_new hMidInj]; exact Finset.card_le_card hSub
    have hPlLe : r.template.placedSlots.card ≤ p.Mstk :=
      le_trans r.template.placedSlots_card_le (by dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
    have hS1Le : S1.card ≤ (2 * p.Mstk + 1) * q.D := by
      dsimp only [S1]; rw [Finset.card_sigma]
      have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
        le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp only [p]; cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
      calc _ ≤ ∑ _i ∈ r.freeOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = r.freeOpenSlots.card * q.D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * p.Mstk + 1) * q.D := Nat.mul_le_mul_right _ hOpLe
    have hQM : p.Mstk + (2 * p.Mstk + 1) * q.D ≤ q.Mfac := by
      unfold ScheduleBase.DEMParams.Mfac; nlinarith only []
    omega
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCprev0 : 0 ≤ C_prev := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCgb0 : 0 ≤ C_gbAll := by dsimp only [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCgbT0 : 0 ≤ C_gbT := by dsimp only [C_gbT]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCbdy0 : 0 ≤ C_bdy := by dsimp only [C_bdy]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hClow0 : 0 ≤ C_low := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (by norm_num)) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))
  have hCgbPin0 : 0 ≤ C_gbPin := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 zero_le_one)) (mul_nonneg hCgbT0 (pow_nonneg hCw0 _)))
  have hCcol0 : 0 ≤ C_col := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (by norm_num)) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))) (pow_nonneg hCw0 _)) (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (pow_nonneg hCw0 _))
  have hCbad0 : 0 ≤ C_bad_con := mul_nonneg (pow_nonneg (by positivity) _) (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCprev0 (add_nonneg hCbdy0 (by norm_num))) (mul_nonneg (add_nonneg (add_nonneg hCgb0 (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1)) (by norm_num)) (pow_nonneg hCw0 _)))) (pow_nonneg hCw0 _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprev0) (add_nonneg (add_nonneg hCgb0 (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk1)) zero_le_one)) (pow_nonneg hCw0 _)))
  have hCpinPref0 : 0 ≤ C_pin_pref := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans zero_le_one hKfac1) _)
  have hFl0_b : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hWP0_b : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hCprevMLe : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) ≤ C_prev :=
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; omega))) hCcon)
      (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi])
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
      (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
  have hCwMLe : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
  have hClowMLe : 16384 * (((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)) * 3 + 3 * C_w ^ M) ≤ C_low := by
    dsimp only [C_low]; linarith only [hCprevMLe, hCwMLe]
  have hCgbPinMLe : 16384 * (((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)) * (C_bdy + 1) + C_gbT * C_w ^ M) ≤ C_gbPin := by
    dsimp only [C_gbPin]
    have h1 := mul_le_mul_of_nonneg_right hCprevMLe (add_nonneg hCbdy0 zero_le_one)
    have h2 := mul_le_mul_of_nonneg_left hCwMLe hCgbT0
    linarith only [h1, h2]
  -- Wrapper turning ANY `Base.filter P_f` count bound into `I_base.filter (P_f fw.1)` expectation bound!
  have hWrap : ∀ (P_f : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop) [DecidablePred P_f]
      [DecidablePred (fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) => P_f fw.1)]
      (M_pin : ℝ), 0 ≤ M_pin →
      (((Base.filter P_f).card : ℝ) ≤ M_pin * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) →
      (∑ fw ∈ I_base.filter (fun fw => P_f fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * M_pin * B_inv * V := fun P_f _ _ M_pin hM0 hCard => by
    have hPin := con_base_pinned_slot_expect_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn hm q hQD hMHi hQSlWin r P_old P_new hPartP hDisjP A_win
      (loWitCoord spec st₀ m₁ A_win false) (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
      s1Slot s1Dir hS1Mem hS1Inj Base (Base.filter P_f) (fun f hf => (Finset.mem_filter.mp (hBaseSub hf)).1) (Finset.filter_subset _ _)
      hM0 hCard pLo hpLo0 hKfac1 hPtFac hWitSum hBinv1 hInvProd
    have hUNe : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))).Nonempty :=
      ⟨loThinCoord spec st₀ m₁ A_win (⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    have hIeq : I_base.filter (fun fw => P_f fw.1) = ((Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
        (fun fw => fw.1 ∈ Base.filter P_f) := by
      ext fw; simp only [I_base, Finset.mem_filter, Finset.mem_sigma, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hfB, hwD⟩, hPA, hWA⟩, hPf⟩; exact ⟨⟨⟨hfB, hwD⟩, fun j hj => hPA _ ⟨j, hj, rfl⟩, hWA⟩, hfB, hPf⟩
      · rintro ⟨⟨⟨hfB, hwD⟩, hPA, hWA⟩, _, hPf⟩; exact ⟨⟨⟨hfB, hwD⟩, fun _ ⟨j, hj, hEq⟩ => hEq ▸ hPA j hj, hWA⟩, hPf⟩
    have hEdEq : ∀ fw ∈ I_base, seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2 =
        if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))).Nonempty then
          (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hU.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hU.choose)
        else ∅ := fun fw _ => by
      rw [dif_pos hUNe]; ext a; unfold seqGridLoBaseEdge
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
      constructor
      · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
    have hSumEq : (∑ fw ∈ I_base.filter (fun fw => P_f fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) =
        ∑ fw ∈ ((Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
            (fun fw => fw.1 ∈ Base.filter P_f),
          ∏ a ∈ (if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))).Nonempty then
            (P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hU.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
              (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hU.choose)
          else ∅), pLo a :=
      Finset.sum_congr hIeq fun fw hfw => by rw [hEdEq fw (Finset.mem_filter.mp (hIeq.symm ▸ hfw)).1]
    rw [hSumEq]; dsimp only [C_pin_pref, V]
    have hR : ∀ a b c d e : ℝ, (a * b * c * d) * e = (b * c) * a * d * e := fun _ _ _ _ _ => by ring
    exact hPin.trans_eq (hR _ _ _ _ _)
  -- (3) Low-height line pinning (`card_conBase_lowLine_pin_le`):
  have hPin3 : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n,
      w₁ ≠ w₂ → bdyLineHeight (w₁, w₂) ≤ RB2 →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V := fun i hi w₁ w₂ hne hLow => by
    rcases hSlotInfo i hi with ⟨hiF, hiO⟩
    have hC := card_conBase_lowLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRbdyHi (by omega) hMHi
      hCstk1 hCcon hInv0 hDisj0 hHS0 hStk1_0 hPre0 (hConAux0 (M - 1) (by omega) (by omega))
      hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive0) P_old i hiF hiO hLive w₁ w₂ hne hLow
    have hSub : Base.filter (fun f => f i ∈ primLinePts w₁ w₂) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i' ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i' (f i')) ∧ f i ∈ primLinePts w₁ w₂ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfL⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfL⟩
    have hC' := le_trans hC (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClowMLe (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hFl0_b) hWP0_b)
    have hW := hWrap (fun f => f i ∈ primLinePts w₁ w₂) (C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)))
      (mul_nonneg hClow0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hC')
    simpa only [mul_assoc] using hW
  -- (2) Exact-point pinning (`u ∈ primLinePts u u'` with `bdyLineHeight (u, u') = 1 ≤ RB2` → `hPin3`!):
  have hPin2 : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ u : Fin n × Fin n,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i = u),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V := fun i hi u => by
    let u' : Fin n × Fin n := (⟨if u.1.1 + 1 < n then u.1.1 + 1 else u.1.1 - 1, by split_ifs <;> have := u.1.2 <;> omega⟩, u.2)
    have huNe : u ≠ u' := fun h => by have := congrArg (fun p : Fin n × Fin n => p.1.1) h; dsimp [u'] at this; split_ifs at this <;> omega
    have huLow : bdyLineHeight (u, u') ≤ RB2 := by
      have hDx : Int.natAbs ((u'.1 : ℤ) - (u.1 : ℤ)) = 1 := by dsimp [u']; split_ifs <;> omega
      have hDy : Int.natAbs ((u'.2 : ℤ) - (u.2 : ℤ)) = 0 := by dsimp [u']; omega
      have hGcd : gcdVec ((u'.1 : ℤ) - (u.1 : ℤ), (u'.2 : ℤ) - (u.2 : ℤ)) = 1 := by
        unfold gcdVec; rw [hDx, hDy]; norm_num
      have hPv : rInfVec (primVec ((u'.1 : ℤ) - (u.1 : ℤ), (u'.2 : ℤ) - (u.2 : ℤ))) ≤ 1 := by
        unfold rInfVec primVec; dsimp only; rw [hGcd]; simp [hDx, hDy]
      unfold bdyLineHeight; exact le_trans hPv hRB2
    have hSub : I_base.filter (fun fw => fw.1 i = u) ⊆ I_base.filter (fun fw => fw.1 i ∈ primLinePts u u') := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨h1, hEq⟩
      exact Finset.mem_filter.mpr ⟨h1, hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) (hPin3 i hi u u' huNe huLow)
  -- (1) Band-1 line pinning (`≤ 1` pt via `hPin2`, `≥ 2` pts via `hPin3` + `not_collinear_band1Line_of_rInf_gt`!):
  have hPin1 : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ l : PaperBand1LineIdx n p.R0,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ latticeLinePts l.dir l.toLatticeIntercept),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * B_inv * V := fun i hi l => by
    set L := latticeLinePts l.dir l.toLatticeIntercept
    by_cases hCard : 2 ≤ L.card
    · rcases Finset.one_lt_card.mp (by omega : 1 < L.card) with ⟨w₁, hw1, w₂, hw2, hw12⟩
      have hLow : bdyLineHeight (w₁, w₂) ≤ RB2 := le_trans (by
        by_contra hGt; push Not at hGt
        exact not_collinear_band1Line_of_rInf_gt l hw12 hw1 hw2 hw2 hGt (by unfold Collinear; ring)) hR0
      have hSub : I_base.filter (fun fw => fw.1 i ∈ L) ⊆ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨h1, hIn⟩
        exact Finset.mem_filter.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, collinear_of_mem_latticeLinePts l.dir_ne_zero hw1 hw2 hIn⟩⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) (hPin3 i hi w₁ w₂ hw12 hLow)
    · by_cases hNE : L.Nonempty
      · rcases hNE with ⟨u, hu⟩
        have hSub : I_base.filter (fun fw => fw.1 i ∈ L) ⊆ I_base.filter (fun fw => fw.1 i = u) := fun fw hfw => by
          rcases Finset.mem_filter.mp hfw with ⟨h1, hIn⟩
          exact Finset.mem_filter.mpr ⟨h1, Finset.card_le_one.mp (by omega : L.card ≤ 1) (fw.1 i) hIn u hu⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) (hPin2 i hi u)
      · rw [Finset.not_nonempty_iff_eq_empty] at hNE
        have hEmp : I_base.filter (fun fw => fw.1 i ∈ L) = ∅ := by rw [hNE]; simp
        rw [hEmp, Finset.sum_empty]
        have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
          (Finset.prod_nonneg fun _ _ => by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le)
        have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
          unfold conResVScale; have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
          exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
            (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpinPref0 hClow0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (le_trans zero_le_one hBinv1)) (mul_nonneg hPfac0 hVS0)
  -- (4) Any-line pinning (`card_conBase_anyLine_pin_le`):
  have hPin4 : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n, w₁ ≠ w₂ →
      (match r with
        | .tier0 _ _ _ => True
        | .tier1 L₁ _ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁)
        | .tier2 L₁ L₂ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁) ∧ ¬ (w₁ ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂)) →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_low * (1 / (RB2 : ℝ)) * B_inv * V := fun i hi w₁ w₂ hne hwNB => by
    rcases hSlotInfo i hi with ⟨hiF, hiO⟩
    have hC := card_conBase_anyLine_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hRbdyHi (by omega) hMHi
      hCstk1 hCcon hInv0 hDisj0 hHS0 hStk1_0 hPre0 (hConAux0 (M - 1) (by omega) (by omega))
      hQSlLo hMomMicro hMomBdy r (by cases r <;> exact hBdyLive0) P_old i hiF hiO hLive w₁ w₂ hne (by cases r <;> exact hwNB)
    have hSub : Base.filter (fun f => f i ∈ primLinePts w₁ w₂) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i' ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i' (f i')) ∧ f i ∈ primLinePts w₁ w₂ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfL⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfL⟩
    have hC' := le_trans hC (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClowMLe (div_nonneg zero_le_one (Nat.cast_nonneg _))) hFl0_b) hWP0_b)
    have hW := hWrap (fun f => f i ∈ primLinePts w₁ w₂) (C_low * (1 / (RB2 : ℝ)))
      (mul_nonneg hClow0 (div_nonneg zero_le_one (Nat.cast_nonneg _))) (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hC')
    simpa only [mul_assoc] using hW
  -- (5) Collinear-pair pinning (`card_conBase_colPair_pin_le`):
  have hPin5 : ∀ j₁ ∈ P_new, ∀ i₂ ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i₂ ≠ midSlot j₁ →
      ∀ w₂ : Fin n × Fin n,
      (match r with | .tier0 v z _ => w₂ ≠ v ∧ w₂ ≠ z | .tier1 _ z _ => w₂ ≠ z | .tier2 _ _ _ => True) →
      (∑ fw ∈ I_base.filter (fun fw => ¬ IsConBaseBadPart0 r P_new fw.1 ∧
          fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧
          Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_col * (1 / (RB2 : ℝ)) * B_inv * V := fun j₁ hj1 i₂ hi2 hne w₂ hw2 => by
    rcases hSlotInfo i₂ hi2 with ⟨hi2F, hi2O⟩
    have hC := card_conBase_colPair_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hRbdyHi hMLo hMHi
      hCstk1 hCcon hInv0 hDisj0 hHS0 hStk1_0 hPre0 hConAux0 hQSlLo hMomMicro hMomBdy r hrLen (by cases r <;> exact hBdyLive0)
      P_old P_new hDisjP hLive j₁ hj1 i₂ hi2F hi2O hne w₂ (by cases r <;> exact hw2)
    have hSub : Base.filter (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧
          Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂)) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i' ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i' (f i')) ∧ ¬ IsConBaseBadPart0 r P_new f ∧
          f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfC⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfC⟩
    have hW := hWrap (fun f => ¬ IsConBaseBadPart0 r P_new f ∧ f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧
        Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂))
      (C_col * (1 / (RB2 : ℝ))) (mul_nonneg hCcol0 (div_nonneg zero_le_one (Nat.cast_nonneg _))) (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hC)
    simpa only [mul_assoc] using hW
  -- (6) `D3^{ext}` geometric-blocking pinning (`card_conBase_geomBlocked_pin_le`):
  have hPin6 : ∀ i ∈ r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ : Fin n × Fin n,
      w₁ ∉ st₀.placed →
      (match r with
        | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
        | .tier1 L₁ z _ => (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
        | .tier2 L₁ L₂ _ =>
            (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧
            (∀ u ∈ st₀.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂))) →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.freeOpenSlots.image fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * C_gbPin * (1 / (RB2 : ℝ)) * B_inv * V := fun i hi w₁ hw1NP hw1NB => by
    rcases hSlotInfo i hi with ⟨hiF, hiO⟩
    have hC := card_conBase_geomBlocked_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hRbdyHi (by omega) hMHi
      hCstk1 hCcon hk₀N hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (hConAux0 (M - 1) (by omega) (by omega))
      hQSlLo hMomMicro hMomBdy hLogRB2 r (by cases r <;> exact hBdyLive0) P_old i hiF hiO hLive w₁ hw1NP (by cases r <;> exact hw1NB)
    have hSub : Base.filter (fun f => f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.freeOpenSlots.image f) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i' ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i' (f i')) ∧
          f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ ∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hNe, hGB, hNotOp⟩
      rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      refine Finset.mem_filter.mpr ⟨hfG, hfA, hNe, hGB, fun j hEq => ?_⟩
      by_cases hPin : r.isPinnedSlot (spineSlot j)
      · have hBdy := (Finset.mem_filter.mp hfG).2.2.1
        cases r with
        | tier0 v z T =>
          simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen] at hPin
          rcases hPin with hj0 | hjL
          · have hS0 : spineSlot j = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simp [spineSlot, hj0])
            rw [hS0, hBdy.2.1] at hEq; exact hw1NB.1 hEq.symm
          · have hSL : spineSlot j = spineSlot (Fin.last M) := Fin.ext (by simp [spineSlot, hjL])
            rw [hSL, hBdy.2.2] at hEq; exact hw1NB.2 hEq.symm
        | tier1 L₁ z T =>
          simp [ConResIdx.isPinnedSlot, spineSlot, ConResIdx.pathLen] at hPin
          have hSL : spineSlot j = spineSlot (Fin.last (M - 1)) := Fin.ext (by simp [spineSlot, hPin])
          rw [hSL, hBdy.2.2.1] at hEq; exact hw1NB.2 hEq.symm
        | tier2 L₁ L₂ T => simp [ConResIdx.isPinnedSlot] at hPin
      · exact hNotOp (Finset.mem_image.mpr ⟨spineSlot j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Band3PathTemplateRes.isPlaced_spineSlot _ j⟩, hPin⟩, hEq⟩)
    have hC' := le_trans hC (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgbPinMLe (div_nonneg zero_le_one (Nat.cast_nonneg _))) hFl0_b) hWP0_b)
    have hW := hWrap (fun f => f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.freeOpenSlots.image f)
      (C_gbPin * (1 / (RB2 : ℝ))) (mul_nonneg hCgbPin0 (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hC')
    simpa only [mul_assoc] using hW
  -- (7) Static `IsConBaseBad` removal (`card_conBase_bad_le`):
  have hPin7 : (∑ fw ∈ I_base.filter (fun fw => IsConBaseBad r st₀ P_new fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
      C_pin_pref * C_bad_con * (1 / (RB2 : ℝ)) * B_inv * V := by
    have hC := card_conBase_bad_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hRbdyHi hLogRB2 hMLo hMHi
      hCstk1 hCcon hk₀N hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 hConAux0 hQSlLo hMomMicro hMomBdy
      r hrLen (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive
    have hSub : Base.filter (fun f => IsConBaseBad r st₀ P_new f) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i' ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i' (f i')) ∧ IsConBaseBad r st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfBad⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfBad⟩
    have hW := hWrap (fun f => IsConBaseBad r st₀ P_new f) (C_bad_con * (1 / (RB2 : ℝ)))
      (mul_nonneg hCbad0 (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hC)
    simpa only [mul_assoc] using hW
  exact ⟨hPin1, hPin2, hPin3, hPin4, hPin5, hPin6, hPin7⟩



end NoThreeInLine.Closure
