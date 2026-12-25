import NoThreeInLine.Closure.ConcreteStkSeqCore

/-! # ConcreteStkSeqLateLoBuild9 -/

namespace NoThreeInLine.Closure

set_option maxRecDepth 65536

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

/-! ### 5d. Lemma 5.2b: Late-Window (`k₁ < k ≤ k_act`) Lower 9-Polynomial Discharge (`stkRes_late_lo_discharge`) -/

/-- Unified `LossIdx` sum type embedding all 8 lower loss families (`D1` thinning,
    `D2_one`/`D2_zero`/`D34_self`/`D34_old`/`D5` single-extra-witness, and `D2_rej`/`D34_new`
    double-extra-witness) into `compile_seqGrid_lower_base_and_losses`! -/
abbrev StkLoLossIdx (n R0 m m₁ m_l1 : ℕ) :=
  (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n R0) m₁), Fin n × Fin n) ⊕
  ((Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n R0) m₁ × Bool) ⊕
   (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n R0) m₁),
      (SeqGridWit n (PaperBand1LineIdx n R0) m₁ × SeqGridWit n (PaperBand1LineIdx n R0) m₁) × (Bool × Bool)))

set_option maxHeartbeats 3000000 in
/-- Shared geometric pinning bundle for `stkRes_late_lo_discharge`: converts ALL 6 `card_stkBase_*_pin_le`
    & `card_stkBase_bad_le` bounds into `seqGridLoBaseEdge` `partialExpect` bounds via `stk_base_pinned_slot_expect_le`! -/
theorem stkRes_lo_pin_bundle
    {n M_dir RB2 R_bdy m_micro D₀ k₀ k m₁ m_l1 : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB219 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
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
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hRoot : r.root ∉ (pref₀ (Fin.last k₀)).placed)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.template.nonRootOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ (stkGeoRealizationsRes (by omega) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r).filter
      fun f => ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt (pref₀ (Fin.last k₀)) P_old i (f i))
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
      let S1 := r.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.nonRootPlacedSlots → S1_sub ⊆ S1 →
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
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bad_raw : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192) * (C_w ^ p.Mstk)
    let S1 := r.template.nonRootOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
    let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
    let V : ℝ := P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
    -- (1) Band-1 line pinning (`saves m_micro² * n^{-0.955 certEps0}`):
    (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ l : PaperBand1LineIdx n p.R0,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ latticeLinePts l.dir l.toLatticeIntercept),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (2) Exact-point pinning (`saves m_micro² * n^{-0.955 certEps0}`):
    (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ u : Fin n × Fin n,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i = u),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (3) Low-height line pinning (`saves m_micro² * n^{-0.955 certEps0}`):
    (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n,
      w₁ ≠ w₂ → bdyLineHeight (w₁, w₂) ≤ RB2 →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V) ∧
    -- (4) Any-line pinning (`saves m_micro² / RB2`):
    (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n, w₁ ≠ w₂ →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (5) Collinear-pair pinning (`saves m_micro² / RB2`):
    (∀ j₁ ∈ P_new, ∀ i₂ ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i₂ ≠ midSlot j₁ →
      ∀ w₂ : Fin n × Fin n, w₂ ≠ r.root →
        (∑ fw ∈ I_base.filter (fun fw => fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧
            Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)),
          ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          C_pin_pref * (8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (6) `D3^{ext}` geometric-blocking pinning (`saves m_micro² / RB2`):
    (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ : Fin n × Fin n,
      w₁ ∉ st₀.placed → w₁ ≠ r.root →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.template.nonRootOpenSlots.image fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V) ∧
    -- (7) Static `IsStkBaseBad` removal (`saves m_micro² / RB2`):
    ((∑ fw ∈ I_base.filter (fun fw => IsStkBaseBad st₀ P_new fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
      C_pin_pref * C_bad_raw * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V) := by
  intro hn p D K_ref spec st₀ candWit I_base C_w C_gbAll C_bad_raw S1 P_fac C_pin_pref V
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
  have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
  have hCwPow : C_w ^ (r.pathLen - 1) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 (by omega)
  have hCwPow' : C_w ^ r.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj (congrArg Fin.val h)))
  have hSlotInfo : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      i.1 ≠ 0 ∧ ¬ (∃ j ∈ P_old, i = midSlot j) := fun i hi => by
    rcases Finset.mem_union.mp hi with hiOp | hiNew
    · refine ⟨(Finset.mem_filter.mp hiOp).2, fun ⟨j, hjO, hEq⟩ => ?_⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
      rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this
      rw [(Finset.mem_filter.mp this).2] at hF; cases hF
    · rcases Finset.mem_image.mp hiNew with ⟨j, hjN, rfl⟩
      exact ⟨by simp [midSlot], fun ⟨j', hjO, hEq⟩ => Finset.disjoint_left.mp hDisjP hjO (hMidInj hEq ▸ hjN)⟩
  -- Helper wrapper turning ANY `Base' ⊆ Base` with `Base'.card ≤ M_pin * geoFloor * ∏ slotWtAt` into the `I_base.filter (fw.1 ∈ Base')` bound!
  have hWrap : ∀ (P_f : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop) [DecidablePred P_f] (M_pin : ℝ), 0 ≤ M_pin →
      (((Base.filter P_f).card : ℝ) ≤ M_pin * stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), slotWtAt (by omega : 0 < n) M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) →
      (∑ fw ∈ I_base.filter (fun fw => P_f fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * M_pin * B_inv * V := fun P_f _ M_pin hM0 hCard => by
    have hPin := stk_base_pinned_slot_expect_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hm q hQD hQSlWin r P_old P_new hPartP hDisjP A_win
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
    have hEdEq : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2 =
        if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))).Nonempty then
          (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h else hU.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hU.choose)
        else ∅ := fun fw => by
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
    have hOrder : ∀ a b c d e : ℝ, a * b * c * d * e = (b * c) * a * d * e := by
      intro a b c d e
      ring
    have hBound := hPin.trans_eq (show _ = C_pin_pref * M_pin * B_inv * V from
      hOrder M_pin ((2 : ℝ) ^ (2 * p.Mstk + 1)) (K_fac ^ q.Mfac) B_inv V)
    refine (Finset.sum_congr hIeq ?_).trans_le hBound
    intro fw _
    rw [hEdEq fw]
  have hFl0 : 0 ≤ stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    unfold stkResGeoFloor; split_ifs; unfold egloScaleB; positivity; positivity
  have hSlotProd0 : 0 ≤ ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  have hScaleNN : 0 ≤ stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i :=
    mul_nonneg hFl0 hSlotProd0
  have hCgb0 : 0 ≤ C_gbAll := by dsimp [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCbad0 : 0 ≤ C_bad_raw := by dsimp [C_bad_raw]; exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) 3) (by positivity)) (pow_nonneg (by linarith only [hCw1]) _)
  have hCwPow0 : 0 ≤ C_w ^ p.Mstk := pow_nonneg (by linarith only [hCw1]) _
  have hM2Sav0 : 0 ≤ (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hM2RB20 : 0 ≤ (m_micro : ℝ) ^ 2 / (RB2 : ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  -- (1) Band-1 line pinning:
  have hPin1 : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ l : PaperBand1LineIdx n p.R0,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ latticeLinePts l.dir l.toLatticeIntercept),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V := fun i hi l => by
    rcases hSlotInfo i hi with ⟨hi0, hiOp⟩
    have hC := card_stkBase_band1_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hInv0 hDisj0 hHS0 hStk1_0 hPre0
      hQSlLo hMomMicro hMomBdy r hRoot P_old i hi0 hiOp hLive l
    have hSub : Base.filter (fun f => f i ∈ latticeLinePts l.dir l.toLatticeIntercept) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧
          f i ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfL⟩
      rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfL⟩
    have hW := hWrap (fun f => f i ∈ latticeLinePts l.dir l.toLatticeIntercept)
      ((C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) (mul_nonneg hCwPow0 hM2Sav0) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwPow' hM2Sav0) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  -- (2) Exact-point pinning (`f i = u → f i ∈ linePts (band1LineOfPtDir d₀ u)`!):
  have hPin2 : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ u : Fin n × Fin n,
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i = u),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V := fun i hi u => by
    have hDne := paperBand1DirFinset_nonempty_of_one_le p.R0_pos
    let d₀ : PaperBand1DirIdx p.R0 := ⟨hDne.choose, hDne.choose_spec⟩
    have hSub : I_base.filter (fun fw => fw.1 i = u) ⊆
        I_base.filter (fun fw => fw.1 i ∈ latticeLinePts (band1LineOfPtDir d₀ u).dir (band1LineOfPtDir d₀ u).toLatticeIntercept) := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨h1, hEq⟩
      exact Finset.mem_filter.mpr ⟨h1, hEq ▸ mem_latticeLinePts_band1LineOfPtDir d₀ u⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) (hPin1 i hi (band1LineOfPtDir d₀ u))
  -- (3) Low-height line pinning (`card_stkBase_lowLine_pin_le`):
  have hPin3 : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n,
      w₁ ≠ w₂ → bdyLineHeight (w₁, w₂) ≤ RB2 →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V := fun i hi w₁ w₂ hne hLow => by
    rcases hSlotInfo i hi with ⟨hi0, hiOp⟩
    have hC := card_stkBase_lowLine_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj0 hHS0 hStk1_0 hPre0
      hQSlLo hMomMicro hMomBdy r hRoot P_old i hi0 hiOp hLive w₁ w₂ hne hLow
    have hSub : Base.filter (fun f => f i ∈ primLinePts w₁ w₂) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧ f i ∈ primLinePts w₁ w₂ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfL⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfL⟩
    have hW := hWrap (fun f => f i ∈ primLinePts w₁ w₂)
      ((3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) (mul_nonneg (mul_nonneg (by norm_num) hCwPow0) hM2Sav0) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwPow (by norm_num : (0 : ℝ) ≤ 3))
          hM2Sav0) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  -- (4) Any-line pinning (`card_stkBase_anyLine_pin_le`):
  have hPin4 : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ w₂ : Fin n × Fin n, w₁ ≠ w₂ →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ∈ primLinePts w₁ w₂),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V := fun i hi w₁ w₂ hne => by
    rcases hSlotInfo i hi with ⟨hi0, hiOp⟩
    have hC := card_stkBase_anyLine_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hCstk1 hInv0 hDisj0 hHS0 hStk1_0 hPre0
      hQSlLo hMomMicro hMomBdy r hRoot P_old i hi0 hiOp hLive w₁ w₂ hne
    have hSub : Base.filter (fun f => f i ∈ primLinePts w₁ w₂) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧ f i ∈ primLinePts w₁ w₂ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfL⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfL⟩
    have hW := hWrap (fun f => f i ∈ primLinePts w₁ w₂)
      ((4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) (mul_nonneg (mul_nonneg (by norm_num) hCwPow0) hM2RB20) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwPow (by norm_num : (0 : ℝ) ≤ 4096)) hM2RB20) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  -- (5) Collinear-pair pinning (`card_stkBase_colPair_pin_le`):
  have hPin5 : ∀ j₁ ∈ P_new, ∀ i₂ ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i₂ ≠ midSlot j₁ →
      ∀ w₂ : Fin n × Fin n, w₂ ≠ r.root →
        (∑ fw ∈ I_base.filter (fun fw => fw.1 (midSlot j₁) ≠ w₂ ∧ fw.1 i₂ ≠ w₂ ∧
            Collinear (Process.toZ (fw.1 (midSlot j₁))) (Process.toZ (fw.1 i₂)) (Process.toZ w₂)),
          ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          C_pin_pref * (8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V := fun j₁ hj1 i₂ hi2 hne w₂ hw2 => by
    rcases hSlotInfo i₂ hi2 with ⟨hi20, hi2Op⟩
    have hC := card_stkBase_colPair_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hCstk1 hInv0 hDisj0 hHS0 hStk1_0 hPre0
      hQSlLo hMomMicro hMomBdy r hRoot P_old j₁ (fun hO => Finset.disjoint_left.mp hDisjP hO hj1) i₂ hi20 hne hi2Op hLive w₂ hw2
    have hSub : Base.filter (fun f => f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂)) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧
          f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfC⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfC⟩
    have hW := hWrap (fun f => f (midSlot j₁) ≠ w₂ ∧ f i₂ ≠ w₂ ∧ Collinear (Process.toZ (f (midSlot j₁))) (Process.toZ (f i₂)) (Process.toZ w₂))
      ((8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) (mul_nonneg (mul_nonneg (by norm_num) hCwPow0) hM2RB20) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwPow (by norm_num : (0 : ℝ) ≤ 8192)) hM2RB20) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  -- (6) `D3^{ext}` geometric-blocking pinning (`card_stkBase_geomBlocked_pin_le`):
  have hPin6 : ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), ∀ w₁ : Fin n × Fin n,
      w₁ ∉ st₀.placed → w₁ ≠ r.root →
      (∑ fw ∈ I_base.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.template.nonRootOpenSlots.image fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V := fun i hi w₁ hw1NP hw1NR => by
    rcases hSlotInfo i hi with ⟨hi0, hiOp⟩
    have hC := card_stkBase_geomBlocked_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hCstk1 hk₀N hInv0 hDisj0 hHS0 hStk1_0 hPre0
      hNotHaz0 hQSlLo hMomMicro hMomBdy r hRoot P_old i hi0 hiOp hLive w₁ hw1NP
    have hSub : Base.filter (fun f => f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.template.nonRootOpenSlots.image f) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧
          f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ ∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁ := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hNe, hGB, hNotOp⟩
      rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      refine Finset.mem_filter.mpr ⟨hfG, hfA, hNe, hGB, fun j hEq => ?_⟩
      by_cases hj0 : j.1 = 0
      · have h0 : spineSlot j = (0 : Fin (2 * r.pathLen + 1)) := Fin.ext (by dsimp [spineSlot]; omega)
        have hR : f 0 = r.root := (Finset.mem_filter.mp hfG).2.2.1
        rw [h0, hR] at hEq; exact hw1NR hEq.symm
      · apply hNotOp; refine Finset.mem_image.mpr ⟨spineSlot j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Band3PathTemplateRes.isPlaced_spineSlot _ j⟩, by dsimp [spineSlot]; omega⟩, hEq⟩
    have hW := hWrap (fun f => f i ≠ w₁ ∧ f i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ r.template.nonRootOpenSlots.image f)
      ((C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) (mul_nonneg (mul_nonneg hCgb0 (pow_nonneg (by linarith only [hCw1]) _)) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwPow hCgb0) hM2RB20) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  -- (7) `IsStkBaseBad` removal (`card_stkBase_bad_le`):
  have hPin7 : (∑ fw ∈ I_base.filter (fun fw => IsStkBaseBad st₀ P_new fw.1),
        ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
      C_pin_pref * C_bad_raw * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V := by
    have hC := card_stkBase_bad_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB219 hCstk1 hk₀N hInv0 hDisj0 hHS0 hStk1_0 hPre0
      hNotHaz0 hQSlLo hMomMicro hMomBdy r hRoot P_old P_new hDisjP hLive
    have hSub : Base.filter (fun f => IsStkBaseBad st₀ P_new f) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i' ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i' (f i')) ∧ IsStkBaseBad st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfB, hfBad⟩; rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfBad⟩
    have hP3 : ((2 * (r.pathLen : ℝ) + 1) ^ 3) ≤ (2 * (p.Mstk : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by have : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := (by exact_mod_cast hPathLe); linarith) 3
    have hW := hWrap (fun f => IsStkBaseBad st₀ P_new f)
      (C_bad_raw * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) (mul_nonneg hCbad0 (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => by have := hSub (Finset.mem_filter.mpr (Finset.mem_filter.mp hf)); simp only [Finset.mem_filter] at this ⊢; exact this)) (le_trans hC ?_)
        have hC0 : 0 ≤ 64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192 := by linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (Nat.cast_nonneg K_ref)) hCstk1, hCgb0]
        have hCoeffLe :
            ((r.pathLen : ℝ) * (2 * (r.pathLen : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
              ((r.pathLen : ℝ) ^ 2 * (2 * (r.pathLen : ℝ) + 1)) * 4096) ≤
            (2 * (r.pathLen : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192) := by
          have hR1 : (r.pathLen : ℝ) ≤ (2 * (r.pathLen : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) r.pathLen]
          have hR2 : (r.pathLen : ℝ) ^ 2 ≤ (2 * (r.pathLen : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hR1 2
          have hA : (r.pathLen : ℝ) * (2 * (r.pathLen : ℝ) + 1) ≤ (2 * (r.pathLen : ℝ) + 1) ^ 3 := by
            have h1 : (r.pathLen : ℝ) * (2 * (r.pathLen : ℝ) + 1) ≤ (2 * (r.pathLen : ℝ) + 1) * (2 * (r.pathLen : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hR1 (by positivity)
            have h2 : (1 : ℝ) ≤ 2 * (r.pathLen : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r.pathLen]
            exact (le_trans h1 (le_mul_of_one_le_right (by positivity) h2)).trans_eq (by ring)
          have hB : (r.pathLen : ℝ) ^ 2 * (2 * (r.pathLen : ℝ) + 1) ≤ (2 * (r.pathLen : ℝ) + 1) ^ 3 := by
            have h1 := mul_le_mul_of_nonneg_right hR2 (by positivity : 0 ≤ 2 * (r.pathLen : ℝ) + 1)
            linarith [show (2 * (r.pathLen : ℝ) + 1) ^ 2 * (2 * (r.pathLen : ℝ) + 1) = (2 * (r.pathLen : ℝ) + 1) ^ 3 by ring]
          have hTerm1 := mul_le_mul_of_nonneg_right hA (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (Nat.cast_nonneg K_ref)) hCstk1) hCgb0)
          have hTerm2 := mul_le_mul_of_nonneg_right hB (by norm_num : (0 : ℝ) ≤ 4096)
          linarith [show (2 * (r.pathLen : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192) =
            (2 * (r.pathLen : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) + (2 * (r.pathLen : ℝ) + 1) ^ 3 * 8192 by ring,
            show (2 * (r.pathLen : ℝ) + 1) ^ 3 * 4096 ≤ (2 * (r.pathLen : ℝ) + 1) ^ 3 * 8192 by exact mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (by positivity) 3)]
        have hM1 : ((r.pathLen : ℝ) * (2 * (r.pathLen : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
              ((r.pathLen : ℝ) ^ 2 * (2 * (r.pathLen : ℝ) + 1)) * 4096) * (C_w ^ (r.pathLen - 1)) ≤ C_bad_raw := by
          dsimp only [C_bad_raw]
          exact mul_le_mul (le_trans hCoeffLe (mul_le_mul_of_nonneg_right hP3 hC0)) hCwPow (pow_nonneg (by linarith only [hCw1]) _) (mul_nonneg (pow_nonneg (by positivity) 3) hC0)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hM2RB20) hScaleNN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    simpa only [mul_assoc] using hW
  exact ⟨hPin1, hPin2, hPin3, hPin4, hPin5, hPin6, hPin7⟩

set_option maxHeartbeats 16000000 in
/-- Standalone polymorphic 9-polynomial compiler + bounder + microscopic lower sandwich
    for `stkRes_late_lo_discharge`, parameterized by `(m_l1, s1Slot, s1Dir, Base_good)`
    with opaque real envelope constants so kernel type-checking stays modular and low-RAM! -/
theorem stkRes_late_lo_build9
    {n M_dir RB2 R_bdy m_micro D₀ m_l1 : ℕ}
    (hn100 : 100 ≤ n) (hn : 0 < n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2Pos : 1 ≤ RB2) (hRB2LeRbdy : RB2 ≤ R_bdy) (hRbdyLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB219 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hRB2955 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (Nat.floor (certMass * (n : ℝ))))
    (rk : StkResWinIdx hn M_dir RB2 m_micro D₀ hm q)
    (pref₀ : Fin ((stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk).1 + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hk0LtN : stkResK0 rk.1.1 < Nat.floor (certMass * (n : ℝ)))
    (hBetaCap : ∀ (d : PaperBand1DirIdx certScheduleBaseActual.R0) (b : ℤ),
      band1CumLoadStep M_dir n (stkResK0 rk.1.1) d.1 b ≤ 2 - 0.45 * certEpsDir)
    (hInit0 : stkResK0 rk.1.1 = 0 →
      pref₀ (Fin.last (stkResK0 rk.1.1)) = initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInv0 : StateInvariant (stkResK0 rk.1.1) (pref₀ (Fin.last (stkResK0 rk.1.1))).toProcessState)
    (hDisj0 : Disjoint (pref₀ (Fin.last (stkResK0 rk.1.1))).openSet (pref₀ (Fin.last (stkResK0 rk.1.1))).placed)
    (hInv1_0 : FullBand1Invariant (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last (stkResK0 rk.1.1))))
    (hNotB1_0 : ¬ ruleGloBand1LineOpenTrack hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀)
    (hNotHaz0 : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀)
    (hNotSubst0 : ¬ ruleExtBand2SubstOpen hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀)
    (hNotGraz0 : ¬ ruleExtBand2CornerGrazing hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀)
    (hHS0 : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm (stkResK0 rk.1.1) (pref₀ (Fin.last (stkResK0 rk.1.1))))
    (hPre0 : PreExtBoundAt hn M_dir RB2 (stkResK0 rk.1.1) (pref₀ (Fin.last (stkResK0 rk.1.1))))
    (hStk1_0 : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm
      (28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) *
        ((330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2))
      (stkResK0 rk.1.1) (pref₀ (Fin.last (stkResK0 rk.1.1))))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      ∀ k' ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c,
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k' c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWinK : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 (stkResK0 rk.1.1) c ≤
        concreteQSlCell hn M_dir RB2 rk.1.2.1 c)
    (hRoot0 : rk.1.1.root ∉ (pref₀ (Fin.last (stkResK0 rk.1.1))).placed)
    (P_old P_new : Finset (Fin rk.1.1.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin rk.1.1.pathLen => rk.1.1.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hPlEq : rk.1.1.template.nonRootPlacedSlots = (P_old ∪ P_new).image (midSlot (m := rk.1.1.pathLen)))
    (hDisjFO : Disjoint rk.1.1.template.nonRootOpenSlots (P_new.image (midSlot (m := rk.1.1.pathLen))))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin rk.1.1.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (rk.1.1.template.region i)) ∧
      stkResK0 rk.1.1 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (rk.1.1.template.region i)))
    (hCardPlS1 :
      let S1 := rk.1.1.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => rk.1.1.template.sig i d = true
      rk.1.1.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac)
    (hPNewLePl : P_new.card ≤ rk.1.1.template.nonRootPlacedSlots.card)
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (hAWin : ∀ t : Fin (rk.1.2.1 - stkResK0 rk.1.1),
      (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur (stkResK0 rk.1.1 + t.1) ⊆ A_win)
    (hASub : A_win ⊆ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur (stkResK0 rk.1.1))
    (hFNe : ∀ c ∈ A_win, ((pref₀ (Fin.last (stkResK0 rk.1.1))).openSet ∩
      (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c).Nonempty)
    (L_lo L_mid : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (p_c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℝ)
    (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin (rk.1.2.1 - stkResK0 rk.1.1) → PaperBand1LineIdx n certScheduleBaseActual.R0 → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin (rk.1.2.1 - stkResK0 rk.1.1) → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (s1Slot : Fin m_l1 → Fin (2 * rk.1.1.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ rk.1.1.template.nonRootOpenSlots ∧ rk.1.1.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (hS1Zero : stkResK0 rk.1.1 = 0 → ∀ i ∈ rk.1.1.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx certScheduleBaseActual.R0,
      rk.1.1.template.sig i d_i = true → ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i)
    (hS1Pos : stkResK0 rk.1.1 ≠ 0 → m_l1 = 0)
    (Base_good : Finset (Fin (2 * rk.1.1.pathLen + 1) → Fin n × Fin n))
    (hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk rk.1.1).filter fun f =>
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin rk.1.1.pathLen)), IsSlotActiveAt (pref₀ (Fin.last (stkResK0 rk.1.1))) P_old i (f i)) ∧
      ¬ IsStkBaseBad (pref₀ (Fin.last (stkResK0 rk.1.1))) P_new f)
    (hBgK0 : stkResK0 rk.1.1 ≠ 0 → ∀ f ∈ Base_good, ∀ i ∈ rk.1.1.template.nonRootOpenSlots,
      siteStateSig (pref₀ (Fin.last (stkResK0 rk.1.1))) (f i) = rk.1.1.template.sig i)
    {K_fac B_inv C_e0 C_sav0 C_lo_loss C_lo_E C_lo_Ep : ℝ}
    (hKfac1 : 1 ≤ K_fac) (hBinv1 : 1 ≤ B_inv) (hCe0_0_top : 0 ≤ C_e0) (hCsav0_top : 0 ≤ C_sav0)
    (hClo1 : 1 ≤ C_lo_loss) (hCloLeLoE : C_lo_loss ≤ C_lo_E) (hCloLeEp : C_lo_loss ≤ C_lo_Ep)
    (hCe0LeLoE : C_e0 ≤ C_lo_E) (hCsavLeEp : C_sav0 ≤ C_lo_Ep)
    (hInvProd :
      let S1 := rk.1.1.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => rk.1.1.template.sig i d = true
      (∀ i ∈ rk.1.1.template.nonRootPlacedSlots, 0 < concreteRhoCell n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * rk.1.1.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * rk.1.1.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ rk.1.1.template.nonRootPlacedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region e.1)) e.2) ≤ B_inv))
    (hPtFacLo : ∀ (j : Fin rk.1.1.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last (stkResK0 rk.1.1))) A_win),
      x ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (rk.1.1.template.region (midSlot j))) →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 (stkResK0 rk.1.1) (band3RegionResCell (rk.1.1.template.region (midSlot j))))
    (hWitSumLo : ∀ (e : Fin m_l1) f, f ∈ Base_good →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
      K_fac * concreteBeta1Cell M_dir n rk.1.2.1 (band3RegionResCell (rk.1.1.template.region (s1Slot e))) (s1Dir e))
    (hPtWtSum : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (hc : c ∈ A_win),
      ∀ (w : Fin n × Fin n) (hw : w ∈ (pref₀ (Fin.last (stkResK0 rk.1.1))).openSet ∩
        paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
      let hwA : seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
      (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
        (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 (stkResK0 rk.1.1) c))
    (hWitSumAll : ∀ (l : PaperBand1LineIdx n certScheduleBaseActual.R0) (excl : Finset (Fin n × Fin n)),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
      let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
        2 * (certMaxStageRate / (0.225 * certEpsDir))
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤
        C_b1_late * ((m₁ : ℝ) / (n : ℝ)))
    (hThinMax : ∀ v : Fin n × Fin n,
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      pLo (loThinCoord spec st₀ m₁ A_win v) ≤
        (m₁ : ℝ) * ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 + certAlphaDiscDerivMax) *
          Real.log (n : ℝ) / (n : ℝ)))
    (hPtSumMax : ∀ (u : Fin n × Fin n)
      (hu : u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last (stkResK0 rk.1.1))) A_win),
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
      let ε_win : ℝ := (n : ℝ) ^ (-(p.eta1 / (16 * (q.Mfac : ℝ)) / 2))
      (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu)) ≤ (2 * C_pt) * ε_win)
    (hGBSum : ∀ x : Fin n × Fin n, x ∉ (pref₀ (Fin.last (stkResK0 rk.1.1))).placed →
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let st₀ := pref₀ (Fin.last (stkResK0 rk.1.1))
      let m₁ := rk.1.2.1 - stkResK0 rk.1.1
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * ((330000 : ℝ) ^ p.Mstk + 2)
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
      let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
      let ε_win : ℝ := (n : ℝ) ^ (-(p.eta1 / (16 * (q.Mfac : ℝ)) / 2))
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤
      ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win)
    (hEnvS :
      let p := certScheduleBaseActual
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let k₀ := stkResK0 rk.1.1
      let k := rk.1.2.1
      let m₁ := k - k₀
      let st₀ := pref₀ (Fin.last k₀)
      let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
      let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
        L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
        0 < μ_grid.prob s →
        k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
        SeqGridGoodDensAll hmLe ρ_min s ∧
        (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
            1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
        (∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v))
    (hRates :
      let p := certScheduleBaseActual
      let d : ℕ := q.Mfac + 2
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * ((330000 : ℝ) ^ p.Mstk + 2)
      let C_w : ℝ := max 64 C_stk1
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
      let B_pt : ℝ := max 1 (2 * C_pt)
      let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
      let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
      let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
      let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
      let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
      let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
      let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
      let scaleRej : ℝ := (1 / 2 : ℝ) * K_sl * (D : ℝ)
      let wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) scaleRej)
      let C_S : ℝ := K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) +
        C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1)
      let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
      let δ : ℝ := γ / 2
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let r := rk.1.1
      let k₀ := stkResK0 r
      let k := rk.1.2.1
      let m₁ := k - k₀
      let S1 := r.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      let V : ℝ := P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
      let G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
      let S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
      ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win ∧
      (m₁ : ℝ) / (n : ℝ) ≤ ε_win ∧
      ε_win ≤ 1 ∧
      S_sav ≤ C_sav0 * ε_win * V ∧
      (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) *
        (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * V ≤ S_sav) ∧
      (C_pin_pref * (3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V ≤ S_sav / (RB2 : ℝ)) ∧
      (C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V ≤ S_sav / (RB2 : ℝ)) ∧
      ((C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V ≤ S_sav / (RB2 : ℝ)) ∧
      (C_pin_pref * (4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (C_pin_pref * (8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav) ∧
      (50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
        ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) ≤ C_lo_loss) ∧
      (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_lo_E) ∧
      (C_lo_loss * ε_win * V ≤ (1 / 64 : ℝ) * G) ∧
      (kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d ≤ (1 / 36 : ℝ) * G))
    (hBase0 :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let r := rk.1.1
      let k₀ := stkResK0 r
      let k := rk.1.2.1
      let m₁ := k - k₀
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      let S1 := r.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      (∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
        C_e0 * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k))
    (hMean0 :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let r := rk.1.1
      let k₀ := stkResK0 r
      let k := rk.1.2.1
      let m₁ := k - k₀
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      |(∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) -
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤
        (1 / 8 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k)
    (hColl0 :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let r := rk.1.1
      let k₀ := stkResK0 r
      let k := rk.1.2.1
      let m₁ := k - k₀
      let st₀ := pref₀ (Fin.last k₀)
      let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
      let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
        seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
        (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
      let B_pt : ℝ := max 1 (2 * C_pt)
      let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
      let S1 := r.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
      let P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
      let V : ℝ := P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
      ∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_base →
        (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
        (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
        (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V) :
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
    let r := rk.1.1
    let k₀ := stkResK0 r
    let k := rk.1.2.1
    let m₁ := k - k₀
    let st₀ := pref₀ (Fin.last k₀)
    let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
    let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
    ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
      (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
      (E_lo E'_lo : Fin (8 + 1) → ℝ),
      (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
      (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
      (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
      (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
      (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 36 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
      (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
      ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 8 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
      (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
        0 < μ_grid.prob s →
        k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
        ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
        ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
        hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
          (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
          stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
            (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2)) := by
  let p := certScheduleBaseActual
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 100) hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 100) hn100)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one hn3
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  let d : ℕ := q.Mfac + 2
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
  let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_stk
  let C_w : ℝ := max 64 C_stk1
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let B_pt : ℝ := max 1 (2 * C_pt)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
  let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
  let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
  let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
  let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
  let scaleRej : ℝ := (1 / 2 : ℝ) * K_sl * (D : ℝ)
  let wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) scaleRej)
  let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  let δ : ℝ := γ / 2
  let ε_win : ℝ := (n : ℝ) ^ (-δ)
  let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
  let N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let r := rk.1.1
  let k₀ := stkResK0 r
  let k := rk.1.2.1
  let m₁ := k - k₀
  let st₀ := pref₀ (Fin.last k₀)
  let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
  let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
    L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
  let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
  let S1 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  let S0 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false
  let P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  let V : ℝ := P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
  let G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
  let S_sav : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
  rcases hRates with ⟨hm₁LogDivN, hm₁DivEps, hEpsLe1, hSavLeEps, hBaseNEFac, hPinLowSav, hPinB1Sav,
    hCollSav, hPinAnySav, hPinColSav, hPinGBSav, hCloBody, hEpToELo, hLossTo64, hKvCore⟩
  have hk0Lt : k₀ < k := rk.2.2.1
  have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj (congrArg Fin.val h)))
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hVScale0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
    stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k
  have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun i hi => (hInvProd.1 i hi).le)
    (Finset.prod_nonneg fun e he => (hInvProd.2.1 e he).le)
  have hV0 : 0 ≤ V := mul_nonneg hPfac0 hVScale0
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCw0 : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 _)
  have hKfac0 : (0 : ℝ) ≤ K_fac := le_trans zero_le_one hKfac1
  have hCpt0 : (0 : ℝ) ≤ C_pt := by dsimp only [C_pt]; positivity
  have hCb10 : (0 : ℝ) ≤ C_b1_late := by dsimp only [C_b1_late]; have := certMaxStageRate_pos; unfold certEpsDir; positivity
  have hCstk0 : (0 : ℝ) ≤ C_stk := by dsimp only [C_stk]; positivity
  have hCstk1_0 : (0 : ℝ) ≤ C_stk1 := by dsimp only [C_stk1]; positivity
  have hCgb0 : (0 : ℝ) ≤ C_gb := by dsimp only [C_gb]; have := p.C0_pos; have := p.eta1_pos; unfold certEpsDir; positivity
  have hCline0 : (0 : ℝ) ≤ C_line := by dsimp only [C_line]; unfold certEpsDir; positivity
  have hCd40 : (0 : ℝ) ≤ C_d4 := by dsimp only [C_d4]; positivity
  have hCth0 : (0 : ℝ) ≤ C_th := by dsimp only [C_th]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
  have hClo0 : (0 : ℝ) ≤ C_lo_loss := le_trans zero_le_one hClo1
  have hCloEp0 : (0 : ℝ) ≤ C_lo_Ep := le_trans hClo0 hCloLeEp
  have hEps0 : 0 ≤ ε_win := by dsimp only [ε_win]; positivity
  have hKsl0_top : 0 ≤ K_sl := by dsimp only [K_sl]; linarith [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hScaleRej0 : 0 ≤ scaleRej := mul_nonneg (mul_nonneg (by norm_num) hKsl0_top) (Nat.cast_nonneg _)
  have hWtMax0 : 0 ≤ wtMax := le_trans zero_le_one (le_max_left 1 _)
  have hL70 : 0 ≤ (egloL n) ^ (7 * q.Mfac) := pow_nonneg hLPos.le _
  have hBinv0 : 0 ≤ B_inv := le_trans zero_le_one hBinv1
  have hMicroBinv0 : 0 ≤ ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv := mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hBinv0
  have hCe0V0 : 0 ≤ C_e0 * V := mul_nonneg hCe0_0_top hV0
  have hEpsV0 : 0 ≤ ε_win * V := mul_nonneg hEps0 hV0
  have hEpsCe0V0 : 0 ≤ ε_win * (C_e0 * V) := mul_nonneg hEps0 hCe0V0
  have hSsav0 : 0 ≤ S_sav := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_top hL70) (Real.rpow_nonneg hnPos.le _)) hV0
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
  have hSavDivRB2 : S_sav / (RB2 : ℝ) ≤ S_sav := div_le_self hSsav0 hRB2Ge1
  change ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
    (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
    (E_lo E'_lo : Fin (8 + 1) → ℝ),
    (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
    (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
    (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
    (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
    (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 36 : ℝ) * G) ∧
    (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G) ∧
    ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 8 : ℝ) * G) ∧
    (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < μ_grid.prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
      ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
      ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
      hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
        (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
        stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2))
  let m_l0 : ℕ := S0.card
  let eS0 : Fin m_l0 ≃ {x // x ∈ S0} := S0.equivFin.symm
  let s0Slot : Fin m_l0 → Fin (2 * r.pathLen + 1) := fun e => (eS0 e).1.1
  let s0Dir : Fin m_l0 → PaperBand1DirIdx p.R0 := fun e => (eS0 e).1.2
  have hS0Mem : ∀ e : Fin m_l0, s0Slot e ∈ r.template.nonRootOpenSlots ∧ r.template.sig (s0Slot e) (s0Dir e) = false := fun e =>
    ⟨(Finset.mem_sigma.mp (eS0 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS0 e).2).2).2⟩
  have hCardMl1 : m_l1 ≤ S1.card := by
    have hInj' : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) := fun a b h =>
      hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
    calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
          rw [Finset.card_image_of_injective _ hInj', Finset.card_univ, Fintype.card_fin]
      _ ≤ S1.card := Finset.card_le_card fun _ hx => by
          rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
          exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
  have hDegBase : P_new.card + m_l1 + 2 ≤ d := Nat.add_le_add_right (le_trans (Nat.add_le_add hPNewLePl hCardMl1) hCardPlS1) 2
  have hDegBase1 : P_new.card + m_l1 + 1 ≤ d := le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hDegBase
  have hCardMl0 : (m_l0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (D : ℝ) := by
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
    have hS0Le : m_l0 ≤ (2 * p.Mstk + 1) * D := by
      dsimp only [m_l0, S0]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
        _ = r.template.nonRootOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
    exact_mod_cast hS0Le
  let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
  let openPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => r.template.nonRootOpenSlots.image f
  let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
  let excl1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
  let reqLine0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → PaperBand1LineIdx n p.R0 := fun f e₀ => band1LineOfPtDir (s0Dir e₀) (f (s0Slot e₀))
  let excl0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l0 → Finset (Fin n × Fin n) := fun f e₀ => {f (s0Slot e₀)}
  let candWit1 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (excl1 f e)
  let candWit0 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e₀ : Fin m_l0) => seqGridCandWit spec st₀ m₁ (reqLine0 f e₀) (excl0 f e₀)
  let mustPts := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    placedNewPts f ∪ realWitPts seqGridWitRealPt w
  let I_base := (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
    (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
  have hBgSubAct : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i (f i) := fun f hf => by
    rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩; exact Finset.mem_filter.mpr ⟨hG, hA⟩
  have hBgGeo : ∀ f ∈ Base_good, Function.Injective f ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st₀.openSet) ∧
      (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
       ∀ j ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ j → p.R0 < bdyLineHeight (f i, f j)) := fun f hf => by
    rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, _⟩
    refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun i _ j _ hne => (Finset.mem_filter.mp hG).2.2.2.2.1 i j hne⟩
    have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, fun j hj => absurd hj (Finset.notMem_empty j)⟩)
    dsimp only [IsSlotActiveAt] at hAi
    rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF)] at hAi
    exact hAi
  have hBaseNE : ∀ A' : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))), A'.Nonempty → A'.card ≤ d →
      (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
        ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) ≤ S_sav := fun A' hA' hCard => by
    have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
      hm hmRB2LeN hRB2955 hCstk1_0 q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
      (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win
      (loWitCoord spec st₀ m₁ A_win false) (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
      s1Slot s1Dir hS1Mem hS1Inj Base_good hBgSubAct pLo hpLo0 hKfac1
      hPtFacLo hWitSumLo hBinv1 hInvProd A' hA'
    have hIeq : I_base = (Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
        (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
      ext fw; simp only [I_base, Finset.mem_filter, placedNewPts]
      exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
    have hEdEq : ∀ fw ∈ I_base, seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 =
        ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hA'.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hA'.choose)) := fun fw _ => by
      ext a; unfold seqGridLoBaseEdge; simp only [placedNewPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
      constructor
      · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
        · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
    let edgeR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then loWitCoord spec st₀ m₁ A_win false (Sum.inl (fw.1 (midSlot j.1))) h else hA'.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then loWitCoord spec st₀ m₁ A_win false (fw.2 e) h else hA'.choose))
    have hSumEq : (∑ fw ∈ I_base.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2),
          ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 \ A', pLo i) =
        ∑ fw ∈ ((Base_good.sigma fun f => distinctWitTuples (candWit1 f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
          (fun fw => A' ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A', pLo i := by
      refine Finset.sum_congr ?_ fun fw hfw => by rw [hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
      ext fw; simp only [Finset.mem_filter, ← hIeq]; exact and_congr_right fun hfw => by rw [hEdEq fw hfw]
    rw [hSumEq]
    have hAC : (A'.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hCard) _
    have hCwP : C_w ^ r.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left 64 C_stk1)) hPathLe
    refine le_trans hB ?_
    have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)
    have hM1 := mul_le_mul (mul_le_mul_of_nonneg_left hAC h2K0) hCwP (pow_nonneg hCw0 _) (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg _) _))
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hMicroBinv0) hV0
    exact le_trans ((le_of_eq (by ring)).trans (hM2.trans_eq (by ring))) hBaseNEFac
  -- All 6 pinning bounds from `stkRes_lo_pin_bundle`:
  rcases stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hCstk1_0
      q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj
      Base_good hBgSubAct pLo hpLo0 hKfac1 hBinv1 hPtFacLo hWitSumLo
      hInvProd with
    ⟨hPinB1Raw, hPinPtRaw, hPinLowRaw, hPinAnyRaw, hPinColRaw, hPinGBRaw, _⟩
  -- Instantiate ALL 8 loss families `(I_0..I_7, wt_0..wt_7, ed_0..ed_7)` and their exact bounds via our 6 polymorphic masters!
  -- **Loss 0 (`D1` thinning)**:
  have hL0 := seqGrid_lossD1_partialExpect_le (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good s1Slot s1Dir
    pLo hpLo0 (B_thin := C_th * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinPt := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCth0 hEps0)
    hCe0V0 hSsav0 hSsav0 hSsav0
    (fun v => le_trans (hThinMax v) (by
      have hEq : (m₁ : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) / (n : ℝ)) = C_th * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by dsimp [C_th]; ring
      rw [hEq]; exact mul_le_mul_of_nonneg_left hm₁LogDivN hCth0))
    hDegBase1 hBase0 hBaseNE
    (fun i hi u => le_trans (hPinPtRaw i hi u) (le_trans hPinB1Sav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_0 := I_base.sigma fun fw => openPts fw.1 ∪ mustPts fw.1 fw.2
  let ed_0 : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), Fin n × Fin n) →
      Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => insert (loThinCoord spec st₀ m₁ A_win x.2) (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
  -- **Loss 1 (`D2_one`)**:
  let L_fam1 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e : Fin m_l1 => (s1Slot e, s1Dir e)
  let extraWits_1 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (Finset.univ : Finset (Fin m_l1)).biUnion fun e => (candWit1 f e).erase (w e)
  have hL1 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam1
    (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e, _, rfl⟩; exact Finset.mem_union_left _ (hS1Mem e).1)
    extraWits_1 (fun f hf w u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨e, _, huE⟩
      rcases Finset.mem_erase.mp huE with ⟨hNe, hIn⟩
      refine ⟨(s1Slot e, s1Dir e), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e' h1 h2 => ?_⟩
      have hEqE : e = e' := hS1Inj (Prod.ext h1 h2); exact hEqE ▸ hNe)
    (wtC := (m_l1 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10 hEps0) hCe0V0 hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10))
    hDegBase1 hBase0 hBaseNE
    (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_1 := I_base.sigma fun fw => ((extraWits_1 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 2 (`D2_zero`)**:
  let L_fam2 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) := Finset.univ.image fun e₀ : Fin m_l0 => (s0Slot e₀, s0Dir e₀)
  let extraWits_2 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (Finset.univ : Finset (Fin m_l0)).biUnion fun e₀ => candWit0 f e₀
  have hL2 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam2
    (fun sd hsd => by rcases Finset.mem_image.mp hsd with ⟨e₀, _, rfl⟩; exact Finset.mem_union_left _ (hS0Mem e₀).1)
    extraWits_2 (fun f _ w u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨e₀, _, hIn⟩
      refine ⟨(s0Slot e₀, s0Dir e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _), hIn, fun e h1 h2 => by
        have hT := (hS1Mem e).2; have hF := (hS0Mem e₀).2; rw [← h1, ← h2, hF] at hT; cases hT⟩)
    (wtC := (m_l0 : ℝ)) (Nat.cast_nonneg _) pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10 hEps0) hCe0V0 hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10))
    hDegBase1 hBase0 hBaseNE
    (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_2 := I_base.sigma fun fw => ((extraWits_2 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 3 (`D2_rej`)**:
  let otherLines := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (pt : Fin n × Fin n) =>
    ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).image fun d_i => band1LineOfPtDir d_i pt).filter fun l =>
      st₀.lineState l = 0 ∧ (∀ e : Fin m_l1, reqLine1 f e ≠ l) ∧ (∀ e₀ : Fin m_l0, reqLine0 f e₀ ≠ l)
  let extraPairs_3 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (mustPts f w).biUnion fun pt => (otherLines f pt).biUnion fun l =>
      let Ω := seqGridCandWit spec st₀ m₁ l {pt}
      Ω.biUnion fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)
  have hL3 := seqGrid_lossD2Rej_partialExpect_le hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) otherLines
    (fun f _ pt l hl => by
      rcases Finset.mem_filter.mp hl with ⟨hlImg, _, hNe1, _⟩
      rcases Finset.mem_image.mp hlImg with ⟨d_i, _, rfl⟩
      exact ⟨mem_latticeLinePts_band1LineOfPtDir d_i pt, fun e => (hNe1 e).symm⟩)
    scaleRej hScaleRej0 pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10 hEps0) hCe0V0 hSsav0 hSsav0 hSsav0
    (fun l => le_trans (hWitSumAll l ∅) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10))
    hDegBase hBase0 hBaseNE
    (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_right _ hi) l) (le_trans hPinB1Sav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_3 := I_base.sigma fun fw => ((extraPairs_3 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  -- **Loss 4 (`D34_self`)**:
  have hL4 := seqGrid_lossD34Self_partialExpect_le (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new hDisjFO Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, fun i hi j hj hne => (hBgGeo f hf).2.2 i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) hne⟩)
    s1Slot s1Dir (fun e => (hS1Mem e).1) pLo hpLo0 (B_ptMax := (2 * C_pt) * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinPt := S_sav)
    (mul_nonneg (mul_nonneg zero_le_two hCpt0) hEps0) hCe0V0 hSsav0 hSsav0 hPtSumMax
    hDegBase1 hBase0 hBaseNE
    (fun i hi u => le_trans (hPinPtRaw i (Finset.mem_union_left _ hi) u) (le_trans hPinB1Sav hSavDivRB2))
  let I_4 := I_base.sigma fun fw => (((openPts fw.1).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- **Loss 5 (`D34_old`, active only when `k₀ > 0`, empty at `k₀ = 0`)**:
  let extraPred_5 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w₁ : Fin n × Fin n) =>
    k₀ ≠ 0 ∧ w₁ ∈ seqGridActiveOpen spec st₀ A_win ∧ w₁ ∉ openPts f ∧ w₁ ≠ r.root ∧
    ∃ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)),
      w₁ ≠ f i ∧ ∃ u ∈ st₀.placed, u ≠ f i ∧ u ≠ w₁ ∧ Collinear (Process.toZ u) (Process.toZ w₁) (Process.toZ (f i))
  let extraWits_5 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) =>
    ((seqGridActiveOpen spec st₀ A_win).filter (extraPred_5 f)).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
  let I_5 := I_base.sigma fun fw => ((extraWits_5 fw.1).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  let ed_single : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × Bool) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => (if h : seqGridWitActive spec st₀ A_win x.2.1 then {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h} else ∅) ∪
      seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2
  have hL5 : (∑ x ∈ I_5, (1 : ℝ) * ∏ i ∈ ed_single x, pLo i) ≤ (2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) * (C_e0 * V) ∧
      ∀ A : Finset _, A.Nonempty → (∑ x ∈ I_5.filter (fun x => A ⊆ ed_single x), (1 : ℝ) * ∏ i ∈ ed_single x \ A, pLo i) ≤
        (d : ℝ) * max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav + ((2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win)) * S_sav := by
    by_cases hk0Z' : k₀ = 0
    · have hEmp5 : I_5 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).1 with ⟨w₁, hw₁, _⟩
        exact (Finset.mem_filter.mp hw₁).2.1 hk0Z'
      rw [hEmp5]; simp only [Finset.sum_empty, Finset.filter_empty]
      have h5Coef0 : 0 ≤ (2 * (r.pathLen : ℝ) + 1) * (((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) :=
        mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one)
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) (mul_nonneg zero_le_two hCpt0)) hEps0)
      refine ⟨mul_nonneg h5Coef0 hCe0V0,
        fun _ _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg h5Coef0 hSsav0)⟩
    · have hm0 : m_l1 = 0 := hS1Pos hk0Z'
      clear I_4 hL4 I_3 hL3 extraPairs_3 otherLines I_2 hL2 extraWits_2 L_fam2 I_1 hL1 extraWits_1 L_fam1 I_0 ed_0 hL0 hColl0
      subst hm0
      have hNotBad5 : ∀ f ∈ Base_good, Function.Injective f ∧
          (∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i ∉ st₀.placed) ∧
          ∀ j ∈ P_new, ∀ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), i ≠ midSlot j →
            ∀ u ∈ st₀.placed, u ≠ f i → u ≠ f (midSlot j) → ¬ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i)) := fun f hf => by
        rcases Finset.mem_filter.mp (hBgSub hf) with ⟨hG, hA, hNB⟩
        refine ⟨(Finset.mem_filter.mp hG).2.1, fun i hi => ?_, fun j hj i _ hne u hu hui huj hCol => hNB (Or.inl ⟨j, hj, i, hne, u, hu, hui, huj, hCol⟩)⟩
        have hOpen : f i ∈ st₀.openSet := by
          have hAi := hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by rcases Finset.mem_union.mp hi with h1 | h2; exact (Finset.mem_filter.mp h1).2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [midSlot]), fun j hj => absurd hj (Finset.notMem_empty j)⟩)
          dsimp only [IsSlotActiveAt] at hAi
          rw [if_neg (fun ⟨j, hjO, hEq⟩ => by
            rcases Finset.mem_union.mp hi with hiOp | hiNew
            · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2; rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
              have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this; rw [(Finset.mem_filter.mp this).2] at hF; cases hF
            · rcases Finset.mem_image.mp hiNew with ⟨j', hjN, hEq'⟩
              exact Finset.disjoint_left.mp hDisjP hjO (hMidInj (hEq.symm.trans hEq'.symm) ▸ hjN))] at hAi
          exact hAi
        exact Finset.disjoint_left.mp hDisj0 hOpen
      have hIbase5 : ∀ fw, fw ∈ I_base ↔
          fw.1 ∈ Base_good ∧
          ∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win := fun fw => by
        simp only [I_base, placedNewPts, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset]
        exact ⟨fun ⟨⟨h1, _, _⟩, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, h2, fun e => Fin.elim0 e⟩⟩
      exact seqGrid_lossD34Old_partialExpect_le_gen (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good hNotBad5 extraPred_5
        (fun f _ w₁ hw₁ => by
          rcases hw₁ with ⟨_, hAct, hNO, _, i, hi, hne, u, hu, hui, huw, hCol⟩
          exact ⟨hAct, hNO, i, hi, hne, u, hu, hui, huw, hCol⟩)
        pLo hpLo0 (B_gbSum := ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinGB := S_sav)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) (mul_nonneg zero_le_two hCpt0)) hEps0)
        hCe0V0 hSsav0 hSsav0 hGBSum hDegBase1
        I_base hIbase5 hBase0
        hBaseNE
        (fun i hi w₁ ⟨_, _, _, hwAct, _, hw1NR, _⟩ => by
          have hw1Open : w₁ ∈ st₀.openSet := by
            rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hwAct with ⟨_, hwC⟩
            exact (Finset.mem_inter.mp hwC).1
          exact le_trans (hPinGBRaw i hi w₁ (Finset.disjoint_left.mp hDisj0 hw1Open) hw1NR) hPinGBSav)
        I_5 (fun x => by
          simp only [I_5, extraWits_5, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, and_true]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩)
        ed_single (fun _ => rfl)
  -- **Loss 6 (`D34_new`)**:
  let U_ext := seqGridActiveOpen spec st₀ A_win \ {r.root}
  let ptSet := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    openPts f ∪ mustPts f w
  let extraPairs_6 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    (ptSet f w).biUnion fun pt => U_ext.biUnion fun w₁ =>
      (U_ext.filter fun w₂ => w₁ ≠ w₂ ∧ w₁ ≠ pt ∧ w₂ ≠ pt ∧ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ pt) ∧ True).image fun w₂ =>
        ((Sum.inl w₁ : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), (Sum.inl w₂ : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁))
  have hL6 := seqGrid_lossD34New_partialExpect_le hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB2Graz
    hBetaCap hCstk1_0 hk0LtN hDisj0 hInv1_0
    hNotB1_0 hNotSubst0 hNotGraz0 hHS0 hStk1_0 (fun c hL hEx => hQSlLo c hL k₀ hEx) hMomMicro hMomBdy
    A_win hASub {r.root} (fun _ _ => True) (fun _ _ h => h) r.template.nonRootOpenSlots P_new hDisjFO Base_good hBgGeo
    (fun f hf j₁ hj1 j₂ hj2 hne i _ h1 h2 hCol => (Finset.mem_filter.mp (hBgSub hf)).2.2 (Or.inr ⟨j₁, hj1, j₂, hj2, hne, i, h1, h2, hCol⟩))
    s1Slot s1Dir (fun e => (hS1Mem e).1)
    (fun f hf e₁ e₂ hne => stkGeo_band1Line_ne_of_ne hn hm (Finset.mem_filter.mp (hBgSub hf)).1 (fun h => hne (hS1Inj h)))
    pLo hpLo0 (B_w := 2 * C_pt * (m₁ : ℝ)) (E_base := C_e0 * V) (E'_base := S_sav)
    (B_pinAny := S_sav) (B_pinLow := S_sav / (RB2 : ℝ)) (B_pinB1 := S_sav / (RB2 : ℝ)) (B_pinColPair := S_sav) (B_collWit := S_sav / (RB2 : ℝ))
    (mul_nonneg (mul_nonneg zero_le_two hCpt0) (Nat.cast_nonneg _)) hCe0V0 hSsav0 hSsav0
    (div_nonneg hSsav0 (Nat.cast_nonneg _)) (div_nonneg hSsav0 (Nat.cast_nonneg _)) hSsav0 (div_nonneg hSsav0 (Nat.cast_nonneg _))
    hPtWtSum hDegBase hBase0 hBaseNE
    (fun i hi w₁ w₂ hne _ => le_trans (hPinAnyRaw i hi w₁ w₂ hne) hPinAnySav)
    (fun i hi w₁ w₂ hne hLow => le_trans (hPinLowRaw i hi w₁ w₂ hne hLow) hPinLowSav)
    (fun i hi l => le_trans (hPinB1Raw i (Finset.mem_union_left _ hi) l) hPinB1Sav)
    (fun j₁ hj1 i₂ hi2 hne w₂ hw2 => le_trans (hPinColRaw j₁ hj1 i₂ hi2 hne w₂ (Finset.notMem_singleton.mp hw2)) hPinColSav)
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) hCollSav)
  let I_6 := I_base.sigma fun fw => ((extraPairs_6 fw.1 fw.2).filter fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  -- **Loss 7 (`D5` preClosedEvent, active only when `k₀ > 0`, empty at `k₀ = 0`)**:
  let L_fam7 : Finset (Fin (2 * r.pathLen + 1) × PaperBand1DirIdx p.R0) :=
    (r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) ×ˢ (Finset.univ : Finset (PaperBand1DirIdx p.R0))
  let extraWits_7 := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    if k₀ = 0 then ∅ else
      (r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).biUnion fun i =>
        ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).filter fun d_i => st₀.lineState (band1LineOfPtDir d_i (f i)) = 1).biUnion fun d_i =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir d_i (f i)) {f i}
  have hL7 := seqGrid_lossSingleBand1_partialExpect_le (d_max := d) hn st₀ A_win r.template.nonRootOpenSlots P_new Base_good
    (fun f hf => ⟨(hBgGeo f hf).1, (hBgGeo f hf).2.2⟩) s1Slot s1Dir (fun e => (hS1Mem e).1) L_fam7
    (fun sd hsd => (Finset.mem_product.mp hsd).1) extraWits_7
    (fun f _ w u hu => by
      dsimp only [extraWits_7] at hu; split_ifs at hu with hkZ
      · exact absurd hu (Finset.notMem_empty _)
      · rcases Finset.mem_biUnion.mp hu with ⟨i, hi, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨d_i, _, hIn⟩
        refine ⟨(i, d_i), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hIn, fun e => by
          have hm0 := hS1Pos hkZ; exact Fin.elim0 (hm0 ▸ e)⟩)
    (wtC := 1) zero_le_one pLo hpLo0 (B_b1 := C_b1_late * ε_win) (E_base := C_e0 * V) (E'_base := S_sav) (B_pinB1 := S_sav) (B_collWit := S_sav)
    (mul_nonneg hCb10 hEps0) hCe0V0 hSsav0 hSsav0 hSsav0
    (fun f _ sd _ => le_trans (hWitSumAll _ _) (mul_le_mul_of_nonneg_left hm₁DivEps hCb10))
    hDegBase1 hBase0 hBaseNE
    (fun i hi l => le_trans (hPinB1Raw i hi l) (le_trans hPinB1Sav hSavDivRB2))
    (fun e₀ I_sub hS hR hU => le_trans (hColl0 e₀ I_sub hS hR hU) (le_trans hCollSav hSavDivRB2))
  let I_7 := I_base.sigma fun fw => ((extraWits_7 fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
  -- Embed all 8 loss families into `StkLoLossIdx n p.R0 r.pathLen m₁ m_l1` and compile via `compile_seqGrid_lower_base_and_losses`!
  let ed_dbl : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
      (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ × SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) × (Bool × Bool)) →
      Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun x => (if h1 : seqGridWitActive spec st₀ A_win x.2.1.1 then {loWitCoord spec st₀ m₁ A_win x.2.2.1 x.2.1.1 h1} else ∅) ∪
      ((if h2 : seqGridWitActive spec st₀ A_win x.2.1.2 then {loWitCoord spec st₀ m₁ A_win x.2.2.2 x.2.1.2 h2} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
  let I_loss : Fin 8 → Finset (StkLoLossIdx n p.R0 r.pathLen m₁ m_l1) :=
    ![I_0.image Sum.inl,
      I_1.image (Sum.inr ∘ Sum.inl),
      I_2.image (Sum.inr ∘ Sum.inl),
      I_3.image (Sum.inr ∘ Sum.inr),
      I_4.image (Sum.inr ∘ Sum.inl),
      I_5.image (Sum.inr ∘ Sum.inl),
      I_6.image (Sum.inr ∘ Sum.inr),
      I_7.image (Sum.inr ∘ Sum.inl)]
  let wt_loss : Fin 8 → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → ℝ :=
    ![fun _ => (1 : ℝ), fun _ => (m_l1 : ℝ), fun _ => (m_l0 : ℝ), fun _ => scaleRej,
      fun _ => (1 : ℝ), fun _ => (1 : ℝ), fun _ => (1 : ℝ), fun _ => (1 : ℝ)]
  let edge_loss : Fin 8 → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
    fun _ x => match x with
      | Sum.inl y => ed_0 y
      | Sum.inr (Sum.inl y) => ed_single y
      | Sum.inr (Sum.inr y) => ed_dbl y
  let edgeBase := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
    seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
  rcases compile_seqGrid_lower_base_and_losses_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
    (m_l1 := m_l1) (K_loss := 8) (d_max := d) Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    placedNewPts (fun f _ => le_trans (Nat.add_le_add_right Finset.card_image_le m_l1) (le_trans (Nat.le_add_right _ 2) hDegBase))
    reqLine1 excl1 I_loss wt_loss (fun j _ _ => by fin_cases j; exact zero_le_one; exact Nat.cast_nonneg _; exact Nat.cast_nonneg _; exact hScaleRej0; exact zero_le_one; exact zero_le_one; exact zero_le_one; exact zero_le_one)
    edge_loss (fun j a ha => by
      have hCardB : ∀ f ∈ Base_good, ∀ w, (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts f) w).card ≤ P_new.card + m_l1 := fun _ _ _ =>
        le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (Nat.add_le_add_right Finset.card_image_le _)
      fin_cases j
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right (hCardB _ hfB y.1.2) 1) hDegBase1)
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)))) (by rw [← Nat.add_assoc, Nat.add_comm (1 + 1)]; exact hDegBase))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)))) (by rw [← Nat.add_assoc, Nat.add_comm (1 + 1)]; exact hDegBase))
      · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hfB := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1).1
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add (by show _ ≤ 1; split_ifs <;> simp) (hCardB _ hfB y.1.2)) (by rw [Nat.add_comm 1]; exact hDegBase1))) with
    ⟨H_lo, w_lo, hCompW0, hCompDeg, hCompPE0_raw, hCompPELoss_raw, hCompEval⟩
  have hCompPE0 : ∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
      (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
      partialExpect pLo (H_lo 0) (w_lo 0) A =
        ∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), (1 : ℝ) * ∏ i ∈ edgeBase fw \ A, pLo i := fun pLo A =>
    (hCompPE0_raw I_base edgeBase (fun fw => by
      simp only [I_base, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, candWit1, placedNewPts, and_assoc]) (fun _ => rfl) pLo A).trans
      (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
  have hCompPELoss : ∀ (j : Fin 8) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
      (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
      partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
        ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i := fun j pLo A =>
    (hCompPELoss_raw j pLo A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
  -- Uniform `E_lo` & `E'_lo` envelopes for ALL 9 lower polynomials (`E'_lo j ≤ E_lo j` via `hEpToELo`!):
  let E_lo : Fin (8 + 1) → ℝ := fun _ => C_lo_E * V
  let E'_lo : Fin (8 + 1) → ℝ := fun _ => C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
  have hE'0 : ∀ j : Fin (8 + 1), 0 ≤ E'_lo j := fun _ => mul_nonneg (mul_nonneg (mul_nonneg hCloEp0 hL70) hEps0) hV0
  have hAllSlotsLe : ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
  have hMl1Le : (m_l1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast le_trans hCardMl1 (le_trans (Nat.le_add_left _ _) hCardPlS1)
  have hPNewLe : (P_new.card : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 := by exact_mod_cast le_trans hPNewLePl (le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1))
  have hPathLeR : 2 * (r.pathLen : ℝ) + 1 ≤ K_sl := by dsimp [K_sl]; have : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := (by exact_mod_cast hPathLe); linarith [show (0 : ℝ) ≤ (q.Mfac : ℝ) by positivity]
  have hKptsLe : (2 * (r.pathLen : ℝ) + 1) + (m_l1 : ℝ) ≤ K_sl := by
    have : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
    dsimp [K_sl]; linarith
  have hKmpLe : (P_new.card : ℝ) + (m_l1 : ℝ) ≤ K_sl := by dsimp [K_sl]; linarith
  have hKptLe : ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ) ≤ K_sl := by
    dsimp [K_sl]; linarith
  have hMl1LeKsl : (m_l1 : ℝ) ≤ K_sl := by dsimp [K_sl]; linarith [show (0 : ℝ) ≤ 2 * (p.Mstk : ℝ) + 1 by positivity]
  have hAllLeKsl : ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ K_sl := by
    dsimp [K_sl]; linarith [show (0 : ℝ) ≤ (q.Mfac : ℝ) by positivity]
  have hPNewLeKsl : (P_new.card : ℝ) ≤ K_sl := by dsimp [K_sl]; linarith [show (0 : ℝ) ≤ (q.Mfac : ℝ) by positivity]
  have hMl1LeWt : (m_l1 : ℝ) ≤ wtMax := by
    have hS1Le : m_l1 ≤ (2 * p.Mstk + 1) * D := by
      have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
      have : S1.card ≤ (2 * p.Mstk + 1) * D := by
        dsimp only [S1]; rw [Finset.card_sigma]
        calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, D := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
          _ = r.template.nonRootOpenSlots.card * D := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * p.Mstk + 1) * D := Nat.mul_le_mul_right D hOpLe
      exact le_trans hCardMl1 this
    exact le_trans (by exact_mod_cast hS1Le) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMl0LeWt : (m_l0 : ℝ) ≤ wtMax := le_trans hCardMl0 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hScaleLeWt : scaleRej ≤ wtMax := le_trans (le_max_right _ _) (le_max_right _ _)
  have hOneLeWt : (1 : ℝ) ≤ wtMax := le_max_left _ _
  have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by
    have h1 : 1 ≤ D := by dsimp only [D]; rw [Fintype.card_coe]; exact (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).card_pos
    exact_mod_cast h1
  have hKsl1 : (1 : ℝ) ≤ K_sl := by dsimp only [K_sl]; linarith [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hDmax1 : (1 : ℝ) ≤ (d : ℝ) := by dsimp [d]; exact_mod_cast le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 q.Mfac)
  have hLFam1Card : (L_fam1.card : ℝ) ≤ K_sl * (D : ℝ) :=
    le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by simp))) (le_trans hMl1LeKsl (le_mul_of_one_le_right (by positivity) hD_pos))
  have hLFam2Card : (L_fam2.card : ℝ) ≤ K_sl * (D : ℝ) :=
    le_trans (Nat.cast_le.mpr (le_trans Finset.card_image_le (by simp)))
      (le_trans hCardMl0 (mul_le_mul_of_nonneg_right (by dsimp [K_sl]; linarith [show (0 : ℝ) ≤ (q.Mfac : ℝ) by positivity]) (Nat.cast_nonneg _)))
  have hLFam7Card : (L_fam7.card : ℝ) ≤ K_sl * (D : ℝ) := by
    have h1 : (L_fam7.card : ℝ) = ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (D : ℝ) := by
      dsimp only [L_fam7, D]; rw [Finset.card_product, Finset.card_univ]; push_cast; rfl
    rw [h1]; exact mul_le_mul_of_nonneg_right hAllLeKsl (Nat.cast_nonneg _)
  -- Helper to pull `partialExpect` of image sums back to `I_0..I_7`:
  have hPullSum : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
      (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
      (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (edL : StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (hEd : ∀ y, edL (emb y) = ed y) (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      [DecidablePred (fun a => A ⊆ edL a)] [DecidablePred (fun y => A ⊆ ed y)],
      (∑ a ∈ (I.image emb).filter (fun a => A ⊆ edL a), c * ∏ i ∈ edL a \ A, pLo i) =
      ∑ y ∈ I.filter (fun y => A ⊆ ed y), c * ∏ i ∈ ed y \ A, pLo i := fun emb hInj I c ed edL hEd A _ _ => by
    have hF : (I.image emb).filter (fun a => A ⊆ edL a) = (I.filter (fun y => A ⊆ ed y)).image emb := by
      ext a; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hA⟩; exact ⟨y, ⟨hy, hEd y ▸ hA⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hA⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (hEd y).symm ▸ hA⟩
    rw [hF, Finset.sum_image (fun a _ b _ h => hInj h)]
    exact Finset.sum_congr rfl fun y _ => by rw [hEd y]
  have hPullSumLe : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
      (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
      (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (edL : StkLoLossIdx n p.R0 r.pathLen m₁ m_l1 → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      (hEd : ∀ y, edL (emb y) = ed y) (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
      [DecidablePred (fun a => A ⊆ edL a)] [DecidablePred (fun y => A ⊆ ed y)] {B : ℝ},
      (∑ y ∈ I.filter (fun y => A ⊆ ed y), c * ∏ i ∈ ed y \ A, pLo i) ≤ B →
      (∑ a ∈ (I.image emb).filter (fun a => A ⊆ edL a), c * ∏ i ∈ edL a \ A, pLo i) ≤ B :=
    fun emb hInj I c ed edL hEd A _ _ _ hB => (hPullSum emb hInj I c ed edL hEd A).trans_le hB
  -- Unified algebraic inequalities for ALL 16 loss bounds (`8 × empty` + `8 × nonempty`)!
  have h2Cpt0 : 0 ≤ 2 * C_pt := mul_nonneg zero_le_two hCpt0
  have hKgbPt0 : 0 ≤ (K_ref : ℝ) * C_gb * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) h2Cpt0
  have hCd4Pt0 : 0 ≤ C_d4 * (2 * C_pt) ^ 2 := mul_nonneg hCd40 (sq_nonneg _)
  have hKlinPt0 : 0 ≤ (K_ref : ℝ) * C_line * (2 * C_pt) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCline0) h2Cpt0
  obtain ⟨C_S, hCS_def⟩ : ∃ x : ℝ, x = K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt +
      (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1) := ⟨_, rfl⟩
  rw [← hCS_def] at hCloBody
  have hCS1 : (1 : ℝ) ≤ C_S := by
    have hSum0 : 0 ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hCth0 hCb10) h2Cpt0) hKgbPt0) hCd4Pt0) hKlinPt0
    have hSum1 : (1 : ℝ) ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 := by
      linarith only [hSum0]
    have hKD1 : (1 : ℝ) ≤ K_sl * ((D : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hKsl1 (by linarith only [hD_pos])
    rw [hCS_def]; exact one_le_mul_of_one_le_of_one_le hKD1 hSum1
  have hCS0 : 0 ≤ C_S := by linarith only [hCS1]
  have hCe0_0 : 0 ≤ C_e0 := hCe0_0_top
  have hCsav0 : 0 ≤ C_sav0 := hCsav0_top
  have hKsl0 : 0 ≤ K_sl := by linarith only [hKsl1]
  have hD0R : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hDmax0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hRB20 : (0 : ℝ) ≤ (RB2 : ℝ) := Nat.cast_nonneg _
  have hKD_one : (1 : ℝ) ≤ K_sl * (D : ℝ) := one_le_mul_of_one_le_of_one_le hKsl1 hD_pos
  have hDK_one : (1 : ℝ) ≤ (D : ℝ) * K_sl := one_le_mul_of_one_le_of_one_le hD_pos hKsl1
  have hSumNN : ∀ (t : ℝ), t ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 →
      0 ≤ t → K_sl * (D : ℝ) * t ≤ C_S := fun t ht ht0 => by
    rw [hCS_def]
    have hKD : K_sl * (D : ℝ) ≤ K_sl * ((D : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hKsl0
    exact mul_le_mul hKD ht ht0 (mul_nonneg hKsl0 (add_nonneg hD0R zero_le_one))
  have hCS_th : K_sl * C_th ≤ C_S := le_trans
    ((le_mul_of_one_le_right (mul_nonneg hKsl0 hCth0) hD_pos).trans_eq (by ring))
    (hSumNN C_th (by linarith only [hCb10, h2Cpt0, hKgbPt0, hCd4Pt0, hKlinPt0]) hCth0)
  have hCS_b1 : K_sl * (D : ℝ) * C_b1_late ≤ C_S :=
    hSumNN C_b1_late (by linarith only [hCth0, h2Cpt0, hKgbPt0, hCd4Pt0, hKlinPt0]) hCb10
  have hCS_b1_alone : C_b1_late ≤ C_S := le_trans (le_mul_of_one_le_left hCb10 hKD_one) hCS_b1
  have hCS_pt : K_sl * (2 * C_pt) ≤ C_S := le_trans
    ((le_mul_of_one_le_right (mul_nonneg hKsl0 h2Cpt0) hD_pos).trans_eq (by ring))
    (hSumNN (2 * C_pt) (by linarith only [hCth0, hCb10, hKgbPt0, hCd4Pt0, hKlinPt0]) h2Cpt0)
  have hCS_gb : K_sl * ((K_ref : ℝ) * C_gb * (2 * C_pt)) ≤ C_S := le_trans
    ((le_mul_of_one_le_right (mul_nonneg hKsl0 hKgbPt0) hD_pos).trans_eq (by ring))
    (hSumNN ((K_ref : ℝ) * C_gb * (2 * C_pt)) (by linarith only [hCth0, hCb10, h2Cpt0, hCd4Pt0, hKlinPt0]) hKgbPt0)
  have hCS_d4 : K_sl * (C_d4 * (2 * C_pt) ^ 2) ≤ C_S := le_trans
    ((le_mul_of_one_le_right (mul_nonneg hKsl0 hCd4Pt0) hD_pos).trans_eq (by ring))
    (hSumNN (C_d4 * (2 * C_pt) ^ 2) (by linarith only [hCth0, hCb10, h2Cpt0, hKgbPt0, hKlinPt0]) hCd4Pt0)
  have hCS_line : K_sl * ((K_ref : ℝ) * C_line * (2 * C_pt)) ≤ C_S := le_trans
    ((le_mul_of_one_le_right (mul_nonneg hKsl0 hKlinPt0) hD_pos).trans_eq (by ring))
    (hSumNN ((K_ref : ℝ) * C_line * (2 * C_pt)) (by linarith only [hCth0, hCb10, h2Cpt0, hKgbPt0, hCd4Pt0]) hKlinPt0)
  have hCS_line_alone : (K_ref : ℝ) * C_line * (2 * C_pt) ≤ C_S :=
    le_trans (le_mul_of_one_le_left hKlinPt0 hKsl1) hCS_line
  clear hCS_def
  obtain ⟨P_lo, hPlo_def⟩ : ∃ x : ℝ, x = wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hCloBody' : 50 * P_lo * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) ≤ C_lo_loss := by
    rw [hPlo_def]; exact (le_of_eq (by ring)).trans hCloBody
  have hOneLeD2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (d : ℝ)]
  have hOneLeK3 : (1 : ℝ) ≤ K_sl ^ 3 + 1 := by linarith only [pow_nonneg hKsl0 3]
  have hOneLeDD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (D : ℝ)]
  have hPlo1 : (1 : ℝ) ≤ P_lo := by
    rw [hPlo_def]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeWt hOneLeD2) hOneLeK3) hOneLeDD2
  have hPlo0 : 0 ≤ P_lo := by linarith only [hPlo1]
  have hMonLePlo : ∀ (w' a' k' d' : ℝ), 0 ≤ w' → w' ≤ wtMax → 0 ≤ a' → a' ≤ (d : ℝ) ^ 2 + 1 →
      0 ≤ k' → k' ≤ K_sl ^ 3 + 1 → 0 ≤ d' → d' ≤ (D : ℝ) ^ 2 + 1 → w' * a' * k' * d' ≤ P_lo := fun w' a' k' d' hw0 hw ha0 ha hk0 hk hd0 hd => by
    rw [hPlo_def]
    exact mul_le_mul (mul_le_mul (mul_le_mul hw ha ha0 hWtMax0) hk hk0 (mul_nonneg hWtMax0 (le_trans zero_le_one hOneLeD2))) hd hd0
      (mul_nonneg (mul_nonneg hWtMax0 (le_trans zero_le_one hOneLeD2)) (le_trans zero_le_one hOneLeK3))
  clear hPlo_def
  have hSsavLeEpsL : S_sav ≤ C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 12)) ≤ ε_win := Real.rpow_le_rpow_of_exponent_le hn1 (by
      dsimp [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 66) q.Mfac_ge_66
      have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
      linarith [p.eta1_pos])
    dsimp only [S_sav]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (mul_nonneg hCsav0 hL70)) hV0
  have hFinEmpty : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V) + cB * S_sav → 0 ≤ cB →
      cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
      val ≤ C_lo_loss * ε_win * V := fun val cA cB hV hB0 hA hB => by
    have hSum : cA + cB * C_sav0 ≤ C_lo_loss := by
      refine le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0)) (le_trans ?_ hCloBody')
      have h50 : 0 ≤ 50 * P_lo := mul_nonneg (by norm_num) hPlo0
      calc 50 * P_lo * (C_S + 1) ^ 2 * C_e0 + 50 * P_lo * (C_S + 1) ^ 2 * C_sav0
          = (50 * P_lo) * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0) := by ring
        _ ≤ (50 * P_lo) * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) := mul_le_mul_of_nonneg_left (by linarith) h50
    calc val ≤ cA * (ε_win * V) + cB * (C_sav0 * ε_win * V) := by linarith [mul_le_mul_of_nonneg_left hSavLeEps hB0]
      _ = (cA + cB * C_sav0) * (ε_win * V) := by ring
      _ ≤ C_lo_loss * (ε_win * V) := mul_le_mul_of_nonneg_right hSum hEpsV0
      _ = C_lo_loss * ε_win * V := by ring
  have hFinNE : ∀ (val cA cB : ℝ), val ≤ cA * (ε_win * V) + cB * S_sav → 0 ≤ cA → 0 ≤ cB →
      cA ≤ 50 * P_lo * (C_S + 1) ^ 2 * C_e0 → cB ≤ 50 * P_lo * (C_S + 1) ^ 2 →
      val ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V := fun val cA cB hV hA0 hB0 hA hB => by
    have hSum : cA + cB * C_sav0 ≤ C_lo_Ep := by
      refine le_trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hCsav0)) (le_trans ?_ (le_trans hCloBody' hCloLeEp))
      have h50 : 0 ≤ 50 * P_lo := mul_nonneg (by norm_num) hPlo0
      calc 50 * P_lo * (C_S + 1) ^ 2 * C_e0 + 50 * P_lo * (C_S + 1) ^ 2 * C_sav0
          = (50 * P_lo) * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0) := by ring
        _ ≤ (50 * P_lo) * ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) := mul_le_mul_of_nonneg_left (by linarith) h50
    have hL7 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have hE1 : ε_win * V ≤ (egloL n) ^ (7 * q.Mfac) * ε_win * V :=
      (le_mul_of_one_le_left hEpsV0 hL7).trans_eq (by ring)
    calc val ≤ cA * ((egloL n) ^ (7 * q.Mfac) * ε_win * V) + cB * (C_sav0 * (egloL n) ^ (7 * q.Mfac) * ε_win * V) :=
          le_trans hV (add_le_add (mul_le_mul_of_nonneg_left hE1 hA0) (mul_le_mul_of_nonneg_left hSsavLeEpsL hB0))
      _ = (cA + cB * C_sav0) * ((egloL n) ^ (7 * q.Mfac) * ε_win * V) := by ring
      _ ≤ C_lo_Ep * ((egloL n) ^ (7 * q.Mfac) * ε_win * V) := mul_le_mul_of_nonneg_right hSum (mul_nonneg (mul_nonneg hL70 hEps0) hV0)
      _ = C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V := by ring
  have hdLeSq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hDmax0 hDmax1
  have hKslLeSq : K_sl ≤ K_sl ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hKsl0 hKsl1
  have hKslSqLeCube : K_sl ^ 2 ≤ K_sl ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hKsl1
  have hD_le : (d : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by linarith only [hdLeSq]
  have hK1_le : K_sl ≤ K_sl ^ 3 + 1 := by linarith only [hKslLeSq, hKslSqLeCube]
  have hK2_le : K_sl ^ 2 ≤ K_sl ^ 3 + 1 := by linarith only [hKslSqLeCube]
  have hK3_le : K_sl ^ 3 ≤ K_sl ^ 3 + 1 := by linarith
  have hD1_le : (D : ℝ) ≤ (D : ℝ) ^ 2 + 1 := by
    have hDsq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hD0R hD_pos
    linarith only [hDsq]
  have hD2_le : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 + 1 := by linarith
  have hCS_sq : C_S ≤ (C_S + 1) ^ 2 := by nlinarith only [hCS0]
  have hCS2_sq : C_S ^ 2 ≤ (C_S + 1) ^ 2 := by nlinarith only [hCS0]
  have h1_sq : (1 : ℝ) ≤ (C_S + 1) ^ 2 := by nlinarith only [hCS0]
  have hCSLePC : C_S ≤ P_lo * (C_S + 1) ^ 2 := by
    simpa only [one_mul] using mul_le_mul hPlo1 hCS_sq hCS0 hPlo0
  have hPloCS0 : 0 ≤ P_lo * (C_S + 1) ^ 2 := mul_nonneg hPlo0 (sq_nonneg _)
  -- Shared `D34_new` helper bounds (`S_dbl`, `S_one`):
  have hD34_Sdbl : (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
      C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ C_S * ε_win := by
    have hEq : (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ) =
        (2 * C_pt) ^ 2 * (((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) := by ring
    have hProd : ((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤ ε_win := by
      calc _ ≤ ε_win * ε_win := mul_le_mul hm₁DivEps hm₁LogDivN (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos.le) hEps0
        _ ≤ 1 * ε_win := mul_le_mul_of_nonneg_right hEpsLe1 hEps0
        _ = ε_win := one_mul _
    rw [mul_assoc _ ((2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2), hEq]
    have hProd0 : 0 ≤ ((m₁ : ℝ) / (n : ℝ)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnPos.le) hLogPos.le)
    have h1 := mul_le_mul hKptLe (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProd (sq_nonneg (2 * C_pt))) hCd40)
      (mul_nonneg hCd40 (mul_nonneg (sq_nonneg (2 * C_pt)) hProd0)) hKsl0
    have h2 := mul_le_mul_of_nonneg_right hCS_d4 hEps0
    exact le_trans ((le_of_eq (by ring)).trans (h1.trans_eq (by ring))) h2
  have hD34_Sone : (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
      (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ≤ C_S * ε_win := by
    have hEq : (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) *
        (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) =
        ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * ((K_ref : ℝ) * C_line * (2 * C_pt))) * ((m₁ : ℝ) / (n : ℝ)) := by ring
    rw [hEq]
    exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hKptLe hKlinPt0) hCS_line) hm₁DivEps (div_nonneg (Nat.cast_nonneg _) hnPos.le) hCS0
  -- **ALL 8 EMPTY-SET LOSS BOUNDS (`hLossEmpty`)**:
  have hLossEmpty : ∀ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅ ≤ C_lo_loss * ε_win * V := fun j => by
    rw [hCompPELoss j pLo ∅]
    fin_cases j
    · -- `j = 0`: `D1`
      change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => ∅ ⊆ edge_loss 0 a), (1 : ℝ) * ∏ i ∈ edge_loss 0 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (by
        refine le_trans hL0.1 ?_
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKptsLe (mul_nonneg hCth0 hEps0)) hCe0V0
        have h2 := mul_le_mul_of_nonneg_right hCS_th hEpsCe0V0
        exact le_trans (h1.trans_eq (by ring)) (h2.trans_eq (by ring))) le_rfl
        (by have h1 := mul_le_mul_of_nonneg_right hCSLePC hCe0_0; nlinarith only [h1, hPloCS0, hCe0_0]) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1)))
    · -- `j = 1`: `D2_one`
      change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 1 a), (m_l1 : ℝ) * ∏ i ∈ edge_loss 1 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (by
        refine le_trans hL1.1 ?_
        have hT1 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) := by
          have h1 := mul_le_mul_of_nonneg_right hLFam1Card (mul_nonneg (mul_nonneg hCb10 hEps0) hCe0V0)
          have h2 := mul_le_mul_of_nonneg_right hCS_b1 hEpsCe0V0
          exact le_trans ((le_of_eq (by ring)).trans (h1.trans_eq (by ring))) (h2.trans_eq (by ring))
        have hT2 : (L_fam1.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav := by
          have h1 := mul_le_mul hLFam1Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 hD0R)
          exact (mul_le_mul_of_nonneg_right h1 hSsav0).trans_eq (by ring)
        have hM := mul_le_mul hMl1LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) hCe0V0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWtMax0
        exact hM.trans_eq (by ring)) (mul_nonneg (mul_nonneg hWtMax0 (sq_nonneg _)) hD0R)
        (by have hP := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax ≤ P_lo) hCS_sq hCS0 hPlo0) hCe0_0
            nlinarith only [hM, hPloCS0, hCe0_0])
        (by have hP := hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWtMax0 le_rfl zero_le_one hOneLeD2 (sq_nonneg _) hK2_le hD0R hD1_le
            have hM := mul_le_mul (by linarith only [hP] : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            nlinarith only [hM, hPloCS0])
    · -- `j = 2`: `D2_zero`
      change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 2 a), (m_l0 : ℝ) * ∏ i ∈ edge_loss 2 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S * C_e0) (wtMax * K_sl ^ 2 * (D : ℝ)) (by
        refine le_trans hL2.1 ?_
        have hT1 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) := by
          have h1 := mul_le_mul_of_nonneg_right hLFam2Card (mul_nonneg (mul_nonneg hCb10 hEps0) hCe0V0)
          have h2 := mul_le_mul_of_nonneg_right hCS_b1 hEpsCe0V0
          exact le_trans ((le_of_eq (by ring)).trans (h1.trans_eq (by ring))) (h2.trans_eq (by ring))
        have hT2 : (L_fam2.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav := by
          have h1 := mul_le_mul hLFam2Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 hD0R)
          exact (mul_le_mul_of_nonneg_right h1 hSsav0).trans_eq (by ring)
        have hM := mul_le_mul hMl0LeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) hCe0V0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hSsav0)) hWtMax0
        exact hM.trans_eq (by ring)) (mul_nonneg (mul_nonneg hWtMax0 (sq_nonneg _)) hD0R)
        (by have hP := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax ≤ P_lo) hCS_sq hCS0 hPlo0) hCe0_0
            nlinarith only [hM, hPloCS0, hCe0_0])
        (by have hP := hMonLePlo wtMax 1 (K_sl ^ 2) (D : ℝ) hWtMax0 le_rfl zero_le_one hOneLeD2 (sq_nonneg _) hK2_le hD0R hD1_le
            have hM := mul_le_mul (by linarith only [hP] : wtMax * K_sl ^ 2 * (D : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            nlinarith only [hM, hPloCS0])
    · -- `j = 3`: `D2_rej`
      change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 3 a), scaleRej * ∏ i ∈ edge_loss 3 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (wtMax * C_S ^ 2 * C_e0) (9 * wtMax * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) (by
        have hL3' := hL3.1; simp only [mul_one] at hL3'; refine le_trans hL3' ?_
        have hT1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * (C_e0 * V) ≤ C_S ^ 2 * C_e0 * (ε_win * V) := by
          have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late ≤ C_S :=
            le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKmpLe hD0R) hCb10) hCS_b1
          have h2 : (((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * C_b1_late) * C_b1_late ≤ C_S ^ 2 := by
            rw [sq]; exact mul_le_mul h1 hCS_b1_alone hCb10 hCS0
          have hEpsSq : ε_win ^ 2 ≤ ε_win := by rw [sq]; exact mul_le_of_le_one_left hEps0 hEpsLe1
          have hM := mul_le_mul h2 hEpsSq (sq_nonneg _) (sq_nonneg _)
          have hM2 := mul_le_mul_of_nonneg_right hM hCe0V0
          exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
        have hT2 : (2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2) * ((D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) * S_sav) ≤
            (9 * (d : ℝ) ^ 2 * K_sl ^ 2 * (D : ℝ) ^ 2 * C_S) * S_sav := by
          have hA : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) + (d : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 2 * (D : ℝ) * C_S := by
            have h1 : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1) hCS_b1_alone
            have h3 : (1 : ℝ) ≤ (D : ℝ) * C_S := one_le_mul_of_one_le_of_one_le hD_pos hCS1
            have hA1 : 2 * (D : ℝ) * (d : ℝ) * (C_b1_late * ε_win) ≤ 2 * (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
              (mul_le_mul (mul_le_mul_of_nonneg_left hdLeSq (mul_nonneg zero_le_two hD0R)) h1 (mul_nonneg hCb10 hEps0) (mul_nonneg (mul_nonneg zero_le_two hD0R) (sq_nonneg _))).trans_eq (by ring)
            have hA2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (D : ℝ) * C_S :=
              (le_mul_of_one_le_right (sq_nonneg (d : ℝ)) h3).trans_eq (by ring)
            linarith only [hA1, hA2]
          have hB : (D : ℝ) * (2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2) ≤ 3 * (D : ℝ) * K_sl ^ 2 := by
            have h1 : (P_new.card : ℝ) * (m_l1 : ℝ) ≤ K_sl ^ 2 := by rw [sq]; exact mul_le_mul hPNewLeKsl hMl1LeKsl (Nat.cast_nonneg _) hKsl0
            have h2 : (m_l1 : ℝ) ^ 2 ≤ K_sl ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMl1LeKsl 2
            have hM := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : 2 * (P_new.card : ℝ) * (m_l1 : ℝ) + (m_l1 : ℝ) ^ 2 ≤ 3 * K_sl ^ 2) hD0R
            exact hM.trans_eq (by ring)
          have hM := mul_le_mul hA hB (mul_nonneg hD0R (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hD0R) hCS0)
          have hM2 := mul_le_mul_of_nonneg_right hM hSsav0
          exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
        have hM := mul_le_mul hScaleLeWt (add_le_add hT1 hT2) (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hD0R) (sq_nonneg _)) hCe0V0) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD0R) hDmax0) (mul_nonneg hCb10 hEps0)) (sq_nonneg _)) (mul_nonneg (mul_nonneg hD0R (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))) hSsav0))) hWtMax0
        exact hM.trans_eq (by ring)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hWtMax0) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) hCS0)
        (by have hP := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax ≤ P_lo) hCS2_sq (sq_nonneg _) hPlo0) hCe0_0
            nlinarith only [hM, hPloCS0, hCe0_0])
        (by have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) (K_sl ^ 2) ((D : ℝ) ^ 2) hWtMax0 le_rfl (sq_nonneg _) (by linarith) (sq_nonneg _) hK2_le (sq_nonneg _) hD2_le
            have hM := mul_le_mul hP hCS_sq hCS0 hPlo0
            nlinarith only [hM, hPloCS0])
    · -- `j = 4`: `D34_self`
      change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 4 a), (1 : ℝ) * ∏ i ∈ edge_loss 4 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (by
        refine le_trans hL4.1 ?_
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg h2Cpt0 hEps0)) hCe0V0
        have h2 := mul_le_mul_of_nonneg_right hCS_pt hEpsCe0V0
        exact le_trans (h1.trans_eq (by ring)) (h2.trans_eq (by ring))) le_rfl
        (by have h1 := mul_le_mul_of_nonneg_right hCSLePC hCe0_0; nlinarith only [h1, hPloCS0, hCe0_0]) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1)))
    · -- `j = 5`: `D34_old`
      change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 5 a), (1 : ℝ) * ∏ i ∈ edge_loss 5 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) 0 (by
        refine le_trans hL5.1 ?_
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg hKgbPt0 hEps0)) hCe0V0
        have h2 := mul_le_mul_of_nonneg_right hCS_gb hEpsCe0V0
        exact le_trans (h1.trans_eq (by ring)) (h2.trans_eq (by ring))) le_rfl
        (by have h1 := mul_le_mul_of_nonneg_right hCSLePC hCe0_0; nlinarith only [h1, hPloCS0, hCe0_0]) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1)))
    · -- `j = 6`: `D34_new`
      change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => ∅ ⊆ edge_loss 6 a), (1 : ℝ) * ∏ i ∈ edge_loss 6 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (3 * (d : ℝ) * C_S * C_e0) (2 * (d : ℝ) ^ 2 * K_sl ^ 3) (by
        refine le_trans hL6.1 ?_
        have hT1 : ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ)) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) :=
          (mul_le_mul_of_nonneg_right hD34_Sdbl hCe0V0).trans_eq (by ring)
        have hT2 : 2 * (d : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * (C_e0 * V) ≤
            (2 * (d : ℝ) * C_S * C_e0) * (ε_win * V) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD34_Sone (mul_nonneg zero_le_two hDmax0)) hCe0V0).trans_eq (by ring)
        have hT3 : (d : ℝ) ^ 2 * ((m_l1 : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ))) * (S_sav / (RB2 : ℝ)) ≤
            (2 * (d : ℝ) ^ 2 * K_sl ^ 3) * S_sav := by
          have hK2 : ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) ^ 2 + (m_l1 : ℝ)) ≤ 2 * K_sl ^ 2 := by
            have h1 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hKptLe 2
            have h2 : (m_l1 : ℝ) ≤ K_sl ^ 2 := le_trans hMl1LeKsl hKslLeSq
            linarith only [h1, h2]
          have hM := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hMl1LeKsl hK2 (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hKsl0) (sq_nonneg (d : ℝ))) hSavDivRB2 (div_nonneg hSsav0 hRB20) (mul_nonneg (sq_nonneg _) (mul_nonneg hKsl0 (mul_nonneg zero_le_two (sq_nonneg _))))
          exact hM.trans_eq (by ring)
        have h1d : C_S * C_e0 * (ε_win * V) ≤ ((d : ℝ) * C_S * C_e0) * (ε_win * V) :=
          (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCS0 hCe0_0) hEpsV0) hDmax1).trans_eq (by ring)
        have hSum := add_le_add (add_le_add (le_trans hT1 h1d) hT2) hT3
        exact hSum.trans_eq (by ring)) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (pow_nonneg hKsl0 3))
        (by have hP := hMonLePlo 1 (d : ℝ) 1 1 zero_le_one hOneLeWt hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : (d : ℝ) ≤ P_lo) hCS_sq hCS0 hPlo0) hCe0_0
            nlinarith only [hM, hPloCS0, hCe0_0])
        (by have hP := hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 3) 1 zero_le_one hOneLeWt (sq_nonneg _) (by linarith) (pow_nonneg hKsl0 3) hK3_le zero_le_one hOneLeDD2
            have hM := mul_le_mul (by linarith only [hP] : (d : ℝ) ^ 2 * K_sl ^ 3 ≤ P_lo) h1_sq zero_le_one hPlo0
            nlinarith only [hM, hPloCS0])
    · -- `j = 7`: `D5`
      change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => ∅ ⊆ edge_loss 7 a), (1 : ℝ) * ∏ i ∈ edge_loss 7 a \ ∅, pLo i) ≤ C_lo_loss * ε_win * V
      rw [hPullSum (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (fun _ => rfl) ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty]
      refine hFinEmpty _ (C_S * C_e0) (K_sl ^ 2 * (D : ℝ)) (by
        refine le_trans hL7.1 ?_; rw [one_mul]
        have hT1 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) := by
          have h1 := mul_le_mul_of_nonneg_right hLFam7Card (mul_nonneg (mul_nonneg hCb10 hEps0) hCe0V0)
          have h2 := mul_le_mul_of_nonneg_right hCS_b1 hEpsCe0V0
          exact le_trans ((le_of_eq (by ring)).trans (h1.trans_eq (by ring))) (h2.trans_eq (by ring))
        have hT2 : (L_fam7.card : ℝ) * (m_l1 : ℝ) * S_sav ≤ (K_sl ^ 2 * (D : ℝ)) * S_sav := by
          have h1 := mul_le_mul hLFam7Card hMl1LeKsl (Nat.cast_nonneg _) (mul_nonneg hKsl0 hD0R)
          exact (mul_le_mul_of_nonneg_right h1 hSsav0).trans_eq (by ring)
        exact add_le_add hT1 hT2) (mul_nonneg (sq_nonneg _) hD0R)
        (by have h1 := mul_le_mul_of_nonneg_right hCSLePC hCe0_0; nlinarith only [h1, hPloCS0, hCe0_0])
        (by have hP := hMonLePlo 1 1 (K_sl ^ 2) (D : ℝ) zero_le_one hOneLeWt zero_le_one hOneLeD2 (sq_nonneg _) hK2_le hD0R hD1_le
            have hM := mul_le_mul (by linarith only [hP] : K_sl ^ 2 * (D : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            nlinarith only [hM, hPloCS0])
  -- **ALL 8 NONEMPTY-`A` LOSS BOUNDS (`hLossNE`)**:
  have hLossNE : ∀ j : Fin 8, ∀ A : Finset _, A.Nonempty → partialExpect pLo (H_lo j.succ) (w_lo j.succ) A ≤ E'_lo j.succ := fun j A hANE => by
    rw [hCompPELoss j pLo A]
    fin_cases j
    · -- `j = 0`: `D1`
      change (∑ a ∈ (I_0.image Sum.inl).filter (fun a => A ⊆ edge_loss 0 a), (1 : ℝ) * ∏ i ∈ edge_loss 0 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (by
        refine hPullSumLe Sum.inl Sum.inl_injective I_0 1 ed_0 (edge_loss 0) (fun _ => rfl) A ?_
        refine le_trans (hL0.2 A hANE) ?_; rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav + (m_l1 : ℝ) * S_sav) S_sav ≤ K_sl * S_sav := max_le
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hKptsLe hSsav0)) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : ((2 * (r.pathLen : ℝ) + 1) + (m_l1 : ℝ)) * (C_th * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hKptsLe (mul_nonneg hCth0 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg hKsl0 hCth0) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_th)
        have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        exact (add_le_add hM1 hM2).trans_eq (by ring)) le_rfl (by linarith only [mul_nonneg hDmax0 hKsl0, hCS0, mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R, hDmax0]) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo 1 (d : ℝ) K_sl 1 zero_le_one hOneLeWt hDmax0 hD_le hKsl0 hK1_le zero_le_one hOneLeDD2
            have h1 : (d : ℝ) * K_sl ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP1] : (d : ℝ) * K_sl ≤ P_lo) h1_sq zero_le_one hPlo0
            linarith only [h1, hCSLePC, hPloCS0])
    · -- `j = 1`: `D2_one`
      change (∑ a ∈ (I_1.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 1 a), (m_l1 : ℝ) * ∏ i ∈ edge_loss 1 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single (edge_loss 1) (fun _ => rfl) A ?_
        refine le_trans (hL1.2 A hANE) ?_; rw [zero_mul, zero_add]
        have hB1 : max ((L_fam1.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le
          (mul_le_mul_of_nonneg_right hLFam1Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_one)
        have hB2 : (L_fam1.card : ℝ) * (C_b1_late * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hLFam1Card (mul_nonneg hCb10 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hKsl0 hD0R) hCb10) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_b1)
        have hIn : (d : ℝ) * max ((L_fam1.card : ℝ) * S_sav) S_sav + ((L_fam1.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤
            ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
          have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
          have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
          exact (add_le_add hM1 hM2).trans_eq (by ring)
        have hM := mul_le_mul hMl1LeWt hIn (add_nonneg (mul_nonneg hDmax0 (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) hDmax0) hSsav0)) hWtMax0
        exact hM.trans_eq (by ring)) le_rfl (mul_nonneg hWtMax0 (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R) hCS0) hDmax0)) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWtMax0 le_rfl hDmax0 hD_le hKsl0 hK1_le hD0R hD1_le
            have hP2 := hMonLePlo wtMax (d : ℝ) 1 1 hWtMax0 le_rfl hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hP3 := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have h1 : wtMax * (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul hP1 h1_sq zero_le_one hPlo0
            have h2 := mul_le_mul (by linarith only [hP3] : wtMax ≤ P_lo) hCS_sq hCS0 hPlo0
            have h3 : wtMax * (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP2] : wtMax * (d : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            have hSum : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) ≤ 3 * (P_lo * (C_S + 1) ^ 2) := by
              linarith only [h1, h2, h3]
            linarith only [hSum, hPloCS0])
    · -- `j = 2`: `D2_zero`
      change (∑ a ∈ (I_2.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 2 a), (m_l0 : ℝ) * ∏ i ∈ edge_loss 2 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 (wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ))) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single (edge_loss 2) (fun _ => rfl) A ?_
        refine le_trans (hL2.2 A hANE) ?_; rw [zero_mul, zero_add]
        have hB1 : max ((L_fam2.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le
          (mul_le_mul_of_nonneg_right hLFam2Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_one)
        have hB2 : (L_fam2.card : ℝ) * (C_b1_late * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hLFam2Card (mul_nonneg hCb10 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hKsl0 hD0R) hCb10) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_b1)
        have hIn : (d : ℝ) * max ((L_fam2.card : ℝ) * S_sav) S_sav + ((L_fam2.card : ℝ) * (C_b1_late * ε_win) + (d : ℝ)) * S_sav ≤
            ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) * S_sav := by
          have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
          have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
          exact (add_le_add hM1 hM2).trans_eq (by ring)
        have hM := mul_le_mul hMl0LeWt hIn (add_nonneg (mul_nonneg hDmax0 (le_trans hSsav0 (le_max_right _ _))) (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCb10 hEps0)) hDmax0) hSsav0)) hWtMax0
        exact hM.trans_eq (by ring)) le_rfl (mul_nonneg hWtMax0 (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R) hCS0) hDmax0)) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWtMax0 le_rfl hDmax0 hD_le hKsl0 hK1_le hD0R hD1_le
            have hP2 := hMonLePlo wtMax (d : ℝ) 1 1 hWtMax0 le_rfl hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hP3 := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have h1 : wtMax * (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul hP1 h1_sq zero_le_one hPlo0
            have h2 := mul_le_mul (by linarith only [hP3] : wtMax ≤ P_lo) hCS_sq hCS0 hPlo0
            have h3 : wtMax * (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP2] : wtMax * (d : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            have hSum : wtMax * ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) ≤ 3 * (P_lo * (C_S + 1) ^ 2) := by
              linarith only [h1, h2, h3]
            linarith only [hSum, hPloCS0])
    · -- `j = 3`: `D2_rej`
      change (∑ a ∈ (I_3.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 3 a), scaleRej * ∏ i ∈ edge_loss 3 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 (10 * P_lo * (C_S + 1) ^ 2) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl (edge_loss 3) (fun _ => rfl) A ?_
        have hL3' := hL3.2 A hANE; simp only [mul_one] at hL3'; refine le_trans hL3' ?_; rw [zero_mul, zero_add]
        have hFixL : (D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav) ≤ (D : ℝ) * K_sl * S_sav :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKmpLe hSsav0) hD0R).trans_eq (by ring))
        have hFixL0 : 0 ≤ (D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav) :=
          mul_nonneg hD0R (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSsav0) (mul_nonneg (Nat.cast_nonneg _) hSsav0))
        have hBb1LeCS : C_b1_late * ε_win ≤ C_S := le_trans (mul_le_of_le_one_right hCb10 hEpsLe1) hCS_b1_alone
        have hDBb1 : (D : ℝ) * (C_b1_late * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD0R hKsl1) (mul_nonneg hCb10 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hKsl0 hD0R) hCb10) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_b1)
        have hT1 : (d : ℝ) ^ 2 * max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤
            P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hM : max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ wtMax * K_sl * (D : ℝ) * S_sav :=
            max_le ((mul_le_mul hScaleLeWt hFixL hFixL0 hWtMax0).trans_eq (by ring))
              ((mul_le_mul hScaleLeWt (le_mul_of_one_le_left hSsav0 hKD_one) hSsav0 hWtMax0).trans_eq (by ring))
          have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWtMax0 le_rfl (sq_nonneg _) (by linarith) hKsl0 hK1_le hD0R hD1_le
          have h1 : (d : ℝ) ^ 2 * max (scaleRej * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * S_sav) ≤ (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav :=
            (mul_le_mul_of_nonneg_left hM (sq_nonneg (d : ℝ))).trans_eq (by ring)
          have h2 : (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
            mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0
          exact le_trans h1 h2
        have hT2 : 2 * (d : ℝ) * max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav)))
            (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 2 * P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hScDB := mul_le_mul hScaleLeWt hDBb1 (mul_nonneg hD0R (mul_nonneg hCb10 hEps0)) hWtMax0
          have hM : max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav)))
              (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ wtMax * C_S * ((D : ℝ) * K_sl * S_sav) := max_le
            ((le_of_eq (by ring)).trans (mul_le_mul hScDB hFixL hFixL0 (mul_nonneg hWtMax0 hCS0)))
            ((le_of_eq (by ring)).trans ((mul_le_mul hScDB (le_mul_of_one_le_left hSsav0 hDK_one) hSsav0 (mul_nonneg hWtMax0 hCS0)).trans_eq (by ring)))
          have hP := hMonLePlo wtMax (d : ℝ) K_sl (D : ℝ) hWtMax0 le_rfl hDmax0 hD_le hKsl0 hK1_le hD0R hD1_le
          have h1 : 2 * (d : ℝ) * max (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 2 * ((wtMax * (d : ℝ) * K_sl * (D : ℝ)) * C_S * S_sav) :=
            (mul_le_mul_of_nonneg_left hM (mul_nonneg zero_le_two hDmax0)).trans_eq (by ring)
          have h2 : 2 * ((wtMax * (d : ℝ) * K_sl * (D : ℝ)) * C_S * S_sav) ≤ 2 * P_lo * (C_S + 1) ^ 2 * S_sav :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hP hCS_sq hCS0 hPlo0) hSsav0) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
          exact le_trans h1 h2
        have hT3 : scaleRej * ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
          have h1 : ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 ≤ C_S ^ 2 := by
            have ha := le_trans (mul_le_mul_of_nonneg_right hKmpLe (mul_nonneg hD0R (mul_nonneg hCb10 hEps0)))
              (le_trans (le_of_eq (by ring)) (le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hKsl0 hD0R) hCb10) hEpsLe1) hCS_b1))
            have hb := mul_le_mul ha hBb1LeCS (mul_nonneg hCb10 hEps0) hCS0
            exact (le_of_eq (by ring)).trans (hb.trans_eq (by ring))
          have hP := hMonLePlo wtMax 1 1 1 hWtMax0 le_rfl zero_le_one hOneLeD2 zero_le_one hOneLeK3 zero_le_one hOneLeDD2
          have h2 : scaleRej * ((P_new.card : ℝ) + (m_l1 : ℝ)) * (D : ℝ) * (C_b1_late * ε_win) ^ 2 * S_sav ≤ wtMax * C_S ^ 2 * S_sav :=
            (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hScaleLeWt h1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hD0R) (sq_nonneg _)) hWtMax0) hSsav0)
          have h3 : wtMax * C_S ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax ≤ P_lo) hCS2_sq (sq_nonneg _) hPlo0) hSsav0
          exact le_trans h2 h3
        have hT4 : 2 * ((d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) +
            scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav) ≤ 4 * P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hM1 : (d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hMm : max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav)))
                (scaleRej * (d : ℝ) * S_sav) ≤ wtMax * (d : ℝ) * ((D : ℝ) * K_sl * S_sav) := max_le
              (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt hDmax0) hFixL hFixL0 (mul_nonneg hWtMax0 hDmax0))
              ((mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt hDmax0) (le_mul_of_one_le_left hSsav0 hDK_one) hSsav0 (mul_nonneg hWtMax0 hDmax0)).trans_eq (by ring))
            have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) K_sl (D : ℝ) hWtMax0 le_rfl (sq_nonneg _) (by linarith) hKsl0 hK1_le hD0R hD1_le
            have h1 : (d : ℝ) * max (scaleRej * (d : ℝ) * ((D : ℝ) * ((P_new.card : ℝ) * S_sav + (m_l1 : ℝ) * S_sav))) (scaleRej * (d : ℝ) * S_sav) ≤ (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav :=
              (mul_le_mul_of_nonneg_left hMm hDmax0).trans_eq (by ring)
            have h2 : (wtMax * (d : ℝ) ^ 2 * K_sl * (D : ℝ)) * 1 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
              mul_le_mul_of_nonneg_right (mul_le_mul hP h1_sq zero_le_one hPlo0) hSsav0
            exact le_trans h1 h2
          have hM2 : scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
            have hP := hMonLePlo wtMax (d : ℝ) 1 1 hWtMax0 le_rfl hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have h1 : scaleRej * (d : ℝ) * (D : ℝ) * (C_b1_late * ε_win) * S_sav ≤ (wtMax * (d : ℝ)) * C_S * S_sav :=
              (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hScaleLeWt hDmax0) hDBb1 (mul_nonneg hD0R (mul_nonneg hCb10 hEps0)) (mul_nonneg hWtMax0 hDmax0)) hSsav0)
            have h2 : (wtMax * (d : ℝ)) * C_S * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax * (d : ℝ) ≤ P_lo) hCS_sq hCS0 hPlo0) hSsav0
            exact le_trans h1 h2
          linarith only [hM1, hM2]
        have hT5 : scaleRej * (d : ℝ) ^ 2 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav := by
          have hP := hMonLePlo wtMax ((d : ℝ) ^ 2) 1 1 hWtMax0 le_rfl (sq_nonneg _) (by linarith) zero_le_one hOneLeK3 zero_le_one hOneLeDD2
          have h1 : scaleRej * (d : ℝ) ^ 2 * S_sav ≤ (wtMax * (d : ℝ) ^ 2) * 1 * S_sav :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleLeWt (sq_nonneg (d : ℝ))) hSsav0).trans_eq (by ring)
          have h2 : (wtMax * (d : ℝ) ^ 2) * 1 * S_sav ≤ P_lo * (C_S + 1) ^ 2 * S_sav :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : wtMax * (d : ℝ) ^ 2 ≤ P_lo) h1_sq zero_le_one hPlo0) hSsav0
          exact le_trans h1 h2
        linarith only [hT1, hT2, hT3, hT4, hT5, mul_nonneg hPloCS0 hSsav0]) le_rfl (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0) (by linarith only [hPloCS0])
    · -- `j = 4`: `D34_self`
      change (∑ a ∈ (I_4.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 4 a), (1 : ℝ) * ∏ i ∈ edge_loss 4 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single (edge_loss 4) (fun _ => rfl) A ?_
        refine le_trans (hL4.2 A hANE) ?_; rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav :=
          max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : (2 * (r.pathLen : ℝ) + 1) * (2 * C_pt * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg h2Cpt0 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg hKsl0 h2Cpt0) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_pt)
        have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        exact (add_le_add hM1 hM2).trans_eq (by ring)) le_rfl (by linarith only [mul_nonneg hDmax0 hKsl0, hCS0, mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R, hDmax0]) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo 1 (d : ℝ) K_sl 1 zero_le_one hOneLeWt hDmax0 hD_le hKsl0 hK1_le zero_le_one hOneLeDD2
            have h1 : (d : ℝ) * K_sl ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP1] : (d : ℝ) * K_sl ≤ P_lo) h1_sq zero_le_one hPlo0
            linarith only [h1, hCSLePC, hPloCS0])
    · -- `j = 5`: `D34_old`
      change (∑ a ∈ (I_5.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 5 a), (1 : ℝ) * ∏ i ∈ edge_loss 5 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 ((d : ℝ) * K_sl + C_S) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single (edge_loss 5) (fun _ => rfl) A ?_
        refine le_trans (hL5.2 A hANE) ?_; rw [zero_mul, zero_add]
        have hB1 : max ((2 * (r.pathLen : ℝ) + 1) * S_sav) S_sav ≤ K_sl * S_sav :=
          max_le (mul_le_mul_of_nonneg_right hPathLeR hSsav0) (le_mul_of_one_le_left hSsav0 hKsl1)
        have hB2 : (2 * (r.pathLen : ℝ) + 1) * ((K_ref : ℝ) * C_gb * (2 * C_pt) * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hPathLeR (mul_nonneg hKgbPt0 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg hKsl0 hKgbPt0) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_gb)
        have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
        have hM2 := mul_le_mul_of_nonneg_right hB2 hSsav0
        exact (add_le_add hM1 hM2).trans_eq (by ring)) le_rfl (by linarith only [mul_nonneg hDmax0 hKsl0, hCS0, mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R, hDmax0]) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo 1 (d : ℝ) K_sl 1 zero_le_one hOneLeWt hDmax0 hD_le hKsl0 hK1_le zero_le_one hOneLeDD2
            have h1 : (d : ℝ) * K_sl ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP1] : (d : ℝ) * K_sl ≤ P_lo) h1_sq zero_le_one hPlo0
            linarith only [h1, hCSLePC, hPloCS0])
    · -- `j = 6`: `D34_new`
      change (∑ a ∈ (I_6.image (Sum.inr ∘ Sum.inr)).filter (fun a => A ⊆ edge_loss 6 a), (1 : ℝ) * ∏ i ∈ edge_loss 6 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ (2 * (d : ℝ) * C_S * C_e0) (35 * P_lo * (C_S + 1) ^ 2) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl (edge_loss 6) (fun _ => rfl) A ?_
        refine le_trans (hL6.2 A hANE) ?_
        have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
        have hBp1 : (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ)) ≤ 2 * (m_l1 : ℝ) * S_sav :=
          (mul_le_mul_of_nonneg_left (add_le_add hSavDivRB2 hSavDivRB2) (Nat.cast_nonneg m_l1)).trans_eq (by ring)
        have hBp2 := mul_le_mul_of_nonneg_right (show ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl by linarith only [hKptLe, hMl1LeKsl]) hSsav0
        have hBp : max (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) S_sav ≤ 2 * K_sl * S_sav := max_le
          (le_trans (add_le_add (le_refl (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav)) hBp1) ((le_of_eq (by ring)).trans hBp2))
          (le_mul_of_one_le_left hSsav0 (by linarith only [hKsl1]))
        have hB1s : max ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (C_e0 * V) +
              4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))))
            (((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤
            C_S * C_e0 * (ε_win * V) + 8 * K_sl * C_S * S_sav := by
          refine max_le ?_ ?_
          · have hA1 : 2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ≤ 2 * C_pt * (m₁ : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_left (mul_nonneg h2Cpt0 (Nat.cast_nonneg _)) hnPos (le_mul_of_one_le_right hnPos.le hRB2Ge1)
            have hP1 : ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
                (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ)))) * (C_e0 * V) ≤ C_S * C_e0 * (ε_win * V) := by
              have h1 := le_trans (mul_le_mul_of_nonneg_left hA1 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hCline0)) hD34_Sone
              exact (mul_le_mul_of_nonneg_right h1 hCe0V0).trans_eq (by ring)
            have hP2 : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) ≤ 8 * K_sl * C_S * S_sav := by
              have hCanc : 4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                  (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                    (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) =
                  4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) *
                    (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ)) * S_sav := by
                field_simp [hRB2PosR.ne', hnPos.ne'] <;> ring
              rw [hCanc]
              have hm1Le1 : (m₁ : ℝ) / (n : ℝ) ≤ 1 := le_trans hm₁DivEps hEpsLe1
              have h1 : 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) * ((m₁ : ℝ) / (n : ℝ)) ≤ 4 * C_S := by
                have h40 : (0 : ℝ) ≤ 4 * ((K_ref : ℝ) * C_line * (2 * C_pt)) := mul_nonneg (by norm_num) hKlinPt0
                have := mul_le_of_le_one_right h40 hm1Le1
                linarith only [this, hCS_line_alone]
              have h2 : ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + 2 * (m_l1 : ℝ) ≤ 2 * K_sl := by linarith only [hKptLe, hMl1LeKsl]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (mul_nonneg (by norm_num) hCS0)) hSsav0).trans_eq (by ring)
            exact add_le_add hP1 hP2
          · have h1 := mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
            have h2 : C_S * S_sav ≤ 8 * K_sl * C_S * S_sav :=
              (le_mul_of_one_le_left (mul_nonneg hCS0 hSsav0) (by linarith only [hKsl1] : (1 : ℝ) ≤ 8 * K_sl)).trans_eq (by ring)
            have h3 : 0 ≤ C_S * C_e0 * (ε_win * V) := mul_nonneg (mul_nonneg hCS0 hCe0_0) hEpsV0
            linarith only [h1, h2, h3]
        have hBcs : max ((d : ℝ) * ((P_new.card : ℝ) * ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            2 * (m_l1 : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ))))
            ((d : ℝ) * S_sav) ≤ 5 * (d : ℝ) * K_sl ^ 2 * S_sav := max_le (by
              have h1 : (P_new.card : ℝ) * ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) ≤ K_sl ^ 2 := by
                rw [sq]; exact mul_le_mul hPNewLeKsl hAllLeKsl (Nat.cast_nonneg _) hKsl0
              have h2 : 2 * (m_l1 : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ)) ≤
                  4 * K_sl ^ 2 * S_sav := by
                have ha : (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ) ≤ 2 * K_sl * S_sav := by
                  have hb := mul_le_mul hKptLe hSavDivRB2 (div_nonneg hSsav0 hRB20) hKsl0
                  have hc := le_mul_of_one_le_left hSsav0 hKsl1; linarith only [hb, hc, hSavDivRB2]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left hMl1LeKsl (by norm_num : (0 : ℝ) ≤ 2)) ha (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg hSsav0 hRB20)) (div_nonneg hSsav0 hRB20)) (mul_nonneg zero_le_two hKsl0)).trans_eq (by ring)
              exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hSsav0) h2) hDmax0).trans_eq (by ring))
            ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hSsav0 (by have : (1 : ℝ) ≤ K_sl ^ 2 := one_le_pow₀ hKsl1; linarith only [this] : (1 : ℝ) ≤ 5 * K_sl ^ 2)) hDmax0).trans_eq (by ring))
        have hSd1 : ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * C_d4 * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) ^ 2 * Real.log (n : ℝ)) * S_sav ≤ C_S * S_sav :=
          mul_le_mul_of_nonneg_right (le_trans hD34_Sdbl (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
        have hSo1 : ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav ≤ C_S * S_sav :=
          mul_le_mul_of_nonneg_right (le_trans hD34_Sone (mul_le_of_le_one_right hCS0 hEpsLe1)) hSsav0
        have hP1 := hMonLePlo 1 ((d : ℝ) ^ 2) (K_sl ^ 2) 1 zero_le_one hOneLeWt (sq_nonneg _) (by linarith) (sq_nonneg _) hK2_le zero_le_one hOneLeDD2
        have hDK2 : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo := by linarith only [hP1]
        have hKsl2Ge1 : (1 : ℝ) ≤ K_sl ^ 2 := one_le_pow₀ hKsl1
        have hTermSum : (2 * (d : ℝ) ^ 2 * K_sl + 16 * (d : ℝ) * K_sl * C_S + C_S + 10 * (d : ℝ) ^ 2 * K_sl ^ 2 + 2 * (d : ℝ) * C_S + (d : ℝ) ^ 2) ≤ 35 * P_lo * (C_S + 1) ^ 2 := by
          have ha : (d : ℝ) ^ 2 * K_sl ≤ P_lo * (C_S + 1) ^ 2 := by
            have hle : (d : ℝ) ^ 2 * K_sl ≤ (d : ℝ) ^ 2 * K_sl ^ 2 := mul_le_mul_of_nonneg_left hKslLeSq (sq_nonneg _)
            simpa only [mul_one] using mul_le_mul (le_trans hle hDK2) h1_sq zero_le_one hPlo0
          have hb : (d : ℝ) * K_sl * C_S ≤ P_lo * (C_S + 1) ^ 2 := by
            have hle : (d : ℝ) * K_sl ≤ (d : ℝ) ^ 2 * K_sl ^ 2 := mul_le_mul hdLeSq hKslLeSq hKsl0 (sq_nonneg _)
            exact mul_le_mul (le_trans hle hDK2) hCS_sq hCS0 hPlo0
          have hd : (d : ℝ) ^ 2 * K_sl ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := by
            simpa only [mul_one] using mul_le_mul hDK2 h1_sq zero_le_one hPlo0
          have he : (d : ℝ) * C_S ≤ P_lo * (C_S + 1) ^ 2 := by
            have hle : (d : ℝ) ≤ (d : ℝ) ^ 2 * K_sl ^ 2 := by
              simpa only [mul_one] using mul_le_mul hdLeSq hKsl2Ge1 zero_le_one (sq_nonneg _)
            exact mul_le_mul (le_trans hle hDK2) hCS_sq hCS0 hPlo0
          have hf : (d : ℝ) ^ 2 ≤ P_lo * (C_S + 1) ^ 2 := by
            have hle : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * K_sl ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hKsl2Ge1
            simpa only [mul_one] using mul_le_mul (le_trans hle hDK2) h1_sq zero_le_one hPlo0
          linarith only [ha, hb, hCSLePC, hd, he, hf, hPloCS0]
        have hM1 : (d : ℝ) ^ 2 * max (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))) S_sav ≤ 2 * (d : ℝ) ^ 2 * K_sl * S_sav :=
          (mul_le_mul_of_nonneg_left hBp (sq_nonneg (d : ℝ))).trans_eq (by ring)
        have hM2 : 2 * (d : ℝ) * max ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (C_e0 * V) +
              4 * (RB2 : ℝ) * (K_ref : ℝ) * C_line * (2 * C_pt * (m₁ : ℝ) / (n : ℝ)) *
                (((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * (S_sav / (RB2 : ℝ)) +
                  (m_l1 : ℝ) * (S_sav / (RB2 : ℝ) + S_sav / (RB2 : ℝ))))
            (((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
              (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤ 2 * (d : ℝ) * C_S * C_e0 * (ε_win * V) + 16 * (d : ℝ) * K_sl * C_S * S_sav :=
          (mul_le_mul_of_nonneg_left hB1s (mul_nonneg zero_le_two hDmax0)).trans_eq (by ring)
        have hM3 : (d : ℝ) * max ((d : ℝ) * ((P_new.card : ℝ) * ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            2 * (m_l1 : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ))))
            ((d : ℝ) * S_sav) ≤ 5 * (d : ℝ) ^ 2 * K_sl ^ 2 * S_sav :=
          (mul_le_mul_of_nonneg_left hBcs hDmax0).trans_eq (by ring)
        have hM4 : (d : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
            (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav ≤ (d : ℝ) * C_S * S_sav :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hSo1 hDmax0).trans_eq (by ring))
        have hM34 : 2 * ((d : ℝ) * max ((d : ℝ) * ((P_new.card : ℝ) * ((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) * S_sav +
            2 * (m_l1 : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (S_sav / (RB2 : ℝ)) + S_sav / (RB2 : ℝ))))
            ((d : ℝ) * S_sav) + (d : ℝ) * ((((r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))).card : ℝ) + (m_l1 : ℝ)) * (K_ref : ℝ) * C_line *
            (2 * C_pt * (m₁ : ℝ) / (n : ℝ))) * S_sav) ≤ (10 * (d : ℝ) ^ 2 * K_sl ^ 2 + 2 * (d : ℝ) * C_S) * S_sav :=
          (mul_le_mul_of_nonneg_left (add_le_add hM3 hM4) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
        have hTermSav := mul_le_mul_of_nonneg_right hTermSum hSsav0
        have hAll : _ ≤ 2 * (d : ℝ) * C_S * C_e0 * (ε_win * V) +
            (2 * (d : ℝ) ^ 2 * K_sl + 16 * (d : ℝ) * K_sl * C_S + C_S + 10 * (d : ℝ) ^ 2 * K_sl ^ 2 + 2 * (d : ℝ) * C_S + (d : ℝ) ^ 2) * S_sav :=
          (add_le_add (add_le_add (add_le_add (add_le_add hM1 hM2) hSd1) hM34) (le_refl ((d : ℝ) ^ 2 * S_sav))).trans_eq (by ring)
        exact le_trans hAll (add_le_add (le_refl _) hTermSav)) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hDmax0) hCS0) hCe0_0) (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1)))
        (by have hP := hMonLePlo 1 (d : ℝ) 1 1 zero_le_one hOneLeWt hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hP] : (d : ℝ) ≤ P_lo) hCS_sq hCS0 hPlo0) hCe0_0
            nlinarith only [hM, hPloCS0, hCe0_0])
        (by linarith only [hPloCS0])
    · -- `j = 7`: `D5`
      change (∑ a ∈ (I_7.image (Sum.inr ∘ Sum.inl)).filter (fun a => A ⊆ edge_loss 7 a), (1 : ℝ) * ∏ i ∈ edge_loss 7 a \ A, pLo i) ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V
      refine hFinNE _ 0 ((d : ℝ) * K_sl * (D : ℝ) + C_S + (d : ℝ)) (by
        refine hPullSumLe (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single (edge_loss 7) (fun _ => rfl) A ?_
        refine le_trans (hL7.2 A hANE) ?_; rw [zero_mul, zero_add, one_mul]
        have hB1 : max ((L_fam7.card : ℝ) * S_sav) S_sav ≤ (K_sl * (D : ℝ)) * S_sav := max_le
          (mul_le_mul_of_nonneg_right hLFam7Card hSsav0) (le_mul_of_one_le_left hSsav0 hKD_one)
        have hB2 : (L_fam7.card : ℝ) * (C_b1_late * ε_win) ≤ C_S := by
          have h1 := mul_le_mul_of_nonneg_right hLFam7Card (mul_nonneg hCb10 hEps0)
          have h2 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hKsl0 hD0R) hCb10) hEpsLe1
          exact le_trans (h1.trans_eq (by ring)) (le_trans h2 hCS_b1)
        have hM1 := mul_le_mul_of_nonneg_left hB1 hDmax0
        have hM2 := mul_le_mul_of_nonneg_right (add_le_add hB2 (le_refl (d : ℝ))) hSsav0
        exact (add_le_add hM1 hM2).trans_eq (by ring)) le_rfl (by linarith only [mul_nonneg hDmax0 hKsl0, hCS0, mul_nonneg (mul_nonneg hDmax0 hKsl0) hD0R, hDmax0]) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPlo0) (sq_nonneg (C_S + 1))) hCe0_0)
        (by have hP1 := hMonLePlo 1 (d : ℝ) K_sl (D : ℝ) zero_le_one hOneLeWt hDmax0 hD_le hKsl0 hK1_le hD0R hD1_le
            have hP2 := hMonLePlo 1 (d : ℝ) 1 1 zero_le_one hOneLeWt hDmax0 hD_le zero_le_one hOneLeK3 zero_le_one hOneLeDD2
            have h1 : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP1] : (d : ℝ) * K_sl * (D : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            have h3 : (d : ℝ) ≤ P_lo * (C_S + 1) ^ 2 := by
              simpa only [mul_one] using mul_le_mul (by linarith only [hP2] : (d : ℝ) ≤ P_lo) h1_sq zero_le_one hPlo0
            linarith only [h1, hCSLePC, h3, hPloCS0])
  -- **EXACT DETERMINISTIC LOWER SANDWICH (`hSandLo`)** via `seqGridSample_lower_microscopic_sandwich` + `hComp.2.2.2.2`!
  have hSandLo : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < μ_grid.prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
      ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
      ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
      hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
        (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
        stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) := by
    intro s hPosS hStop hNotRetEnd hNotFailS
    rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
    have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
    let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
    have hGlueAtK : pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2
        (Fin.last (stkResWinK1 hn M_dir RB2 m_micro D₀ hm q rk).1) = stEnd := by
      dsimp only [pathPrefix, gluePrefixSuffix, stkResWinK1, stkResWinK0, stEnd]
      have hNotLe : ¬ rk.1.2.1 ≤ stkResK0 rk.1.1 := not_le_of_gt hk0Lt
      simp only [Fin.val_last]
      rw [dif_neg hNotLe]
    have hRootNotEnd : r.root ∉ stEnd.placed := fun hR => hNotRetEnd (Or.inl hR)
    let otherBand1Lines := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (pt : Fin n × Fin n) =>
      (otherLines f pt).image fun l => seqGridCandWit spec st₀ m₁ l {pt}
    let colOld := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (_ : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      ∃ w₁ ∈ seqGridActiveOpen spec st₀ A_win, extraPred_5 f w₁ ∧ seqGridWitHi s (Sum.inl w₁) = true
    let colNew := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      ∃ pr ∈ extraPairs_6 f w, seqGridWitHi s pr.1 = true ∧ seqGridWitHi s pr.2 = true
    let colEvent := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      colOld f w ∨ colNew f w
    let preClosedEvent := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (w : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      ∃ u ∈ extraWits_7 f w, seqGridWitHi s u = true
    have hMicro := seqGridSample_lower_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s
      hDisj0 Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) openPts placedNewPts
      (fun f hf z hz => by rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; exact (hBgGeo f hf).2.1 i hi)
      reqLine1 excl1 reqLine0 excl0
      (fun f _ e => by
        by_cases hkZ : k₀ = 0
        · dsimp only [st₀]; rw [hInit0 hkZ]; rfl
        · exact Fin.elim0 (hS1Pos hkZ ▸ e))
      (fun f hf e₀ => by
        by_cases hkZ : k₀ = 0
        · dsimp only [st₀]; rw [hInit0 hkZ]; rfl
        · have hSig := hBgK0 hkZ f hf (s0Slot e₀) (hS0Mem e₀).1
          have hF : siteStateSig st₀ (f (s0Slot e₀)) (s0Dir e₀) = false := by rw [hSig]; exact (hS0Mem e₀).2
          have hNot2 : st₀.lineState (reqLine0 f e₀) ≠ 2 := fun h2 =>
            Finset.disjoint_left.mp (hInv1_0.1 _ h2) ((hBgGeo f hf).2.1 _ (hS0Mem e₀).1) (mem_latticeLinePts_band1LineOfPtDir _ _)
          have hNe1 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 1 := by
            unfold siteStateSig at hF; simp only [decide_eq_false_iff_not] at hF; exact fun h => hF (Fin.ext h)
          have hLt3 := (st₀.lineState (reqLine0 f e₀)).2
          have hNe2 : (st₀.lineState (reqLine0 f e₀)).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
          exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp hLt3) hNe2)) hNe1))))
      (fun f _ e u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS1Mem e).1)
      (fun f _ e₀ u hu => by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_image_of_mem _ (hS0Mem e₀).1)
      (fun f hf z hz l hzl => by
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hzl
        cases hSig : r.template.sig i l.dirIdx
        · right; left
          have hMem0 : (⟨i, l.dirIdx⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0 :=
            Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSig⟩⟩
          refine ⟨eS0.symm ⟨⟨i, l.dirIdx⟩, hMem0⟩, ?_⟩
          dsimp only [reqLine0, s0Slot, s0Dir]; rw [Equiv.apply_symm_apply]; exact hlEq.symm
        · by_cases hkZ : k₀ = 0
          · left; rcases hS1Zero hkZ i hi l.dirIdx hSig with ⟨e, h1, h2⟩
            exact ⟨e, by dsimp only [reqLine1]; rw [h1, h2, ← hlEq]⟩
          · right; right
            have hS := hBgK0 hkZ f hf i hi
            have hT : siteStateSig st₀ (f i) l.dirIdx = true := by rw [hS]; exact hSig
            unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT
            rw [hlEq]; exact hT)
      otherBand1Lines
      (fun f _ pt l hptL hL0 hNe1 hNe0 => Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l pt).mp hptL).symm⟩, hL0, hNe1, hNe0⟩, rfl⟩)
      colEvent
      (fun f hf w _ x hx hC => by
        rcases hC with ⟨u, huPl, w₁, hw1Hi, hw1End, hw1NO, huNeX, hw1NeX, hCol⟩ | ⟨w₁, hw1Hi, w₂, hw2Hi, hw1End, hw2End, _, _, hw12Ne, hw1NeX, hw2NeX, hCol⟩
        · left
          have hkNZ : k₀ ≠ 0 := fun hkZ => by dsimp only [st₀] at huPl; rw [hInit0 hkZ] at huPl; exact Finset.notMem_empty u huPl
          have hm0 : m_l1 = 0 := hS1Pos hkNZ
          have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
          have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
          have hw1Open : w₁ ∈ st₀.openSet := by
            rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hw1AO with ⟨_, hC⟩; exact (Finset.mem_inter.mp hC).1
          have huNeW1 : u ≠ w₁ := fun h => Finset.disjoint_left.mp hDisj0 hw1Open (h ▸ huPl)
          have hw1NeRoot : w₁ ≠ r.root := fun h => hRootNotEnd (h ▸ hw1End)
          have hxSlot : ∃ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i = x := by
            rcases Finset.mem_union.mp hx with hOp | hMu
            · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
            · rcases Finset.mem_union.mp hMu with hPl | hRw
              · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
              · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
          rcases hxSlot with ⟨i, hi, rfl⟩
          exact ⟨w₁, hw1AO, ⟨hkNZ, hw1AO, hw1NO, hw1NeRoot, i, hi, hw1NeX, u, huPl, huNeX, huNeW1, hCol⟩, hw1PtHi⟩
        · right
          have hw1PtHi : seqGridPtHi s w₁ = true := (mem_seqGridPlacedHi_iff_ptHi s w₁).mp hw1Hi
          have hw2PtHi : seqGridPtHi s w₂ = true := (mem_seqGridPlacedHi_iff_ptHi s w₂).mp hw2Hi
          have hw1AO : w₁ ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw1PtHi; cases hw1PtHi
          have hw2AO : w₂ ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hw2PtHi; cases hw2PtHi
          have hw1U : w₁ ∈ U_ext := Finset.mem_sdiff.mpr ⟨hw1AO, Finset.notMem_singleton.mpr fun h => hRootNotEnd (h ▸ hw1End)⟩
          have hw2U : w₂ ∈ U_ext := Finset.mem_sdiff.mpr ⟨hw2AO, Finset.notMem_singleton.mpr fun h => hRootNotEnd (h ▸ hw2End)⟩
          refine ⟨(Sum.inl w₁, Sum.inl w₂), Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨w₁, hw1U,
            Finset.mem_image.mpr ⟨w₂, Finset.mem_filter.mpr ⟨hw2U, hw12Ne, hw1NeX, hw2NeX, hCol, trivial⟩, rfl⟩⟩⟩, hw1PtHi, hw2PtHi⟩)
      preClosedEvent
      (fun f _ w _ ⟨x, hx, l, hxl, hl1, a, haNe, hWa⟩ => by
        have hkNZ : k₀ ≠ 0 := fun hkZ => by dsimp only [st₀] at hl1; rw [hInit0 hkZ] at hl1; cases hl1
        have hm0 : m_l1 = 0 := hS1Pos hkNZ
        have hxSlot : ∃ i ∈ r.template.nonRootOpenSlots ∪ P_new.image (midSlot (m := r.pathLen)), f i = x := by
          rcases Finset.mem_union.mp hx with hOp | hMu
          · rcases Finset.mem_image.mp hOp with ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
          · rcases Finset.mem_union.mp hMu with hPl | hRw
            · rcases Finset.mem_image.mp hPl with ⟨j, hj, rfl⟩; exact ⟨midSlot j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
            · unfold realWitPts at hRw; rcases Finset.mem_biUnion.mp hRw with ⟨e, _, _⟩; exact Fin.elim0 (hm0 ▸ e)
        rcases hxSlot with ⟨i, hi, rfl⟩
        have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hxl
        rcases mem_seqGridCandWit_of_lineWitnessHi hWa (fun z hz hMem => haNe (hz.trans (congrArg Sum.inl (Finset.mem_singleton.mp hMem)))) with ⟨hMemC, hHi⟩
        refine ⟨seqGridToWit l a, ?_, hHi⟩
        dsimp only [extraWits_7]; rw [if_neg hkNZ]
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlEq ▸ hl1⟩, hlEq ▸ hMemC⟩⟩)
      (stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
        (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2))
      (by
        unfold stkResWinVPref; rw [hGlueAtK]; unfold stkResRawCount
        calc ∑ f ∈ Base_good.filter _, (1 : ℝ)
            ≤ ∑ f ∈ Base_good.filter _, if IsStkStateValidRes r.template stEnd f then (1 : ℝ) else 0 := Finset.sum_le_sum fun f hf => by
              rcases Finset.mem_filter.mp hf with ⟨hfB, hOpEnd, hPlEnd, hL1End, hL0End⟩
              have hVal : IsStkStateValidRes r.template stEnd f :=
                (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mpr
                  ⟨hOpEnd, fun u hu => by
                    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
                    rw [hPlEq] at hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
                    rcases Finset.mem_union.mp hj with hjO | hjN
                    · have hA0 := (Finset.mem_filter.mp (hBgSub hfB)).2.1 (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
                      dsimp only [IsSlotActiveAt] at hA0; rw [if_pos ⟨j, hjO, rfl⟩] at hA0
                      exact hInvEnd.2.2.1 hA0
                    · exact hPlEnd _ (Finset.mem_image_of_mem _ hjN),
                  fun i hi d_i hSigT => by
                    by_cases hkZ : k₀ = 0
                    · rcases hS1Zero hkZ i hi d_i hSigT with ⟨e, h1, h2⟩
                      have := hL1End e; dsimp only [reqLine1] at this; rwa [h1, h2] at this
                    · have hS0 := hBgK0 hkZ f hfB i hi
                      have hT : siteStateSig st₀ (f i) d_i = true := by rw [hS0]; exact hSigT
                      unfold siteStateSig at hT; simp only [decide_eq_true_eq] at hT
                      have hMono := hInvEnd.2.2.2 (band1LineOfPtDir d_i (f i))
                      have hNot2 : stEnd.lineState (band1LineOfPtDir d_i (f i)) ≠ 2 := fun h2 =>
                        Finset.disjoint_left.mp (hInvEnd.2.1.1 _ h2) (hOpEnd _ (Finset.mem_image_of_mem _ hi)) (mem_latticeLinePts_band1LineOfPtDir _ _)
                      have hLt3 := (stEnd.lineState (band1LineOfPtDir d_i (f i))).2
                      have hNe2 : (stEnd.lineState (band1LineOfPtDir d_i (f i))).1 ≠ 2 := fun h => hNot2 (Fin.ext h)
                      exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp hLt3) hNe2)) (by rw [hT] at hMono; exact hMono),
                  fun i hi d_i hSigF => by
                    have hMem0 : (⟨i, d_i⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S0 :=
                      Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigF⟩⟩
                    have := hL0End (eS0.symm ⟨⟨i, d_i⟩, hMem0⟩)
                    dsimp only [reqLine0, s0Slot, s0Dir] at this; rwa [Equiv.apply_symm_apply] at this⟩
              rw [if_pos hVal]
          _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r, if IsStkStateValidRes r.template stEnd f then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => (Finset.mem_filter.mp (hBgSub (Finset.mem_filter.mp hf).1)).1)
                fun _ _ _ => by split_ifs <;> norm_num)
    -- Connect `Y_minus_dist` and all 6 microscopic losses to `H_lo 0..8` via `hComp.2.2.2.2`!
    rcases hCompEval s with ⟨hBaseEq, hLossEq⟩
    have hPullEval : ∀ {β : Type} [DecidableEq β] (emb : β → StkLoLossIdx n p.R0 r.pathLen m₁ m_l1)
        (hInj : Function.Injective emb) (I : Finset β) (c : ℝ)
        (ed : β → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) (j : Fin 8),
        I_loss j = I.image emb → (∀ a ∈ I_loss j, wt_loss j a = c) → (∀ y, edge_loss j (emb y) = ed y) →
        (∑ y ∈ I, c * ∏ i ∈ ed y, bitReal (seqGridPiLoFin s i)) = hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
      fun emb hInj I c ed j hI hW hE => by
        rw [← hLossEq j]
        refine ((Finset.sum_congr rfl fun y hy => by rw [hW _ (hI ▸ Finset.mem_image_of_mem _ hy), hE y]).trans
          (Finset.sum_image (g := emb) (fun _ _ _ _ h => hInj h)).symm).trans (Finset.sum_congr hI.symm fun _ _ => rfl)
    have hB0Eq : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))))) =
        hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) := hBaseEq
    have hB_D1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ pt ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s pt))) ≤
        hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) := by
      rw [lossD1_eq_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) placedNewPts openPts reqLine1 excl1]
      exact le_of_eq (hPullEval Sum.inl Sum.inl_injective I_0 1 ed_0 0 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D21 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤
        hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) ≤
          ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (m_l1 : ℝ) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => by
        have hIn : (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w')) ≤
            (m_l1 : ℝ) * ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := by
          calc _ ≤ ∑ _e : Fin m_l1, ∑ u ∈ extraWits_1 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hP0 : 0 ≤ (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
        have hM := mul_le_mul_of_nonneg_left hIn hP0; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
      refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (m_l1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) placedNewPts reqLine1 excl1 extraWits_1) ?_)
      exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_1 (m_l1 : ℝ) ed_single 1 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D20 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤
        hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) ≤
          ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (m_l0 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => by
        have hIn : (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w')) ≤
            (m_l0 : ℝ) * ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := by
          calc _ ≤ ∑ _e₀ : Fin m_l0, ∑ u ∈ extraWits_2 f w, bitReal (seqGridWitHi s u) := Finset.sum_le_sum fun e₀ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ _, hu⟩) fun _ _ _ => bitReal_nonneg _
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hP0 : 0 ≤ (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
        have hM := mul_le_mul_of_nonneg_left hIn hP0; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
      refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (m_l0 : ℝ)) (fun _ _ => Nat.cast_nonneg _) placedNewPts reqLine1 excl1 extraWits_2) ?_)
      exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_2 (m_l0 : ℝ) ed_single 2 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D2r : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
          ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤
        hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) ≤
          ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (scaleRej * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => by
          have hP0 : 0 ≤ (1 : ℝ) * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) :=
            mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
          refine mul_le_mul_of_nonneg_left ?_ hP0
          have hMustC : ((mustPts f w).card : ℝ) ≤ K_sl := by
            have hReal : (realWitPts seqGridWitRealPt w).card ≤ m_l1 := by
              unfold realWitPts
              calc _ ≤ ∑ _e : Fin m_l1, 1 := le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e _ => by cases seqGridWitRealPt (w e) <;> simp)
                _ = m_l1 := by simp
            have hC : (mustPts f w).card ≤ P_new.card + m_l1 :=
              le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le hReal)
            exact le_trans (Nat.cast_le.mpr hC) (by push_cast; exact hKmpLe)
          have hPerPt : ∀ pt ∈ mustPts f w, (∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤
              (D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := fun pt hpt => by
            refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) ?_
            have hOthC : ((otherLines f pt).card : ℝ) ≤ (D : ℝ) := by
              exact_mod_cast le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
            calc _ ≤ ∑ _l ∈ otherLines f pt, ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := Finset.sum_le_sum fun l hl => by
                  set Ω := seqGridCandWit spec st₀ m₁ l {pt}
                  have hDisjPair : Set.PairwiseDisjoint (Ω : Set _) (fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)) := fun a _ b _ hne =>
                    Finset.disjoint_left.mpr fun pr h1 h2 => by
                      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
                      exact hne (congrArg Prod.fst hEq).symm
                  have hEqBi : (∑ w₁ ∈ Ω, ∑ w₂ ∈ Ω.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) =
                      ∑ pr ∈ Ω.biUnion (fun w₁ => (Ω.erase w₁).image fun w₂ => (w₁, w₂)), bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                    rw [Finset.sum_biUnion hDisjPair]
                    exact Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
                  rw [hEqBi]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun pr hpr => Finset.mem_biUnion.mpr ⟨pt, hpt, Finset.mem_biUnion.mpr ⟨l, hl, hpr⟩⟩)
                    fun _ _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)
              _ = ((otherLines f pt).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (D : ℝ) * _ := mul_le_mul_of_nonneg_right hOthC (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
          have hS : (∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt, ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂)) ≤
              K_sl * ((D : ℝ) * ∑ pr ∈ extraPairs_3 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
            le_trans (Finset.sum_le_sum hPerPt) (by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hMustC (mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))))
          dsimp only [scaleRej]
          exact (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
      refine le_trans hStep1 (le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraPairs_3 scaleRej hScaleRej0) ?_)
      simp only [mul_one]
      exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_3 scaleRej ed_dbl 3 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hB_D34 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) ≤
        hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hSplit : ∀ f w, (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then (1 : ℝ) else 0) ≤
          (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u)) +
          (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) +
          (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := fun f w => by
        have h4 : (∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) =
            ∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; rfl
        have h56 : (if colEvent f w then (1 : ℝ) else 0) ≤ (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u)) +
            (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := by
          split_ifs with hCE
          · rcases hCE with ⟨w₁, hw1AO, hw1P, hw1Hi⟩ | ⟨pr, hpr6, h1, h2⟩
            · have h1Le : (1 : ℝ) ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := by
                have hMem : Sum.inl w₁ ∈ extraWits_5 f := Finset.mem_image.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw1AO, hw1P⟩, rfl⟩
                calc (1 : ℝ) = bitReal (seqGridWitHi s (Sum.inl w₁)) := by rw [hw1Hi]; rfl
                  _ ≤ _ := Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hMem
              have h2NN : 0 ≤ 1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) :=
                mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _))
              linarith
            · have h2Le : (1 : ℝ) ≤ 1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
                rw [one_mul]
                calc (1 : ℝ) = bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by rw [h1, h2]; norm_num [bitReal]
                  _ ≤ ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) :=
                    Finset.single_le_sum (f := fun pr => bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))
                      (fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)) hpr6
              have h1NN : 0 ≤ ∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u) := Finset.sum_nonneg fun _ _ => bitReal_nonneg _
              linarith
          · exact add_nonneg (Finset.sum_nonneg fun _ _ => bitReal_nonneg _)
              (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (bitReal_nonneg _) (bitReal_nonneg _)))
        linarith
      have hSum3 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) ≤
          (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ (openPts f).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), bitReal (seqGridWitHi s u))) +
          (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (∑ u ∈ extraWits_5 f, bitReal (seqGridWitHi s u))) +
          (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
            ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
            (1 * ∑ pr ∈ extraPairs_6 f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hSplit f w) (mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
      have hC4 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 (fun f _ => (openPts f).image Sum.inl))
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_4 1 ed_single 4 rfl (fun _ _ => rfl) (fun _ => rfl)))
      have hC5 := le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 (fun f _ => extraWits_5 f))
        (le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_5 1 ed_single 5 rfl (fun _ _ => rfl) (fun _ => rfl)))
      have hC6 := le_trans (loss_doubleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraPairs_6 1 zero_le_one)
        (by simp only [mul_one]; exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) I_6 1 ed_dbl 6 rfl (fun _ _ => rfl) (fun _ => rfl)))
      linarith
    have hB_D5 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
        ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
        (if preClosedEvent f w then 1 else 0)) ≤
        hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by
      have hStep1 : (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (if preClosedEvent f w then 1 else 0)) ≤
          ∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits_7 f w, bitReal (seqGridWitHi s u)) := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (by
          split_ifs with hPC
          · rcases hPC with ⟨u, hu7, huHi⟩
            calc (1 : ℝ) = bitReal (seqGridWitHi s u) := by rw [huHi]; rfl
              _ ≤ _ := Finset.single_le_sum (fun _ _ => bitReal_nonneg _) hu7
          · exact Finset.sum_nonneg fun _ _ => bitReal_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _) (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)))
      refine le_trans hStep1 (le_trans (loss_singleWit_le_compiled_sum hDisjCells s Base_good (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts reqLine1 excl1 extraWits_7) ?_)
      exact le_of_eq (hPullEval (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) I_7 1 ed_single 7 rfl (fun _ _ => rfl) (fun _ => rfl))
    have hSum8 : (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) =
        hypergraphPoly (H_lo (0 : Fin 8).succ) (w_lo (0 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (1 : Fin 8).succ) (w_lo (1 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (2 : Fin 8).succ) (w_lo (2 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (3 : Fin 8).succ) (w_lo (3 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (4 : Fin 8).succ) (w_lo (4 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (5 : Fin 8).succ) (w_lo (5 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (6 : Fin 8).succ) (w_lo (6 : Fin 8).succ) (seqGridPiLoFin s) +
        hypergraphPoly (H_lo (7 : Fin 8).succ) (w_lo (7 : Fin 8).succ) (seqGridPiLoFin s) := by
      simp [Fin.sum_univ_eight]
    have hLossSumLe :
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ pt ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s pt))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e : Fin m_l1, ∑ w' ∈ (candWit1 f e).erase (w e), bitReal (seqGridWitHi s w'))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ e₀ : Fin m_l0, ∑ w' ∈ candWit0 f e₀, bitReal (seqGridWitHi s w'))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((1 / 2 : ℝ) * ∑ pt ∈ mustPts f w, ∑ Ω' ∈ otherBand1Lines f pt,
            ∑ w₁ ∈ Ω', ∑ w₂ ∈ Ω'.erase w₁, bitReal (seqGridWitHi s w₁) * bitReal (seqGridWitHi s w₂))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          ((∑ z ∈ openPts f, bitReal (seqGridPtHi s z)) + (if colEvent f w then 1 else 0))) +
        (∑ f ∈ Base_good, ∑ w ∈ distinctWitTuples (candWit1 f), (1 : ℝ) *
          ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (if preClosedEvent f w then 1 else 0)) ≤
        ∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) := by
      rw [hSum8]
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hB_D1 hB_D21) hB_D20) hB_D2r) hB_D34) hB_D5).trans_eq (by ring)
    dsimp only at hMicro
    refine le_trans (sub_le_sub (le_of_eq hB0Eq.symm) hLossSumLe) (le_trans (le_of_eq ?_) hMicro)
    dsimp only [candWit1, candWit0, mustPts]
    refine congrArg₂ Sub.sub
      (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => rfl)
      (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1)
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 2))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 2; split_ifs <;> rfl))
        (Finset.sum_congr rfl fun f _ => Finset.sum_congr (by congr! 3) fun w _ => by congr 1; split_ifs <;> rfl))
  -- Package all 10 properties of `(H_lo, w_lo, E_lo, E'_lo)`!
  have hE0_0 : partialExpect pLo (H_lo 0) (w_lo 0) ∅ =
      ∑ fw ∈ I_base, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2, pLo a := by
    rw [hCompPE0 pLo ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]; rfl
  refine ⟨H_lo, w_lo, E_lo, E'_lo, hCompW0, hCompDeg, hE'0,
    fun _ => mul_le_mul_of_nonneg_right hEpToELo hV0,
    fun j => Fin.cases (by rw [hE0_0]; exact le_trans hBase0 (mul_le_mul_of_nonneg_right hCe0LeLoE hV0))
      (fun j' => le_trans (hLossEmpty j') (mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right hClo0 hEpsLe1) hCloLeLoE) hV0)) j,
    fun j A hANE => Fin.cases (by
      rw [hCompPE0 pLo A]
      by_cases hAd : d < A.card
      · have hEmp : I_base.filter (fun fw => A ⊆ edgeBase fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeBase fw).card ≤ P_new.card + m_l1 := le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _) (Nat.add_le_add_right Finset.card_image_le _)
          exact absurd (le_trans h1 (le_trans h2 (le_trans (Nat.le_add_right _ 2) hDegBase))) (not_le_of_gt hAd)
        rw [hEmp, Finset.sum_empty]; exact hE'0 0
      · simp only [one_mul]
        exact le_trans (hBaseNE A hANE (not_lt.mp hAd)) (le_trans hSsavLeEpsL
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsavLeEp hL70) hEps0) hV0)))
      (fun j' => hLossNE j' A hANE) j,
    fun _ => hKvCore,
    by rw [hE0_0]; exact hMean0,
    by calc ∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅
          ≤ ∑ _j : Fin 8, C_lo_loss * ε_win * V := Finset.sum_le_sum fun j _ => hLossEmpty j
        _ = 8 * (C_lo_loss * ε_win * V) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
        _ ≤ 8 * ((1 / 64 : ℝ) * G) := mul_le_mul_of_nonneg_left hLossTo64 (by norm_num)
        _ = (1 / 8 : ℝ) * G := by ring,
    hSandLo⟩

end NoThreeInLine.Closure
