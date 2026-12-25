import NoThreeInLine.Closure.ConcreteConSeqEarlyHi
import NoThreeInLine.Closure.ConcreteConSeqLateHi

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

lemma conResMkParent_not_retired {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hElig : ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm r)
    (hk0Lt : conResK0 r < k)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotRet : ¬ conResRetired r k st₀)
    (τ : {j : Fin r.pathLen // j ∈ Finset.univ.filter fun j : Fin r.pathLen =>
      r.template.midPlaced j = true ∧ j ∉ Finset.univ.filter fun j' : Fin r.pathLen =>
        r.template.midPlaced j' = true ∧ paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j'))) < conResK0 r} →
      Band1StateSig certScheduleBaseActual.R0) :
    let p := certScheduleBaseActual
    let k₀ := conResK0 r
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
      r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    ¬ conResRetired (conResMkParent r P_old P_new τ) k₀ st₀ := by
  intro p k₀ P_old P_new hRetP
  have hInfo := conRes_bdyLive_of_not_retired r k st₀ hNotRet
  have hRegEq : ∀ i : Fin (2 * (conResMkParent r P_old P_new τ).pathLen + 1),
      (conResMkParent r P_old P_new τ).template.region i = r.template.region (conResMkParent_pathLen r P_old P_new τ ▸ i) := by
    cases r <;> intro i <;> rfl
  rcases hRetP with ⟨i, hiOp, hBadI⟩ | hBdy
  · have hEqLen : (conResMkParent r P_old P_new τ).pathLen = r.pathLen := conResMkParent_pathLen r P_old P_new τ
    have hValCast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin (2 * m₁ + 1)), (h ▸ x : Fin (2 * m₂ + 1)).1 = x.1 := by rintro _ _ rfl _; rfl
    have hVi : (hEqLen ▸ i).1 = i.1 := hValCast hEqLen i
    have hNP : ¬ r.isPinnedSlot (hEqLen ▸ i) := by
      have hNP' := (Finset.mem_filter.mp hiOp).2
      cases r <;> exact hNP'
    have hRegion : (conResMkParent r P_old P_new τ).template.region i = r.template.region (hEqLen ▸ i) := hRegEq i
    rw [hRegion] at hBadI
    by_cases hPl : r.template.isPlaced (hEqLen ▸ i) = true
    · have hiMem : (hEqLen ▸ i) ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
      have hL := hElig.2.2 _ hiMem
      have hNotOld : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (hEqLen ▸ i))) < k₀ := fun hLt => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
        cases r with
        | tier0 v z T =>
          dsimp [conResMkParent, ConResIdx.template, Band3PathTemplateRes.isPlaced] at hF
          unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · rename_i hOdd; rw [dif_pos hOdd] at hF
            have hi2 := i.2; dsimp only [conResMkParent, ConResIdx.pathLen] at hi2
            have hjO : (⟨i.1 / 2, by omega⟩ : Fin M) ∈ P_old := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, ?_⟩
              have hEqM : midSlot (⟨i.1 / 2, by omega⟩ : Fin M) = i := Fin.ext (by simp only [midSlot, Fin.val_mk]; rw [hVi] at hOdd; omega)
              rwa [hEqM]
            exact absurd hjO (of_decide_eq_false hF)
          · cases hPl
        | tier1 L₁ z T =>
          dsimp [conResMkParent, ConResIdx.template, Band3PathTemplateRes.isPlaced] at hF
          unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · rename_i hOdd; rw [dif_pos hOdd] at hF
            have hi2 := i.2; dsimp only [conResMkParent, ConResIdx.pathLen] at hi2
            have hjO : (⟨i.1 / 2, by omega⟩ : Fin (M - 1)) ∈ P_old := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, ?_⟩
              have hEqM : midSlot (⟨i.1 / 2, by omega⟩ : Fin (M - 1)) = i := Fin.ext (by simp only [midSlot, Fin.val_mk]; rw [hVi] at hOdd; omega)
              rwa [hEqM]
            exact absurd hjO (of_decide_eq_false hF)
          · cases hPl
        | tier2 L₁ L₂ T =>
          dsimp [conResMkParent, ConResIdx.template, Band3PathTemplateRes.isPlaced] at hF
          unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · rename_i hOdd; rw [dif_pos hOdd] at hF
            have hi2 := i.2; dsimp only [conResMkParent, ConResIdx.pathLen] at hi2
            have hjO : (⟨i.1 / 2, by omega⟩ : Fin (M - 2)) ∈ P_old := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, ?_⟩
              have hEqM : midSlot (⟨i.1 / 2, by omega⟩ : Fin (M - 2)) = i := Fin.ext (by simp only [midSlot, Fin.val_mk]; rw [hVi] at hOdd; omega)
              rwa [hEqM]
            exact absurd hjO (of_decide_eq_false hF)
          · cases hPl
      have hLeK0 : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (hEqLen ▸ i))) ≤ k₀ :=
        Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hiMem
      have hGap := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r.template.region (hEqLen ▸ i))) hL
      rcases hBadI with hNL | hLt
      · exact hNL hL
      · exact Nat.not_lt.mpr (le_trans (Nat.le_of_not_lt hNotOld) (le_trans (Nat.le_add_right _ _) hGap)) hLt
    · have hiR : (hEqLen ▸ i) ∈ r.freeOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
      have hL := hInfo.1 _ hiR
      rcases hBadI with hNL | hLt
      · exact hNL hL.1
      · exact Nat.not_lt.mpr (le_trans hk0Lt.le hL.2) hLt
  · cases r with
    | tier0 v z T => rcases hBdy with hv | hz; exact hInfo.2.1 hv; exact hInfo.2.2 hz
    | tier1 L₁ z T => rcases hBdy with hL1 | hz; exact not_le_of_gt hInfo.2.1 hL1; exact hInfo.2.2 hz
    | tier2 L₁ L₂ T => rcases hBdy with hL1 | hL2; exact not_le_of_gt hInfo.2.1 hL1; exact not_le_of_gt hInfo.2.2 hL2

private lemma s3_biUnion_range_subset_eq {α : Type*} [DecidableEq α]
    (f : ℕ → Finset α) (S : Finset α) (k₀ m₁ : ℕ)
    (h0 : f k₀ = S) (h : ∀ t : Fin m₁, f (k₀ + t.1) = S) :
    (Finset.range m₁).biUnion (fun t => f (k₀ + t)) ⊆ f k₀ :=
  Finset.biUnion_subset.mpr fun t ht =>
    ((h ⟨t, Finset.mem_range.mp ht⟩).trans h0.symm).subset

private lemma s3_sum_if_const_active_eq {α : Type*} [DecidableEq α]
    (A_cur : ℕ → Finset α) (pCell : ℕ → α → ℝ) (S : Finset α) (pS : α → ℝ)
    (k₀ m₁ : ℕ) (h0A : A_cur k₀ = S) (h0P : pCell k₀ = pS)
    (h : ∀ t : Fin m₁, A_cur (k₀ + t.1) = S ∧ pCell (k₀ + t.1) = pS)
    (c : α) (hc : c ∈ A_cur k₀) :
    (∑ t : Fin m₁, if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) =
      (m₁ : ℝ) * pCell k₀ c := by
  have hEq : ∀ t : Fin m₁, (if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) = pCell k₀ c := fun t => by
    rw [(h t).1, ← h0A, if_pos hc, (h t).2, ← h0P]
  rw [Finset.sum_congr rfl (fun t _ => hEq t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

noncomputable def conResLateGridSetupProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) : Prop :=
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ N_setup : ℕ, 100 ≤ N_setup ∧ ∀ n ≥ N_setup, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let N_hi := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
      let N_lo := 3 * (n * n) + 2 * (N * Fintype.card (PaperBand1LineIdx n p.R0))
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      let p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
      let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
      let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
        2 * (certMaxStageRate / (0.225 * certEpsDir))
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref → ¬ ruleExtBand1LineEarlyLower p.R0 γ j pref) →
        ∀ {D₀ M : ℕ} (hMLo : p.Maux ≤ M) (hMHi : M ≤ p.Mstk)
          (r : ConResIdx n p.R0 M_dir m_micro D₀ M)
          (hElig : ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm r)
          (kFin : Fin (N + 1))
          (hk0Lt : conResK0 r < kFin.1)
          (hkLeAct : kFin.1 ≤ conResKAct (N := N) q r)
          (hk1Lt : conResK0 r + Nat.floor (((conResKAct (N := N) q r - conResK0 r : ℕ) : ℝ) / (egloL n) ^ 4) < kFin.1),
          let k₀ := conResK0 r
          let k := kFin.1
          let k₀Fin : Fin (N + 1) := ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le (Nat.le_of_lt_succ kFin.2))⟩
          ∀ (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
            let st₀ := pref₀ (Fin.last k₀)
            let m₁ := k - k₀
            let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ kFin.2) k₀
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            (∀ j : Fin (N + 1), (hj : j ≤ k₀Fin) →
              ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
            0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N) k₀Fin pref₀ →
            ∃ (A_win : Finset (PaperRefinedCell p.R0))
              (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
              (hASub : A_win ⊆ spec.A_cur k₀)
              (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
              (_hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
              (_hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
              (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
              (p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ)
              (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
              (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ)
              (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
              (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
              (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
              (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
              (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ),
              let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
                L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
              let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
              let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
              μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
              (∀ j ∈ P_new,
                let c := band3RegionResCell (r.template.region (midSlot j))
                ∃ hcA : c ∈ A_win,
                  let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩ + L_mid ⟨c, hcA⟩)
                  let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                    ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                  (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) ∧
              (∀ j ∈ P_new,
                let c := band3RegionResCell (r.template.region (midSlot j))
                ∃ hcA : c ∈ A_win,
                  let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩)
                  let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                    ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                  (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) ∧
              (∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
                k₀ = 0 → pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ (2 * C_pt) / (n : ℝ)) ∧
              (∀ (c) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c),
                let hwA : seqGridWitActive spec st₀ A_win (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
                (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
                  (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) ∧
              (k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
                ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
                ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
                  let l := band1LineOfPtDir d_i (f i)
                  let c := band3RegionResCell (r.template.region i)
                  ((1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                    (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ∧
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
                    (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) ∧
                  ((1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                    (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ∧
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                      pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
                    (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i)) ∧
              (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                  pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) ∧
              (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                  ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) ∧
              (∀ v : Fin n × Fin n, pLo (loThinCoord spec st₀ m₁ A_win v) ≤
                (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * (m₁ : ℝ)) ∧
              (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
                SeqGridGoodDensAll hmLe ρ_min s ∧
                (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
                  (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
                  pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
                  pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
                    1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
                (∀ (t : Fin m₁) (v : Fin n × Fin n),
                  pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v))

set_option maxHeartbeats 1200000 in
private lemma conRes_late_grid_failLe
    {n m₁ N K_ref A_card : ℕ}
    {ε_win p_coup μ_lo_min δ C_area C_pt C_tgt failProb : ℝ}
    (hn3 : 3 ≤ n) (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hnPos : (0 : ℝ) < (n : ℝ))
    (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ)) (hLogPos : 0 < Real.log (n : ℝ))
    (hK12Pos : (0 : ℝ) < 12 * (K_ref : ℝ) + 12)
    (hTermArea0 : (0 : ℝ) ≤ 6 * C_area)
    (hTermPt0 : (0 : ℝ) ≤ 1600 * C_pt / certEpsDir)
    (hTermMsr0 : (0 : ℝ) ≤ 256 * certMaxStageRate)
    (hTermTgt0 : (0 : ℝ) ≤ 64 * C_tgt)
    (hTermK0 : (0 : ℝ) ≤ 4 * (K_ref : ℝ) + 32)
    (hδPos : 0 < δ) (hε0 : 0 < ε_win) (hε16 : ε_win ≤ 1 / 16)
    (hpCoupEq : p_coup = (n : ℝ) ^ (-20 : ℝ))
    (hNLe : (N : ℝ) ≤ certMass * (n : ℝ))
    (hm₁LeN : m₁ ≤ N) (hACard : (A_card : ℝ) ≤ (K_ref : ℝ))
    (hBRej : ((21 + Real.log 6) / Real.log 8 + 1) * Real.log (n : ℝ) ≤ (n : ℝ))
    (hBAcc1 : (6 * C_area + 1600 * C_pt / certEpsDir + 256 * certMaxStageRate + 64 * C_tgt + 4 * (K_ref : ℝ) + 32) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (hε2μ : (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8) * Real.log (n : ℝ) ≤ ε_win ^ 2 * μ_lo_min)
    (hFail0 : failProb ≤ (m₁ : ℝ) * (ε_win / 8) ^ n +
      4 * (A_card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_lo_min) +
      (A_card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ))) :
    failProb ≤ p_coup := by
  have hmLe2n : (m₁ : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (m₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₁LeN
    have h3 : certMass ≤ 2 := by unfold certMass; norm_num
    exact le_trans h1 (le_trans hNLe (mul_le_mul_of_nonneg_right h3 hnPos.le))
  have hT1 : (m₁ : ℝ) * (ε_win / 8) ^ n ≤ (1 / 3 : ℝ) * p_coup := by
    have hPowLe : (ε_win / 8) ^ n ≤ (1 / 8 : ℝ) ^ n := pow_le_pow_left₀ (div_nonneg hε0.le (by norm_num)) (by linarith only [hε16]) n
    have hLog8Pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hExpArg : 21 * Real.log (n : ℝ) + Real.log 6 ≤ (n : ℝ) * Real.log 8 := by
      have h1 : ((21 + Real.log 6) / Real.log 8) * Real.log (n : ℝ) ≤ (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) hLogPos.le) hBRej
      have hM := mul_le_mul_of_nonneg_right h1 hLog8Pos.le
      have hC : ((21 + Real.log 6) / Real.log 8) * Real.log (n : ℝ) * Real.log 8 = 21 * Real.log (n : ℝ) + Real.log 6 * Real.log (n : ℝ) := by field_simp [hLog8Pos.ne']
      have hLog6 : Real.log 6 ≤ Real.log 6 * Real.log (n : ℝ) := le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hLogGe1
      linarith only [hM, hC, hLog6]
    have hEightPow : (1 / 8 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 8)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (8 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8), ← Real.exp_neg]; congr 1; ring
    have hRhs : (1 / 3 : ℝ) * p_coup / (2 * (n : ℝ)) = Real.exp (-(21 * Real.log (n : ℝ) + Real.log 6)) := by
      rw [hpCoupEq, Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6),
          show Real.exp (21 * Real.log (n : ℝ)) = Real.exp (20 * Real.log (n : ℝ)) * (n : ℝ) by
            rw [show 21 * Real.log (n : ℝ) = 20 * Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add, Real.exp_log hnPos],
          show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      field_simp [(Real.exp_pos _).ne', hnPos.ne'] <;> ring
    calc (m₁ : ℝ) * (ε_win / 8) ^ n ≤ (2 * (n : ℝ)) * (1 / 8 : ℝ) ^ n := mul_le_mul hmLe2n hPowLe (pow_nonneg (div_nonneg hε0.le (by norm_num)) n) (mul_nonneg (by norm_num) hnPos.le)
      _ = (2 * (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log 8)) := by rw [hEightPow]
      _ ≤ (2 * (n : ℝ)) * Real.exp (-(21 * Real.log (n : ℝ) + Real.log 6)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hExpArg])) (mul_nonneg (by norm_num) hnPos.le)
      _ = (1 / 3 : ℝ) * p_coup := by rw [← hRhs]; field_simp [hnPos.ne']
  have hT2 : 4 * (A_card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_lo_min) ≤ (1 / 3 : ℝ) * p_coup := by
    have hArg : 20 * Real.log (n : ℝ) + Real.log (12 * (K_ref : ℝ) + 12) ≤ (ε_win ^ 2 / 32) * μ_lo_min := by
      have hLn0 : 0 ≤ Real.log (12 * (K_ref : ℝ) + 12) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
      have hLnMul : Real.log (12 * (K_ref : ℝ) + 12) ≤ Real.log (12 * (K_ref : ℝ) + 12) * Real.log (n : ℝ) := le_mul_of_one_le_right hLn0 hLogGe1
      have hε2μ' : 640 * Real.log (n : ℝ) + 32 * (Real.log (12 * (K_ref : ℝ) + 12) * Real.log (n : ℝ)) + 8 * Real.log (n : ℝ) ≤ ε_win ^ 2 * μ_lo_min := by
        have hEq : (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8) * Real.log (n : ℝ) = 640 * Real.log (n : ℝ) + 32 * (Real.log (12 * (K_ref : ℝ) + 12) * Real.log (n : ℝ)) + 8 * Real.log (n : ℝ) := by ring
        linarith only [hε2μ, hEq]
      linarith only [hε2μ', hLnMul, hLogGe1]
    have hExp : Real.exp (-(ε_win ^ 2 / 32) * μ_lo_min) ≤ p_coup / (12 * (K_ref : ℝ) + 12) := by
      have hEq : p_coup / (12 * (K_ref : ℝ) + 12) = Real.exp (-(20 * Real.log (n : ℝ) + Real.log (12 * (K_ref : ℝ) + 12))) := by
        rw [hpCoupEq, Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log hK12Pos,
            show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
            div_eq_mul_inv, mul_inv]
      rw [hEq, show -(ε_win ^ 2 / 32) * μ_lo_min = -((ε_win ^ 2 / 32) * μ_lo_min) by ring]
      exact Real.exp_le_exp.mpr (by linarith only [hArg])
    calc 4 * (A_card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_lo_min)
        ≤ (4 * (K_ref : ℝ) + 4) * (p_coup / (12 * (K_ref : ℝ) + 12)) :=
          mul_le_mul (by linarith only [hACard]) hExp (Real.exp_pos _).le (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
      _ = (1 / 3 : ℝ) * p_coup := by
          have h4Ne : (4 * (K_ref : ℝ) + 4) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
          rw [show 12 * (K_ref : ℝ) + 12 = 3 * (4 * (K_ref : ℝ) + 4) by ring, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h4Ne]; ring
  have hT3 : (A_card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ (1 / 3 : ℝ) * p_coup := by
    have hKLe : 6 * (K_ref : ℝ) ≤ (n : ℝ) ^ (79 : ℕ) := by
      have h1 : (4 * (K_ref : ℝ) + 32) ≤ (n : ℝ) := by
        have ha : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) := (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hδPos] : (1 - δ : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        have hb : 4 * (K_ref : ℝ) + 32 ≤ (6 * C_area + 1600 * C_pt / certEpsDir + 256 * certMaxStageRate + 64 * C_tgt + 4 * (K_ref : ℝ) + 32) * Real.log (n : ℝ) :=
          le_trans (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermTgt0])
            (le_mul_of_one_le_right (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermTgt0, hTermK0]) hLogGe1)
        linarith only [ha, hb, hBAcc1]
      have h3 : 2 * (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ n)) hnPos.le
      exact le_trans (le_trans (by linarith only [h1] : 6 * (K_ref : ℝ) ≤ 2 * (n : ℝ)) h3) (pow_le_pow_right₀ hn1 (by omega))
    have hPcEq : p_coup = 1 / ((n : ℝ) ^ (20 : ℕ)) := by
      rw [hpCoupEq, Real.rpow_neg hnPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hPcEq]
    calc (A_card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ))
        ≤ (K_ref : ℝ) * (2 * (n : ℝ)) / ((n : ℝ) ^ (100 : ℕ)) :=
          div_le_div_of_nonneg_right (mul_le_mul hACard hmLe2n (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hnPos.le 100)
      _ = (1 / 3 : ℝ) * ((6 * (K_ref : ℝ) * (n : ℝ)) / ((n : ℝ) ^ (100 : ℕ))) := by ring
      _ ≤ (1 / 3 : ℝ) * ((((n : ℝ) ^ (79 : ℕ)) * (n : ℝ)) / ((n : ℝ) ^ (100 : ℕ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKLe hnPos.le) (pow_nonneg hnPos.le 100)) (by norm_num)
      _ = (1 / 3 : ℝ) * (1 / ((n : ℝ) ^ (20 : ℕ))) := by
          rw [show ((n : ℝ) ^ (79 : ℕ)) * (n : ℝ) = (n : ℝ) ^ (80 : ℕ) by ring, show (n : ℝ) ^ (100 : ℕ) = (n : ℝ) ^ (80 : ℕ) * (n : ℝ) ^ (20 : ℕ) by ring]
          field_simp [hnPos.ne']
  exact le_trans hFail0 (by linarith only [hT1, hT2, hT3])

set_option maxHeartbeats 2000000 in
private lemma conRes_late_grid_witSumUnif
    {M_dir RB2 n k₀ m₁ : ℕ}
    (hn : 0 < n) (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hk0LtN : k₀ < Nat.floor (certMass * (n : ℝ)))
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (hASub : A_win ⊆ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c).Nonempty)
    (hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint ((concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c₁) ((concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c₂))
    (hInv1_0 : FullBand1Invariant (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀)
    (hBetaCapWin : ∀ (t : ℕ) (d : PaperBand1DirIdx certScheduleBaseActual.R0) (b : ℤ), k₀ ≤ t → t ≤ k₀ + m₁ → band1CumLoadStep M_dir n t d.1 b ≤ 2 - 0.45 * certEpsDir)
    (hAreaAll14 : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧ |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ 1 / 4)
    (hCellLo0 : ∀ c ∈ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀,
      (1 / 2 : ℝ) * concreteQRef hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k₀ c ≤ ((st₀.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hB1Track : ∀ (l' : PaperBand1LineIdx n certScheduleBaseActual.R0) (c : PaperRefinedCell certScheduleBaseActual.R0),
      c ∈ A_win → (st₀.lineState l').1 < 2 →
      ((st₀.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c ∩ latticeLinePts l'.dir l'.toLatticeIntercept).card : ℝ) ≤
        (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c)
    (L_lo L_mid : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (p_c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℝ)
    (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n certScheduleBaseActual.R0 → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    {ε_win : ℝ} (hε0 : 0 < ε_win) (hε16 : ε_win ≤ 1 / 16)
    (hPCell0 : ∀ c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win},
      0 ≤ (m₁ : ℝ) * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀ c.1)
    (hPtHiLe : ∀ (c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win})
      (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1}),
      seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ≤
        (1 + 5 * ε_win) * (((m₁ : ℝ) * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀ c.1) /
          ((st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1).card : ℝ)))
    (hPtLoLe1 : ∀ (c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win})
      (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1}),
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨c, x⟩)) ≤
        (1 - 2 * ε_win) * (((m₁ : ℝ) * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀ c.1) /
          ((st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1).card : ℝ)))
    (hPtLoLe2 : ∀ (c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win})
      (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1}),
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inr ⟨c, x⟩)) ≤
        8 * ε_win * (((m₁ : ℝ) * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀ c.1) /
          ((st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1).card : ℝ)))
    (hVirtSumLe2Tgt : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n certScheduleBaseActual.R0),
      pVirtLo t l + pVirtDel t l ≤ 2 * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate (k₀ + t.1) l) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
    let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
    let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
    let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
      2 * (certMaxStageRate / (0.225 * certEpsDir))
    (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) ∧
    (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) := by
  intro p spec pHi pLo C_pt C_b1_late
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  constructor
  · intro l excl
    let pWit : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w =>
      if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0
    have hEqS : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win), pWit w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [pWit]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqS]
    exact sum_pWit_band1Line_le hn3 hM hDiv80k hMSize hk0LtN A_win hASub hFNe hInv1_0
      hBetaCapWin hAreaAll14 hCellLo0 hB1Track
      pWit (fun w => by dsimp [pWit]; split_ifs; exact hpHi0 _; exact le_rfl)
      (K_pt := 2) (K_v := 2) (m_eff := (m₁ : ℝ)) (by norm_num) (by norm_num) (Nat.cast_nonneg _) le_rfl
      (fun c hc x hx => by
        have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
        dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]; dsimp only [pHi]
        rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl,
          pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hc⟩ x hx hxA]
        have hr0 : 0 ≤ ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) :=
          div_nonneg (hPCell0 ⟨c, hc⟩) (Nat.cast_nonneg _)
        have h1 := mul_le_mul_of_nonneg_right (by linarith only [hε16] : 1 + 5 * ε_win ≤ 2) hr0
        exact le_trans (hPtHiLe ⟨c, hc⟩ ⟨x, hx⟩) (le_trans h1 (le_of_eq (show 2 * (((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) = 2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) by ring))))
      (fun t l' => by
        dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l')) from trivial)]
        dsimp only [pHi, Function.comp_apply, hiWitCoord]; rw [Equiv.symm_apply_apply]
        change 1 - (1 - pVirtLo t l') * (1 - pVirtDel t l') ≤ 2 * spec.targetRate (k₀ + t.1) l'
        exact le_trans (by nlinarith only [hlo0 t l', hdel0 t l']) (hVirtSumLe2Tgt t l')) l excl
  · intro l excl
    let pWit : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w =>
      if h : seqGridWitActive spec st₀ A_win w then ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w h) else 0
    have hEqS : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win), pWit w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [pWit]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqS]
    exact sum_pWit_band1Line_le hn3 hM hDiv80k hMSize hk0LtN A_win hASub hFNe hInv1_0
      hBetaCapWin hAreaAll14 hCellLo0 hB1Track
      pWit (fun w => by dsimp [pWit]; split_ifs; exact Finset.sum_nonneg fun _ _ => hpLo0 _; exact le_rfl)
      (K_pt := 2) (K_v := 2) (m_eff := (m₁ : ℝ)) (by norm_num) (by norm_num) (Nat.cast_nonneg _) le_rfl
      (fun c hc x hx => by
        have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
        dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA), Fintype.sum_bool]
        have hEqF := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨c, hc⟩ x hx hxA
        have hEqT := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi true ⟨c, hc⟩ x hx hxA
        change pLo (loPtCoord spec st₀ m₁ A_win true x hxA) + pLo (loPtCoord spec st₀ m₁ A_win false x hxA) ≤ _
        dsimp only [pLo]; rw [hEqT, hEqF]
        have hr0 : 0 ≤ ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) :=
          div_nonneg (hPCell0 ⟨c, hc⟩) (Nat.cast_nonneg _)
        have h1 := mul_le_mul_of_nonneg_right (by linarith only [hε16] : 8 * ε_win + (1 - 2 * ε_win) ≤ 2) hr0
        exact le_trans (add_le_add (hPtLoLe2 ⟨c, hc⟩ ⟨x, hx⟩) (hPtLoLe1 ⟨c, hc⟩ ⟨x, hx⟩))
          (le_trans (le_of_eq (by ring)) (le_trans h1 (le_of_eq (show 2 * (((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) = 2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) by ring)))))
      (fun t l' => by
        dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l')) from trivial), Fintype.sum_bool]
        dsimp only [pLo, Function.comp_apply, loWitCoord]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        change pVirtDel t l' + pVirtLo t l' ≤ 2 * spec.targetRate (k₀ + t.1) l'
        linarith only [hVirtSumLe2Tgt t l']) l excl

set_option maxHeartbeats 2000000 in
private lemma conRes_late_grid_witApprox0Both
    {M_dir RB2 R_bdy m_micro D₀ M n k₀ k m₁ : ℕ}
    (hn : 0 < n) (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hm : 0 < m_micro)
    (hk0LtN : k₀ < Nat.floor (certMass * (n : ℝ)))
    (hkLeN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hm1Eq : m₁ = k - k₀)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (hASub : A_win ⊆ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (hAWinEq : A_win = (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c).Nonempty)
    (hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint ((concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c₁) ((concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c₂))
    (hInit0 : k₀ = 0 → st₀ = initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hStg0Eq : k₀ = 0 → ∀ t : Fin m₁,
      (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur t.1 =
        (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀ ∧
      (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell t.1 =
        (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀)
    (hAreaAll14 : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧ |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ 1 / 4)
    (hBetaCap0 : ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, ∀ b : ℤ, band1CumLoadStep M_dir n k₀ d.1 b ≤ 2 - 0.45 * certEpsDir)
    (hCellLo0 : ∀ c ∈ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀,
      (1 / 2 : ℝ) * concreteQRef hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k₀ c ≤ ((st₀.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (L_lo L_mid : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℕ)
    (p_c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win} → ℝ)
    (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
    (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n certScheduleBaseActual.R0 → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    {ε_win γ δ : ℝ} (hδDef : δ = γ / 2) (hεDef : ε_win = (n : ℝ) ^ (-δ))
    (hγPos : 0 < γ) (hε0 : 0 < ε_win) (hε16 : ε_win ≤ 1 / 16)
    (hm₁LeR : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ))
    (hLineLeTgt0 : k₀ = 0 → ∀ (t : Fin m₁) (l : PaperBand1LineIdx n certScheduleBaseActual.R0),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) ≤ spec.targetRate t.1 l ∧
      spec.targetRate t.1 l ≤ 1 / 2)
    (hpVirtLo0 : k₀ = 0 → ∀ (t : Fin m₁) (l : PaperBand1LineIdx n certScheduleBaseActual.R0),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      pVirtLo t l = min 1 (max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l))))
    (hpVirtDel0 : k₀ = 0 → ∀ (t : Fin m₁) (l : PaperBand1LineIdx n certScheduleBaseActual.R0),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      pVirtDel t l = min 1 (2 * ((ε_win / 4) * realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) +
        320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) +
        4 * spec.targetRate t.1 l * realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l))))
    (hCptBound : 1600 * ((400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) / certEpsDir ≤ (n : ℝ) ^ (1 - δ))
    (hMsrBound : 256 * certMaxStageRate ≤ (n : ℝ) ^ (1 - δ))
    (hMsrDelta : 10 * certMaxStageRate ≤ (n : ℝ) ^ δ)
    (hErrGamma : 8 * 640000 * (200 / certEpsDir) ≤ (n : ℝ) ^ ((1 / 4 : ℝ) * γ))
    (hPCell0 : ∀ c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win},
      0 ≤ (m₁ : ℝ) * (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).pCell k₀ c.1)
    (hSP2_pt : ∀ (c : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ A_win})
      (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).cellPts c.1}),
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let r_c := ((m₁ : ℝ) * spec.pCell k₀ c.1) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
      (1 - 4 * ε_win) * r_c ≤ seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨c, x⟩)) ∧
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨c, x⟩)) ≤ (1 - 2 * ε_win) * r_c ∧
      (1 - 4 * ε_win) * r_c ≤ seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ∧
      seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ≤ (1 + 5 * ε_win) * r_c) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
    let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
    k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
      ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
      ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
        let l := band1LineOfPtDir d_i (f i)
        let c := band3RegionResCell (r.template.region i)
        ((1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
          (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
            pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ∧
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
            pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
          (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) ∧
        ((1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
          (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
            pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ∧
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
            pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
          (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) := by
  intro p spec pHi pLo hk0Z i hiOp d_i _ f hf
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hpHi0 : ∀ idx, 0 ≤ pHi idx := fun idx =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hpLo0 : ∀ idx, 0 ≤ pLo idx := fun idx =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
  have hm1EqK : m₁ = k := by omega
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
  let h0_fn : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l' =>
    realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c' => spec.cellPts c') (spec.linePts l')
  set l := band1LineOfPtDir d_i (f i)
  set c := band3RegionResCell (r.template.region i)
  have hVE0 := early_band1_virt_env_k0_zero hn hM hDiv80k hMSize (hm1EqK.symm ▸ hkLeN) hγPos hε0 hε16 hAreaAll14 (hLineLeTgt0 hk0Z)
  have hLamLe : band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) ≤ certMaxStageRate * ((m₁ : ℝ) / (n : ℝ)) := by
    have := band1CumLoadStep_le_steps_mul_rate hn3 M_dir m₁ (hm1EqK.symm ▸ hkLeN) d_i.1 (c.band1Band d_i); linarith
  have hm1DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using hm₁LeR
  have h5Lam : 5 * band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) ≤ ε_win / 2 := by
    have hPow : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by
      rw [hεDef, ← Real.rpow_add hnPos]; congr 1; linarith only [hδDef]
    have h1 : 10 * band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) :=
      calc 10 * band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i)
          ≤ (10 * certMaxStageRate) * ((m₁ : ℝ) / (n : ℝ)) := by linarith only [hLamLe]
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hMsrDelta hm1DivN (div_nonneg (Nat.cast_nonneg _) hnPos.le) (Real.rpow_nonneg hnPos.le _)
    linarith only [h1, hPow]
  have hLam4 : band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) ≤ 1 / 4 := by linarith only [h5Lam, hε16]
  have hPart3 := hVE0.2.2.2.2 c d_i (f i) (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 i (Finset.mem_filter.mp hiOp).2)) hLam4 h5Lam
  dsimp only at hPart3
  have hB1LoM : ((1 / 200 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ)) ≤ concreteBeta1Cell M_dir n k c d_i := by
    have hΛLo : ((1 / 100 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ)) ≤ band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) := by
      unfold band1CumLoadStep band1CumLoadStepGen
      calc ((1 / 100 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ))
          = (1 / (n : ℝ)) * ∑ _j ∈ Finset.range m₁, (1 / 100 : ℝ) * certEpsDir := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => band1TildeLambdaGen_ge_slack _ _ _ _ _ _) (div_nonneg zero_le_one hnPos.le)
    have hL0 : 0 ≤ band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i) :=
      band1CumLoadStepGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n m₁ d_i.1 (c.band1Band d_i)
    have hApprox := (beta1Of_approx_load hL0 hLam4).1
    rw [← hm1EqK]; change _ ≤ beta1Of (band1ParamOfLoad (band1CumLoadStep M_dir n m₁ d_i.1 (c.band1Band d_i)))
    nlinarith only [hApprox, hΛLo, h5Lam, hε16, hL0]
  have hB1Pos : 0 ≤ concreteBeta1Cell M_dir n k c d_i :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) hEpsDirPos.le) (div_nonneg (Nat.cast_nonneg _) hnPos.le)) hB1LoM
  have hInv : (n : ℝ) ^ (1 - δ) / (n : ℝ) = ε_win := by
    rw [hεDef, Real.rpow_sub hnPos, Real.rpow_one, Real.rpow_neg hnPos.le]
    field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos δ).ne']
  have hRealSumEq : (∑ c' ∈ A_win.attach, ∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l,
      ((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)) = ∑ t : Fin m₁, h0_fn t l := by
    have hOpen0 : ∀ c' : PaperRefinedCell p.R0, st₀.openSet ∩ spec.cellPts c' = spec.cellPts c' := fun c' => by rw [hSt0Eq]; exact Finset.univ_inter _
    calc ∑ c' ∈ A_win.attach, ∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l, ((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)
        = ∑ c' ∈ A_win.attach, ((m₁ : ℝ) * spec.pCell k₀ c'.1) * (((spec.cellPts c'.1 ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c'.1).card : ℝ)) :=
          Finset.sum_congr rfl fun c' _ => by rw [Finset.sum_const, nsmul_eq_mul, hOpen0]; ring
      _ = ∑ c' ∈ A_win, (m₁ : ℝ) * (spec.pCell k₀ c' * (((spec.cellPts c' ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c').card : ℝ))) := by
          rw [← Finset.sum_attach A_win]; exact Finset.sum_congr rfl fun c' _ => by ring
      _ = (m₁ : ℝ) * ∑ c' ∈ spec.A_cur k₀, spec.pCell k₀ c' * (((spec.cellPts c' ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c').card : ℝ)) := by rw [← Finset.mul_sum, hAWinEq]
      _ = ∑ t : Fin m₁, h0_fn t l := by
          have hTConst : ∀ t : Fin m₁, h0_fn t l = ∑ c' ∈ spec.A_cur k₀, spec.pCell k₀ c' * (((spec.cellPts c' ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c').card : ℝ)) := fun t => by
            dsimp only [h0_fn]; unfold realHitProb
            rw [(hStg0Eq hk0Z t).1, (hStg0Eq hk0Z t).2]
            refine Finset.sum_congr rfl fun c' hc' => ?_
            have hNE : (spec.cellPts c').card ≠ 0 := by have := (hFNe c' ((Finset.ext_iff.mp hAWinEq c').mpr hc')).card_pos; rw [hOpen0] at this; omega
            rw [if_neg hNE, Finset.inter_comm]
          rw [Finset.sum_congr rfl (fun t _ => hTConst t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDropFi : ∀ (c' : {c : PaperRefinedCell p.R0 // c ∈ A_win}),
      2 * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)) ≤ (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i := fun c' => by
    have hPtU := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN hAreaAll14
      hBetaCap0 hCellLo0 (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m₁) c'.1 (hASub c'.2) (hFNe c'.1 c'.2)
    dsimp only at hPtU
    rw [show concreteQSlCell hn M_dir RB2 k₀ c'.1 = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hPtU
    change 2 * ((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ) ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) at hPtU
    have h1 : 2 * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)) ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) :=
      (le_of_eq (by ring)).trans hPtU
    have hDivN : (1600 * C_pt / certEpsDir) / (n : ℝ) ≤ ε_win := hInv ▸ div_le_div_of_nonneg_right hCptBound hnPos.le
    have hEq : (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) = (1 / 4 : ℝ) * ((1600 * C_pt / certEpsDir) / (n : ℝ)) * (((1 / 200 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ))) := by
      field_simp [hEpsDirPos.ne', hnPos.ne'] <;> ring
    refine le_trans h1 ?_; rw [hEq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hDivN (by norm_num)) hB1LoM
      (mul_nonneg (mul_nonneg (by norm_num) hEpsDirPos.le) (div_nonneg (Nat.cast_nonneg _) hnPos.le))
      (mul_nonneg (by norm_num) hε0.le)
  have hSplitCand : ∀ (g : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ),
      (∑ w ∈ (seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win), g w) =
      (∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), g (Sum.inl x)) +
      (∑ t : Fin m₁, g (Sum.inr (t, l))) := fun g => by
    have hDisjRV : Disjoint
        (((spec.linePts l ∩ st₀.openSet) \ {f i}).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) |>.filter (seqGridWitActive spec st₀ A_win))
        ((Finset.univ : Finset (Fin m₁)).image (fun t => Sum.inr (t, l)) |>.filter (seqGridWitActive spec st₀ A_win)) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, hC⟩; cases hC
    unfold seqGridCandWit; rw [Finset.filter_union, Finset.sum_union hDisjRV]
    congr 1
    · have hBi : (((spec.linePts l ∩ st₀.openSet) \ {f i}).image (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)).filter (seqGridWitActive spec st₀ A_win) =
          A_win.attach.biUnion fun c' => (((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i)).image Sum.inl := by
        ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨⟨x, ⟨⟨hxL, hxO⟩, hxNe⟩, rfl⟩, hxA⟩
          rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨c', hxC'⟩
          exact ⟨c', x, ⟨hxNe, ⟨Finset.mem_inter.mp hxC', hxL⟩⟩, rfl⟩
        · rintro ⟨c', x, ⟨hxNe, ⟨⟨hxO, hxC⟩, hxL⟩⟩, rfl⟩
          exact ⟨⟨x, ⟨⟨hxL, hxO⟩, hxNe⟩, rfl⟩, Finset.mem_biUnion.mpr ⟨c'.1, c'.2, Finset.mem_inter.mpr ⟨hxO, hxC⟩⟩⟩
      rw [hBi, Finset.sum_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun w h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨x, hx1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨x', hx2, hEq⟩; cases Sum.inl.inj hEq
        exact Finset.disjoint_left.mp (hDisjCells c₁.1 c₁.2 c₂.1 c₂.2 (fun h => hne (Subtype.ext h)))
          (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx1).2).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).1).2)]
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)
    · have hF : ((Finset.univ : Finset (Fin m₁)).image (fun t => (Sum.inr (t, l) : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁))).filter (seqGridWitActive spec st₀ A_win) =
          (Finset.univ : Finset (Fin m₁)).image (fun t => Sum.inr (t, l)) :=
        Finset.filter_true_of_mem fun _ hw => by rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; trivial
      rw [hF, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1)]
  have hDelSumSmall : (∑ t : Fin m₁, pVirtDel t l) ≤ (9 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i := by
    have hEqD : (∑ t : Fin m₁, pVirtDel t l) = ∑ t : Fin m₁, min 1 (2 * ((ε_win / 4) * h0_fn t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) + 4 * spec.targetRate t.1 l * h0_fn t l)) :=
      Finset.sum_congr rfl fun t _ => hpVirtDel0 hk0Z t l
    rw [hEqD]
    have h1 : 32 * certMaxStageRate / (n : ℝ) ≤ ε_win / 8 := by
      have hM := div_le_div_of_nonneg_right hMsrBound hnPos.le; rw [hInv] at hM
      linarith only [hM, show 8 * (32 * certMaxStageRate / (n : ℝ)) = 256 * certMaxStageRate / (n : ℝ) by ring]
    have h2 : 640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ) ≤ ε_win / 8 := by
      have hM := mul_le_mul_of_nonneg_right hErrGamma (Real.rpow_nonneg hnPos.le (-(3 / 4 : ℝ) * γ))
      rw [← Real.rpow_add hnPos, show (1 / 4 : ℝ) * γ + -(3 / 4 : ℝ) * γ = -δ by linarith only [hδDef], ← hεDef] at hM
      linarith only [hM, show 8 * (640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ)) = 8 * 640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ) by ring]
    rw [← hm1EqK]
    exact le_trans hPart3.2.2 (mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (hm1EqK ▸ hB1Pos))
  have hSumH0Virt : (1 - ε_win) * concreteBeta1Cell M_dir n k c d_i ≤ (∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l) ∧
      (∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l) ≤ (1 + 2 * ε_win) * concreteBeta1Cell M_dir n k c d_i := by
    have hEqV : (∑ t : Fin m₁, pVirtLo t l) = ∑ t : Fin m₁, min 1 (max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0_fn t l)) :=
      Finset.sum_congr rfl fun t _ => hpVirtLo0 hk0Z t l
    rw [hEqV, ← Finset.sum_add_distrib, ← hm1EqK]; exact ⟨hPart3.1, hPart3.2.1⟩
  have hH0NN : 0 ≤ ∑ t : Fin m₁, h0_fn t l := Finset.sum_nonneg fun t _ => (realHitProb_bounds (spec.A_cur t.1) (spec.pCell t.1) (fun c' => spec.cellPts c') (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le).1
  have hVLoNN : 0 ≤ ∑ t : Fin m₁, pVirtLo t l := Finset.sum_nonneg fun t _ => hlo0 t l
  have hEraseDiff : ∀ (g_pt : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ),
      (∀ c', 0 ≤ g_pt c') → (∀ c', g_pt c' ≤ 2 * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ))) →
      (∑ c' ∈ A_win.attach, ∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l, g_pt c') -
        (∑ c' ∈ A_win.attach, ∑ _x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), g_pt c') ≤
        (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i := fun g_pt hg0 hgLe => by
    rw [← Finset.sum_sub_distrib]
    have hTerm : ∀ c' ∈ A_win.attach, (∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l, g_pt c') -
        (∑ _x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), g_pt c') =
        if f i ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l then g_pt c' else 0 := fun c' _ => by
      split_ifs with hIn
      · rw [← Finset.add_sum_erase _ _ hIn]; ring
      · rw [Finset.erase_eq_of_notMem hIn, sub_self]
    rw [Finset.sum_congr rfl hTerm]
    by_cases hEx : ∃ c' ∈ A_win.attach, f i ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l
    · rcases hEx with ⟨c₀, hc0, hIn0⟩
      rw [Finset.sum_eq_single c₀ (fun c' _ hne => by
        rw [if_neg fun hIn => hne (Subtype.ext (by
          by_contra hNeC
          exact Finset.disjoint_left.mp (hDisjCells c'.1 c'.2 c₀.1 c₀.2 hNeC)
            (Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hIn0).1).2))])
        (fun h => absurd hc0 h), if_pos hIn0]
      exact le_trans (hgLe c₀) (hDropFi c₀)
    · push Not at hEx; rw [Finset.sum_eq_zero fun c' hc' => if_neg (hEx c' hc')]; exact mul_nonneg (mul_nonneg (by norm_num) hε0.le) hB1Pos
  constructor
  · let gHi : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0
    have hEqA : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win), gHi w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp [gHi]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqA, hSplitCand gHi]
    have hRealLo : (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) - (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i ≤
        ∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gHi (Sum.inl x) := by
      have hEr := hEraseDiff (fun c' => (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)))
        (fun c' => mul_nonneg (by linarith only [hε16]) (div_nonneg (hPCell0 c') (Nat.cast_nonneg _)))
        (fun c' => mul_le_mul_of_nonneg_right (by linarith only [hε0]) (div_nonneg (hPCell0 c') (Nat.cast_nonneg _)))
      have h1 : (∑ c' ∈ A_win.attach, ∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l,
            (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ))) = (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) := by
        rw [← hRealSumEq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      have h2 : (∑ c' ∈ A_win.attach, ∑ _x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i),
            (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ))) ≤
          ∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gHi (Sum.inl x) :=
        Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun x hx => by
          have hxC := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
          have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c'.1, c'.2, hxC⟩
          dsimp only [gHi]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]; dsimp only [pHi]
          rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl,
            pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi c' x hxC hxA]
          exact (hSP2_pt c' ⟨x, hxC⟩).2.2.1
      linarith only [hEr, h1, h2]
    have hRealHi : (∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gHi (Sum.inl x)) ≤
        (1 + 5 * ε_win) * (∑ t : Fin m₁, h0_fn t l) := by
      rw [← hRealSumEq, Finset.mul_sum]; refine Finset.sum_le_sum fun c' _ => ?_; rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by dsimp [gHi]; split_ifs; exact hpHi0 _; exact le_rfl) ?_
      exact Finset.sum_le_sum fun x hx => by
        have hxC := (Finset.mem_inter.mp hx).1
        have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c'.1, c'.2, hxC⟩
        dsimp only [gHi]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]; dsimp only [pHi]
        rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl,
          pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi c' x hxC hxA]
        exact (hSP2_pt c' ⟨x, hxC⟩).2.2.2
    have hVirtLoB : (∑ t : Fin m₁, pVirtLo t l) ≤ ∑ t : Fin m₁, gHi (Sum.inr (t, l)) :=
      Finset.sum_le_sum fun t _ => by
        dsimp only [gHi]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l)) from trivial)]
        dsimp only [pHi, Function.comp_apply, hiWitCoord]; rw [Equiv.symm_apply_apply]
        change pVirtLo t l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l); nlinarith only [hlo1 t l, hdel0 t l]
    have hVirtHiB : (∑ t : Fin m₁, gHi (Sum.inr (t, l))) ≤ (∑ t : Fin m₁, pVirtLo t l) + (∑ t : Fin m₁, pVirtDel t l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ => by
        dsimp only [gHi]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l)) from trivial)]
        dsimp only [pHi, Function.comp_apply, hiWitCoord]; rw [Equiv.symm_apply_apply]
        change 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) ≤ pVirtLo t l + pVirtDel t l; nlinarith only [hlo0 t l, hdel0 t l]
    constructor
    · have h1 : (1 - 4 * ε_win) * ((∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l)) ≤
          (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l) := by nlinarith only [hε0, hVLoNN]
      have h2 : (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
          (1 - 4 * ε_win) * ((1 - ε_win) * concreteBeta1Cell M_dir n k c d_i) - (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i := by
        have hSc : (1 - 10 * ε_win) ≤ (1 - 4 * ε_win) * (1 - ε_win) - (1 / 4 : ℝ) * ε_win := by nlinarith only [hε0]
        exact (mul_le_mul_of_nonneg_right hSc hB1Pos).trans_eq (by ring)
      have h3 := mul_le_mul_of_nonneg_left hSumH0Virt.1 (by linarith only [hε16] : 0 ≤ 1 - 4 * ε_win)
      linarith only [hRealLo, hVirtLoB, h1, h2, h3]
    · have h1 : (1 + 5 * ε_win) * (∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l) ≤
          (1 + 5 * ε_win) * ((∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l)) := by nlinarith only [hε0, hVLoNN]
      have h2 := mul_le_mul_of_nonneg_left hSumH0Virt.2 (by linarith only [hε0] : 0 ≤ 1 + 5 * ε_win)
      have h3 : (1 + 5 * ε_win) * ((1 + 2 * ε_win) * concreteBeta1Cell M_dir n k c d_i) + (9 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i ≤
          (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i := by
        have hSc : (1 + 5 * ε_win) * (1 + 2 * ε_win) + (9 / 4 : ℝ) * ε_win ≤ 1 + 10 * ε_win := by nlinarith only [hε0, hε16]
        exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hSc hB1Pos)
      linarith only [hRealHi, hVirtHiB, hDelSumSmall, h1, h2, h3]
  · let gLo : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w => if h : seqGridWitActive spec st₀ A_win w then pLo (loWitCoord spec st₀ m₁ A_win false w h) else 0
    have hEqA : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win), gLo w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp [gLo]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqA, hSplitCand gLo]
    have hRealLo : (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) - (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i ≤
        ∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gLo (Sum.inl x) := by
      have hEr := hEraseDiff (fun c' => (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ)))
        (fun c' => mul_nonneg (by linarith only [hε16]) (div_nonneg (hPCell0 c') (Nat.cast_nonneg _)))
        (fun c' => mul_le_mul_of_nonneg_right (by linarith only [hε0]) (div_nonneg (hPCell0 c') (Nat.cast_nonneg _)))
      have h1 : (∑ c' ∈ A_win.attach, ∑ _x ∈ (st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l,
            (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ))) = (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) := by
        rw [← hRealSumEq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      have h2 : (∑ c' ∈ A_win.attach, ∑ _x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i),
            (1 - 4 * ε_win) * (((m₁ : ℝ) * spec.pCell k₀ c'.1) / ((st₀.openSet ∩ spec.cellPts c'.1).card : ℝ))) ≤
          ∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gLo (Sum.inl x) :=
        Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun x hx => by
          have hxC := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
          have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c'.1, c'.2, hxC⟩
          dsimp only [gLo]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]; dsimp only [pLo]
          rw [show loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA = loPtCoord spec st₀ m₁ A_win false x hxA from rfl,
            pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false c' x hxC hxA]
          exact (hSP2_pt c' ⟨x, hxC⟩).1
      linarith only [hEr, h1, h2]
    have hRealHi : (∑ c' ∈ A_win.attach, ∑ x ∈ ((st₀.openSet ∩ spec.cellPts c'.1) ∩ spec.linePts l).erase (f i), gLo (Sum.inl x)) ≤
        (1 - 2 * ε_win) * (∑ t : Fin m₁, h0_fn t l) := by
      rw [← hRealSumEq, Finset.mul_sum]; refine Finset.sum_le_sum fun c' _ => ?_; rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by dsimp [gLo]; split_ifs; exact hpLo0 _; exact le_rfl) ?_
      exact Finset.sum_le_sum fun x hx => by
        have hxC := (Finset.mem_inter.mp hx).1
        have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c'.1, c'.2, hxC⟩
        dsimp only [gLo]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]; dsimp only [pLo]
        rw [show loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA = loPtCoord spec st₀ m₁ A_win false x hxA from rfl,
          pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false c' x hxC hxA]
        exact (hSP2_pt c' ⟨x, hxC⟩).2.1
    have hVirtEq : (∑ t : Fin m₁, gLo (Sum.inr (t, l))) = ∑ t : Fin m₁, pVirtLo t l :=
      Finset.sum_congr rfl fun t _ => by dsimp only [gLo]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l)) from trivial)]; dsimp only [pLo, Function.comp_apply, loWitCoord]; rw [Equiv.symm_apply_apply]; rfl
    rw [hVirtEq]
    constructor
    · have h1 : (1 - 4 * ε_win) * ((∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l)) ≤
          (1 - 4 * ε_win) * (∑ t : Fin m₁, h0_fn t l) + (∑ t : Fin m₁, pVirtLo t l) := by nlinarith only [hε0, hVLoNN]
      have h2 : (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
          (1 - 4 * ε_win) * ((1 - ε_win) * concreteBeta1Cell M_dir n k c d_i) - (1 / 4 : ℝ) * ε_win * concreteBeta1Cell M_dir n k c d_i := by
        have hSc : (1 - 10 * ε_win) ≤ (1 - 4 * ε_win) * (1 - ε_win) - (1 / 4 : ℝ) * ε_win := by nlinarith only [hε0]
        exact (mul_le_mul_of_nonneg_right hSc hB1Pos).trans_eq (by ring)
      have h3 := mul_le_mul_of_nonneg_left hSumH0Virt.1 (by linarith only [hε16] : 0 ≤ 1 - 4 * ε_win)
      linarith only [hRealLo, h1, h2, h3]
    · have h1 : (1 - 2 * ε_win) * (∑ t : Fin m₁, h0_fn t l) ≤ ∑ t : Fin m₁, h0_fn t l := by nlinarith only [hε0, hH0NN]
      have h2 : (1 + 2 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤ (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i := by nlinarith only [hε0, hB1Pos]
      linarith only [hRealHi, h1, hSumH0Virt.2, h2]

set_option maxHeartbeats 4000000 in
/-- **POLYMORPHIC LATE-WINDOW (`k₁ < k ≤ k_act`) SHARED `SeqGrid` SETUP FOR `ConResIdx`
    (`conRes_late_grid_setup`)**:
    Instantiates `seqGrid_singleStage_params_discharge` ONCE (`ε_win = n^{-δ}`, `R_rej = n`),
    `early_band1_virt_env_k0_zero`/`early_band1_virt_env_k0_pos`, and `concrete_thin_env`
    uniformly across ALL `p.Maux ≤ M ≤ p.Mstk`, exporting BOTH upper (`pHi`) and lower (`pLo`)
    probability approximations so `E_con^+` (`ruleConUpWinActual`) and `E_con` (`ruleConResWinActual`)
    share the EXACT same late-window grid construction with zero duplication! -/
theorem conRes_late_grid_setup
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    conResLateGridSetupProp hM hDiv80k hMSize q hQD := by
  unfold conResLateGridSetupProp
  intro p γ δ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  have hCmsrPos : (0 : ℝ) < certMaxStageRate := certMaxStageRate_pos
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_tgt : ℝ := certMaxStageRate / (0.225 * certEpsDir)
  have hCpt0 : (0 : ℝ) ≤ C_pt := div_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hEpsDirPos.le) _)
  have hCtgt0 : (0 : ℝ) ≤ C_tgt := div_nonneg hCmsrPos.le (mul_nonneg (by norm_num) hEpsDirPos.le)
  have hK12Pos : (0 : ℝ) < 12 * (K_ref : ℝ) + 12 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
  obtain ⟨c_area, C_area, N_cal4, hcAreaPos, hCareaPos, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  have hTermArea0 : (0 : ℝ) ≤ 6 * C_area := mul_nonneg (by norm_num) hCareaPos.le
  have hTermPt0 : (0 : ℝ) ≤ 1600 * C_pt / certEpsDir := div_nonneg (mul_nonneg (by norm_num) hCpt0) hEpsDirPos.le
  have hTermMsr0 : (0 : ℝ) ≤ 256 * certMaxStageRate := mul_nonneg (by norm_num) hCmsrPos.le
  have hTermTgt0 : (0 : ℝ) ≤ 64 * C_tgt := mul_nonneg (by norm_num) hCtgt0
  have hTermK0 : (0 : ℝ) ≤ 4 * (K_ref : ℝ) + 32 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
  obtain ⟨cOpen, N_gd, hcOpenPos, _, hGD⟩ := seqGrid_goodDens_of_not_gloFull hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := conRes_window_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_opA, _, hOpA⟩ := exists_N_openCellCard_approx_qRef_of_not_egloQ hM hDiv80k hMSize q
  obtain ⟨N_line, _, hBarLine⟩ := exists_N_sum_pCell_lineInter_le_barLambda (R0 := p.R0) hM
  have hγPos : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
  have hδPos : 0 < δ := by dsimp [δ]; linarith
  have hγSmall : γ ≤ p.eta1 / 16 := by
    dsimp [γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
    exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
  have hδLt8 : δ < p.eta1 / 8 := by dsimp [δ]; linarith
  have hExpHalf : (1 / 2 : ℝ) ≤ 1 - (31 / 100 : ℝ) * p.eta1 - γ := by
    have hE := p.eta1_lt_one_div_seven; linarith
  obtain ⟨N_mu, _, hNmu⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (20000 / c_area) * (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8) + 1) (δ := (1 / 2 : ℝ)) (by norm_num) 1
  obtain ⟨N_rej, _, hNrej⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (21 + Real.log 6) / Real.log 8 + 1) (δ := 1) zero_lt_one 1
  obtain ⟨N_acc1, _, hNacc1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 6 * C_area + 1600 * C_pt / certEpsDir + 256 * certMaxStageRate + 64 * C_tgt + 4 * (K_ref : ℝ) + 32)
    (δ := 1 - δ) (by have := p.eta1_lt_one_div_seven; linarith) 1
  obtain ⟨N_acc2, _, hNacc2⟩ := exists_N_const_mul_log_pow_le_rpow (C := 6 + 1) (δ := p.eta1 / 8 - δ) (by linarith) 1
  obtain ⟨N_acc3, _, hNacc3⟩ := exists_N_const_mul_log_pow_le_rpow (C := 16 / cOpen + 10 * certMaxStageRate + 16) (δ := δ) hδPos 1
  obtain ⟨N_acc4, _, hNacc4⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 8 * 640000 * (200 / certEpsDir) + 320000 * (1000 / certEpsDir) + 1) (δ := (1 / 4 : ℝ) * γ) (by positivity) 1
  let N_setup : ℕ := max (max (max N_cal4 N_gd) (max N_reg N_opA))
    (max (max N_line N_mu) (max (max N_rej N_acc1) (max N_acc2 (max N_acc3 N_acc4))))
  refine ⟨N_setup, le_trans hNcal100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec N_hi N_lo ε_win p_coup C_pt_g C_b1_g rStop hQSlLo hCovGlo hCovEarly D₀ M hMLo hMHi r hElig kFin hk0Lt hkLeAct hk1Lt k₀ k k₀Fin pref₀ st₀ m₁ hmLe P_old P_new hNotStop0 hPos0
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with ⟨hInit0, _, _, hInv1_0, _⟩
  have hnL : max (max N_cal4 N_gd) (max N_reg N_opA) ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_line N_mu) (max (max N_rej N_acc1) (max N_acc2 (max N_acc3 N_acc4))) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnL)
  have hnGd : N_gd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnL)
  have hnReg : N_reg ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnL)
  have hnOpA : N_opA ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnL)
  have hnLine : N_line ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnMu : N_mu ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_rej N_acc1) (max N_acc2 (max N_acc3 N_acc4)) ≤ n := le_trans (le_max_right _ _) hnR
  have hnRej : N_rej ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnAcc1 : N_acc1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnR3 : max N_acc2 (max N_acc3 N_acc4) ≤ n := le_trans (le_max_right _ _) hnR2
  have hnAcc2 : N_acc2 ≤ n := le_trans (le_max_left _ _) hnR3
  have hnAcc3 : N_acc3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR3)
  have hnAcc4 : N_acc4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR3)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 100) hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  rcases hCal4 n hnCal hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnDen, _, hCareaSmall, hAreaAcc, _, hBetaCap, _, _, _, hPCellLo, _, _, _⟩
  have hε0 : 0 < ε_win := Real.rpow_pos_of_pos hnPos _
  have hε16 : ε_win ≤ 1 / 16 := by
    have hB := hNacc3 n hnAcc3; rw [pow_one] at hB
    have h16 : (16 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by norm_num) hLogGe1)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 16 / cOpen + 10 * certMaxStageRate by have := certMaxStageRate_pos; positivity]) hLogPos.le) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, one_div_le (Real.rpow_pos_of_pos hnPos _) (by norm_num)]; linarith
  have hεGeN : (n : ℝ) ^ (-50 : ℝ) ≤ ε_win := Real.rpow_le_rpow_of_exponent_le hn1 (by
    have := p.eta1_lt_one_div_seven; dsimp [δ]; linarith)
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  rcases hReg n hnReg hn hm hMHi r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, _, _, _⟩
  change conResKAct (N := N) q r ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact le_trans hkLeAct hkActLe)
  have hm₁LeR : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
  have hkLeN : k ≤ N := Nat.le_of_lt_succ kFin.2
  have hk0AddM1 : k₀ + m₁ ≤ N := by dsimp only [m₁]; rw [Nat.add_sub_of_le hk0Lt.le]; exact hkLeN
  have hk0LtN : k₀ < N := lt_of_lt_of_le hk0Lt hkLeN
  have hm₁LeN : m₁ ≤ N := le_trans (Nat.sub_le k k₀) hkLeN
  have hm₁Pos : 0 < m₁ := Nat.sub_pos_of_lt hk0Lt
  have hNotGlo0 := hCovGlo k₀Fin pref₀ (hNotStop0 k₀Fin le_rfl)
  let A_win := (Finset.range m₁).biUnion fun t => spec.A_cur (k₀ + t)
  have hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win := fun t c hc => Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_range.mpr t.2, hc⟩
  have hGDn := hGD n hnGd hn RB2 k₀ m₁ hm₁LeR hk0AddM1 hQSlLo
  have hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty := fun c hc => (hGDn.2.2.1 pref₀ hNotGlo0.2.1 c hc).2
  obtain ⟨stK0, hStK0Eq⟩ := exists_stage_of_sup_entryTick (n := n) r.template.placedSlots
    (fun i => band3RegionResCell (r.template.region i)) hElig.2.2
  have hStgConst := singleStage_window_A_cur_const_and_mem (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2) (k₀ := k₀) (m₁ := m₁)
    hn hnDen p.C0 p.uMax p.eta1 stK0 hStK0Eq (by dsimp only [m_hi, γ, p] at hm₁LeMhi; exact le_trans (le_trans hm₁LeMhi (Nat.le_add_right _ 2)) hmGap) hk0AddM1
  have hStg0A : spec.A_cur k₀ = unifiedStageActiveCells p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, hm₁Pos⟩).1; simpa only [add_zero] using this
  have hStg0P : spec.pCell k₀ = unifiedStagePCell p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, hm₁Pos⟩).2; simpa only [add_zero] using this
  have hASub : A_win ⊆ spec.A_cur k₀ :=
    s3_biUnion_range_subset_eq spec.A_cur (unifiedStageActiveCells p.R0 M_dir stK0) k₀ m₁
      hStg0A (fun t => (hStgConst.1 t).1)
  have hAWinEq : A_win = spec.A_cur k₀ := Finset.Subset.antisymm hASub (fun c hc => hAWin ⟨0, hm₁Pos⟩ (by simpa using hc))
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hCards := card_seqGridIdx_le_of_disjoint spec st₀ m₁ A_win hDisjCells
  have hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi := le_trans hCards.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm₁LeN) _)
  have hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo := le_trans hCards.2 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm₁LeN)) _)
  have hQAcc0 : ∀ c ∈ spec.A_cur k₀,
      |((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c| ≤
        (n : ℝ) ^ (-(p.eta1 / 8)) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c := fun c hc => by
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN hc
    exact hOpA n hnOpA hn RB2 k₀ hk0LtN.le pref₀ hNotGlo0.2.1 c hcP.1 hcP.2.2.1 hcP.2.1 hcP.2.2.2
  have hCellLo0 : ∀ c ∈ spec.A_cur k₀,
      (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c ≤ ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
    have h1 := (abs_le.mp (hQAcc0 c hc)).1
    have hPowLe : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 / 2 := le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -(p.eta1 / 8) ≤ -δ)) (by linarith)
    have hQ0 : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c := concreteQRef_nonneg hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c
    nlinarith only [h1, hPowLe, hQ0]
  have hAreaAll14 : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧ |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤ 1 / 4 :=
    fun c hc hNe => ⟨(hAreaAcc c hc hNe).1, le_trans (hAreaAcc c hc hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩
  have hLineLeTgt0 : k₀ = 0 → ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
      realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) ≤ spec.targetRate t.1 l ∧
      spec.targetRate t.1 l ≤ 1 / 2 := fun hk0Z t l => by
    have htN : t.1 < N := lt_of_lt_of_le t.2 hm₁LeN
    have hRH : certMaxStageRate + (1 / 100 : ℝ) * certEpsDir ≤ (1 / 2 : ℝ) * (0.225 * certEpsDir) * (n : ℝ) := by
      have hB := hNacc1 n hnAcc1; rw [pow_one] at hB
      have hNGe : 64 * C_tgt ≤ (n : ℝ) := by
        have h1 : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) := (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 - δ : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        have h2 : 64 * C_tgt ≤ (6 * C_area + 1600 * C_pt / certEpsDir + 256 * certMaxStageRate + 64 * C_tgt + 4 * (K_ref : ℝ) + 32) * Real.log (n : ℝ) :=
          le_trans (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermK0])
            (le_mul_of_one_le_right (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermTgt0, hTermK0]) hLogGe1)
        linarith
      have hM := mul_le_mul_of_nonneg_left hNGe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.225) hEpsDirPos.le))
      have hEq : (1 / 2 : ℝ) * (0.225 * certEpsDir) * (64 * C_tgt) = 32 * certMaxStageRate := by
        dsimp [C_tgt]; have hNeE : certEpsDir ≠ 0 := hEpsDirPos.ne'
        field_simp [hNeE] <;> ring
      have hSl : (1 / 100 : ℝ) * certEpsDir ≤ 31 * certMaxStageRate := by
        have h1 := band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n t.1) l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
        unfold band1TildeLambda at h1
        have h2 := band1TildeLambdaGen_ge_slack (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n t.1) l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
        linarith
      linarith
    exact realHitProb_le_targetRate_of_barLambda hn p.C0 p.uMax p.eta1 hRH t.1 htN l
      (betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap t.1 htN.le l.dirIdx _))
      (hBarLine n hnLine hn t.1 htN l)
  let h0_fn : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l => realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l)
  let pVirtLo : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l =>
    if k₀ = 0 then min 1 (max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0_fn t l)) else 0
  let pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l =>
    if k₀ = 0 then min 1 (2 * ((ε_win / 4) * h0_fn t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) +
      4 * spec.targetRate t.1 l * h0_fn t l)) else min 1 (max 0 (spec.targetRate (k₀ + t.1) l))
  have hlo0 : ∀ t l, 0 ≤ pVirtLo t l := fun t l => by dsimp [pVirtLo]; split_ifs; exact le_min zero_le_one (le_max_left _ _); exact le_rfl
  have hlo1 : ∀ t l, pVirtLo t l ≤ 1 := fun t l => by dsimp [pVirtLo]; split_ifs; exact min_le_left _ _; exact zero_le_one
  have hdel0 : ∀ t l, 0 ≤ pVirtDel t l := fun t l => by
    dsimp [pVirtDel]; split_ifs with hkZ
    · have hh0 : 0 ≤ h0_fn t l := (realHitProb_bounds (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le).1
      have hr0 : 0 ≤ spec.targetRate t.1 l := le_trans hh0 (hLineLeTgt0 hkZ t l).1
      exact le_min zero_le_one (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg (div_nonneg hε0.le (by norm_num)) hh0) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _))) (mul_nonneg (mul_nonneg (by norm_num) hr0) hh0)))
    · exact le_min zero_le_one (le_max_left _ _)
  have hdel1 : ∀ t l, pVirtDel t l ≤ 1 := fun t l => by dsimp [pVirtDel]; split_ifs <;> exact min_le_left _ _
  let pThinHi := concretePThinHi p.C0 p.uMax p.eta1 n m₁
  have hTE := concrete_thin_env hn3 p.R0 M_dir RB2 k₀ m₁ hk0AddM1 p.C0_pos.le p.uMax_pos.le p.eta1_pos.le
  let μ_lo_min : ℝ := (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
  have hμMinPos : 0 < μ_lo_min := by dsimp [μ_lo_min]; positivity
  have hε2μ : (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8) * Real.log (n : ℝ) ≤ ε_win ^ 2 * μ_lo_min := by
    have hB := hNmu n hnMu; rw [pow_one] at hB
    have hExpEq : ε_win ^ 2 * μ_lo_min = (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1 - γ) := by
      have hSq : ε_win ^ 2 = (n : ℝ) ^ (-γ) := by
        dsimp only [ε_win, δ]; rw [← Real.rpow_natCast ((n : ℝ) ^ (-(γ / 2))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      rw [hSq]; dsimp only [μ_lo_min]; rw [show (n : ℝ) ^ (-γ) * ((c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)) =
        (c_area / 20000) * ((n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ (-γ)) by ring, ← Real.rpow_add hnPos, ← sub_eq_add_neg]
    rw [hExpEq]
    have hHalfLe : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1 - γ) := Real.rpow_le_rpow_of_exponent_le hn1 hExpHalf
    have hM := mul_le_mul_of_nonneg_left (le_trans hB hHalfLe) (show 0 ≤ c_area / 20000 by positivity)
    have hCanc : (c_area / 20000) * ((20000 / c_area) * (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8)) =
        640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8 := by field_simp [hcAreaPos.ne']
    have hLn0 : 0 ≤ Real.log (12 * (K_ref : ℝ) + 12) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
    have hEq : (c_area / 20000) * (((20000 / c_area) * (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8) + 1) * Real.log (n : ℝ)) =
      (640 + 32 * Real.log (12 * (K_ref : ℝ) + 12) + 8 + c_area / 20000) * Real.log (n : ℝ) := by
      rw [← mul_assoc, mul_add, mul_one, hCanc]
    nlinarith only [hM, hEq, hLogPos, hcAreaPos, hLn0]
  have hεμ8 : 8 ≤ ε_win * μ_lo_min := by
    have h1 : ε_win ^ 2 * μ_lo_min ≤ ε_win * μ_lo_min := mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left hε0.le (by linarith only [hε16])) hμMinPos.le
    have hLn0 : 0 ≤ Real.log (12 * (K_ref : ℝ) + 12) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
    nlinarith only [hε2μ, h1, hLogGe1, hLn0]
  have hμEqConst : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) = (m₁ : ℝ) * spec.pCell k₀ c.1 := fun c =>
    s3_sum_if_const_active_eq spec.A_cur spec.pCell (unifiedStageActiveCells p.R0 M_dir stK0)
      (unifiedStagePCell p.R0 M_dir stK0) k₀ m₁ hStg0A hStg0P hStgConst.1 c.1 (hASub c.2)
  have hμLower : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      μ_lo_min ≤ ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0 := fun c => by
    rw [hμEqConst c]
    have hP := hPCellLo k₀ m₁ hm₁LeMhi hk0AddM1 c.1 (hASub c.2)
    have hmGe : (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ (m₁ : ℝ) := le_trans hk1Gap (Nat.cast_le.mpr (Nat.sub_le_sub_right hk1Lt.le k₀))
    dsimp only [μ_lo_min]
    calc (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) = (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (c_area / 20000) := by ring
      _ ≤ (m₁ : ℝ) * spec.pCell k₀ c.1 := mul_le_mul hmGe hP (by positivity) (Nat.cast_nonneg _)
  have hμDivF : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≤ ε_win / 4 := fun c => by
    rw [hμEqConst c]
    have hFGe := (hGDn.2.2.1 pref₀ hNotGlo0.2.1 c.1 c.2).1
    have hP1 : spec.pCell k₀ c.1 ≤ 1 := by
      have hS := spec.hpSum k₀
      have hLe := Finset.single_le_sum (fun c' hc' => spec.hp0 k₀ c' hc') (hASub c.2)
      linarith
    have hB := hNacc3 n hnAcc3; rw [pow_one] at hB
    have hC : 16 / cOpen ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 10 * certMaxStageRate + 16 by have := certMaxStageRate_pos; positivity]) hLogPos.le) hB)
    have hPow : (n : ℝ) ^ (1 - γ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-γ) := by
      rw [← Real.rpow_sub hnPos]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
    have hProd : (2 / cOpen) * (n : ℝ) ^ (-γ) ≤ ε_win / 4 := by
      have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
      have h8Le16 : 8 / cOpen ≤ 16 / cOpen := div_le_div_of_nonneg_right (by norm_num) hcOpenPos.le
      have h1 : (8 / cOpen) * (n : ℝ) ^ (-γ) ≤ ε_win := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right (le_trans h8Le16 hC) (Real.rpow_nonneg hnPos.le _)
      linarith only [h1, show (2 / cOpen) * (n : ℝ) ^ (-γ) = ((8 / cOpen) * (n : ℝ) ^ (-γ)) / 4 by ring]
    calc (m₁ : ℝ) * spec.pCell k₀ c.1 / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
        ≤ (n : ℝ) ^ (1 - γ) / ((cOpen / 2) * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) :=
          div_le_div₀ (Real.rpow_nonneg hnPos.le _) (le_trans (mul_le_of_le_one_right (Nat.cast_nonneg m₁) hP1) hm₁LeR) (by positivity) hFGe
      _ = (2 / cOpen) * ((n : ℝ) ^ (1 - γ) / (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := by field_simp [hcOpenPos.ne']
      _ ≤ (2 / cOpen) * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ ε_win / 4 := hProd
  have hμUpper : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ (m₁ : ℝ) := fun c => by
    rw [hμEqConst c]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (le_trans (Finset.single_le_sum (fun c' hc' => spec.hp0 k₀ c' hc') (hASub c.2)) (spec.hpSum k₀).le)
  have hm₁LeN2 : m₁ ≤ n ^ 2 := le_trans hm₁LeN (by
    have hN2 : (N : ℝ) ≤ 2 * (n : ℝ) := le_trans (Nat.floor_le (by unfold certMass; positivity))
      (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
    have hN2' : N ≤ 2 * n := by exact_mod_cast hN2
    exact le_trans hN2' (by rw [sq]; exact Nat.mul_le_mul_right n (le_trans (by decide : 2 ≤ 3) hn3)))
  have hSP := seqGrid_singleStage_params_discharge spec st₀ k₀ m₁ (N - k₀) hmLe A_win hAWin hFNe
    pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
    hn100 hm₁LeN2 hε0 hε16 hεGeN hμMinPos hεμ8 hμLower hμUpper hμDivF n
  let μ_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c => ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0
  let L_lo : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.floor ((1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)))
  let L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.ceil (7 * ε_win * μ_c c * ((n : ℝ) ^ (100 : ℕ)))
  let p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c => 1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))
  have hpc0 : ∀ c, 0 ≤ p_c c := fun c =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg n) 100))
  have hpc1 : ∀ c, p_c c ≤ 1 := fun c => by
    dsimp only [p_c]
    have hF1 : (1 : ℝ) ≤ ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := Nat.one_le_cast.mpr (hFNe c.1 c.2).card_pos
    have hn100' : (1 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := one_le_pow₀ hn1
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hF1 hn100')
      (mul_nonneg (zero_le_one.trans hF1) (zero_le_one.trans hn100'))
  let ρ_min : ℝ := 1 - ε_win / 8
  let D_lo : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.floor ((1 - 2 * ε_win) * μ_c c)
  let D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.ceil ((1 + 2 * ε_win) * μ_c c)
  let μ_grid := seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
    pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
  let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
  let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) _).1
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i => (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) _).1
  have hFailLe : μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup :=
    conRes_late_grid_failLe hn3 hn1 hnPos hLogGe1 hLogPos hK12Pos hTermArea0 hTermPt0 hTermMsr0 hTermTgt0 hTermK0
      hδPos hε0 hε16 rfl (Nat.floor_le (by unfold certMass; positivity)) hm₁LeN
      (by exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1)
      (by have hB := hNrej n hnRej; rw [Real.rpow_one, pow_one] at hB; exact hB)
      (by have hB := hNacc1 n hnAcc1; rw [pow_one] at hB; exact hB)
      hε2μ hSP.1
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> (clear * -; omega)
  have hNewEqK0 : ∀ j ∈ P_new, paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ := fun j hj => by
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjMem : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
    have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hjMem
    have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := fun hLt =>
      (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    exact le_antisymm hLe (Nat.le_of_not_lt hNotLt)
  have hRatioNew : ∀ j ∈ P_new,
      let c := band3RegionResCell (r.template.region (midSlot j))
      ∃ hcA : c ∈ A_win,
        let r_c := μ_c ⟨c, hcA⟩ / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)
        let ideal := (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
        (1 - ε_win) * ideal ≤ r_c ∧ r_c ≤ (1 + ε_win) * ideal := fun j hj => by
    set c := band3RegionResCell (r.template.region (midSlot j))
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjPl : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
    have hcLive := hElig.2.2 (midSlot j) hjPl
    have hcCons := conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (hMidNP j)
    have hcEnt := hNewEqK0 j hj
    have hGapC := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) c hcLive
    have hcA : c ∈ A_win := by
      rw [hAWinEq]
      have hcMem : c ∈ paperRefinedCellFinset p.R0 M_dir := band3RegionResCell_mem _
      have hk0LtEx : k₀ < paperRefinedCellExitTick n p.R0 c := by
        have hmGap0 : 0 < n / certMassDen := lt_of_lt_of_le (Nat.zero_lt_succ 1) (le_trans (Nat.le_add_left 2 m_hi) hmGap)
        calc k₀ < k₀ + n / certMassDen := Nat.lt_add_of_pos_right hmGap0
          _ = paperRefinedCellEntryTick n p.R0 c + n / certMassDen := by rw [hcEnt]
          _ ≤ paperRefinedCellExitTick n p.R0 c := hGapC
      have hStage : certStageOfStep n k₀ = paperRefinedCellStage c hcLive :=
        (certStageOfStep_eq_iff_window hk0LtN (paperRefinedCellStage c hcLive)).mpr
          ⟨by rw [← paperRefinedCellEntryTick_eq_stageTick c hcLive, hcEnt],
           by rw [← paperRefinedCellExitTick_eq_stageTick c hcLive]; exact hk0LtEx⟩
      have hArea0 : 0 < polyArea p.R0 M_dir c := by
        obtain ⟨f0, hf0⟩ := hElig.1
        have hNE : (paperRefinedCellPts hn p.R0 M_dir c).Nonempty := ⟨f0 (midSlot j), band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf0).2.2.2.1 (midSlot j) (hMidNP j))⟩
        exact (hAreaAcc c hcMem hNE.card_pos.ne').1
      change c ∈ unifiedStageActiveCells p.R0 M_dir (certStageOfStep n k₀)
      rw [hStage]; unfold unifiedStageActiveCells unifiedStageActiveCellsGen paperRefinedCellStage
      cases hSl : c.phase1Slice with
      | some j1 =>
        simp only [j1.2, ↓reduceDIte, Finset.mem_filter, phase1SliceCells]
        exact ⟨⟨hcMem, hSl⟩, hArea0⟩
      | none =>
        change paperRefinedCellIsLive p.R0 c at hcLive
        unfold paperRefinedCellIsLive at hcLive; rw [hSl] at hcLive; dsimp only at hcLive ⊢
        have hs1 := hcLive.2.1; have hs2 := hcLive.2.2
        split_ifs with hLt
        · clear * - hs1 hLt; omega
        · exact Finset.mem_filter.mpr ⟨hcMem, hArea0, hcLive.1, by clear * - hs1 hs2; omega⟩
    refine ⟨hcA, ?_⟩
    have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hcA)
    have hCardPos : 0 < (paperRefinedCellPts hn p.R0 M_dir c).card := by
      obtain ⟨f0, hf0⟩ := hElig.1
      exact Finset.card_pos.mpr ⟨f0 (midSlot j), band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf0).2.2.2.1 (midSlot j) (hMidNP j))⟩
    have hArea := hAreaAcc c hcProp.1 hCardPos.ne'
    have hkLeExC : k ≤ paperRefinedCellExitTick n p.R0 c :=
      calc k ≤ k₀ + (k - k₀) := le_of_eq (Nat.add_sub_of_le hk0Lt.le).symm
        _ ≤ k₀ + m_hi := Nat.add_le_add_left hm₁LeMhi k₀
        _ ≤ k₀ + n / certMassDen := Nat.add_le_add_left (le_trans (Nat.le_add_right m_hi 2) hmGap) k₀
        _ = paperRefinedCellEntryTick n p.R0 c + n / certMassDen := by rw [hcEnt]
        _ ≤ paperRefinedCellExitTick n p.R0 c := hGapC
    have hRat := single_stage_pCell_ratio_approx hn hM hkLeN hcProp.1 hArea.1 hcLive hcCons hcEnt hk0Lt.le hkLeExC hk0LtN
      (by positivity) (le_trans hCareaSmall (min_le_left _ _)) (by positivity)
      (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -(p.eta1 / 8) ≤ -δ)) (by linarith))
      hArea.2 (hQAcc0 c (hASub hcA)) hCardPos
    have hSmall3 : 3 * (C_area / (n : ℝ) + (n : ℝ) ^ (-(p.eta1 / 8))) ≤ ε_win := by
      have h1 : 3 * (C_area / (n : ℝ)) ≤ ε_win / 2 := by
        have hB := hNacc1 n hnAcc1; rw [pow_one] at hB
        have hC1 : 6 * C_area ≤ (n : ℝ) ^ (1 - δ) := le_trans (le_mul_of_one_le_right hTermArea0 hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hTermPt0, hTermMsr0, hTermTgt0, hTermK0]) hLogPos.le) hB)
        have hInv : (n : ℝ) ^ (1 - δ) / (n : ℝ) = ε_win := by dsimp [ε_win]; rw [Real.rpow_sub hnPos, Real.rpow_one, Real.rpow_neg hnPos.le]; field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos δ).ne']
        have hM := div_le_div_of_nonneg_right hC1 hnPos.le; rw [hInv] at hM
        linarith only [hM, show 2 * (3 * (C_area / (n : ℝ))) = 6 * C_area / (n : ℝ) by ring]
      have h2 : 3 * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ ε_win / 2 := by
        have hB := hNacc2 n hnAcc2; rw [pow_one] at hB
        have hC2 : (6 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 8 - δ) := le_trans (le_mul_of_one_le_right (by norm_num) hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hLogPos.le) hB)
        have hM := mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hnPos.le (-(p.eta1 / 8)))
        rw [← Real.rpow_add hnPos, show p.eta1 / 8 - δ + -(p.eta1 / 8) = -δ by ring] at hM; dsimp only [ε_win]; linarith only [hM]
      linarith only [h1, h2]
    have hIdeal0 : 0 ≤ (concreteRhoCell n k c / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) :=
      div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (concreteQSlCell_pos _ _ _ _ _).le)
    dsimp only [μ_c]; rw [hμEqConst ⟨c, hcA⟩]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith only [hSmall3]) hIdeal0) hRat.1, le_trans hRat.2 (mul_le_mul_of_nonneg_right (by linarith only [hSmall3]) hIdeal0)⟩
  have hPtApproxHi : ∀ j ∈ P_new,
      let c := band3RegionResCell (r.template.region (midSlot j))
      ∃ hcA : c ∈ A_win,
        let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩ + L_mid ⟨c, hcA⟩)
        let ideal := (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
        (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal := fun j hj => by
    rcases hRatioNew j hj with ⟨hcA, hRLo, hRHi⟩; refine ⟨hcA, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hFNe _ hcA; have hP := hSP.2 ⟨_, hcA⟩ ⟨x₀, hx₀⟩
    have hIdeal0 : 0 ≤ (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) :=
      div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (concreteQSlCell_pos _ _ _ _ _).le)
    have h1 : (1 - 10 * ε_win) ≤ (1 - 4 * ε_win) * (1 - ε_win) := by nlinarith only [hε0]
    have h2 : (1 + 5 * ε_win) * (1 + ε_win) ≤ (1 + 10 * ε_win) := by nlinarith only [hε0, hε16]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right h1 hIdeal0) (le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRLo (by linarith only [hε16])) hP.2.2.2.1),
      le_trans hP.2.2.2.2 (le_trans (mul_le_mul_of_nonneg_left hRHi (by linarith only [hε0])) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hIdeal0))⟩
  have hPtApproxLo : ∀ j ∈ P_new,
      let c := band3RegionResCell (r.template.region (midSlot j))
      ∃ hcA : c ∈ A_win,
        let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩)
        let ideal := (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
        (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal := fun j hj => by
    rcases hRatioNew j hj with ⟨hcA, hRLo, hRHi⟩; refine ⟨hcA, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hFNe _ hcA; have hP := hSP.2 ⟨_, hcA⟩ ⟨x₀, hx₀⟩
    have hIdeal0 : 0 ≤ (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) :=
      div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (concreteQSlCell_pos _ _ _ _ _).le)
    have h1 : (1 - 10 * ε_win) ≤ (1 - 4 * ε_win) * (1 - ε_win) := by nlinarith only [hε0]
    have h2 : (1 - 2 * ε_win) * (1 + ε_win) ≤ (1 + 10 * ε_win) := by nlinarith only [hε0]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right h1 hIdeal0) (le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRLo (by linarith only [hε16])) hP.1),
      le_trans hP.2.1 (le_trans (mul_le_mul_of_nonneg_left hRHi (by linarith only [hε16])) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hIdeal0))⟩
  have hPtWtSumLo : ∀ (c) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c),
      let hwA : seqGridWitActive spec st₀ A_win (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
      (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
        (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := fun c hc w hw => by
    intro hwA
    change w ∈ st₀.openSet ∩ spec.cellPts c at hw
    rw [Fintype.sum_bool]
    have hEqF := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨c, hc⟩ w hw hwA
    have hEqT := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi true ⟨c, hc⟩ w hw hwA
    change pLo (loPtCoord spec st₀ m₁ A_win true w hwA) + pLo (loPtCoord spec st₀ m₁ A_win false w hwA) ≤ _
    dsimp only [pLo]; rw [hEqT, hEqF]
    have hP := hSP.2 ⟨c, hc⟩ ⟨w, hw⟩
    have hSum2 : seqGridProbLo (spec := spec) (st₀ := st₀) L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inr ⟨⟨c, hc⟩, ⟨w, hw⟩⟩)) +
        seqGridProbLo (spec := spec) (st₀ := st₀) L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨⟨c, hc⟩, ⟨w, hw⟩⟩)) ≤
        2 * (((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) := by
      have hP1 := hP.2.1; have hP2 := hP.2.2.1
      dsimp only at hP1 hP2
      rw [hμEqConst ⟨c, hc⟩] at hP1 hP2
      have hr0 : 0 ≤ ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) :=
        div_nonneg (hμEqConst ⟨c, hc⟩ ▸ le_trans hμMinPos.le (hμLower ⟨c, hc⟩)) (Nat.cast_nonneg _)
      nlinarith only [hP1, hP2, hr0, hε0, hε16]
    have hPtU := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN hAreaAll14
      (fun d b => hBetaCap k₀ hk0LtN.le d b) hCellLo0 (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m₁) c (hASub hc) (hFNe c hc)
    dsimp only at hPtU
    change 2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤
      (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) at hPtU
    exact le_trans hSum2 ((le_of_eq (show 2 * (((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) =
      2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) by ring)).trans hPtU)
  have hPtMaxHi0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      k₀ = 0 → pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ (2 * C_pt) / (n : ℝ) := fun x hxA hk0Z => by
    rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
    rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]
    rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxC hxA]
    have hP := (hSP.2 ⟨c, hcA⟩ ⟨x, hxC⟩).2.2.2.2
    have hLe2 : seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxC⟩⟩) ≤
        2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) := by
      dsimp only at hP
      rw [hμEqConst ⟨c, hcA⟩] at hP
      have hr0 : 0 ≤ ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) :=
        div_nonneg (hμEqConst ⟨c, hcA⟩ ▸ le_trans hμMinPos.le (hμLower ⟨c, hcA⟩)) (Nat.cast_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hε16] : 1 + 5 * ε_win ≤ 2) hr0
      exact le_trans hP (le_trans h1 (le_of_eq (show 2 * (((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) = 2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) by ring)))
    have hPtU := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN hAreaAll14
      (fun d b => hBetaCap k₀ hk0LtN.le d b) hCellLo0 (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m₁) c (hASub hcA) (hFNe c hcA)
    dsimp only at hPtU
    rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hPtU
    change 2 * ((m₁ : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) at hPtU
    have hm1LeN' : (m₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans hm₁LeMhi (le_trans (Nat.le_add_right m_hi 2) hmGap)) (Nat.div_le_self n certMassDen)
    calc _ ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) := le_trans hLe2 hPtU
      _ ≤ (2 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1LeN' (mul_nonneg (by norm_num) hCpt0)) (sq_nonneg _)
      _ = (2 * C_pt) / (n : ℝ) := by field_simp [hnPos.ne']
  have hVirtSumLe2Tgt : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0), pVirtLo t l + pVirtDel t l ≤ 2 * spec.targetRate (k₀ + t.1) l := by
    intro t l
    by_cases hkZ : k₀ = 0
    · dsimp only [pVirtLo, pVirtDel]; rw [if_pos hkZ, if_pos hkZ, hkZ, zero_add]
      have hLT := hLineLeTgt0 hkZ t l
      have hh0 : 0 ≤ h0_fn t l := (realHitProb_bounds (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le).1
      have hr0 : 0 ≤ spec.targetRate t.1 l := le_trans hh0 hLT.1
      have hLoLe : min 1 (max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0_fn t l)) ≤ spec.targetRate t.1 l := le_trans (min_le_right _ _) (max_le hr0 (by nlinarith only [hε0, hh0]))
      have hTgtGe : ((1 / 100 : ℝ) * certEpsDir) / (n : ℝ) ≤ spec.targetRate t.1 l := by
        change _ ≤ concreteTargetRateGen _ _ _ M_dir n p.R0 t.1 l; unfold concreteTargetRateGen band1BlockTargetRateGen
        have hSl := band1TildeLambdaGen_ge_slack (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n t.1) l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
        have hBt1 : band1BetaTotStep M_dir n t.1 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one _
        exact div_le_div₀ (le_trans (mul_nonneg (by norm_num) hEpsDirPos.le) hSl) hSl (mul_pos (betaTotOf_band1ParamOfLoad_pos _) hnPos) (mul_le_of_le_one_left hnPos.le hBt1)
      have hTgtLe : spec.targetRate t.1 l ≤ C_tgt / (n : ℝ) := by
        change concreteTargetRateGen _ _ _ M_dir n p.R0 t.1 l ≤ _; unfold concreteTargetRateGen band1BlockTargetRateGen
        have hTil := band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n t.1) l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))
        have hBtGe := betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap t.1 (le_trans t.2.le hm₁LeN) l.dirIdx (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)))
        calc _ ≤ certMaxStageRate / ((0.225 * certEpsDir) * (n : ℝ)) := div_le_div₀ certMaxStageRate_pos.le hTil (mul_pos (mul_pos (by norm_num) hEpsDirPos) hnPos) (mul_le_mul_of_nonneg_right hBtGe hnPos.le)
          _ = C_tgt / (n : ℝ) := by dsimp [C_tgt]; ring
      have hTgtSmall : spec.targetRate t.1 l ≤ 1 / 64 := by
        have hB := hNacc1 n hnAcc1; rw [pow_one] at hB
        have hNGe : 64 * C_tgt ≤ (n : ℝ) := by
          have h1 : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) := (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 - δ : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
          have h2 : 64 * C_tgt ≤ (6 * C_area + 1600 * C_pt / certEpsDir + 256 * certMaxStageRate + 64 * C_tgt + 4 * (K_ref : ℝ) + 32) * Real.log (n : ℝ) :=
            le_trans (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermK0])
              (le_mul_of_one_le_right (by linarith only [hTermArea0, hTermPt0, hTermMsr0, hTermTgt0, hTermK0]) hLogGe1)
          linarith only [h1, h2, hB]
        exact le_trans hTgtLe ((div_le_iff₀ hnPos).mpr (by linarith only [hNGe]))
      have hErrLe : 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) ≤ (1 / 10 : ℝ) * spec.targetRate t.1 l := by
        have hB := hNacc4 n hnAcc4; rw [pow_one] at hB
        have hP : 320000 * (1000 / certEpsDir) ≤ (n : ℝ) ^ ((3 / 4 : ℝ) * γ) := by
          have h1 : (n : ℝ) ^ ((1 / 4 : ℝ) * γ) ≤ (n : ℝ) ^ ((3 / 4 : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          have h2 : 320000 * (1000 / certEpsDir) ≤ (8 * 640000 * (200 / certEpsDir) + 320000 * (1000 / certEpsDir) + 1) * Real.log (n : ℝ) :=
            le_trans (by unfold certEpsDir; norm_num) (le_mul_of_one_le_right (by unfold certEpsDir; positivity) hLogGe1)
          linarith only [h1, h2, hB]
        have h3 : 320000 * (n : ℝ) ^ (-((3 / 4 : ℝ) * γ)) ≤ (1 / 1000 : ℝ) * certEpsDir := by
          have hM := mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hnPos.le (-((3 / 4 : ℝ) * γ)))
          rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM
          have hM2 := mul_le_mul_of_nonneg_right hM (show 0 ≤ (1 / 1000 : ℝ) * certEpsDir by unfold certEpsDir; norm_num)
          have hCanc : 320000 * (1000 / certEpsDir) * (n : ℝ) ^ (-((3 / 4 : ℝ) * γ)) * ((1 / 1000 : ℝ) * certEpsDir) = 320000 * (n : ℝ) ^ (-((3 / 4 : ℝ) * γ)) := by
            have : certEpsDir ≠ 0 := by unfold certEpsDir; norm_num
            field_simp [this]
          linarith only [hM2, hCanc]
        have hSplit : (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) = (n : ℝ) ^ (-((3 / 4 : ℝ) * γ)) / (n : ℝ) := by
          rw [show -(1 + (3 / 4 : ℝ) * γ) = -((3 / 4 : ℝ) * γ) - 1 by ring, Real.rpow_sub hnPos, Real.rpow_one]
        rw [hSplit, ← mul_div_assoc]
        calc 320000 * (n : ℝ) ^ (-((3 / 4 : ℝ) * γ)) / (n : ℝ) ≤ ((1 / 1000 : ℝ) * certEpsDir) / (n : ℝ) := div_le_div_of_nonneg_right h3 hnPos.le
          _ = (1 / 10 : ℝ) * (((1 / 100 : ℝ) * certEpsDir) / (n : ℝ)) := by ring
          _ ≤ (1 / 10 : ℝ) * spec.targetRate t.1 l := mul_le_mul_of_nonneg_left hTgtGe (by norm_num)
      have hDelLe : min 1 (2 * ((ε_win / 4) * h0_fn t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) + 4 * spec.targetRate t.1 l * h0_fn t l)) ≤ spec.targetRate t.1 l :=
        le_trans (min_le_right _ _) (by nlinarith only [hLT.1, hTgtSmall, hErrLe, hε16, hε0, hh0, hr0])
      linarith only [hLoLe, hDelLe]
    · simp only [pVirtLo, pVirtDel, if_neg hkZ, zero_add]
      have hr0 : 0 ≤ spec.targetRate (k₀ + t.1) l := by
        change 0 ≤ concreteTargetRateGen _ _ _ M_dir n p.R0 (k₀ + t.1) l; unfold concreteTargetRateGen band1BlockTargetRateGen
        exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le (mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le hnPos.le)
      have hLe : min 1 (max 0 (spec.targetRate (k₀ + t.1) l)) ≤ spec.targetRate (k₀ + t.1) l := le_trans (min_le_right _ _) (max_le hr0 le_rfl)
      linarith only [hLe, hr0]
  have hPCell0 : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win}, 0 ≤ (m₁ : ℝ) * spec.pCell k₀ c.1 := fun c =>
    hμEqConst c ▸ le_trans hμMinPos.le (hμLower c)
  have hWitSumUnif := conRes_late_grid_witSumUnif hn hn3 hM hDiv80k hMSize hk0LtN st₀ A_win hASub hFNe hDisjCells hInv1_0
    (fun t d b _ ht => hBetaCap t (le_trans ht hk0AddM1) d b) hAreaAll14 hCellLo0
    (fun l' c hc hl => card_openCell_inter_band1Line_le_of_not_b1 hn3 hk0LtN hNotGlo0.2.2
      (fun d b => hBetaCap k₀ hk0LtN.le d b) c (hASub hc) l' hl)
    L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
    hε0 hε16 hPCell0
    (fun c x => by have hP := (hSP.2 c x).2.2.2.2; dsimp only at hP; rwa [hμEqConst c] at hP)
    (fun c x => by have hP := (hSP.2 c x).2.1; dsimp only at hP; rwa [hμEqConst c] at hP)
    (fun c x => by have hP := (hSP.2 c x).2.2.1; dsimp only at hP; rwa [hμEqConst c] at hP)
    hVirtSumLe2Tgt
  have hWitSumUnifHi : ∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_g * ((m₁ : ℝ) / (n : ℝ)) :=
    hWitSumUnif.1
  have hWitSumUnifLo : ∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_g * ((m₁ : ℝ) / (n : ℝ)) :=
    hWitSumUnif.2
  have hWitApprox0Both := conRes_late_grid_witApprox0Both (R_bdy := R_bdy) hn hn3 hM hDiv80k hMSize hm hk0LtN hkLeN rfl r st₀ A_win
    hASub hAWinEq hFNe hDisjCells hInit0
    (fun hk0Z t =>
      let hEqT : k₀ + t.1 = t.1 := (congrArg (· + t.1) hk0Z).trans (Nat.zero_add t.1)
      ⟨(congrArg spec.A_cur hEqT.symm).trans ((hStgConst.1 t).1.trans hStg0A.symm), (congrArg spec.pCell hEqT.symm).trans ((hStgConst.1 t).2.trans hStg0P.symm)⟩)
    hAreaAll14 (fun d b => hBetaCap k₀ hk0LtN.le d b) hCellLo0
    L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
    rfl rfl hγPos hε0 hε16 hm₁LeR hLineLeTgt0
    (fun hk0Z t l => by dsimp only [pVirtLo]; rw [if_pos hk0Z])
    (fun hk0Z t l => by dsimp only [pVirtDel]; rw [if_pos hk0Z])
    (by change 1600 * C_pt / certEpsDir ≤ (n : ℝ) ^ (1 - δ)
        have hB := hNacc1 n hnAcc1; rw [pow_one] at hB
        exact le_trans (le_mul_of_one_le_right hTermPt0 hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hTermArea0, hTermMsr0, hTermTgt0, hTermK0]) hLogPos.le) hB))
    (by have hB := hNacc1 n hnAcc1; rw [pow_one] at hB
        exact le_trans (le_mul_of_one_le_right hTermMsr0 hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hTermArea0, hTermPt0, hTermTgt0, hTermK0]) hLogPos.le) hB))
    (by have hB := hNacc3 n hnAcc3; rw [pow_one] at hB
        exact le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hCmsrPos.le) hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hcOpenPos.le]) hLogPos.le) hB))
    (by have hB := hNacc4 n hnAcc4; rw [pow_one] at hB
        exact le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hEpsDirPos.le)) hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 320000) (div_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hEpsDirPos.le)]) hLogPos.le) hB))
    hPCell0
    (fun c x => by have hP := hSP.2 c x; dsimp only at hP; rw [hμEqConst c] at hP; exact ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.2.2⟩)
  have hThinMax : ∀ v : Fin n × Fin n, pLo (loThinCoord spec st₀ m₁ A_win v) ≤
      (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) * (m₁ : ℝ) := fun v => by
    have h1Sub : ∀ s : Finset (Fin m₁), 1 - ∏ t ∈ s, (1 - pThinHi t v) ≤ ∑ t ∈ s, pThinHi t v := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hP0 : 0 ≤ ∏ t ∈ s, (1 - pThinHi t v) := Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hTE.1 t v).2
        have hP1 : ∏ t ∈ s, (1 - pThinHi t v) ≤ 1 := Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hTE.1 t v).2) (fun t _ => by linarith [(hTE.1 t v).1])
        nlinarith only [ih, hP0, hP1, (hTE.1 a v).1, (hTE.1 a v).2]
    dsimp only [pLo, Function.comp_apply, loThinCoord]; rw [Equiv.symm_apply_apply]
    change 1 - ∏ t : Fin m₁, (1 - pThinHi t v) ≤ _
    refine le_trans (h1Sub Finset.univ) (le_trans (hTE.2.2 v) (le_of_eq (by ring)))
  have hEnvS : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < μ_grid.prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
      SeqGridGoodDensAll hmLe ρ_min s ∧
      (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
        (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
        pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
        pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
          1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
      (∀ (t : Fin m₁) (v : Fin n × Fin n),
        pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v) := fun s hPosS hStop => by
    have hInitS : (s.ω_seq 0).st = st₀ := congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
    have hk0tLeN : ∀ t : Fin m₁, k₀ + t.1 ≤ N := fun t => le_trans (Nat.add_le_add_left t.2.le k₀) hk0AddM1
    have hk0tLtK : ∀ t : Fin m₁, k₀ + t.1 < k := fun t => by
      have h1 := Nat.add_lt_add_left t.2 k₀; rwa [Nat.add_sub_of_le hk0Lt.le] at h1
    have hGlueEq : ∀ t : Fin m₁,
        (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩ =
        (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st := fun t => by
      dsimp only [gluePrefixSuffix]; split_ifs with hLe
      · have ht0 : t.1 = 0 := Nat.le_zero.mp (Nat.add_le_add_iff_left.mp (by simpa only [add_zero] using hLe))
        have hEq0 : (⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩ : Fin (N - k₀ + 1)) = 0 := Fin.ext ht0
        rw [hEq0, hInitS]; congr 1; exact Fin.ext ((congrArg (k₀ + ·) ht0).trans (Nat.add_zero k₀))
      · exact congrArg (fun idx => (s.ω_seq idx).st) (Fin.ext (Nat.add_sub_cancel_left k₀ t.1))
    have hGoodS : SeqGridGoodDensAll hmLe ρ_min s :=
      hGDn.2.2.2 pref₀ n (N - k₀) hmLe hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) s hPosS
        (fun t => by
          have hNotStopT : ¬ rStop ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩ (pathPrefix (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩) :=
            conSeq_not_rule_of_lt_prefixStop rStop _ (hk0tLeN t) (lt_of_lt_of_le (hk0tLtK t) hStop)
          have hNotGloT := hCovGlo ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩ _ hNotStopT
          exact ⟨hNotGloT.1, hNotGloT.2.1⟩)
        hNotGlo0.2.1 hPos0
        (fun j hj => (hCovGlo j _ (hNotStop0 j (Fin.le_iff_val_le_val.mpr hj))).1)
    refine ⟨hGoodS, fun t l hl => ?_, fun t v => hTE.2.1 t v _⟩
    dsimp only [pVirtLo, pVirtDel]; split_ifs with hkZ
    · have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hkZ
      have hm1EqK : m₁ = k := by dsimp only [m₁]; rw [hkZ, Nat.sub_zero]
      have hVE0 := early_band1_virt_env_k0_zero hn hM hDiv80k hMSize (hm1EqK.symm ▸ hkLeN) hγPos hε0 hε16 hAreaAll14 (hLineLeTgt0 hkZ)
      have hNotStopT : ¬ rStop ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩ (pathPrefix (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩) :=
        conSeq_not_rule_of_lt_prefixStop rStop _ (hk0tLeN t) (lt_of_lt_of_le (hk0tLtK t) hStop)
      have hNotEarly := hCovEarly ⟨k₀ + t.1, Nat.lt_succ_of_le (hk0tLeN t)⟩ _ hNotStopT
      set stT := (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st
      have hLost : ((spec.linePts l \ stT.openSet).card : ℝ) ≤ (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ) := by
        by_contra hGt; push Not at hGt
        refine hNotEarly ⟨le_trans (by change k₀ + t.1 ≤ m₁; rw [hkZ, zero_add]; exact t.2.le) hm₁LeMhi, l, ?_, ?_⟩
        · simpa only [pathPrefix, Fin.val_last, hGlueEq t] using hl
        · have hGt' : (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ) < ((latticeLinePts l.dir l.toLatticeIntercept \ stT.openSet).card : ℝ) := hGt
          simpa only [pathPrefix, Fin.val_last, hGlueEq t] using hGt'
      have hG0 : SeqGridGoodDens spec (initFullState n (PaperBand1LineIdx n p.R0)) 0 (1 - ε_win / 8) t.1 stT := by
        have hGt0 : SeqGridGoodDens spec st₀ k₀ (1 - ε_win / 8) t.1 stT := hGoodS t
        rwa [hkZ, hSt0Eq] at hGt0
      have hVEt := hVE0.2.2.1 t l stT hl hG0 hLost
      have hK0Add : k₀ + t.1 = t.1 := by rw [hkZ, zero_add]
      rwa [hK0Add]
    · exact (early_band1_virt_env_k0_pos spec k₀ m₁).2.2 t l _ hl
  refine ⟨A_win, hAWin, hASub, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
    pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
    ρ_min, D_lo, D_hi, ?_⟩
  intro _ _ _
  exact ⟨hFailLe, hPtApproxHi, hPtApproxLo, hPtMaxHi0, hPtWtSumLo, hWitApprox0Both,
    hWitSumUnifHi, hWitSumUnifLo, hThinMax, hEnvS⟩

/-- Explicit vanishing `O(n^{-10})` tail bound for the auxiliary `E_con^+` activation-window rule
    `ruleConUpWinActual` (`M ∈ [p.Maux, p.Mstk - 1]`)! -/
noncomputable def conUpWinActualTailBound (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let d : ℕ := q.Mfac + 2
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  let C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (1 + 6 * C_N ^ d) / ((n : ℝ) ^ (10 : ℕ))

/-- `conUpWinActualTailBound M_dir D₀ q n → 0` as `n → ∞`. -/
theorem conUpWinActualTailBound_tendsto_zero (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    Filter.Tendsto (conUpWinActualTailBound M_dir D₀ q) Filter.atTop (nhds 0) := by
  unfold conUpWinActualTailBound
  dsimp only
  have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (10 : ℕ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hMul := hInv.const_mul
    (((certScheduleBaseActual.Mstk - certScheduleBaseActual.Maux : ℕ) : ℝ) *
      (9 * ((2 : ℝ) ^ certScheduleBaseActual.Mstk * (((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) *
        (1 + (D₀ : ℝ) ^ 2) * (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (5 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (1 + 6 * (5 + 20 * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * (certScheduleBaseActual.R0 : ℝ)) ^ (q.Mfac + 2)))
  rw [mul_zero] at hMul
  exact hMul.congr fun n => by rw [← div_eq_mul_inv]

set_option maxHeartbeats 1200000 in
/-- **MAIN `E_con^+` EXPORT (`concretePaperSpecFull_conUpWinActual_tail_discharged`)**:
    Discharges the one-sided upper activation-window stopping rule `ruleConUpWinActual` across
    ALL auxiliary path lengths `M ∈ [p.Maux, p.Mstk - 1]` with `O(n^{-10}) → 0` tail!
    Uses ONLY `H_hi 0..2` (`concretePaperSpecFull_seqGrid_frozenWindow_tail_active_upper`),
    requiring ZERO lower sandwich (`H_lo`) and ZERO circularity with `M = p.Mstk`! -/
theorem concretePaperSpecFull_conUpWinActual_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_stk
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ¬ ruleExtBand1LineEarlyLower p.R0 γ j pref ∧
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1)) ∧
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j.1 (pref (Fin.last j.1))) →
        (∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ rStop j pref →
          ∀ u : EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk,
            conResKAct (N := N) q u.2 < j.1 → ¬ conResRetired u.2 j.1 (pref (Fin.last j.1)) →
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last j.1)) ≤
              conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 j.1 +
              conResFV n j.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ u.2 j.1 +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 j.1) →
        μ.probOf (fun ω =>
          prefixStop (ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ N ∧
          prefixStop (ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
        conUpWinActualTailBound M_dir D₀ q n := by
  intro p γ C_stk C_stk1
  obtain ⟨_, _, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_bd, _, hBd⟩ := conUpBoundAt_of_not_win_and_post hM hDiv80k hMSize q hQD C_g hCg
  have hEarlyRaw := conRes_early_hi_discharge hM hDiv80k hMSize q hQD D₀
  unfold conResEarlyHiProp at hEarlyRaw
  obtain ⟨N_early, _, hEarly⟩ := hEarlyRaw
  have hSetupRaw := conRes_late_grid_setup hM hDiv80k hMSize q hQD
  unfold conResLateGridSetupProp at hSetupRaw
  obtain ⟨N_setup, _, hSetup⟩ := hSetupRaw
  have hLHiRaw := conRes_late_hi_discharge hM hDiv80k hMSize q hQD D₀ C_g hCg
  unfold conResLateHiProp at hLHiRaw
  obtain ⟨N_lhi, _, hLHi⟩ := hLHiRaw
  refine ⟨max (max N_cal4 N_bd) (max N_early (max N_setup N_lhi)), le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec μ rStop hQSlLo hCovGlo hCovExt hCovPost
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnGe)
  have hnBd : N_bd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnGe)
  have hnR : max N_early (max N_setup N_lhi) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnEarly : N_early ≤ n := le_trans (le_max_left _ _) hnR
  have hnSetup : N_setup ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR)
  have hnLHi : N_lhi ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 100) hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  set d : ℕ := q.Mfac + 2
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set N_hi : ℕ := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
  set lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
  set p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
  let G_fn : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q → ℝ := fun uk =>
    conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ uk.1.1.2 uk.1.2.1
  let ε_mean : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q → ℝ := fun uk => (1 / 4 : ℝ) * G_fn uk
  let ε_exc : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q → ℝ := fun uk => (1 / 6 : ℝ) * G_fn uk
  let dev : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q → ℝ := fun uk => (1 / 36 : ℝ) * G_fn uk
  have hTolEq : (fun uk => ε_mean uk + ε_exc uk + 3 * dev uk) = conUpWinTol hn M_dir RB2 R_bdy m_micro D₀ hm q := by
    funext uk; dsimp only [ε_mean, ε_exc, dev, G_fn, conUpWinTol]; ring
  have hRuleEq : ruleFrozenWindowActiveUpper (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q)
      (conUpWinRetired hn M_dir RB2 R_bdy m_micro D₀ hm q) (conUpWinVPref hn M_dir RB2 R_bdy m_micro D₀ hm q)
      (conUpWinVRef hn M_dir RB2 R_bdy m_micro D₀ hm q) (fun uk => ε_mean uk + ε_exc uk + 3 * dev uk) =
      ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q := by rw [hTolEq]; rfl
  have hTail := concretePaperSpecFull_seqGrid_frozenWindow_tail_active_upper (N := N) hn p.R0 M_dir RB2
    p.C0 p.uMax p.eta1 rStop
    (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q) (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (fun uk => Fin.lt_def.mpr uk.2.2.1)
    (conUpWinRetired hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (fun uk ω hPosω hRet0 => conResRetired_mono hn uk.1.1.2 ω hPosω (Fin.le_iff_val_le_val.mpr uk.2.2.1.le) le_rfl hRet0)
    (conUpWinVPref hn M_dir RB2 R_bdy m_micro D₀ hm q) (conUpWinVRef hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (N_hi := N_hi) (d := d) (lam := lam) (p_coup := p_coup)
    (by dsimp [lam]; have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith only [hd0, hLogGe1]) (by dsimp [p_coup]; positivity)
    ε_mean ε_exc dev
    (fun uk pref₀ hNotStop0 hNotWin0 hNotRet0 hPos0 => by
      have hNotWinAt0 : ¬ ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀ := by
        have hW := hNotWin0 (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) le_rfl; rw [hRuleEq] at hW; exact hW
      have hPostAt0 := hCovPost (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀
        (hNotStop0 (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) le_rfl)
      have hExt0 := hCovExt (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀
        (hNotStop0 (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) le_rfl)
      set dM := uk.1.1.1
      set r := uk.1.1.2
      have hMLo : p.Maux ≤ p.Maux + dM.1 := Nat.le_add_right _ _
      have hMHiLt : p.Maux + dM.1 < p.Mstk := by have hdM := dM.2; have hM60 := p.Maux_ge_60; have hMstk : p.Mstk = 3 * p.Maux + 6 := rfl; dsimp only [p] at hdM hM60 hMstk ⊢; omega
      have hCon0 : ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ (p.Maux + dM.1) hm ((330000 : ℝ) ^ p.Mstk + 2)
          (conResK0 r) (pref₀ (Fin.last (conResK0 r))) :=
        hBd n hnBd hn3 RB2 R_bdy m_micro D₀ hm (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀ hPos0 hNotWinAt0 hPostAt0
          (p.Maux + dM.1) hMLo hMHiLt
      have hGPos : 0 ≤ G_fn uk := by
        unfold G_fn conResGVVScaleFull
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r uk.1.2.1 := by
          unfold conResVScale; exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
            (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hBeta0 : ∀ (c : PaperRefinedCell p.R0) (d_i : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n uk.1.2.1 c d_i := fun c d_i => by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
          (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
          (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) uk.1.2.1 (band3RegionResCell (r.template.region i))])))
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d_i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d_i]))) hVS0
      let k₀ := conResK0 r
      let k := uk.1.2.1
      let k_act := conResKAct (N := N) q r
      let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
      by_cases hkLe1 : k ≤ k₁
      · rcases hEarly n hnEarly hn rStop hQSlLo hCovGlo (fun j pref hNS => ⟨(hCovExt j pref hNS).2.1, (hCovExt j pref hNS).2.2.1⟩)
            hMLo hMHiLt.le r uk.2.1 uk.1.2 uk.2.2.1 uk.2.2.2 hkLe1 pref₀ hPos0 hNotStop0 hCon0 hExt0.2.2.2 hNotRet0 with
          ⟨R_rej, A_win, hAWin, hFNe, hCardHi, _, L_lo, L_mid, p_c, hpc0, hpc1,
           pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
           H_hi, w_hi, E_hi, E'_hi, hFailLe, hwHi, hDegHi, hE'0, hE'Le, hPE0, hPENE, hKv, hE0Le16, hVRefLe16, hExc, hSandHi⟩
        have hVRef0 : 0 ≤ conUpWinVRef hn M_dir RB2 R_bdy m_micro D₀ hm q uk :=
          (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ (p.Maux + dM.1) r k).1
        refine ⟨R_rej, A_win, hAWin, hFNe, hCardHi, L_lo, L_mid, p_c, hpc0, hpc1,
          pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
          H_hi, w_hi, E_hi, E'_hi, hFailLe, hwHi, hDegHi, hE'0, hE'Le, hPE0, hPENE, hKv,
          le_trans (sub_le_self _ hVRef0) (le_trans hE0Le16 (mul_le_mul_of_nonneg_right (by norm_num) hGPos)),
          le_trans hExc (mul_le_mul_of_nonneg_right (by norm_num) hGPos), ?_⟩
        intro s hPosS hStop hNotRetS hNotFailS
        have hGlueAtK : pathPrefix (gluePrefixSuffix (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀ (fun i => (s.ω_seq i).st))
            (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk)
            (Fin.last (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk).1) =
            (s.ω_seq ⟨k - k₀, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ uk.1.2.2) k₀)⟩).st := by
          dsimp only [pathPrefix, gluePrefixSuffix, conUpWinK1, conUpWinK0]
          have hNotLe : ¬ uk.1.2.1 ≤ conResK0 uk.1.1.2 := by have := uk.2.2.1; omega
          simp only [Fin.val_last]; rw [dif_neg hNotLe]
        unfold conUpWinVPref; rw [hGlueAtK]; exact hSandHi s hPosS hStop hNotRetS hNotFailS
      · rcases hSetup n hnSetup hn rStop hQSlLo hCovGlo (fun j pref hNS => (hCovExt j pref hNS).1)
            hMLo hMHiLt.le r uk.2.1 uk.1.2 uk.2.2.1 uk.2.2.2 (not_le.mp hkLe1) pref₀ hNotStop0 hPos0 with
          ⟨A_win, hAWin, hASub, hFNe, hCardHi, _, L_lo, L_mid, p_c, hpc0, hpc1,
           pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
           hFailLe, hPtApproxHi, _, hPtMaxHi0, _, hWitApprox0Both, hWitSumUnifHi, _, _, hEnvS⟩
        have hParUp : 0 < k₀ → ∀ τ,
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            let rPar := conResMkParent r P_old P_new τ
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar (pref₀ (Fin.last k₀)) ≤
              conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
              conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀ := fun _ τ =>
          conUpTrackAt_of_not_win_and_post hn3 hm q hCg (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀ hPos0 hNotWinAt0 hPostAt0
            ⟨dM, conResMkParent r _ _ τ⟩ (conResMkParent_not_retired hn hm r uk.2.1 uk.2.2.1 _ hNotRet0 τ)
        rcases hLHi n hnLHi hn rStop hQSlLo hMLo hMHiLt.le r uk.2.1 uk.1.2 uk.2.2.1 uk.2.2.2 (not_le.mp hkLe1) pref₀
            hPos0 hExt0.2.1 hExt0.2.2.1 hCon0 hExt0.2.2.2 hParUp hNotRet0
            A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
            hPtApproxHi hPtMaxHi0 (fun hkZ i hi d_i hS f hf => (hWitApprox0Both hkZ i hi d_i hS f hf).1) hWitSumUnifHi hEnvS with
          ⟨H_hi, w_hi, E_hi, E'_hi, hwHi, hDegHi, hE'0, hE'Le, hPE0, hPENE, hKv, hMeanUp, _, hExc, hSandHi⟩
        refine ⟨n, A_win, hAWin, hFNe, hCardHi, L_lo, L_mid, p_c, hpc0, hpc1,
          pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
          H_hi, w_hi, E_hi, E'_hi, hFailLe, hwHi, hDegHi, hE'0, hE'Le, hPE0, hPENE, hKv,
          le_trans hMeanUp (mul_le_mul_of_nonneg_right (by norm_num) hGPos),
          le_trans hExc (mul_le_mul_of_nonneg_right (by norm_num) hGPos), ?_⟩
        intro s hPosS hStop hNotRetS hNotFailS
        have hGlueAtK : pathPrefix (gluePrefixSuffix (conUpWinK0 hn M_dir RB2 R_bdy m_micro D₀ hm q uk) pref₀ (fun i => (s.ω_seq i).st))
            (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk)
            (Fin.last (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk).1) =
            (s.ω_seq ⟨k - k₀, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ uk.1.2.2) k₀)⟩).st := by
          dsimp only [pathPrefix, gluePrefixSuffix, conUpWinK1, conUpWinK0]
          have hNotLe : ¬ uk.1.2.1 ≤ conResK0 uk.1.1.2 := by have := uk.2.2.1; omega
          simp only [Fin.val_last]; rw [dif_neg hNotLe]
        unfold conUpWinVPref; rw [hGlueAtK]; exact hSandHi s hPosS hStop hNotRetS hNotFailS)
  dsimp only at hTail
  rw [hRuleEq] at hTail
  refine le_trans hTail ?_
  set C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  set C_N : ℝ := 5 + 20 * (D : ℝ) * (p.R0 : ℝ)
  have hCardW : (Fintype.card (ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ) ≤
      ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (n : ℝ) ^ (10 : ℕ) :=
    (card_conResWinIdx_and_up_le M_dir D₀ q hn3).2
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := le_trans (Nat.floor_le (by unfold certMass; positivity))
    (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
  have hB1Card : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) := by
    have h1 := card_paperBand1LineIdx_le n p.R0
    have hR1 : (1 : ℝ) ≤ (p.R0 : ℝ) := by exact_mod_cast p.R0_pos
    have hM := mul_le_mul_of_nonneg_left (by nlinarith only [hR1, hn1] : 4 * (p.R0 : ℝ) * (n : ℝ) + 1 ≤ 5 * (p.R0 : ℝ) * (n : ℝ)) (Nat.cast_nonneg D)
    linarith [h1, hM]
  have hNhiLe : (N_hi + 2 : ℝ) ≤ C_N * (n : ℝ) ^ (2 : ℕ) := by
    have h1 : (N_hi + 2 : ℝ) = 2 * (n : ℝ) ^ (2 : ℕ) + (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) + 2 := by dsimp only [N_hi]; push_cast; ring
    have h2 : (N : ℝ) * (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ 10 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
      have := mul_le_mul hNLe2n hB1Card (Nat.cast_nonneg _) (by positivity)
      linarith [show 2 * (n : ℝ) * (5 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ)) = 10 * (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) by ring]
    have h2Le : (2 : ℝ) ≤ 3 * (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn1]
    rw [h1]; dsimp only [C_N]; nlinarith only [h2, h2Le, show (0 : ℝ) ≤ (D : ℝ) * (p.R0 : ℝ) * (n : ℝ) ^ (2 : ℕ) by positivity]
  have hExpEq : Real.exp (-lam) = 1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ)) := by
    dsimp only [lam]
    rw [show -((2 * (d : ℝ) + 20) * Real.log (n : ℝ)) = -(((2 * d + 20 : ℕ) : ℝ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hnPos, Real.rpow_natCast, ← inv_eq_one_div, pow_add]
  have hPcEq : p_coup = 1 / ((n : ℝ) ^ (20 : ℕ)) := by
    dsimp only [p_coup]; rw [Real.rpow_neg hnPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hPowHi : ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) ≤ C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by
    have hP : (N_hi + 2 : ℝ) ^ d ≤ C_N ^ d * (n : ℝ) ^ (2 * d) := by
      calc (N_hi + 2 : ℝ) ^ d ≤ (C_N * (n : ℝ) ^ (2 : ℕ)) ^ d := pow_le_pow_left₀ (by positivity) hNhiLe d
        _ = C_N ^ d * ((n : ℝ) ^ (2 : ℕ)) ^ d := mul_pow _ _ _
        _ = C_N ^ d * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
    rw [hExpEq]
    calc (N_hi + 2 : ℝ) ^ d * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ)))
        ≤ (C_N ^ d * (n : ℝ) ^ (2 * d)) * (1 / ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ (20 : ℕ))) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = C_N ^ d / ((n : ℝ) ^ (20 : ℕ)) := by field_simp [(pow_pos hnPos (2 * d)).ne', (pow_pos hnPos 20).ne']
  have hBracket : p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) ≤ (1 + 6 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_left hPowHi (by norm_num : (0 : ℝ) ≤ 6)
    rw [hPcEq, mul_assoc 6]; linarith [show 1 / (n : ℝ) ^ (20 : ℕ) + 6 * (C_N ^ d / (n : ℝ) ^ (20 : ℕ)) = (1 + 6 * C_N ^ d) / (n : ℝ) ^ (20 : ℕ) by ring]
  have hBr0 : 0 ≤ p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) := by dsimp [p_coup]; positivity
  unfold conUpWinActualTailBound; dsimp only
  calc (Fintype.card (ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ) * (p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam))
      ≤ (((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (n : ℝ) ^ (10 : ℕ)) * ((1 + 6 * C_N ^ d) / ((n : ℝ) ^ (20 : ℕ))) :=
        mul_le_mul hCardW hBracket hBr0
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _)
              (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (sq_nonneg _))) (Nat.cast_nonneg _)) _)))
              (pow_nonneg (by norm_num) _)))
            (pow_nonneg hnPos.le _))
    _ = ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (1 + 6 * C_N ^ d) / ((n : ℝ) ^ (10 : ℕ)) := by
        rw [show (n : ℝ) ^ (20 : ℕ) = (n : ℝ) ^ (10 : ℕ) * (n : ℝ) ^ (10 : ℕ) by ring]
        field_simp [(pow_pos hnPos 10).ne']


end NoThreeInLine.Closure
