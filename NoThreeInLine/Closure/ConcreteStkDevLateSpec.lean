import NoThreeInLine.Closure.ConcreteStkDevMeans
import NoThreeInLine.Closure.ConcreteStkDevEdges

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

noncomputable def stkResWeightedLateHiProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_l C_bj : ℝ) (hCwtl : 1 ≤ C_wt_l) (hCbj : 0 ≤ C_bj) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ N_lhi : ℕ, 100 ≤ N_lhi ∧ ∀ n ≥ N_lhi, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        ∀ (rk : StkResDevWinIdx n M_dir m_micro D₀ q)
          (r_tgt : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk)
          (hRel : StkResTargetRel rk.1.1 r_tgt)
          (wt : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → ℝ)
          (W_max v_center : ℝ)
          (pref₀ : Fin ((stkResDevWinK0 rk).1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          let r_ref := rk.1.1
          let k₀ := stkResK0 r_ref
          let k := rk.1.2.1
          let k_act := stkResKAct (N := N) q r_ref
          let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
          let st₀ := pref₀ (Fin.last k₀)
          let m₁ := k - k₀
          let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
          k₁ < k →
          0 ≤ W_max →
          (∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, 0 ≤ wt f ∧ wt f ≤ W_max) →
          W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k ≤
            C_wt_l * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k →
          (k₀ = 0 →
            |(∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, wt f) *
              stkResFullPFac hn M_dir RB2 r_tgt k - v_center| ≤
              C_bj * (1 / (RB2 : ℝ)) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k) →
          (k₀ ≠ 0 →
            v_center =
              (∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (fun f =>
                  (∀ i : Fin (2 * r_tgt.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ (stkResPOld r_tgt k₀) i (f i)) ∧
                  (∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i)), wt f) *
              (∏ j ∈ stkResPNew r_tgt k₀, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j)) →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N)
            (stkResDevWinK0 rk) pref₀ →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
          PreExtBoundAt hn M_dir RB2 k₀ st₀ →
          StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k₀ st₀ →
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
          ¬ stkResRetired r_ref k st₀ →
          ∀ (A_win : Finset (PaperRefinedCell p.R0))
            (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
            (hASub : A_win ⊆ spec.A_cur k₀)
            (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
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
            let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
            let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
              2 * (certMaxStageRate / (0.225 * certEpsDir))
            (∀ j ∈ stkResPNew r_tgt k₀,
              let c := band3RegionResCell (r_tgt.template.region (midSlot j))
              ∃ (hcA : c ∈ A_win),
                let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩ + L_mid ⟨c, hcA⟩)
                (1 - 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤ p_j ∧
                p_j ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) →
            (∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
              k₀ = 0 → pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ (2 * C_pt) / (n : ℝ)) →
            (k₀ = 0 → ∀ (i : Fin (2 * r_tgt.pathLen + 1)), i ∈ r_tgt.template.nonRootOpenSlots →
              ∀ (d_i : PaperBand1DirIdx p.R0), r_tgt.template.sig i d_i = true →
              ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt,
                let l := band1LineOfPtDir d_i (f i)
                let c := band3RegionResCell (r_tgt.template.region i)
                (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ∧
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
                  (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) →
            (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
              (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) →
            (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
              SeqGridGoodDensAll hmLe ρ_min s ∧
              (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
                (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
                pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
                pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
                  1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
              (∀ (t : Fin m₁) (v : Fin n × Fin n),
                pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)) →
            ∃ (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
              (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
              (E_hi E'_hi : Fin 3 → ℝ),
              (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
              (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
              (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
              (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
              (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 72 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 16 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
                ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f) ≤
                  hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s))

noncomputable def stkResWeightedLateLoProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_wt_l C_bj : ℝ) (hCwtl : 1 ≤ C_wt_l) (hCbj : 0 ≤ C_bj) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_con
    let C_stk_all : ℝ := (9000000 : ℝ) ^ p.Mstk
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ N_llo : ℕ, 100 ≤ N_llo ∧ ∀ n ≥ N_llo, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        ∀ (rk : StkResDevWinIdx n M_dir m_micro D₀ q)
          (r_tgt : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk)
          (hRel : StkResTargetRel rk.1.1 r_tgt)
          (wt : (Fin (2 * r_tgt.pathLen + 1) → Fin n × Fin n) → ℝ)
          (W_max v_center : ℝ)
          (pref₀ : Fin ((stkResDevWinK0 rk).1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          let r_ref := rk.1.1
          let k₀ := stkResK0 r_ref
          let k := rk.1.2.1
          let k_act := stkResKAct (N := N) q r_ref
          let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
          let st₀ := pref₀ (Fin.last k₀)
          let m₁ := k - k₀
          let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
          k₁ < k →
          0 ≤ W_max →
          (∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, 0 ≤ wt f ∧ wt f ≤ W_max) →
          W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_tgt k ≤
            C_wt_l * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k →
          (k₀ = 0 →
            |(∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt, wt f) *
              stkResFullPFac hn M_dir RB2 r_tgt k - v_center| ≤
              C_bj * (1 / (RB2 : ℝ)) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_ref k) →
          (k₀ ≠ 0 →
            v_center =
              (∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt).filter (fun f =>
                  (∀ i : Fin (2 * r_tgt.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ (stkResPOld r_tgt k₀) i (f i)) ∧
                  (∀ i ∈ r_tgt.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r_tgt.template.sig i)), wt f) *
              (∏ j ∈ stkResPNew r_tgt k₀, stkResIdealFac hn M_dir RB2 r_tgt k₀ k j)) →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N)
            (stkResDevWinK0 rk) pref₀ →
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResDevWinK0 rk) pref₀ →
          ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 (stkResDevWinK0 rk) pref₀ →
          ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResDevWinK0 rk) pref₀ →
          ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResDevWinK0 rk) pref₀ →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
          PreExtBoundAt hn M_dir RB2 k₀ st₀ →
          StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk_all k₀ st₀ →
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
          ¬ stkResRetired r_ref k st₀ →
          ∀ (A_win : Finset (PaperRefinedCell p.R0))
            (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
            (hASub : A_win ⊆ spec.A_cur k₀)
            (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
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
            let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
            let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
            let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
              2 * (certMaxStageRate / (0.225 * certEpsDir))
            (∀ j ∈ stkResPNew r_tgt k₀,
              let c := band3RegionResCell (r_tgt.template.region (midSlot j))
              ∃ (hcA : c ∈ A_win),
                let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩)
                (1 - 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j ≤ p_j ∧
                p_j ≤ (1 + 10 * ε_win) * stkResIdealFac hn M_dir RB2 r_tgt k₀ k j) →
            (∀ (c) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c),
              let hwA : seqGridWitActive spec st₀ A_win (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
              (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
                (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) →
            (k₀ = 0 → ∀ (i : Fin (2 * r_tgt.pathLen + 1)), i ∈ r_tgt.template.nonRootOpenSlots →
              ∀ (d_i : PaperBand1DirIdx p.R0), r_tgt.template.sig i d_i = true →
              ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt,
                let l := band1LineOfPtDir d_i (f i)
                let c := band3RegionResCell (r_tgt.template.region i)
                (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ∧
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
                  (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) →
            (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
              (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b w.1 (Finset.mem_filter.mp w.2).2)) ≤
                C_b1_late * ((m₁ : ℝ) / (n : ℝ))) →
            (∀ v : Fin n × Fin n,
              pLo (loThinCoord spec st₀ m₁ A_win v) ≤ (m₁ : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * Real.log (n : ℝ) / (n : ℝ))) →
            (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
              SeqGridGoodDensAll hmLe ρ_min s ∧
              (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
                (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
                pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
                pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
                  1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
              (∀ (t : Fin m₁) (v : Fin n × Fin n),
                pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)) →
            ∃ (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
              (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
              (E_lo E'_lo : Fin (8 + 1) → ℝ),
              (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
              (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
              (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
              (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
              (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 72 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_center| ≤ (1 / 16 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 16 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r_ref k) ∧
              (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                k ≤ prefixStop rStop (gluePrefixSuffix (stkResDevWinK0 rk) pref₀ (fun i => (s.ω_seq i).st)) →
                ¬ stkResRetired r_ref k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
                  (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
                  ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_tgt (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st, wt f)

end NoThreeInLine.Closure
