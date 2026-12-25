import NoThreeInLine.Closure.ConcreteStkSeqCore

/-! # ConcreteStkSeqLateHi -/

namespace NoThreeInLine.Closure

set_option maxRecDepth 65536

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

private lemma stkSeq_base_ne_step1 {Mfac Mstk d aCard pathLen : ℕ} {K_fac C_w C_b1 : ℝ}
    (hMfac : 1 ≤ Mfac) (ha : (aCard : ℝ) ≤ (d : ℝ)) (hPath : pathLen ≤ Mstk)
    (hK : 0 ≤ K_fac) (hCw1 : 1 ≤ C_w) (hCb1 : 0 ≤ C_b1) :
    ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((aCard : ℝ) ^ Mfac) * (C_w ^ pathLen) ≤
      ((Mfac : ℝ) ^ Mfac) * ((d : ℝ) + 1) * (1 + C_b1) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) *
        (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) := by
  have h1 : (aCard : ℝ) ^ Mfac ≤ (d : ℝ) ^ Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) ha Mfac
  have h2 : C_w ^ pathLen ≤ C_w ^ Mstk := pow_le_pow_right₀ hCw1 hPath
  have hM1 : (1 : ℝ) ≤ (Mfac : ℝ) ^ Mfac := one_le_pow₀ (by exact_mod_cast hMfac)
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hB1 : (1 : ℝ) ≤ 1 + C_b1 := by linarith
  have h3 : (1 : ℝ) ≤ ((Mfac : ℝ) ^ Mfac) * ((d : ℝ) + 1) * (1 + C_b1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hD1) hB1
  have h2K0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) :=
    mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hK _)
  have hCw0 : (0 : ℝ) ≤ C_w := le_trans zero_le_one hCw1
  have h4 : ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((aCard : ℝ) ^ Mfac) * (C_w ^ pathLen) ≤
      ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) h2 (pow_nonneg hCw0 pathLen)
      (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) Mfac))
  have h5 : ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) ≤
      (((Mfac : ℝ) ^ Mfac) * ((d : ℝ) + 1) * (1 + C_b1)) *
        (((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk)) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) Mfac))
      (pow_nonneg hCw0 Mstk)) h3
  exact (le_trans h4 h5).trans_eq (by ring)

private lemma stkSeq_diag_ne_step1 {Mfac Mstk d aCard pathLen : ℕ} {K_fac C_w C_b1 : ℝ}
    (ha : (aCard : ℝ) ≤ (d : ℝ)) (hPath : pathLen ≤ Mstk)
    (hK : 0 ≤ K_fac) (hCw1 : 1 ≤ C_w) (hCb1 : 0 ≤ C_b1) :
    ((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((aCard : ℝ) ^ Mfac) * (C_w ^ pathLen) ≤
      ((Mfac : ℝ) ^ Mfac) * ((d : ℝ) + 1) * (1 + C_b1) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) *
        (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) := by
  have h1 : (aCard : ℝ) ^ Mfac ≤ (d : ℝ) ^ Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) ha Mfac
  have h2 : C_w ^ pathLen ≤ C_w ^ Mstk := pow_le_pow_right₀ hCw1 hPath
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hB1 : (1 : ℝ) ≤ 1 + C_b1 := by linarith
  have h3 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + C_b1) := one_le_mul_of_one_le_of_one_le hD1 hB1
  have hM2K0 : (0 : ℝ) ≤ ((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg Mfac) Mfac) (pow_nonneg zero_le_two _)) (pow_nonneg hK _)
  have hCw0 : (0 : ℝ) ≤ C_w := le_trans zero_le_one hCw1
  have h4 : ((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((aCard : ℝ) ^ Mfac) * (C_w ^ pathLen) ≤
      ((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hM2K0) h2 (pow_nonneg hCw0 pathLen)
      (mul_nonneg hM2K0 (pow_nonneg (Nat.cast_nonneg d) Mfac))
  have h5 : ((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk) ≤
      (((d : ℝ) + 1) * (1 + C_b1)) *
        (((Mfac : ℝ) ^ Mfac) * ((2 : ℝ) ^ (Mfac + 2 * Mstk + 2)) * (K_fac ^ Mfac) * ((d : ℝ) ^ Mfac) * (C_w ^ Mstk)) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg hM2K0 (pow_nonneg (Nat.cast_nonneg d) Mfac))
      (pow_nonneg hCw0 Mstk)) h3
  exact (le_trans h4 h5).trans_eq (by ring)


/-! ### 5c. Lemma 5.2a: Late-Window (`k₁ < k ≤ k_act`) Upper Polynomial Discharge (`stkRes_late_hi_discharge`) -/

noncomputable def stkResLateHiProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_stk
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
        ∀ (rk : StkResWinIdx hn M_dir RB2 m_micro D₀ hm q)
          (pref₀ : Fin ((stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk).1 + 1) →
            FullProcessState n (PaperBand1LineIdx n p.R0)),
          let r := rk.1.1
          let k₀ := stkResK0 r
          let k := rk.1.2.1
          let k_act := stkResKAct (N := N) q r
          let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
          let st₀ := pref₀ (Fin.last k₀)
          let m₁ := k - k₀
          let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
          k₁ < k →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N)
            (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
          PreExtBoundAt hn M_dir RB2 k₀ st₀ →
          StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk k₀ st₀ →
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
          (∀ r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
            (r'.template.midPlaced ⟨0, by omega⟩ = true → (r'.template.region ⟨1, by omega⟩).1.isLeft) →
            ¬ stkResRetired r' k₀ st₀ →
            |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st₀ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r' k₀| ≤
              stkResFV q n r'.pathLen k₀ * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r' k₀ +
              C_g * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r' k₀) →
          ¬ stkResRetired r k st₀ →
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
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            -- Grid probability guarantees from `seqGrid_singleStage_params_discharge` + `early_band1_virt_env`:
            (∀ j ∈ P_new,
              let c := band3RegionResCell (r.template.region (midSlot j))
              ∃ (hcA : c ∈ A_win),
                let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩ + L_mid ⟨c, hcA⟩)
                let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                  ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) →
            (∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
              k₀ = 0 → pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ (2 * C_pt) / (n : ℝ)) →
            (k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.template.nonRootOpenSlots →
              ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
              ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                let l := band1LineOfPtDir d_i (f i)
                let c := band3RegionResCell (r.template.region i)
                (1 - 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i ≤
                  (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ∧
                (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l {f i}).filter (seqGridWitActive spec st₀ A_win)).attach,
                    pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
                  (1 + 10 * ε_win) * concreteBeta1Cell M_dir n k c d_i) →
            (∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
              (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
                pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤ C_b1_late * ((m₁ : ℝ) / (n : ℝ))) →
            -- Path-wise envelopes on stopped samples:
            (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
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
              (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 36 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
              (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
              (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k) ∧
              (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
                ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
                  (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) ≤
                  hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s))

set_option maxHeartbeats 12000000 in
/-- **LEMMA 5.2a (`stkRes_late_hi_discharge`)**:
    Given the shared `seqGrid_singleStage_params_discharge` grid `(L_lo, L_mid, p_c, pVirtLo, pVirtDel, pThinHi)`
    at a late-window check `(r, k)` (`k₁ < k ≤ k_act`), builds `(H_hi : Fin 3 → ..., w_hi, E_hi, E'_hi)`
    satisfying ALL upper `partialExpect`, `kvConst`, mean-match (`≤ (1/8) G`), excess (`≤ (1/8) G`),
    and deterministic upper-sandwich obligations! -/
theorem stkRes_late_hi_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    stkResLateHiProp hM hDiv80k hMSize q hQD D₀ C_g hCg := by
  unfold stkResLateHiProp
  intro p d C_stk C_stk1 γ δ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  obtain ⟨c_area, C_area, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_window_regime_data hM hDiv80k hMSize q hQD
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (2 * C_pt)
  let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
  let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
    (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
  let C_e0_l : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_e1_l : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_l : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_late
  let C_ep_l : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hCb1LoPos : 0 < certBeta1LoConst := certBeta1LoConst_pos
  have hCrat0 : 0 ≤ C_rat := le_trans zero_le_one (le_max_left _ _)
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hDerivMax0 : (0 : ℝ) ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
  have hStepLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
  have hCpt0 : 0 ≤ C_pt := by dsimp only [C_pt]; positivity
  have hCb10 : 0 ≤ C_b1_late := by dsimp only [C_b1_late]; have := certMaxStageRate_pos; unfold certEpsDir; positivity
  have hKfac0 : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hBpt0 : 0 ≤ B_pt := le_trans zero_le_one (le_max_left _ _)
  have hCstk0 : 0 ≤ C_stk := by dsimp only [C_stk]; positivity
  have hCstk1_0 : 0 ≤ C_stk1 := by dsimp only [C_stk1]; positivity
  have hCe0_0 : 0 ≤ C_e0_l := le_trans (by positivity) (le_max_left _ _)
  have hCe1_0 : 0 ≤ C_e1_l := by dsimp only [C_e1_l]; positivity
  have hCe2_0 : 0 ≤ C_e2_l := by dsimp only [C_e2_l]; positivity
  have hCep0 : 0 ≤ C_ep_l := by dsimp only [C_ep_l]; positivity
  have hCpar0_top : 0 ≤ C_par := by dsimp [C_par, c_min_rho, c_min_b1]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  obtain ⟨C_tot_l, hCtotL_def⟩ : ∃ x : ℝ, x = max 1 (max (C_e0_l + C_e1_l + C_e2_l) C_ep_l) := ⟨_, rfl⟩
  have hCtot1 : (1 : ℝ) ≤ C_tot_l := by rw [hCtotL_def]; exact le_max_left _ _
  have hCtot0 : (0 : ℝ) ≤ C_tot_l := le_trans zero_le_one hCtot1
  have hCeSumLeL : Unit → C_e0_l + C_e1_l + C_e2_l ≤ C_tot_l := fun _ => by
    rw [hCtotL_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCepLeL : Unit → C_ep_l ≤ C_tot_l := fun _ => by
    rw [hCtotL_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  clear hCtotL_def
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have : 1 ≤ q.Bstk := by have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast this
  -- Thresholds for `ε_win = n^{-δ}`, mean-match error `≤ (1/8) G`, excess `≤ (1/8) G`, and KV deviation `≤ (1/36) G`:
  -- 1. `40 * (q.Mfac + 2 * M_stk + 2) * n^{-δ} ≤ 1/4` AND `mean-match linear error ≤ (1/16) * c_step_g / L_n`:
  let C_mm : ℝ := 16 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1
  have hCmmTerm1 : 0 ≤ 16 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g := by positivity
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_mm) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 1
  -- 2. `C_par * stkResFV * (L_n / c_step_g) ≤ (1/16)`:
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) (δ := p.eta1 / 8) (by have := p.eta1_pos; positivity) 8
  -- 3. `C_e1_l * (1/n) * B_inv * (L_n / c_step_g) ≤ (1/16)` (also controls `E_diag` in mean-match!):
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1) (δ := 1 - p.eta1 / 4) (by linarith [p.eta1_lt_one_div_seven]) (4 * q.Mfac + 1)
  -- 4. `C_e2_l * n^{-γ} * (L_n / c_step_g) ≤ (1/8)` AND `δ_b0 = max (certMaxStageRate * n^{-γ}) (qsl * m_hi) ≤ ε_win`:
  have hγPos : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
  have hδPos : 0 < δ := by dsimp [δ]; linarith
  have hCmm0 : 0 ≤ C_mm := by dsimp [C_mm]; positivity
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  have h20Pos_lhi : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := by have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
  have hCqslb0 : 0 ≤ C_qsl_b := by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  obtain ⟨N_e2, _, hNe2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1)) (δ := δ) hδPos 2
  -- 5. `36 * kvConst d * (2 * d + 20)^d * (C_tot_l / c_step_g) * (ln n)^{d + 4 * q.Mfac + 1} ≤ n^{p.eta1 / 24}`:
  let C_kv_l : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_tot_l / c_step_g + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_l) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac + 1)
  -- 6. `hSigSmall` & `hQSlEps` for `stk_parent_mean_match` (`2 * D * C_lip * n^{-γ} ≤ 10 * ε_win` & `C_lip * n^{-γ} ≤ 1 / (2 (D+1))`):
  let c_min_s : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
  let C_lip_s : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min_s
  obtain ⟨N_sig, _, hNsig⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * ((D : ℝ) + 1) * C_lip_s + 1) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 1
  let N_lhi : ℕ := max (max N_cal4 N_reg) (max (max N_mm N_fv) (max (max N_e1 N_e2) (max N_kv N_sig)))
  refine ⟨N_lhi, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec lam ε_win rStop hQSlLo rk pref₀ r k₀ k k_act k₁ st₀ m₁ hmLe hk1Lt hPos0 hHS0 hPre0 hStk0 hStk1_0 hTrack0 hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pHi _ _ P_old P_new hPtApprox hPtMax0 hWitApprox0 hWitUnif hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hNL1 : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hNR1 : max (max N_mm N_fv) (max (max N_e1 N_e2) (max N_kv N_sig)) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hNL1
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hNL1
  have hnMm : N_mm ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNR1)
  have hnFv : N_fv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNR1)
  have hNR2 : max (max N_e1 N_e2) (max N_kv N_sig) ≤ n := le_trans (le_max_right _ _) hNR1
  have hnE1 : N_e1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNR2)
  have hnE2 : N_e2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNR2)
  have hnKv : N_kv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNR2)
  have hnSig : N_sig ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hNR2)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, hRB2Graz, hRB219, hRB2955,
    hMicroSqDiv, hMomMicro, hMomBdy, _, hSn, hnDen, hLBig, _, _, _, hBetaCap, _, hQslSmall, _, _, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith [le_max_left 1 (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hElig : StkResIsEligible (RB2 := RB2) hn hm r := rk.2.1
  have hk0Lt : k₀ < k := rk.2.2.1
  have hkLeAct : k ≤ k_act := rk.2.2.2
  rcases hReg n hnReg hn hm r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, _, hAllReg, _, hInvProdAll⟩
  change m_hi + 2 ≤ n / certMassDen at hmGap
  change k₀ + m_hi ≤ N at hk0AddN
  change k₀ < k₁ at hk0Lt1
  change k₁ ≤ k_act at hk1LeAct
  change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁]; omega
  have hm₁LeGap : m₁ + 2 ≤ n / certMassDen := by omega
  have hkLeN : k ≤ N := le_trans hkLeAct (le_trans hkActLe hk0AddN)
  have hk0LtN : k₀ < N := by omega
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  set S1 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
  have hVScale0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
    stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k
  have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
    (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
  have hPfacVS0 : 0 ≤ P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := mul_nonneg hPfac0 hVScale0
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1) hPfacVS0
  -- Key late-window scaling: `stkResVScaleFull r k = P_fac * stkResVScale r k ≤ (egloL n / c_step_g) * G`!
  have hVSFToG : P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ stkResGV q r k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hM := mul_le_mul_of_nonneg_right hGVLo hPfacVS0
    have hM2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ egloL n / c_step_g by positivity)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)) =
        P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by field_simp [hcStepPos.ne', hLPos.ne']
    linarith
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp [m₁]; omega) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k (by omega) (by dsimp [m₁]; omega)).1
  have hL70 : 0 ≤ (egloL n) ^ (7 * q.Mfac) := pow_nonneg hLPos.le _
  have hBinv0 : 0 ≤ B_inv := mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two hCrat0) _) hL70) (Real.rpow_nonneg hnPos.le _)
  have hMicroBinv0 : 0 ≤ ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv := mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hBinv0
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv
        ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  -- Shared KV deviation helper for late window (`E ≤ C_tot_l * P_fac * VScale`, `E' ≤ C_ep_l * L_n^{7 Mfac} * n^{-eta1/12} * P_fac * VScale`)!
  have hKvLate : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' →
      E ≤ C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) →
      E' ≤ C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 36 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hEpLe : C_ep_l ≤ C_tot_l := hCepLeL ()
    have hL2 : (egloL n) ^ (7 * q.Mfac + 2) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
      calc (egloL n) ^ (7 * q.Mfac + 2) ≤ (egloL n) ^ (2 * (8 * q.Mfac + 2)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac + 2) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [egloL_sq_eq_log (by omega)]
    have hE_G : E ≤ (C_tot_l / c_step_g) * egloL n * G :=
      (le_trans hEB (mul_le_mul_of_nonneg_left hVSFToG hCtot0)).trans_eq (by ring)
    have hE'_G : E' ≤ (C_tot_l / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by
      have h1 := le_trans hE'B (mul_le_mul_of_nonneg_left hVSFToG (by positivity))
      have h2 := mul_le_mul_of_nonneg_right hEpLe (show 0 ≤ (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G) by positivity)
      have hPow : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      calc E' ≤ C_tot_l * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G)) := (h1.trans_eq (by ring)).trans h2
        _ = (C_tot_l / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by ring
        _ = _ := by rw [hPow]
    have hProd : E * E' ≤ ((C_tot_l / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(p.eta1 / 24))) ^ 2 = (n : ℝ) ^ (-(p.eta1 / 12)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p.eta1 / 24))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
        rw [← pow_mul]; congr 1; ring
      have hLPow : egloL n * (egloL n) ^ (7 * q.Mfac + 1) = (egloL n) ^ (7 * q.Mfac + 2) := by rw [← pow_succ']
      calc E * E' ≤ ((C_tot_l / c_step_g) * egloL n * G) * ((C_tot_l / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
            mul_le_mul hE_G hE'_G hE'0 (by positivity)
        _ = (C_tot_l / c_step_g) ^ 2 * (egloL n * (egloL n) ^ (7 * q.Mfac + 1)) * (n : ℝ) ^ (-(p.eta1 / 12)) * G ^ 2 := by ring
        _ ≤ (C_tot_l / c_step_g) ^ 2 * (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 12)) * G ^ 2 := by
            rw [hLPow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) (Real.rpow_nonneg hnPos.le _)) (sq_nonneg _)
        _ = ((C_tot_l / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKvB := hNkv n hnKv
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_tot_l / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) *
            (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 36 : ℝ) * ((36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_tot_l / c_step_g)) *
            (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1)) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          rw [show d + 4 * q.Mfac + 1 = (4 * q.Mfac + 1) + d by omega, pow_add]; ring
      _ ≤ (1 / 36 : ℝ) * (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          have h1 : (36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_tot_l / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤
              C_kv_l * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
            dsimp only [C_kv_l]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 hKvB) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 36 : ℝ) * G := by rw [mul_assoc ((1 / 36 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Useful shared arithmetic helpers:
  have hEpToTot : C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_tot_l := by
    have hEpLe : C_ep_l ≤ C_tot_l := hCepLeL ()
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hCkv1 : (1 : ℝ) ≤ C_kv_l := by
      dsimp only [C_kv_l]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ C_tot_l / c_step_g + 1 := by linarith [show 0 ≤ C_tot_l / c_step_g by positivity]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2) h3
    have hR1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ (n : ℝ) ^ (p.eta1 / 24) := le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = C_ep_l * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ C_ep_l * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hR1) hCep0
      _ ≤ C_tot_l := by linarith
  have hEpsSmall : 10 * ε_win ≤ 1 / 4 := by
    have hB := hNmm n hnMm; rw [pow_one] at hB
    have h1 : (40 : ℝ) ≤ (n : ℝ) ^ δ := by
      have hC : (40 : ℝ) ≤ C_mm := by
        dsimp only [C_mm]
        have hM66 : (66 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast q.Mfac_ge_66
        have hQ : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) + 2 * (p.Mstk : ℝ) + 2 := by positivity
        linarith only [hCmmTerm1, hM66, hQ]
      exact le_trans (le_mul_of_one_le_right (by norm_num) hLogGe1) (le_trans (mul_le_mul_of_nonneg_right hC hLogPos.le) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp only [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact (Finset.mem_filter.mp h).2.1; exact (Finset.mem_filter.mp h).2.1
    · intro h; by_cases hO : j ∈ P_old
      · exact Or.inl hO
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hO⟩)
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hRoot0 : r.root ∉ st₀.placed := fun hR => hNotRet0 (Or.inl hR)
  have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNotO => by
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r.template.isPlaced i = true
    · have hiMem : i ∈ r.template.nonRootPlacedSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩
      have hL := hElig.2.2.1 i hiMem
      have hEnt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) = k₀ := by
        have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) ≤ k₀ :=
          Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hiMem
        have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) < k₀ := fun hLt => by
          obtain ⟨j, hjPl, hiEq⟩ := (isPlaced_iff_midPlaced_slot r.template i).mp hPl
          exact hNotO ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjPl, by rwa [← hiEq]⟩, hiEq⟩
        omega
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r.template.region i)) hL
      exact ⟨hL, hEnt ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
      by_contra hNot; push Not at hNot
      by_cases hL : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
      · exact hNotRet0 (Or.inr ⟨i, hiOp, Or.inr (lt_trans (hNot hL) hk0Lt)⟩)
      · exact hNotRet0 (Or.inr ⟨i, hiOp, Or.inl hL⟩)
  have hNewEqK0 : ∀ j ∈ P_new, paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ := fun j hj => by
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjMem : midSlot j ∈ r.template.nonRootPlacedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
    have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hjMem
    have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := fun hLt =>
      (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    omega
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r.template.nonRootPlacedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · rintro ⟨hT, _⟩
      obtain ⟨j, hj, rfl⟩ := (isPlaced_iff_midPlaced_slot r.template i).mp hT
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hjT, rfl⟩; exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT, by simp [midSlot]⟩
  have hCardPlS1 : r.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac := by
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r.template.nonRootPlacedSlots_eq_placedSlots]
      exact le_trans r.template.placedSlots_card_le r.len.2
    have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
    have hS1B : S1.card ≤ r.template.nonRootOpenSlots.card * q.D := by
      dsimp only [S1]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    unfold ScheduleBase.DEMParams.Mfac
    have h1 : r.template.nonRootPlacedSlots.card + S1.card ≤ p.Mstk + (2 * p.Mstk + 1) * q.D :=
      Nat.add_le_add hPlLe (le_trans hS1B (Nat.mul_le_mul_right q.D hOpLe))
    have h2 : p.Mstk + (2 * p.Mstk + 1) * q.D ≤ (2 * q.D + 1) * (p.Mstk + 2) := by
      have : (2 * q.D + 1) * (p.Mstk + 2) = (p.Mstk + (2 * p.Mstk + 1) * q.D) + (3 * q.D + 2) := by ring
      omega
    exact le_trans h1 h2
  -- Per-point `pHi` bound (`K_fac * (ρ / n) / qSl(k₀)`) from `hPtApprox`:
  have hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    rcases hPtApprox j hj with ⟨hcA, _, hUpJ⟩
    set c := band3RegionResCell (r.template.region (midSlot j))
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr
      ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxF hxA
    rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]; rw [hEqP]
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by positivity
    have hIdealLe : (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    have hKGe : 2 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_max_right _ _
    have h1Plus : 1 + 10 * ε_win ≤ 2 := by linarith
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ (1 + 10 * ε_win) * _ := hUpJ
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
          mul_le_mul h1Plus hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Split on `k₀ = 0` vs `k₀ > 0`!
  by_cases hk0Z : k₀ = 0
  · -- **CASE 1: `k₀ = 0`** (`st₀ = initFullState`, `Base = stkGeoRealizationsRes r`, `m_l1 = S1.card`, `I_prom = ∅`)!
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true := by
      rw [← hPartP, hPoldEmp, Finset.empty_union]
    let m_l1 : ℕ := S1.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1} := S1.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.template.nonRootOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)))
    let Base := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r.template.nonRootPlacedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]; exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw => pairAct (fw.1, fw.2)
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct (fw.1, fw.2)
    let edgeFW := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases compile_seqGrid_upper_polys_ex (PromIdx := Unit) spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := m_l1) (d_base := d) Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      placedNewPts hCardP reqLine1 exclPts (∅ : Finset Unit) (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun _ => ∅) (fun _ h => absurd h (Finset.notMem_empty _)) with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist edgeFW (fun fw => by
        simp only [I_dist, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag edgeFW (fun fw => by
        simp only [I_diag, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct, candWit, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hWitSumK : ∀ (e : Fin m_l1) f, f ∈ Base →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := fun e f hf => by
      have hW := (hWitApprox0 hk0Z (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2 f hf).2
      have h12 : 1 + 10 * ε_win ≤ K_fac := le_trans (by linarith) (le_max_left 2 _)
      exact le_trans hW (mul_le_mul_of_nonneg_right h12 ((hAllReg k hk0Lt hkLeAct).2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
    -- `H_hi 1` (`I_diag`) bounds via `stk_diag_partialExpect_le`:
    have hDiagGen : ∀ (st' : FullProcessState n (PaperBand1LineIdx n p.R0)) (hEqSt : st' = initFullState n (PaperBand1LineIdx n p.R0))
        (pHi' : Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)) → ℝ) (hpHi0' : ∀ i, 0 ≤ pHi' i)
        (hPtMax' : ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win), pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
        (hPtFac' : ∀ j : Fin r.pathLen, r.template.midPlaced j = true → ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win),
          x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
          pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
        (hWitSum' : ∀ (e : Fin m_l1) f, f ∈ Base →
          (∑ w ∈ ((seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st' A_win)).attach,
            pHi' (hiWitCoord spec st' m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
          K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
        (A' : Finset (Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)))),
        let candWit' := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_diag' := (Base.sigma fun f => (Fintype.piFinset (candWit' f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st' A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st' A_win (fw.2 e))
        let edgeFW' := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
          seqGridHiEdge spec st' m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
        (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)) ∧
        (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
            (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)) := by
      intro st' hEqSt
      rcases hEqSt with rfl
      intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A' 
      have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by rwa [hk0Z, hSt0Eq] at hHS0
      have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by rwa [hk0Z, hSt0Eq] at hStk1_0
      have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by rwa [hk0Z, hSt0Eq] at hPre0
      have hD := stk_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 hCstk1_0 q hQD
        (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy
        (fun c => by have := hQSlWinK c; rwa [hk0Z] at this)
        hHS0' hStk1_0' hPre0' r
        (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (hPoldEmp ▸ Finset.notMem_empty j)); rwa [hk0Z] at this)
        A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
        (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_trans (by norm_num) (le_max_left 2 _)) (le_max_left _ _)
        hPtMax' hPtFac' hWitSum' hBinv1
        ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A'
      have hUNe' : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
        ⟨seqGridHiEquivFin spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
      have hIeq' : (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
          (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) =
          (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
          (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) := by
        ext fw; rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
      have hEdEq' : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) →
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) →
          seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2 =
          if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
              (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) (show seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (Sum.inl (fw.1 (midSlot j.1))) from h') else h.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
              (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
          else ∅ := fun fw hPA hWA => by
        rw [dif_pos hUNe']; ext a; unfold seqGridHiEdge
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
          · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
      let S_L := (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
        (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
      let S_R := (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
        (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)))
      let eL := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
          ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
      let eR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
        if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
          ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
            (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) (show seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (Sum.inl (fw.1 (midSlot j.1))) from h') else h.choose) ∪
          ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
            (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
        else ∅
      have hEdLR : ∀ fw ∈ S_R, eL fw = eR fw := fun fw hfw => by
        rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
        exact hEdEq' fw (fun u hu => by rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩; exact hPA j hj) hWA
      constructor
      · intro hAE
        have hEqSum : (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) = ∑ fw ∈ S_R, ∏ i ∈ eR fw, pHi' i :=
          Finset.sum_congr hIeq' fun fw hfw => by rw [hEdLR fw hfw]
        dsimp only [C_e1_l]; change (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) ≤ _; rw [hEqSum]; exact hD.1 hAE
      · intro hANE
        have hEqSum : (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) =
            ∑ fw ∈ S_R.filter (fun fw => A' ⊆ eR fw), ∏ i ∈ eR fw \ A', pHi' i := by
          refine Finset.sum_congr ?_ fun fw hfw => by rw [hEdLR fw (Finset.mem_filter.mp hfw).1]
          have hIeqSLR : S_L = S_R := hIeq'
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; have h1R : fw ∈ S_R := hIeqSLR ▸ h1; exact ⟨h1R, hEdLR fw h1R ▸ h2⟩
          · rintro ⟨h1R, h2⟩; exact ⟨hIeqSLR.symm ▸ h1R, (hEdLR fw h1R).symm ▸ h2⟩
        change (∑ fw ∈ S_L.filter (fun fw => A' ⊆ eL fw), ∏ i ∈ eL fw \ A', pHi' i) ≤ _
        rw [hEqSum]; exact hD.2 hANE
    have hE1B0 : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      rw [hCompPE1 pHi ∅]
      have hEq : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) = ∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i :=
        Finset.sum_congr (by ext fw; simp only [Finset.mem_filter, Finset.empty_subset, and_true]) fun _ _ => by rw [one_mul, Finset.sdiff_empty]
      rw [hEq]
      have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
        (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
        hWitSumK ∅).1 rfl
      simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
    have hE1SmallG : C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) ≤ (1 / 16 : ℝ) * G := by
      have hE1B := hNe1 n hnE1
      have hL7 : (egloL n) ^ (7 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
        calc (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
          _ ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
          _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
          _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
      have hNsp : (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := by rw [← Real.rpow_add hnPos]; simp
      have hFrac : C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) ≤ 1 / 16 := by
        have hNum : 16 * C_e1_l * B_inv * (egloL n / c_step_g) ≤ (n : ℝ) := by
          have hCe0 : 0 ≤ 16 * C_e1_l / c_step_g := by positivity
          calc 16 * C_e1_l * B_inv * (egloL n / c_step_g)
              = (16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (p.eta1 / 4) := by dsimp [B_inv]; ring
            _ ≤ (16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (p.eta1 / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hL7 (by positivity) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hE1B (Real.rpow_nonneg hnPos.le _)
            _ = (n : ℝ) := hNsp.symm
        rw [show C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) = (C_e1_l * B_inv * (egloL n / c_step_g)) / (n : ℝ) by ring, div_le_iff₀ hnPos]
        linarith
      calc C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)
          ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * ((egloL n / c_step_g) * G) :=
            mul_le_mul_of_nonneg_left hVSFToG (by positivity)
        _ = (C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
    -- Clean exact `E_diag'` (with `0 ≤ E_diag' ≤ partialExpect (H_hi 1) ∅`) for `stk_k0_zero_mean_match`:
    let pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ := fun f i =>
      if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f i) h) else 0
    let wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)
    have hNewInAO : ∀ f ∈ Base, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      exact Finset.mem_biUnion.mpr ⟨band3RegionResCell (r.template.region (midSlot j)), hcA,
        Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    let E_diag' : ℝ := ∑ fw ∈ I_diag,
      (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
      (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0)
    have hEdiag'0 : 0 ≤ E_diag' := Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => by dsimp [pF]; split_ifs; exact hpHi0 _; exact le_rfl)
      (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
    have hEdiag'Le : E_diag' ≤ partialExpect pHi (H_hi 1) (w_hi 1) ∅ := by
      rw [hCompPE1 pHi ∅]
      have hEq1 : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) = ∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i :=
        Finset.sum_congr (by ext fw; simp only [Finset.mem_filter, Finset.empty_subset, and_true]) fun _ _ => by rw [one_mul, Finset.sdiff_empty]
      rw [hEq1]
      refine Finset.sum_le_sum fun fw hfw => ?_
      rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨hPA, hWA⟩⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
      have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
      have hR0Gt := (Finset.mem_filter.mp hfB).2.2.2.2.1
      have hpHi1 : ∀ i, pHi i ≤ 1 := fun i =>
        (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
      have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
        have hwMem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwD).1) e
        rw [← hEq] at hwMem
        rcases Finset.mem_union.mp hwMem with hR | hV
        · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
          have := Sum.inl.inj hxEq; subst this
          have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
            have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
            rw [← h, Band3PathTemplateRes.isPlaced_midSlot] at hF
            rw [(Finset.mem_filter.mp hj).2.1] at hF; cases hF
          exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
            (hR0Gt (s1Slot e) (midSlot j) hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
        · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
      let S_p := P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
      let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
      have hEqEd : edgeFW fw = S_p ∪ S_w := by
        ext a; dsimp only [edgeFW, seqGridHiEdge, S_p, S_w]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
        constructor
        · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
          · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
        · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
          · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩
            rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
          · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
      have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
        rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
        exact hiPtCoord_ne_hiWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
      rw [hEqEd, Finset.prod_union hDisjSW]
      have hEqSp : ∏ j ∈ P_new, pF fw.1 (midSlot j) = ∏ a ∈ S_p, pHi a := by
        dsimp only [S_p]
        rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
      have hLeSw : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) ≤ ∏ a ∈ S_w, pHi a := by
        let fMap : Fin m_l1 → Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) := fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
        have hEqF : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) =
            ∏ e : Fin m_l1, pHi (fMap e) := Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
        rw [hEqF, show (Finset.univ : Finset (Fin m_l1)) = S_w.biUnion (fun a => Finset.univ.filter fun e => fMap e = a) from by
          ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          exact ⟨fMap e, Finset.mem_image_of_mem _ (Finset.mem_univ e), rfl⟩]
        rw [Finset.prod_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hpHi0 _) fun a ha => ?_
        rcases Finset.mem_image.mp ha with ⟨e₀, _, rfl⟩
        have hMem : e₀ ∈ Finset.univ.filter fun e => fMap e = fMap e₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [← Finset.mul_prod_erase _ _ hMem]
        exact mul_le_of_le_one_right (hpHi0 _) (Finset.prod_le_one₀ (fun _ _ => hpHi0 _) fun _ _ => hpHi1 _)
      rw [hEqSp]; exact mul_le_mul_of_nonneg_left hLeSw (Finset.prod_nonneg fun _ _ => hpHi0 _)
    have hValSplitEq : partialExpect pHi (H_hi 0) (w_hi 0) ∅ + E_diag' =
        ∑ f ∈ Base, (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e) := by
      rw [hCompPE0 pHi ∅]
      have hDistEq : (∑ fw ∈ I_dist.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) =
          ∑ fw ∈ I_dist, (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) := by
        rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]
        refine Finset.sum_congr rfl fun fw hfw => ?_
        rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
        rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
        have hR0Gt := (Finset.mem_filter.mp hfB).2.2.2.2.1
        have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
        have hPtNeW : ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun j hj e hEq => by
          have hwMem := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1) e
          rw [← hEq] at hwMem
          rcases Finset.mem_union.mp hwMem with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
            have := Sum.inl.inj hxEq; subst this
            have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
              rw [← h, Band3PathTemplateRes.isPlaced_midSlot] at hF
              rw [(Finset.mem_filter.mp hj).2.1] at hF; cases hF
            exact notMem_band1LineOfPtDir_of_height_gt (s1Dir e) (fw.1 (s1Slot e)) (fw.1 (midSlot j))
              (hR0Gt (s1Slot e) (midSlot j) hSlotNe.symm) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
          · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
        let S_p := P_new.attach.image fun j => hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
        let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
        have hEqEd : edgeFW fw = S_p ∪ S_w := by
          ext a; dsimp only [edgeFW, seqGridHiEdge, S_p, S_w]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
            · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO fw.1 hfB j.1 j.2, ?_⟩
              rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
            · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
        have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
          rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
          exact hiPtCoord_ne_hiWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
        rw [hEqEd, Finset.prod_union hDisjSW]
        congr 1
        · dsimp only [S_p]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
          rw [← Finset.prod_attach P_new]
          exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
        · dsimp only [S_w]
          rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (hiWitCoord_injective _ _ h))]
          exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      rw [hDistEq]
      have hDisjDD : Disjoint I_dist I_diag := Finset.disjoint_left.mpr fun fw h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).2
          (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).2
      have hUnionDD : I_dist ∪ I_diag = Base.sigma fun f => Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win) := by
        ext fw; simp only [Finset.mem_union, I_dist, I_diag, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct, placedNewPts, Finset.mem_image]
        constructor
        · rintro (⟨⟨hfB, hw, _⟩, _, hWA⟩ | ⟨⟨hfB, hw, _⟩, _, hWA⟩)
          · exact ⟨hfB, fun e => ⟨hw e, hWA e⟩⟩
          · exact ⟨hfB, fun e => ⟨hw e, hWA e⟩⟩
        · rintro ⟨hfB, hw⟩
          have hPA : ∀ u, (∃ j ∈ P_new, fw.1 (midSlot j) = u) → u ∈ seqGridActiveOpen spec st₀ A_win := by rintro _ ⟨j, hj, rfl⟩; exact hNewInAO fw.1 hfB j hj
          by_cases hInj : Function.Injective fw.2
          · exact Or.inl ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
          · exact Or.inr ⟨⟨hfB, fun e => (hw e).1, hInj⟩, hPA, fun e => (hw e).2⟩
      rw [← Finset.sum_union hDisjDD, hUnionDD, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only
      refine (Finset.mul_sum
        (Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
        (fun s => ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (s e) then pHi (hiWitCoord spec st₀ m₁ A_win (s e) h) else 0)
        (∏ j ∈ P_new, pF f (midSlot j))).symm.trans ?_
      congr 1
      · rw [hPlEq, hPoldEmp, Finset.empty_union]; symm
        exact (Finset.prod_congr (by ext i; simp only [Finset.mem_image]) fun _ _ => rfl).trans
          (Finset.prod_image (s := P_new) (f := pF f) (g := midSlot (m := r.pathLen)) (fun _ _ _ _ h => hMidInj h))
      · rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
          (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0)).symm]
        rw [← Finset.prod_attach S1]
        refine Fintype.prod_equiv eS1 _ _ fun e => ?_
        dsimp only [wF, candWit, reqLine1, exclPts, s1Slot, s1Dir]
        rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win))]
        exact Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
    -- Apply `stk_k0_zero_mean_match` with `hBase := Base`, `E_bad := 0`, `E_diag := E_diag'`, `ε_m := 10 * ε_win`, `δ_b0 := ε_win`!
    have hMeanMatch : |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G := by
      have hB0Close : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = false →
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) := fun i _ d_i _ => by
        set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
        have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
        have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := hBetaCap k hkLeN d_i _
        have hCapEq : band1Cap (band1ParamOfLoad Λ) = 2 - Λ := band1Cap_band1ParamOfLoad hΛ0 (by unfold certEpsDir at hΛCap; linarith)
        have hSum : beta0Of (band1ParamOfLoad Λ) + betaTotOf (band1ParamOfLoad Λ) = 2 - Λ := by
          unfold band1Cap at hCapEq; unfold beta0Of betaTotOf; linarith
        have hTot1 : betaTotOf (band1ParamOfLoad Λ) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one Λ
        have hΛLe : Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by
          dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen
          calc _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range k, certMaxStageRate :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => band1TildeLambda_le_certMaxStageRate M_dir _ _ _) (by positivity)
            _ = certMaxStageRate * ((k : ℝ) / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
          have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
          have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
        have hΛEps : Λ ≤ ε_win := by
          have hE2 := hNe2 n hnE2
          have h1 : certMaxStageRate ≤ (n : ℝ) ^ δ := by
            have hC : certMaxStageRate ≤ max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1) := le_trans (by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; linarith [h20Pos_lhi]) (le_max_right _ _)
            exact le_trans (le_mul_of_one_le_right certMaxStageRate_pos.le (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right hC (by positivity)) hE2)
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc Λ ≤ certMaxStageRate * (n : ℝ) ^ (-γ) := le_trans hΛLe (mul_le_mul_of_nonneg_left hkDiv certMaxStageRate_pos.le)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        change 1 - ε_win ≤ beta0Of (band1ParamOfLoad Λ); linarith
      have hQSlClose : ∀ i ∈ r.template.nonRootOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r.template.region i))
        rw [zero_add] at hW
        have h0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 (band3RegionResCell (r.template.region i)) = 1 :=
          concreteQSlCell_zero_eq_one hn M_dir RB2 _
        dsimp only at hW; rw [h0, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
          have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
          have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hE2 := hNe2 n hnE2
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := hStepLip0
            have hD : certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ certAlphaDiscStepLip := div_le_self hL0 (by linarith)
            linarith [certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have h1 : C_qsl_b * Real.log (n : ℝ) ≤ max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1) * (Real.log (n : ℝ)) ^ 2 := by
              have hC0 : 0 ≤ C_qsl_b := by positivity
              have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
              exact mul_le_mul (le_trans (by linarith) (le_max_right _ _)) h2 hLogPos.le (by positivity)
            exact le_trans h1 hE2
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
              = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (by positivity) (by positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith) (le_trans hExp hW)
      have hMM := stk_k0_zero_mean_match hn3 hM hDiv80k hMSize hm q hQD r hk0Z (by omega) hkLeN (by dsimp [m₁] at hm₁LeGap; omega)
        hElig.2.2.1 (fun i hi => stkGeo_nonempty_phase1_consistent hn hm r hElig.1 i (Finset.mem_filter.mp hi).2)
        Base Finset.Subset.rfl (ε_m := 10 * ε_win) (by dsimp [ε_win]; positivity)
        (by
          have hB := hNmm n hnMm; rw [pow_one] at hB
          have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by
              dsimp only [C_mm]
              have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _
              have hQ : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) + 2 * (p.Mstk : ℝ) + 2 := by positivity
              linarith only [hCmmTerm1, hM0, hQ]) hLogPos.le) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith)
        (δ_b0 := ε_win) (by dsimp [ε_win]; positivity)
        (by
          have hB := hNmm n hnMm; rw [pow_one] at hB
          have h1 : 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hQ0 : (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := (by positivity); linarith only [hCmmTerm1, hM0, hQ0]) hLogPos.le) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith)
        hB0Close hQSlClose (partialExpect pHi (H_hi 0) (w_hi 0) ∅) E_diag' 0 hEdiag'0 le_rfl
        ⟨pF, wF, hValSplitEq, fun f hf i hi => by
          have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
          rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
          rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
          have hxA := hNewInAO f hf j hj
          have hxCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))
          have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j))) :=
            Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, hxCell⟩
          have hEqP : pF f (midSlot j) = 1 - (1 - p_c ⟨_, hcA⟩) ^ (L_lo ⟨_, hcA⟩ + L_mid ⟨_, hcA⟩) := by
            dsimp only [pF, pHi]; rw [dif_pos hxA, pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, hcA⟩ _ hxF hxA]; rfl
          have hBeta0 : ∀ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) = 1 := fun d => by
            rw [hk0Z]; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
          rw [hEqP]; rw [Finset.prod_eq_one (fun d _ => hBeta0 d), one_mul, hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hLoJ hUpJ
          exact ⟨hLoJ, hUpJ⟩,
          fun f hf e he => hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf⟩
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul])
      have hLinErr : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤ (1 / 16 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hB := hNmm n hnMm; rw [pow_one] at hB
        have hCoef : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g) ≤ 1 / 16 := by
          have h1 : 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n ≤ (n : ℝ) ^ δ := by
            have hLLog : egloL n ≤ Real.log (n : ℝ) := by
              have hSq := egloL_sq_eq_log (by omega : 1 ≤ n)
              rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
            have hCLe : 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g ≤ C_mm := by
              dsimp [C_mm]; have : 0 ≤ (160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1) := by positivity
              have : 0 ≤ (32 * (p.Mstk : ℝ) + 12) := by positivity
              have : 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := by positivity
              have hM := div_le_div_of_nonneg_right (by linarith : 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤
                16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
              linarith
            exact le_trans (mul_le_mul hCLe hLLog hLPos.le (by positivity)) hB
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (8 * (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * (1 / (n : ℝ) ^ δ))) * (egloL n / c_step_g) =
            ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) / (n : ℝ) ^ δ by ring,
            div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith [show 16 * ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) =
            16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n by ring]
        calc _ ≤ (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVSFToG (by dsimp [ε_win]; positivity)
          _ = ((8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
      linarith [hMM, hEdiag'Le, hE1B0, hE1SmallG]
    -- `E_hi 0` upper bound: from `hValSplitEq`, `partialExpect (H_hi 0) ∅ ≤ ∑ Base, (∏ pF) * (∏ wF) ≤ C_e0_l * (P_fac * stkResVScale)`!
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      have hKfac1 : (1 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
      have hSumB : (∑ f ∈ Base, (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ≤
          (Base.card : ℝ) * ((∏ i ∈ r.template.nonRootPlacedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun f hf => mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => by dsimp [pF]; split_ifs; exact hpHi0 _; exact le_rfl) fun i hi => by
            have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
            rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
            have hxA := hNewInAO f hf j hj
            dsimp only [pF]; rw [dif_pos hxA]
            have hPF := hPtFac j hj (f (midSlot j)) hxA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot])))
            rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hpHi0 _) fun e he => by
            have hW := (hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf).2
            exact le_trans hW (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpHi0 _)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hQ1Lo : (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
        have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
        calc (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (1 / 2 : ℝ) ^ r.template.nonRootOpenSlots.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hOpLe
          _ = ∏ _i ∈ r.template.nonRootOpenSlots, (1 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have hW := hQSlWinK (band3RegionResCell (r.template.region i))
              rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW; exact hW
      have hBaseLeVS : (Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) ≤
          (2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
        have hFl0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
          stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r
        have h2Inv : (2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) = 1 := by rw [← mul_pow]; norm_num
        unfold stkResVScale
        have hProdInv0 : 0 ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ) :=
          Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
        have hM := mul_le_mul (mul_le_mul_of_nonneg_right
          (by linarith only [hFl0] : (Base.card : ℝ) ≤ (Base.card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
          hProdInv0) hQ1Lo (pow_nonneg (by norm_num) _)
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hProdInv0)
        have hM2 := mul_le_mul_of_nonneg_left hM (pow_nonneg zero_le_two (2 * p.Mstk + 1))
        have hEq : (Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) =
            (2 : ℝ) ^ (2 * p.Mstk + 1) * (((Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
              (1 / 2 : ℝ) ^ (2 * p.Mstk + 1)) := by
          have h1 : (Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) =
              ((Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1)) := by rw [h2Inv, mul_one]
          exact h1.trans (by ring)
        exact hEq.le.trans hM2
      have hKPow : K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card ≤ K_fac ^ q.Mfac := by
        rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 hCardPlS1
      have hFac : (∏ i ∈ r.template.nonRootPlacedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) =
          (K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * P_fac := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        have hDiv : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * ∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        rw [hDiv]; dsimp only [P_fac]; ring
      have hMain : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (Base.card : ℝ) * ((K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) *
          (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * P_fac) := by rw [← hFac]; linarith [hValSplitEq, hSumB, hEdiag'0]
      calc partialExpect pHi (H_hi 0) (w_hi 0) ∅
          ≤ (K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) * ((Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) * P_fac := hMain.trans_eq (by ring)
        _ ≤ (K_fac ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) * P_fac :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKPow hBaseLeVS (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (pow_nonneg hKfac0 _)) hPfac0
        _ = ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by ring
        _ ≤ C_e0_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := mul_le_mul_of_nonneg_right (le_max_left _ _) hPfacVS0
    -- `H_hi 0` & `H_hi 1` nonempty-`A` bounds:
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 hCstk1_0 q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by
            dsimp only [IsSlotActiveAt]; split_ifs with hO
            · rcases hO with ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j)
            · change f i ∈ st₀.openSet; rw [hSt0Eq]; exact Finset.mem_univ _⟩)
          pHi hpHi0 (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hPtFac hWitSumK hBinv1
          ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A hANE
        have hIeq : I_dist = (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist, Finset.mem_filter, pairAct, placedNewPts, Finset.mem_image]
          exact and_congr_right fun _ => and_congr_left fun _ => ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hEdEq : ∀ fw ∈ I_dist, edgeFW fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
          ext a; dsimp only [edgeFW, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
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
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose))
        have hSumEq : (∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i) =
            ∑ fw ∈ ((Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
                (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          refine Finset.sum_congr ?_ fun fw hfw => by rw [one_mul, hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
          ext fw; simp only [Finset.mem_filter, ← hIeq]; exact and_congr_right fun hfw => by rw [hEdEq fw hfw]
        rw [hSumEq]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10]
        refine le_trans hB ?_
        have hStep1 := stkSeq_base_ne_step1 (Mfac := q.Mfac) (by have := q.Mfac_ge_66; omega) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfacVS0
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by dsimp only [C_ep_l]; ring))
    have hE1NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := fun A hANE => by
      rw [hCompPE1 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
          (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
          hWitSumK A).2 hANE
        have hEqS : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i) =
            ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i := by simp only [one_mul]
        rw [hEqS]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10]
        have hStep1 := stkSeq_diag_ne_step1 (Mfac := q.Mfac) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfacVS0
        have hRes' : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
              (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
          simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
        exact (le_trans hRes' ((le_of_eq (by ring)).trans hM)).trans_eq (by dsimp only [C_ep_l]; ring)
    let E_hi : Fin 3 → ℝ := ![C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k), C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k), 0]
    let E'_hi : Fin 3 → ℝ := ![C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k),
      C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k), 0]
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    have hE'0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0; exact le_rfl
    have hE'Le : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by
      fin_cases j
      · dsimp [E'_hi, E_hi]; exact mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
      · dsimp [E'_hi, E_hi]; exact mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
      · dsimp [E'_hi, E_hi]; exact le_rfl
    have hCe0Le : C_e0_l ≤ C_tot_l := le_trans (by linarith only [hCe1_0, hCe2_0]) (hCeSumLeL ())
    have hCe1Le : C_e1_l ≤ C_tot_l := le_trans (by linarith only [hCe0_0, hCe2_0]) (hCeSumLeL ())
    have hBinvLeN : (1 / (n : ℝ)) * B_inv ≤ 1 := by
      have hE1B := hNe1 n hnE1
      have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
        calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
          _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
          _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
      have hNsp : (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := by rw [← Real.rpow_add hnPos]; simp
      have hCe1 : (1 : ℝ) ≤ 16 * C_e1_l / c_step_g := by
        have h1 : (1 : ℝ) ≤ C_e1_l := by
          dsimp [C_e1_l]
          have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
          have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) := one_le_pow₀ (by norm_num)
          have hK1 : (1 : ℝ) ≤ K_fac ^ q.Mfac := one_le_pow₀ (le_trans (by norm_num) (le_max_left 2 _))
          have hB1 : (1 : ℝ) ≤ B_pt := le_max_left _ _
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h21) hK1) hB1
        have hCs1 : c_step_g ≤ 1 := by
          dsimp only [c_step_g]; rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]
          exact one_le_pow₀ (by linarith [Real.one_le_exp q.K1_pos.le])
        rw [one_le_div hcStepPos]; linarith
      have hBLN : B_inv ≤ (n : ℝ) := by
        calc B_inv = (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := rfl
          _ ≤ (16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (p.eta1 / 4) := by
              have hC : (2 * C_rat) ^ q.Mfac ≤ 16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1 := by
                have hM := le_mul_of_one_le_left (pow_nonneg (mul_nonneg zero_le_two hCrat0) q.Mfac) hCe1
                linarith [show (16 * C_e1_l / c_step_g) * (2 * C_rat) ^ q.Mfac = 16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul hC hL7 (pow_nonneg hLPos.le _) (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCe1_0) (pow_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one (le_max_left _ _))) q.Mfac)) hcStepPos.le) zero_le_one)) (Real.rpow_nonneg hnPos.le _)
          _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hE1B (Real.rpow_nonneg hnPos.le _)
          _ = (n : ℝ) := hNsp.symm
      rw [one_div, inv_mul_le_one₀ hnPos]; exact hBLN
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'0, hE'Le, ?_, ?_, ?_, hMeanMatch, ?_, ?_⟩
    · intro j; fin_cases j
      · exact le_trans hE0Empty (mul_le_mul_of_nonneg_right hCe0Le hPfacVS0)
      · calc partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_e1_l * ((1 / (n : ℝ)) * B_inv) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := hE1B0.trans_eq (by ring)
          _ ≤ C_e1_l * 1 * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBinvLeN hCe1_0) hPfacVS0
          _ ≤ C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCe1Le hPfacVS0
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ _; exact hE0NE A hANE
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ _; exact hE1NE A hANE
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; fin_cases j
      · exact hKvLate _ _ (mul_nonneg hCtot0 hPfacVS0) (hE'0 0) le_rfl le_rfl
      · exact hKvLate _ _ (mul_nonneg hCtot0 hPfacVS0) (hE'0 1) le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · rw [hEHi2Z ∅, add_zero]; exact le_trans hE1B0 (le_trans hE1SmallG (by linarith))
    · -- Deterministic upper sandwich `hSandHi` at `k₀ = 0`:
      intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe (by omega) hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hGlueAtK : pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2
          (Fin.last (stkResWinK1 hn M_dir RB2 m_micro D₀ hm q rk).1) = stEnd := by
        dsimp only [pathPrefix, gluePrefixSuffix, stkResWinK1, stkResWinK0, stEnd]
        have hNotLe : ¬ rk.1.2.1 ≤ stkResK0 rk.1.1 := by dsimp only [k, k₀, r] at hk0Lt; omega
        simp only [Fin.val_last]
        rw [dif_neg hNotLe]
      have hUS := seqGridSample_upper_microscopic_sandwich hmLe (by omega) hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun _ _ u _ => by rw [hSt0Eq]; exact Finset.notMem_empty u) reqLine1 exclPts
        (fun _ _ _ => by rw [hSt0Eq]; rfl) stEnd rfl (IsStkStateValidRes r.template stEnd)
        (fun f _ hV u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun f _ hV e => ((isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV).2.2.1 (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2)
        (fun f _ hV e x hx => by
          rw [Finset.mem_singleton.mp hx]
          exact Finset.disjoint_left.mp hInvEnd.1 (((isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV).1 _ (Finset.mem_image_of_mem _ (hS1Mem e).1)))
      have hCountEq : stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) =
          ∑ f ∈ Base.filter (IsStkStateValidRes r.template stEnd), (1 : ℝ) := by
        unfold stkResWinVPref stkResRawCount; rw [hGlueAtK, Finset.sum_filter]
      have hC := hCompEval s
      have hH2NN : 0 ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        rw [← hC.2.2]; exact Finset.sum_nonneg fun _ h => absurd h (Finset.notMem_empty _)
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith
  · -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base = Base_k0`, `H_hi 1 = ∅`, `H_hi 2 = I_prom`, `stk_parent_mean_match`!)
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlNE : r.template.nonRootPlacedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold stkResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hEqS : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
      rw [← hEqS]; exact stage_entryTick_ge_div_of_pos _ (hElig.2.2.1 iStar hiStar) (by omega)
    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjPl : midSlot j ∈ r.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2.1 (midSlot j) hjPl) (hElig.2.2.1 iStar hiStar)
        (stkGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (by simp [midSlot]))
        (by rw [← hSup]; exact (Finset.mem_filter.mp hj).2.2)
      exact ⟨by have h1 := hFr.1; rwa [← hSup] at h1, hFr.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
        c_old ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d_i := fun i _ d_i _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hkLeN (band3RegionResCell (r.template.region i)) d_i).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); rw [mul_comm] at hDM; omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          rw [← Nat.cast_sub (by omega : certMassDen ≤ n)]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (by unfold certMassDen; positivity)]; linarith only [h2, hnGe2]
      have hkFrac : 1 / (2 * (certMassDen : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by unfold certMassDen; positivity) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) (by unfold certMassDen; positivity)
        have hM2 := mul_le_mul_of_nonneg_right hLe (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        linarith only [hM, hM2, hEq]
      have hLo : certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ certBeta1LoConst * ((k : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hkFrac certBeta1LoConst_pos.le
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans hLo hB1)
    let Base_all := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      ∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
    let BaseAct := Base_all.filter fun f => ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win
    let I_prom := (S1 ×ˢ BaseAct).sigma fun ef =>
      (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir ef.1.2 (ef.2 ef.1.1)) {ef.2 ef.1.1}).filter (seqGridWitActive spec st₀ A_win)
    have hUFin : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty :=
      ⟨seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
    let edge_prom : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
        SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) := fun x =>
      if hU : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty then
        (if hw : seqGridWitActive spec st₀ A_win x.2 then {hiWitCoord spec st₀ m₁ A_win x.2 hw} else ∅) ∪
        (P_new.attach.filter (fun j => x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hU.choose)
      else ∅
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    have hPNewLePl : P_new.card ≤ r.template.nonRootPlacedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by
      have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      calc _ ≤ (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card +
              ((P_new.attach.filter _).image _).card := Finset.card_union_le _ _
        _ ≤ 1 + P_new.card := Nat.add_le_add (by split_ifs <;> simp) (le_trans Finset.card_image_le (by simpa using Finset.card_filter_le P_new.attach _))
        _ ≤ d := by dsimp only [d]; omega
    let candWit0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin 0 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ ((fun _ => Fin.elim0) f e) ((fun _ => Fin.elim0) f e)
    let pairAct0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw => pairAct0 (fw.1, fw.2)
    let I_diag0 := (Base_k0.sigma fun f => (Fintype.piFinset (candWit0 f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct0 (fw.1, fw.2)
    let edgeFW0 := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases compile_seqGrid_upper_polys_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
      (m_l1 := 0) (d_base := d) Base_k0 (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      placedNewPts hCardP (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      I_prom (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) edge_prom hDegProm with
      ⟨H_hi, w_hi, hCompW0, hCompDeg, hCompPE0_raw, hCompPE1_raw, hCompPE2_raw, hCompEval⟩
    have hCompPE0 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 0) (w_hi 0) A =
          ∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE0_raw I_dist0 edgeFW0 (fun fw => by
        simp only [I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE1 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 1) (w_hi 1) A =
          ∑ fw ∈ I_diag0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i := fun pHi A =>
      (hCompPE1_raw I_diag0 edgeFW0 (fun fw => by
        simp only [I_diag0, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, pairAct0, candWit0, and_assoc]) (fun _ => rfl) pHi A).trans
        (Finset.sum_congr (by ext fw; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hCompPE2 : ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
        (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 2) (w_hi 2) A =
          ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), (1 : ℝ) * ∏ i ∈ edge_prom a \ A, pHi i := fun pHi A =>
      (hCompPE2_raw pHi A).trans (Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    have hDiag0Emp : I_diag0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw =>
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).2 (fun a => Fin.elim0 a)
    have hEHi1Z : ∀ A, partialExpect pHi (H_hi 1) (w_hi 1) A = 0 := fun A => by rw [hCompPE1 pHi A, hDiag0Emp]; simp
    -- Exact identity `partialExpect pHi (H_hi 0) (w_hi 0) ∅ = Base_k0.card * ∏ j ∈ P_new, pFac j`!
    let pFac : Fin r.pathLen → ℝ := fun j =>
      if h : j ∈ P_new then
        let hcA := (hPtApprox j h).choose
        1 - (1 - p_c ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩) ^
          (L_lo ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩ + L_mid ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩)
      else 0
    have hNewAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      have hfA := (Finset.mem_filter.mp hf).1
      have hfG := (Finset.mem_filter.mp hfA).1
      have hAct := (Finset.mem_filter.mp hfA).2 (midSlot j) (by simp [midSlot])
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj))] at hAct
      exact Finset.mem_biUnion.mpr ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose,
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    have hE0EqProd : partialExpect pHi (H_hi 0) (w_hi 0) ∅ = (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j := by
      rw [hCompPE0 pHi ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]
      have hBi : I_dist0 = Base_k0.image (fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) := by
        ext fw; simp only [I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, placedNewPts, Finset.mem_image]
        constructor
        · rintro ⟨⟨hfB, _, _⟩, _, _⟩
          exact ⟨fw.1, hfB, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
        · rintro ⟨f, hfB, rfl⟩
          exact ⟨⟨hfB, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, fun _ ⟨j, hj, hjEq⟩ => hjEq ▸ hNewAO f hfB j hj, fun e => Fin.elim0 e⟩
      rw [hBi, Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) (fun f₁ _ f₂ _ h => congrArg Sigma.fst h)]
      have hPer : ∀ f ∈ Base_k0, ∏ i ∈ edgeFW0 ⟨f, Fin.elim0⟩, pHi i = ∏ j ∈ P_new, pFac j := by
        intro f hf
        have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        have hfInj : Function.Injective f := (Finset.mem_filter.mp hfG).2.1
        have hEdEq : edgeFW0 ⟨f, Fin.elim0⟩ = P_new.attach.image (fun j => hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) (hNewAO f hf j.1 j.2)) := by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewAO f hf j.1 j.2, ?_⟩
            rw [dif_pos (hNewAO f hf j.1 j.2)]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hxF : f (midSlot j.1) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j.1))) := by
          have hAct := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 (midSlot j.1) (by simp [midSlot])
          dsimp only [IsSlotActiveAt] at hAct
          rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ j.2))] at hAct
          exact Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))⟩
        dsimp only [pHi]; rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, (hPtApprox j.1 j.2).choose⟩ _ hxF (hNewAO f hf j.1 j.2)]
        dsimp only [pFac]; rw [dif_pos j.2]; rfl
      exact (Finset.sum_congr rfl fun f hf => hPer f hf).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    -- Apply `stk_parent_mean_match` to get `|partialExpect pHi (H_hi 0) ∅ - stkResVRef r k| ≤ (1 / 8) * G`!
    have hMeanMatch : |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G := by
      have hmDiv : ((k - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
        have h1 : ((k - k₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
        rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
      have hPM := stk_parent_mean_match hn3 hM hDiv80k hMSize hSn hnDen hm q hQD r
        (fun i hi => ⟨hElig.2.2.1 i hi, stkGeo_nonempty_phase1_consistent hn hm r hElig.1 i (Finset.mem_filter.mp hi).2⟩)
        (fun i hi => by by_contra hNL; exact hNotRet0 (Or.inr ⟨i, hi, Or.inl hNL⟩))
        k hk0Pos hk0Lt hkLeN hm₁LeGap
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁LeMhi) (by have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity))
          (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
        (ε_p := 10 * ε_win) (by dsimp [ε_win]; positivity)
        (by
          have hB := hNmm n hnMm; rw [pow_one] at hB
          have hPathLe : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast (r.len.2 : r.pathLen ≤ p.Mstk)
          have h1 : 40 * (2 * (p.Mstk : ℝ) + 1) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by
              dsimp only [C_mm]
              have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _
              have hQ : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) := by positivity
              linarith only [hCmmTerm1, hM0, hQ]) hLogPos.le) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (2 * (r.pathLen : ℝ) + 1) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (2 * (r.pathLen : ℝ) + 1)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1, hPathLe])
        (st₀ := st₀) pFac (fun j => by
          dsimp only [pFac]; split_ifs with h
          · exact sub_nonneg.mpr (pow_le_one₀ (by linarith [hpc1 ⟨_, (hPtApprox j h).choose⟩]) (by linarith [hpc0 ⟨_, (hPtApprox j h).choose⟩]))
          · exact le_rfl)
        (fun j hjT hjEnt => by
          have hjN : j ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, fun hO => by have hLt := (Finset.mem_filter.mp hO).2.2; dsimp only [p, k₀] at hLt; omega⟩
          dsimp only [pFac]; rw [dif_pos hjN]; exact (hPtApprox j hjN).choose_spec)
        (by
          have hS := hNsig n hnSig; rw [pow_one] at hS
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          have hClip0 : 0 ≤ C_lip_s := by dsimp [C_lip_s, c_min_s]; have := certBeta1LoConst_pos; unfold certEpsDir certMassDen; positivity
          have hDLe : 2 * (D : ℝ) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip_s]; linarith) hLogPos.le) hS)
          constructor
          · calc 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ))
                ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hDLe hmDiv (by positivity) (by positivity)
              _ = ε_win := h2
              _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith [Real.rpow_pos_of_pos hnPos (-δ)]
          · have hD1Le : 2 * ((D : ℝ) + 1) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
              (le_trans (mul_le_mul_of_nonneg_right (by linarith) hLogPos.le) hS)
            have hNG : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [δ]; linarith [hγPos])
            have hInv : (n : ℝ) ^ (-δ) = 1 / (n : ℝ) ^ δ := by rw [Real.rpow_neg hnPos.le, one_div]
            calc C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ C_lip_s * (1 / (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hInv ▸ le_trans hmDiv hNG) hClip0
              _ ≤ C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) := by
                  by_cases hC0 : C_lip_s = 0
                  · rw [hC0]; simp
                  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hD1Le) hClip0
              _ ≤ 1 / (2 * ((D : ℝ) + 1)) := by
                  by_cases hC0 : C_lip_s = 0
                  · rw [hC0, zero_mul]; positivity
                  · rw [show C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) = 1 / (2 * ((D : ℝ) + 1)) by field_simp [hC0]] )
        (by
          have hE2 := hNe2 n hnE2
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := hStepLip0
            linarith [div_le_self hL0 (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have hC0 : 0 ≤ C_qsl_b := by positivity
            have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
            exact le_trans (mul_le_mul (le_trans (by linarith) (le_max_right _ _)) h2 hLogPos.le (le_trans (by linarith [hC0]) (le_max_right _ _))) hE2
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
              = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hmDiv (by positivity) (by positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
            _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith [Real.rpow_pos_of_pos hnPos (-δ)])
        hLBig hCg (fun τ => hTrack0 _ (fun h0 => hElig.2.2.2 (Finset.mem_filter.mp (of_decide_eq_true h0)).2.1) (by
          rintro (hR | ⟨i, hiOp, hBadI⟩)
          · exact hRoot0 hR
          · by_cases hiOld : i ∈ r.template.nonRootOpenSlots
            · rcases hBadI with hNL | hLt
              · exact hNotRet0 (Or.inr ⟨i, hiOld, Or.inl hNL⟩)
              · exact hNotRet0 (Or.inr ⟨i, hiOld, Or.inr (lt_trans hLt hk0Lt)⟩)
            · -- `i = midSlot j` with `j ∈ P_new`: live and `entryTick = k₀ ≤ exitTick`!
              have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hiOp).2
              have hPlT : r.template.isPlaced i = true := by
                by_contra hF; exact hiOld (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hF⟩, hi0⟩)
              have hiPl : i ∈ r.template.nonRootPlacedSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlT⟩, hi0⟩
              have hL := hElig.2.2.1 i hiPl
              have hNotO : ¬ (∃ j ∈ P_old, i = midSlot j) := fun ⟨j, hjO, hEq⟩ => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
                rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
                change decide (j ∈ P_old) = false at hF
                rw [decide_eq_true hjO] at hF; cases hF
              have hLv := hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNotO
              rcases hBadI with hNL | hLt
              · exact hNL hLv.1
              · exact Nat.not_lt.mpr hLv.2 hLt))
      have hLinErr : ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * stkResFV q n r.pathLen k₀) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤ (1 / 8 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hPathLe : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast (r.len.2 : r.pathLen ≤ p.Mstk)
        have hT1 : (32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) ≤ 1 / 16 := by
          have hB := hNmm n hnMm; rw [pow_one] at hB
          have hLLog : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
          have hCLe : 16 * (32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g ≤ C_mm := by
            dsimp [C_mm]
            have h1 := div_le_div_of_nonneg_right (by linarith [show 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity] :
              16 * (32 * (p.Mstk : ℝ) + 12) * 10 ≤ 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
            linarith [show 0 ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1 by positivity]
          have h1 : 16 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul (le_trans (div_le_div_of_nonneg_right (by linarith) hcStepPos.le) hCLe) hLLog hLPos.le (by positivity)) hB
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (32 * (r.pathLen : ℝ) + 12) * (10 * (1 / (n : ℝ) ^ δ)) * (egloL n / c_step_g) =
            ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith [show 16 * ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) = 16 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n by ring]
        have hT2 : C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤ 1 / 16 := by
          have hFvB := hNfv n hnFv
          have hClock : egloEClock p n k₀ ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
            (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hk0LtN.le)).2.1
          have hCVLe : stkCV q n r.pathLen ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) := by
            unfold stkCV; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBGe1 (Nat.sub_le _ _)) (by positivity)
          have hL16 : (egloL n) ^ 15 * egloL n = (Real.log (n : ℝ)) ^ 8 := by
            calc (egloL n) ^ 15 * egloL n = (egloL n) ^ 16 := (pow_succ _ _).symm
              _ = ((egloL n) ^ 2) ^ 8 := by rw [← pow_mul]
              _ = (Real.log (n : ℝ)) ^ 8 := by rw [egloL_sq_eq_log (by omega)]
          have hCpar0 : 0 ≤ C_par := hCpar0_top
          have h1 : 16 * C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤ 1 := by
            have hS : 16 * C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤
                (16 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) * (Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
              unfold stkResFV
              calc 16 * C_par * (stkCV q n r.pathLen * egloEClock p n k₀) * (egloL n / c_step_g)
                  ≤ 16 * C_par * (((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8))) * (egloL n / c_step_g) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hCVLe hClock (egloEClock_pos _ _ _).le (by positivity)) (by positivity)) (by positivity)
                _ = (16 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g) * ((egloL n) ^ 15 * egloL n) * (n : ℝ) ^ (-(p.eta1 / 8)) := by ring
                _ ≤ (16 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) * (Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
                    rw [hL16]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            refine le_trans hS ?_
            have hM := mul_le_mul_of_nonneg_right hFvB (Real.rpow_nonneg hnPos.le (-(p.eta1 / 8)))
            rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM; exact hM
          linarith
        calc ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * stkResFV q n r.pathLen k₀) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)
            ≤ ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * stkResFV q n r.pathLen k₀) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVSFToG (by have : 0 ≤ C_par := hCpar0_top
                                                    have : 0 ≤ stkResFV q n r.pathLen k₀ := by unfold stkResFV stkCV; exact mul_nonneg (by positivity) (egloEClock_pos _ _ _).le
                                                    dsimp [ε_win]; positivity)
          _ = ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) + C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 8 : ℝ) * G := mul_le_mul_of_nonneg_right (by linarith) hGPos
      have hBk0Eq : Base_k0 = (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)) ∧
          (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) := by
        ext f; simp only [Base_k0, Base_all, Finset.mem_filter, and_assoc]
      dsimp only at hPM; rw [← hBk0Eq] at hPM
      rw [hE0EqProd]; exact le_trans hPM hLinErr
    -- `H_hi 0` upper bound via `stk_base_unpinned_expect_le` & nonempty-`A` via `stk_base_partialExpect_nonempty_le`:
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      rw [hE0EqProd]
      have hUnp := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k) hn3 hm hCstk0 q hQD
        hStk0 hQSlWinK r hElig.2.2.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hcOldPos (min_le_left _ _) hOldGe hS1Ge
      have hProdLe : (∏ j ∈ P_new, pFac j) ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j hj => by dsimp [pFac]; rw [dif_pos hj]; exact sub_nonneg.mpr (pow_le_one₀ (by linarith [hpc1 ⟨_, (hPtApprox j hj).choose⟩]) (by linarith [hpc0 ⟨_, (hPtApprox j hj).choose⟩]))) fun j hj => by
          dsimp only [pFac]; rw [dif_pos hj]
          have hU := (hPtApprox j hj).choose_spec.2
          set c := band3RegionResCell (r.template.region (midSlot j))
          have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun d _ =>
              betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
          have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
          have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by positivity
          have hIdealLe : (concreteRhoCell n k c / (n : ℝ)) /
                ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
              (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
            calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
                  div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
              _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
          calc _ ≤ (1 + 10 * ε_win) * _ := hU
            _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
                mul_le_mul (by linarith) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
            _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
            _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
      exact le_trans (mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)) (le_trans hUnp (mul_le_mul_of_nonneg_right (le_max_right _ _) hPfacVS0))
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 hCstk1_0 q hQD hInv0 hDisj0 hHS0 hStk1_0 hPre0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hPtFac (fun e => Fin.elim0 e) hBinv1
          ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A hANE
        have hCand0Eq : ∀ f, candWit0 f = fun e : Fin 0 => Fin.elim0 e := fun _ => funext fun e => Fin.elim0 e
        have hIeq : I_dist0 = (Base_k0.sigma fun f => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist0, Finset.mem_filter, pairAct0, placedNewPts, hCand0Eq]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hEdEq : ∀ fw ∈ I_dist0, edgeFW0 fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin 0) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · rintro ⟨j, hjA, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
        let edgeR := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin 0) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose))
        have hSumEq : (∑ fw ∈ I_dist0.filter (fun fw => A ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ A, pHi i) =
            ∑ fw ∈ ((Base_k0.sigma fun f => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
                (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          refine Finset.sum_congr ?_ fun fw hfw => by rw [one_mul, hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
          ext fw; simp only [Finset.mem_filter, ← hIeq]; exact and_congr_right fun hfw => by rw [hEdEq fw hfw]
        rw [hSumEq]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10]
        refine le_trans hB ?_
        have hStep1 := stkSeq_base_ne_step1 (Mfac := q.Mfac) (by have := q.Mfac_ge_66; omega) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfacVS0
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by dsimp only [C_ep_l]; ring))
    -- `H_hi 2` (`I_prom`) via `stk_prom_partialExpect_le` with `B_wit := C_b1_late * (m₁ / n)`:
    have hm₁DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
      have h1 : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
      rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
    have hm₁DivLe1 : (m₁ : ℝ) / (n : ℝ) ≤ 1 := le_trans hm₁DivN (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hγPos]))
    have hPromB : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) ∧
        ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
          C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) := by
      have hCall := fun A => stk_prom_partialExpect_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 hCstk0 hCstk1_0 q hQD
        hInv0 hDisj0 hHS0 hStk0 hStk1_0 hPre0 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK
        r hElig.2.2.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        Base_all Finset.Subset.rfl pHi hpHi0 (K_fac := K_fac) (B_wit := C_b1_late * ((m₁ : ℝ) / (n : ℝ)))
        (le_trans (by norm_num) (le_max_left 2 _))
        (mul_nonneg hCb10 (div_nonneg (Nat.cast_nonneg _) hnPos.le))
        hPtFac hWitUnif hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge
        ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A
      constructor
      · rw [hCompPE2 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]
        have h1 := (hCall ∅).1 rfl; exact h1.trans (le_of_eq (by dsimp only [C_e2_l]; ring))
      · intro A hANE
        rw [hCompPE2 pHi A]
        by_cases hAd : d < A.card
        · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := Finset.card_le_card (Finset.mem_filter.mp hx).2; have := hDegProm x (Finset.mem_filter.mp hx).1; omega
          rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
        · have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
          have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
          have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
          have hMfacLe : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
          have hP2 := (hCall A).2 hANE; dsimp only at hP2; simp only [one_mul]
          refine le_trans hP2 ?_
          have hBwLe : 1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ)) ≤ 1 + C_b1_late := by
            linarith [mul_le_of_le_one_right hCb10 hm₁DivLe1]
          have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ))) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
                (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard q.Mfac
            have h2 := pow_le_pow_right₀ hCw1 hPathLe
            have hBw0 : 0 ≤ 1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ)) := add_nonneg zero_le_one (mul_nonneg hCb10 (div_nonneg (Nat.cast_nonneg _) hnPos.le))
            have h3a := mul_le_mul hMfacLe (by linarith : (A.card : ℝ) + 1 ≤ (d : ℝ) + 1) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)
            have h3aR0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
            have h3 := mul_le_mul h3a hBwLe hBw0 h3aR0
            have h3R0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) := mul_nonneg h3aR0 (add_nonneg zero_le_one hCb10)
            have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (pow_nonneg zero_le_two (q.Mfac + 2 * p.Mstk + 2))) (pow_nonneg hKfac0 q.Mfac)
            have h4R0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) * (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac :=
              mul_nonneg (mul_nonneg h3R0 (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)
            exact mul_le_mul (mul_le_mul h4 h1 (pow_nonneg (Nat.cast_nonneg _) _) h4R0) h2 (pow_nonneg hCw0 _) (mul_nonneg h4R0 (pow_nonneg (Nat.cast_nonneg _) _))
          have hLhs0 : 0 ≤ (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ))) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
              (add_nonneg zero_le_one (mul_nonneg hCb10 (div_nonneg (Nat.cast_nonneg _) hnPos.le)))) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfacVS0
          exact (le_of_eq (by ring)).trans (hM.trans_eq (by dsimp only [C_ep_l]; ring))
    have hE2SmallG : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * G := by
      have hE2 := hNe2 n hnE2
      have hC2Le : 16 * C_e2_l / c_step_g * egloL n ≤ (n : ℝ) ^ δ := by
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by
          have hSq := egloL_sq_eq_log (by omega : 1 ≤ n)
          calc egloL n ≤ Real.log (n : ℝ) := by rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
            _ ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
        exact le_trans (mul_le_mul (le_trans (by linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCe2_0) hcStepPos.le]) (le_max_left _ _)) hLLog hLPos.le (le_trans (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCe2_0) hcStepPos.le) zero_le_one) (le_max_left _ _))) hE2
      have hFrac : C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g) ≤ 1 / 8 := by
        have hCe20 : 0 ≤ C_e2_l := hCe2_0
        have hNG : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [δ]; linarith [hγPos])
        have h1 : 16 * C_e2_l * (egloL n / c_step_g) * ((m₁ : ℝ) / (n : ℝ)) ≤ 1 := by
          calc 16 * C_e2_l * (egloL n / c_step_g) * ((m₁ : ℝ) / (n : ℝ))
              ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-δ) := mul_le_mul ((le_of_eq (by ring)).trans hC2Le) (le_trans hm₁DivN hNG) (div_nonneg (Nat.cast_nonneg _) hnPos.le) (Real.rpow_nonneg hnPos.le _)
            _ = 1 := by rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]
        linarith [show 16 * (C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g)) = 16 * C_e2_l * (egloL n / c_step_g) * ((m₁ : ℝ) / (n : ℝ)) by ring]
      calc partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * ((egloL n / c_step_g) * G) :=
            le_trans hPromB.1 (mul_le_mul_of_nonneg_left hVSFToG (mul_nonneg hCe2_0 (div_nonneg (Nat.cast_nonneg _) hnPos.le)))
        _ = (C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 8 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
    let E_hi : Fin 3 → ℝ := ![C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k), 0, C_tot_l * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)]
    let E'_hi : Fin 3 → ℝ := ![C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k),
      0, C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k)]
    have hE'0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0; exact le_rfl; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
    have hE'Le : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by
      fin_cases j
      · dsimp [E'_hi, E_hi]; exact mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
      · dsimp [E'_hi, E_hi]; exact le_rfl
      · dsimp [E'_hi, E_hi]; exact mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
    have hCe0Le : C_e0_l ≤ C_tot_l := le_trans (by linarith only [hCe1_0, hCe2_0]) (hCeSumLeL ())
    have hCe2Le : C_e2_l ≤ C_tot_l := le_trans (by linarith only [hCe0_0, hCe1_0]) (hCeSumLeL ())
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'0, hE'Le, ?_, ?_, ?_, hMeanMatch, ?_, ?_⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ _; exact le_trans hE0Empty (mul_le_mul_of_nonneg_right hCe0Le hPfacVS0)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ _; exact le_trans hPromB.1 (mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right hCe2_0 hm₁DivLe1) hCe2Le) hPfacVS0)
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ _; exact hE0NE A hANE
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ _; exact hPromB.2 A hANE
    · intro j; fin_cases j
      · exact hKvLate _ _ (mul_nonneg hCtot0 hPfacVS0) (hE'0 0) le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvLate _ _ (mul_nonneg hCtot0 hPfacVS0) (hE'0 2) le_rfl le_rfl
    · rw [hEHi1Z ∅, zero_add]; exact hE2SmallG
    · -- Deterministic upper sandwich `hSandHi` at `k₀ > 0` (`Base_k0` + `I_prom`)!
      intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe (by omega) hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hGlueAtK : pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2
          (Fin.last (stkResWinK1 hn M_dir RB2 m_micro D₀ hm q rk).1) = stEnd := by
        dsimp only [pathPrefix, gluePrefixSuffix, stkResWinK1, stkResWinK0, stEnd]
        have hNotLe : ¬ rk.1.2.1 ≤ stkResK0 rk.1.1 := by dsimp only [k, k₀, r] at hk0Lt; omega
        simp only [Fin.val_last]
        rw [dif_neg hNotLe]
      rcases seqGridSample_deterministic_sandwich hmLe (by omega) hPosS hGoodS hNotFailS hVE_s hTE_s with
        ⟨hGoal1, hGoal2, _, hGoal4, _, _, _⟩
      have hValidInAll : ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
          IsStkStateValidRes r.template stEnd f → f ∈ Base_all ∧ f ∈ BaseAct := fun f hfG hV => by
        have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
        have hNewAct : ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win ∧ f (midSlot j) ∈ SeqGridPlacedHi s := fun j hj => by
          have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
          have hNot0 : f (midSlot j) ∉ st₀.placed := fun hIn0 =>
            Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hInHi : f (midSlot j) ∈ SeqGridPlacedHi s := (Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0
          have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
          have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
          exact ⟨hAct, hInHi⟩
        have hfAll : f ∈ Base_all := Finset.mem_filter.mpr ⟨hfG, fun i hi0 => by
          dsimp only [IsSlotActiveAt]; split_ifs with hO
          · rcases hO with ⟨j, hjO, rfl⟩
            have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_left _ hjO), rfl⟩)
            rcases Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl) with hIn0 | hInHi
            · exact hIn0
            · exfalso
              have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
              have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
                by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
              rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨⟨c', hc'A⟩, hxC'⟩
              have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
              have hEqC : c' = band3RegionResCell (r.template.region (midSlot j)) :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hCell).2
              exact notMem_activeCells_of_ge_exitTick hk0LtN (hOldFrozen j hjO).1 (hEqC ▸ hASub hc'A)
          · by_cases hPl : r.template.isPlaced i = true
            · obtain ⟨j, hjPl, hiEq⟩ := (isPlaced_iff_midPlaced_slot r.template i).mp hPl
              have hjN : j ∈ P_new :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjPl, fun hInO => hO ⟨j, hInO, hiEq⟩⟩
              have hAct := (hNewAct j hjN).1; rw [← hiEq] at hAct
              rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨_, hxC⟩; exact (Finset.mem_inter.mp hxC).1
            · have hiOp : i ∈ r.template.nonRootOpenSlots :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
              have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
              have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
                congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
              dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))⟩
        exact ⟨hfAll, Finset.mem_filter.mpr ⟨hfAll, fun j hj => (hNewAct j hj).1⟩⟩
      have hPartA := seqGridSample_upper_microscopic_sandwich hmLe (by omega) hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base_k0 (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun f hf u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (by simp [midSlot]))
          exact fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩))
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ _ e => Fin.elim0 e)
        stEnd rfl (IsStkStateValidRes r.template stEnd)
        (fun f _ hV u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun _ _ _ e => Fin.elim0 e) (fun _ _ _ e => Fin.elim0 e)
      let PromF := (Base_all \ Base_k0).filter (IsStkStateValidRes r.template stEnd)
      have hPromEx : ∀ f ∈ PromF, ∃ x ∈ I_prom, x.1.2 = f ∧ (∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i)) = 1 := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfSD, hV⟩
        rcases Finset.mem_sdiff.mp hfSD with ⟨hfAll, hfNotK0⟩
        have hfG := (Finset.mem_filter.mp hfAll).1
        have hfAct : f ∈ BaseAct := (hValidInAll f hfG hV).2
        have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
        have hExDiff : ∃ i ∈ r.template.nonRootOpenSlots, ∃ d_i : PaperBand1DirIdx p.R0, siteStateSig st₀ (f i) d_i ≠ r.template.sig i d_i := by
          by_contra hAll; push Not at hAll
          exact hfNotK0 (Finset.mem_filter.mpr ⟨hfAll, fun i hi => funext fun d_i => hAll i hi d_i⟩)
        rcases hExDiff with ⟨i, hiOp, d_i, hNeSig⟩
        set l := band1LineOfPtDir d_i (f i)
        have hOp0 : f i ∈ st₀.openSet := by
          have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
          have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
            congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
          dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))
        have hSt0Le1 : (st₀.lineState l).1 ≤ 1 := by
          by_contra hGt; have hLt3 := (st₀.lineState l).2
          exact Finset.disjoint_left.mp (hInv1_0.1 l (Fin.ext (show (st₀.lineState l).1 = 2 by omega))) hOp0 (mem_latticeLinePts_band1LineOfPtDir d_i (f i))
        have hMonoL : (st₀.lineState l).1 ≤ (stEnd.lineState l).1 := (hGoal4 l).1 m₁ le_rfl
        have hSigT : r.template.sig i d_i = true := by
          cases hTd : r.template.sig i d_i
          · exfalso; have hEnd0 : (stEnd.lineState l).1 = 0 := hMic.2.2.2 i hiOp d_i hTd; have hSt0Z : (st₀.lineState l).1 = 0 := by omega
            have hSig0 : siteStateSig st₀ (f i) d_i = false := by
              unfold siteStateSig; rw [decide_eq_false_iff_not]; intro h; have h1V : (st₀.lineState l).1 = 1 := congrArg Fin.val h; omega
            exact hNeSig (hSig0.trans hTd.symm)
          · rfl
        have hEnd1 : (stEnd.lineState l).1 = 1 := hMic.2.2.1 i hiOp d_i hSigT
        have hSt0Z : (st₀.lineState l).1 = 0 := by
          have hNe1 : st₀.lineState l ≠ 1 := fun h1 => hNeSig (by unfold siteStateSig; rw [decide_eq_true_eq.mpr h1, hSigT])
          have : (st₀.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h); omega
        rcases (hGoal4 l).2.2.1 m₁ le_rfl (show (st₀.lineState l).1 < (stEnd.lineState l).1 by omega) with ⟨a, hWa, hWaPl⟩
        have hNotEx : ∀ u, a = Sum.inl u → u ∉ ({f i} : Finset (Fin n × Fin n)) := fun u hu hMem => by
          rw [Finset.mem_singleton.mp hMem] at hu
          exact Finset.disjoint_left.mp hInvEnd.1 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)) (hWaPl (f i) hu)
        have hCW := mem_seqGridCandWit_of_lineWitnessHi hWa hNotEx
        have hwAct : seqGridWitActive spec st₀ A_win (seqGridToWit l a) := by
          by_contra hNA; rw [seqGridWitHi_eq_false_of_not_active s hNA] at hCW; cases hCW.2
        let x : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
            SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := ⟨(⟨i, d_i⟩, f), seqGridToWit l a⟩
        refine ⟨x, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hiOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigT⟩⟩, hfAct⟩,
          Finset.mem_filter.mpr ⟨hCW.1, hwAct⟩⟩, rfl, ?_⟩
        refine Finset.prod_eq_one fun idx hIdx => ?_
        dsimp only [edge_prom, x] at hIdx; rw [dif_pos hUFin, dif_pos hwAct] at hIdx
        rcases Finset.mem_union.mp hIdx with hW | hP
        · rw [Finset.mem_singleton.mp hW, ← bitReal_seqGridWitHi_eq_coord hDisjCells s hwAct, hCW.2]; rfl
        · rcases Finset.mem_image.mp hP with ⟨j, hjF, rfl⟩
          have hjA : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win := (Finset.mem_filter.mp hjF).2
          rw [dif_pos hjA, show hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot j.1))) hjA = hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) hjA from rfl,
              ← bitReal_seqGridPtHi_eq_coord hDisjCells s hjA]
          have hPl := hMic.2.1 (f (midSlot j.1)) (Finset.mem_image.mpr ⟨midSlot j.1, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ j.2), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))
          have hNot0 : f (midSlot j.1) ∉ st₀.placed := fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j.1 j.2).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          rw [(mem_seqGridPlacedHi_iff_ptHi s _).mp ((Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0)]; rfl
      have hPartB : (∑ _f ∈ PromF, (1 : ℝ)) ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        let pickX : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) →
            (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
              SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f =>
          if h : f ∈ PromF then Classical.choose (hPromEx f h) else ⟨(⟨0, ⟨(paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose, (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose_spec⟩⟩, f), Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
        have hPickInj : ∀ f₁ ∈ PromF, ∀ f₂ ∈ PromF, pickX f₁ = pickX f₂ → f₁ = f₂ := fun f₁ h1 f₂ h2 hEq => by
          dsimp only [pickX] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
          rw [← (Classical.choose_spec (hPromEx f₁ h1)).2.1, ← (Classical.choose_spec (hPromEx f₂ h2)).2.1, hEq]
        have hPickSub : PromF.image pickX ⊆ I_prom := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩; dsimp only [pickX]; rw [dif_pos hf]; exact (Classical.choose_spec (hPromEx f hf)).1
        rw [← (hCompEval s).2.2]
        calc (∑ _f ∈ PromF, (1 : ℝ)) = ∑ f ∈ PromF, (1 : ℝ) * ∏ i ∈ edge_prom (pickX f), bitReal (seqGridPiHiFin s i) :=
              Finset.sum_congr rfl fun f hf => by dsimp only [pickX]; rw [dif_pos hf, (Classical.choose_spec (hPromEx f hf)).2.2, mul_one]
          _ = ∑ x ∈ PromF.image pickX, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) := by
              rw [Finset.sum_image (fun a ha b hb h => hPickInj a ha b hb h)]
          _ ≤ ∑ x ∈ I_prom, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPickSub fun _ _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
      have hCountEq : stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) =
          (∑ _f ∈ Base_k0.filter (IsStkStateValidRes r.template stEnd), (1 : ℝ)) + (∑ _f ∈ PromF, (1 : ℝ)) := by
        unfold stkResWinVPref stkResRawCount; rw [hGlueAtK, ← Finset.sum_filter]
        have hEqA : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter (IsStkStateValidRes r.template stEnd) =
            Base_all.filter (IsStkStateValidRes r.template stEnd) :=
          Finset.Subset.antisymm (fun f hf => Finset.mem_filter.mpr ⟨(hValidInAll f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2).1, (Finset.mem_filter.mp hf).2⟩)
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        rw [hEqA, ← Finset.sum_union (Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
        congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, PromF]
        constructor
        · rintro ⟨hfA, hV⟩; by_cases hK : f ∈ Base_k0; exact Or.inl ⟨hK, hV⟩; exact Or.inr ⟨⟨hfA, hK⟩, hV⟩
        · rintro (⟨hK, hV⟩ | ⟨⟨hfA, _⟩, hV⟩); exact ⟨(Finset.mem_filter.mp hK).1, hV⟩; exact ⟨hfA, hV⟩
      have hC := hCompEval s
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith


end NoThreeInLine.Closure
