import NoThreeInLine.Closure.ConcreteStkSeqLateLoBuild9

/-! # ConcreteStkSeqLateLo -/

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

/-! ### 5d. Lemma 5.2b: Late-Window (`k₁ < k ≤ k_act`) Lower 9-Polynomial Discharge (`stkRes_late_lo_discharge`) -/
noncomputable def stkResLateLoProp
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
          ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
          ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
          ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
          ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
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
            let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
            let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx p.R0))
            let C_b1_late : ℝ := 2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt +
              2 * (certMaxStageRate / (0.225 * certEpsDir))
            let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
              r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
            let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
            -- Lower grid probability guarantees:
            (∀ j ∈ P_new,
              let c := band3RegionResCell (r.template.region (midSlot j))
              ∃ (hcA : c ∈ A_win),
                let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩)
                let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                  ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) →
            (∀ (c : PaperRefinedCell p.R0) (hc : c ∈ A_win), ∀ (w : Fin n × Fin n) (hw : w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c),
              let hwA : seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl w) := Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
              (∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl w) hwA)) ≤
                (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) →
            (k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.template.nonRootOpenSlots →
              ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
              ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                let l := band1LineOfPtDir d_i (f i)
                let c := band3RegionResCell (r.template.region i)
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
                    (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2))

set_option maxHeartbeats 12000000 in
/-- **LEMMA 5.2b (`stkRes_late_lo_discharge`)**:
    Given the shared `seqGrid_singleStage_params_discharge` grid `(L_lo, L_mid, p_c, pVirtLo, pVirtDel, pThinHi)`
    at a late-window check `(r, k)` (`k₁ < k ≤ k_act`), builds `(H_lo : Fin (8 + 1) → ..., w_lo, E_lo, E'_lo)`
    using `compile_seqGrid_lower_base_and_losses`, `seqGridSample_lower_microscopic_sandwich`, and ALL 6
    polymorphic loss masters (`D1`, `D2_one`, `D2_zero`, `D2_rej`, `D34_self`, `D34_old`, `D34_new`, `D5`)! -/
theorem stkRes_late_lo_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    stkResLateLoProp hM hDiv80k hMSize q hQD D₀ C_g hCg := by
  unfold stkResLateLoProp
  intro p d C_stk C_stk1 γ δ
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  obtain ⟨c_area, C_area, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_window_regime_data hM hDiv80k hMSize q hQD
  -- Unified `n`-independent constants for ALL 9 lower polynomials (`H_lo 0..8`):
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (2 * C_pt)
  let C_pin_pref : ℝ := (2 : ℝ) ^ (2 * p.Mstk + 1) * (K_fac ^ q.Mfac)
  let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
  let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  let C_bad_raw : ℝ := (2 * (p.Mstk : ℝ) + 1) ^ 3 * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll + 8192) * (C_w ^ p.Mstk)
  let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
  let C_d4 : ℝ := (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1
  let C_e0 : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_ep_base : ℝ := ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  let C_pin_sav : ℝ := C_pin_pref * (C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt) * (16 * (2 * C_rat) ^ q.Mfac)
  let C_sav0 : ℝ := max C_ep_base C_pin_sav
  let C_th : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  let K_sl : ℝ := 2 * (p.Mstk : ℝ) + 1 + (q.Mfac : ℝ)
  let scaleRej : ℝ := (1 / 2 : ℝ) * K_sl * (D : ℝ)
  let wtMax : ℝ := max 1 (max ((2 * (p.Mstk : ℝ) + 1) * (D : ℝ)) scaleRej)
  let C_S : ℝ := K_sl * ((D : ℝ) + 1) * (C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) +
    C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1)
  -- Master envelope constants for ALL 9 lower polynomials:
  -- `E_lo j = C_lo_E * V`, `partialExpect (H_lo j.succ) ∅ ≤ C_lo_loss * n^{-δ} * V`, `E'_lo j = C_lo_Ep * (egloL n)^{7 Mfac} * n^{-δ} * V`!
  have hCw0 : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 _)
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hCb1LoPos : 0 < certBeta1LoConst := certBeta1LoConst_pos
  have hCrat0 : (0 : ℝ) ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hKfac0 : (0 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
  have hBpt0 : (0 : ℝ) ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hDerivMax0 : (0 : ℝ) ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
  have hStepLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
  have hCpt0 : (0 : ℝ) ≤ C_pt := by dsimp only [C_pt]; positivity
  have hCb10 : (0 : ℝ) ≤ C_b1_late := by dsimp only [C_b1_late]; have := certMaxStageRate_pos; unfold certEpsDir; positivity
  have hCgbAll0 : (0 : ℝ) ≤ C_gbAll := by dsimp only [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCpinPref0 : (0 : ℝ) ≤ C_pin_pref := by dsimp only [C_pin_pref]; positivity
  have hCstk0 : (0 : ℝ) ≤ C_stk := by dsimp only [C_stk]; positivity
  have hCstk1_0 : (0 : ℝ) ≤ C_stk1 := by dsimp only [C_stk1]; positivity
  have hCgb0 : (0 : ℝ) ≤ C_gb := by dsimp only [C_gb]; have := p.C0_pos; have := p.eta1_pos; unfold certEpsDir; positivity
  have hCline0 : (0 : ℝ) ≤ C_line := by dsimp only [C_line]; unfold certEpsDir; positivity
  have hCd40 : (0 : ℝ) ≤ C_d4 := by dsimp only [C_d4]; positivity
  have hCth0 : (0 : ℝ) ≤ C_th := by dsimp only [C_th]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
  have hCbadRaw0 : (0 : ℝ) ≤ C_bad_raw := by dsimp only [C_bad_raw]; positivity
  have hCe0_0_top : (0 : ℝ) ≤ C_e0 := le_trans (by positivity) (le_max_left _ _)
  have hCepBase0_top : (0 : ℝ) ≤ C_ep_base := by dsimp only [C_ep_base]; positivity
  have hCsav0_top : (0 : ℝ) ≤ C_sav0 := le_trans hCepBase0_top (le_max_left _ _)
  have hγPos : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
  have hδPos : 0 < δ := by dsimp [δ]; linarith only [hγPos]
  have h20Pos_llo : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := by have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
  obtain ⟨C_lo_loss, hCloLoss_def⟩ : ∃ x : ℝ, x = max 1 (50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
    ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1)) := ⟨_, rfl⟩
  have hClo1 : (1 : ℝ) ≤ C_lo_loss := by rw [hCloLoss_def]; exact le_max_left 1 _
  have hClo0 : (0 : ℝ) ≤ C_lo_loss := le_trans zero_le_one hClo1
  have hCloBody : Unit → 50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) *
      ((C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1) ≤ C_lo_loss := fun _ => by
    rw [hCloLoss_def]; exact le_max_right 1 _
  clear hCloLoss_def
  obtain ⟨C_lo_E, hCloE_def⟩ : ∃ x : ℝ, x = max C_e0 C_lo_loss := ⟨_, rfl⟩
  have hCloLeLoE : C_lo_loss ≤ C_lo_E := by rw [hCloE_def]; exact le_max_right _ _
  have hCloE0 : (0 : ℝ) ≤ C_lo_E := le_trans hClo0 hCloLeLoE
  have hCe0LeLoE : Unit → C_e0 ≤ C_lo_E := fun _ => by rw [hCloE_def]; exact le_max_left _ _
  clear hCloE_def
  let C_lo_Ep : ℝ := C_lo_loss
  let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
  let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
    (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCpar0_top : 0 ≤ C_par := by dsimp [C_par, c_min_rho, c_min_b1]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have : 1 ≤ q.Bstk := by have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast this
  -- Thresholds for `n`:
  -- 1. `mean-match linear + bad + diag ≤ (1/8) G` and `64 * C_lo_loss * (L_n / c_step_g) * n^{-δ} ≤ 1` and `ln n ≤ n^{δ}`:
  let C_mm : ℝ := 64 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g +
    64 * C_lo_loss / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_mm) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  -- 2. `64 * C_par * q.Bstk^Mstk / c_step_g * (ln n)^8 ≤ n^{p.eta1 / 8}`:
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) (δ := p.eta1 / 8) (by have := p.eta1_pos; positivity) 8
  -- 3. `64 * C_sav0 / c_step_g * (ln n)^{4 Mfac + 1} ≤ n^{p.eta1 / 12}` (controls `E_bad` & `B_collWit` & `E_diag` in mean-match & losses!):
  obtain ⟨N_sav, _, hNsav⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g + 1) (δ := p.eta1 / 12 - δ)
    (by dsimp [δ, γ]; have hE := p.eta1_pos; have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
        have h32 : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith only [hM1])
        linarith only [hE, h32]) (4 * q.Mfac + 1)
  -- 4. `C_qsl_b * (ln n)^2 ≤ n^δ` (for `δ_b0 ≤ ε_win` and `hQSlEps`):
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  obtain ⟨N_qsl, _, hNqsl⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_qsl_b + 1) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  -- 5. `hSigSmall` (`2 * (D + 1) * C_lip_s * ln n ≤ n^δ`):
  let c_min_s : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
  let C_lip_s : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min_s
  obtain ⟨N_sig, _, hNsig⟩ := exists_N_const_mul_log_pow_le_rpow (C := 2 * ((D : ℝ) + 1) * C_lip_s + 1) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 1
  -- 6. KV deviation for ALL 9 lower polynomials: `36 * kvConst d * (2 d + 20)^d * (max C_lo_E C_lo_Ep / c_step_g + 1) * (ln n)^{d + 4 Mfac + 1} ≤ n^{δ / 2}`!
  have hCmm0 : 0 ≤ C_mm := by dsimp [C_mm]; positivity
  have hCqslb0 : 0 ≤ C_qsl_b := by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
  let C_kv_lo : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (max C_lo_E C_lo_Ep / c_step_g + 1)
  have hCkv0 : 0 ≤ C_kv_lo := by
    dsimp only [C_kv_lo]
    have hKV0 := kvConst_nonneg d
    have hMax0 : 0 ≤ max C_lo_E C_lo_Ep := le_trans hCloE0 (le_max_left _ _)
    positivity
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_kv_lo) (δ := δ / 2) (by linarith only [hδPos]) (d + 4 * q.Mfac + 1)
  let N_llo : ℕ := max (max N_cal4 N_reg) (max (max N_mm N_fv) (max (max N_sav N_qsl) (max N_sig N_kv)))
  refine ⟨N_llo, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec lam ε_win rStop hQSlLo rk pref₀ r k₀ k k_act k₁ st₀ m₁ hmLe hk1Lt hPos0 hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hStk0 hStk1_0 hTrack0 hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pLo _ _ P_old P_new hPtApprox hPtWtSum hWitApprox0 hWitSumAll hThinMax hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hNL1 : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hNR1 : max (max N_mm N_fv) (max (max N_sav N_qsl) (max N_sig N_kv)) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hNL1
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hNL1
  have hnMm : N_mm ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNR1)
  have hnFv : N_fv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNR1)
  have hNR2 : max (max N_sav N_qsl) (max N_sig N_kv) ≤ n := le_trans (le_max_right _ _) hNR1
  have hnSav : N_sav ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNR2)
  have hnQsl : N_qsl ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNR2)
  have hnSig : N_sig ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNR2)
  have hnKv : N_kv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hNR2)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, hRB2Graz, hRB219, hRB2955,
    hMicroSqDiv, hMomMicro, hMomBdy, hMomRB2, hSn, hnDen, hLBig, _, _, _, hBetaCap, _, hQslSmall, _, _, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith only [le_max_left (1 : ℝ) (certMaxStageRate / certBeta1LoConst)])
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
  have hpLo0 : ∀ i, 0 ≤ pLo i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  have hpLo1 : ∀ i, pLo i ≤ 1 := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
  set S1 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set S0 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false
  set P_fac : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set V : ℝ := P_fac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
  have hVScale0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
    stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k
  have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
    (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
  have hV0 : 0 ≤ V := mul_nonneg hPfac0 hVScale0
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1) hV0
  have hVToG : V ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ stkResGV q r k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGVLo hV0) (show 0 ≤ egloL n / c_step_g by positivity)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * V) = V := by field_simp [hcStepPos.ne', hLPos.ne']
    exact hEq.symm.le.trans hM
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp [m₁]; omega) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k (by omega) (by dsimp [m₁]; omega)).1
  -- Core saving inequalities:
  have hLogLeRpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have hB := hNmm n hnMm
    have hC1 : (1 : ℝ) ≤ C_mm := by dsimp [C_mm]; linarith only [show 0 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 64 * C_lo_loss / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) by positivity]
    have hL2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
    exact le_trans (le_mul_of_one_le_left hLogPos.le hC1) (le_trans (mul_le_mul_of_nonneg_left hL2 hCmm0) hB)
  have hm₁DivN : (m₁ : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
    have h1 : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
    rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
  have hm₁LogDivN : ((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ ε_win := by
    have h2 : (n : ℝ) ^ (-γ) * (n : ℝ) ^ δ = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
    exact le_trans (mul_le_mul hm₁DivN hLogLeRpow hLogPos.le (Real.rpow_nonneg hnPos.le _)) h2.le
  have hm₁DivEps : (m₁ : ℝ) / (n : ℝ) ≤ ε_win := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1) hm₁LogDivN
  have hEpsSmall : 10 * ε_win ≤ 1 / 4 := by
    have hB := hNmm n hnMm
    have h1 : (40 : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hLogGe1))
      (le_trans (mul_le_mul_of_nonneg_right (by
        dsimp only [C_mm]
        have hM66 : (66 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast q.Mfac_ge_66
        have hQ : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) + 2 * (p.Mstk : ℝ) + 2 := by positivity
        have hT : (0 : ℝ) ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 64 * C_lo_loss / c_step_g := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)) hcStepPos.le) (div_nonneg (mul_nonneg (by norm_num) hClo0) hcStepPos.le)
        linarith only [hM66, hQ, hT]) (by positivity)) hB)
    have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
    rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1]
  have hEps0 : 0 ≤ ε_win := by dsimp only [ε_win]; positivity
  have hEpsLe1 : ε_win ≤ 1 := by linarith only [hEpsSmall]
  have hKsl0_top : 0 ≤ K_sl := by dsimp only [K_sl]; linarith only [Nat.cast_nonneg (α := ℝ) p.Mstk, Nat.cast_nonneg (α := ℝ) q.Mfac]
  have hScaleRej0 : 0 ≤ scaleRej := mul_nonneg (mul_nonneg (by norm_num) hKsl0_top) (Nat.cast_nonneg _)
  have hWtMax0 : 0 ≤ wtMax := le_trans zero_le_one (le_max_left 1 _)
  have hC2rat0 : 0 ≤ (2 * C_rat) ^ q.Mfac := pow_nonneg (mul_nonneg zero_le_two hCrat0) _
  have hL70 : 0 ≤ (egloL n) ^ (7 * q.Mfac) := pow_nonneg hLPos.le _
  have hBinv0 : 0 ≤ B_inv := mul_nonneg (mul_nonneg hC2rat0 hL70) (Real.rpow_nonneg hnPos.le _)
  have hMicroBinv0 : 0 ≤ ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv := mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hBinv0
  have hPinSum0 : 0 ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hCbadRaw0 (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))
      (mul_nonneg hCgbAll0 (pow_nonneg hCw0 _))) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))
      (mul_nonneg (by norm_num) (pow_nonneg hCw0 _))) hBpt0
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hLowBinv : (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hRB10 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) :=
      le_trans hRB2Graz (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hM2 : (m_micro : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) := by
      have h1 : (m_micro : ℝ) ^ 2 ≤ 8 * (RB2 : ℝ) * (n : ℝ) ^ (-(p.eta1 / 3)) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr hRB2Pos)).mp hMicroSqDiv).trans_eq (by ring)
      have hR1 : (n : ℝ) ^ (-(p.eta1 / 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [p.eta1_pos])
      exact le_trans h1 (by have hMul := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 8 * (RB2 : ℝ)); linarith only [hMul, hRB10])
    have hEta25 : (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; linarith only [hE])
    have hPowComb : (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) *
        (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; have hE0 : 0 < certEps0 := p.heps0_pos; linarith only [hE, hE0])
    have hProd : (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4) ≤
        8 * (n : ℝ) ^ (-(p.eta1 / 12)) := by
      calc (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * ((8 * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0)) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
            mul_le_mul (mul_le_mul hRB10 (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hnPos.le _)) (by positivity) (by positivity)) hEta25 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = 8 * ((n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0)) := by ring
        _ ≤ 8 * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_left hPowComb (by norm_num)
    calc (RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv
        = ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * ((RB2 : ℝ) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ ≤ ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * (8 * (n : ℝ) ^ (-(p.eta1 / 12))) := mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = _ := by ring
  have hCollBinv : (RB2 : ℝ) * ((1 / (n : ℝ)) * B_inv) ≤
      (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hRB10 : (RB2 : ℝ) ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) :=
      le_trans hRB2Graz (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num))
    have hEta25 : (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; linarith only [hE])
    have hProd : (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4) ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := by
      have hInv : (1 / (n : ℝ)) = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      calc (RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)
          ≤ (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((25 / 100 : ℝ) * certEps0) := by
            rw [← hInv]; exact mul_le_mul (mul_le_mul_of_nonneg_right hRB10 (by positivity)) hEta25 (Real.rpow_nonneg hnPos.le _) (by positivity)
        _ = (n : ℝ) ^ ((1 / 10 : ℝ) * certEps0 + (-1 : ℝ) + (25 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        _ ≤ (n : ℝ) ^ (-(p.eta1 / 12)) := Real.rpow_le_rpow_of_exponent_le hn1 (by have hE : p.eta1 ≤ certEps0 := p.eta1_le_eps0; have hE0 : certEps0 < 1 := p.heps0_lt1; linarith only [hE, hE0])
    calc (RB2 : ℝ) * ((1 / (n : ℝ)) * B_inv) = ((2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac)) * ((RB2 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac))).trans_eq (by ring)
  have hEta12ToDelta : (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ (n : ℝ) ^ (-δ) := by
    have hSav := hNsav n hnSav
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hC1 : (1 : ℝ) ≤ 64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g + 1 :=
      le_add_of_nonneg_left (by have := hCsav0_top; positivity)
    have h1 : (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
      le_trans hL7 (le_trans (le_mul_of_one_le_left (by positivity) hC1) hSav)
    calc (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (-δ) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  have hLossTo64 : C_lo_loss * ε_win * V ≤ (1 / 64 : ℝ) * G := by
    have hB := hNmm n hnMm
    have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hSq := egloL_sq_eq_log (by omega : 1 ≤ n)
      calc egloL n ≤ Real.log (n : ℝ) := by rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
        _ ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
    have hCLe : 64 * C_lo_loss / c_step_g ≤ C_mm := by
      dsimp [C_mm]; linarith only [show 0 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1 by positivity]
    have h1 : 64 * C_lo_loss / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
      le_trans (mul_le_mul hCLe hLLog hLPos.le (by positivity)) hB
    have hFrac : C_lo_loss * ε_win * (egloL n / c_step_g) ≤ 1 / 64 := by
      have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
      rw [hEq, show C_lo_loss * (1 / (n : ℝ) ^ δ) * (egloL n / c_step_g) = (C_lo_loss / c_step_g * egloL n) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
      linarith only [h1, show 64 * (C_lo_loss / c_step_g * egloL n) = 64 * C_lo_loss / c_step_g * egloL n by ring]
    calc C_lo_loss * ε_win * V ≤ C_lo_loss * ε_win * ((egloL n / c_step_g) * G) :=
          mul_le_mul_of_nonneg_left hVToG (by dsimp [ε_win]; positivity)
      _ = (C_lo_loss * ε_win * (egloL n / c_step_g)) * G := by ring
      _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
  -- Shared KV deviation helper for ALL 9 lower polynomials (`E ≤ C_lo_E * V`, `E' ≤ C_lo_Ep * (egloL n)^{7 Mfac} * ε_win * V`)!
  have hKvLo : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' → E ≤ C_lo_E * V → E' ≤ C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 36 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    set C_M := max C_lo_E C_lo_Ep
    have hCM0 : 0 ≤ C_M := le_trans hClo0 (le_max_right _ _)
    have hE_G : E ≤ (C_M / c_step_g) * egloL n * G := by
      have h1 := le_trans hEB (mul_le_mul_of_nonneg_right (le_max_left C_lo_E C_lo_Ep) hV0)
      exact (le_trans h1 (mul_le_mul_of_nonneg_left hVToG hCM0)).trans_eq (by ring)
    have hE'_G : E' ≤ (C_M / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-δ) * G := by
      have h1 := le_trans hE'B (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_lo_E C_lo_Ep) (by positivity)) (by dsimp [ε_win]; positivity)) hV0)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hVToG (by dsimp [ε_win]; positivity))
      have hPow : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      dsimp only [ε_win] at h2
      calc E' ≤ (C_M / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (-δ) * G := h2.trans_eq (by ring)
        _ = _ := by rw [hPow]
    have hL2 : (egloL n) ^ (7 * q.Mfac + 2) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
      calc (egloL n) ^ (7 * q.Mfac + 2) ≤ (egloL n) ^ (2 * (8 * q.Mfac + 2)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac + 2) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [egloL_sq_eq_log (by omega)]
    have hProd : E * E' ≤ ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(δ / 2))) ^ 2 = (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(δ / 2))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [← pow_mul]; congr 1; ring
      have hLPow : egloL n * (egloL n) ^ (7 * q.Mfac + 1) = (egloL n) ^ (7 * q.Mfac + 2) := by rw [← pow_succ']
      calc E * E' ≤ ((C_M / c_step_g) * egloL n * G) * ((C_M / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-δ) * G) :=
            mul_le_mul hE_G hE'_G hE'0 (by positivity)
        _ = (C_M / c_step_g) ^ 2 * (egloL n * (egloL n) ^ (7 * q.Mfac + 1)) * (n : ℝ) ^ (-δ) * G ^ 2 := by ring
        _ ≤ (C_M / c_step_g) ^ 2 * (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) * (n : ℝ) ^ (-δ) * G ^ 2 := by
            rw [hLPow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) (Real.rpow_nonneg hnPos.le _)) (sq_nonneg _)
        _ = ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_M / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(δ / 2)) * G) * (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 36 : ℝ) * ((36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_M / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1)) * (n : ℝ) ^ (-(δ / 2)) * G := by
          rw [show d + 4 * q.Mfac + 1 = (4 * q.Mfac + 1) + d by omega, pow_add]; ring
      _ ≤ (1 / 36 : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ / 2)) * G := by
          have h1 : (36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_M / c_step_g)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ C_kv_lo * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
            dsimp only [C_kv_lo, C_M]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 (hNkv n hnKv)) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 36 : ℝ) * G := by rw [mul_assoc ((1 / 36 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Shared `E'_lo ≤ E_lo` inequality (`C_lo_Ep * (egloL n)^{7 Mfac} * ε_win ≤ C_lo_E`!):
  have hEpToELo : C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ C_lo_E := by
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hC1 : C_lo_Ep ≤ C_kv_lo := by
      dsimp only [C_kv_lo]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) d])
      have hCs1 : c_step_g ≤ 1 := by
        dsimp only [c_step_g]; rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by linarith only [Real.one_le_exp q.K1_pos.le])
      have hM : C_lo_Ep ≤ max C_lo_E C_lo_Ep / c_step_g + 1 := by
        have hMax0 : (0 : ℝ) ≤ max C_lo_E C_lo_Ep := le_trans hCloE0 (le_max_left C_lo_E C_lo_Ep)
        have hDiv : max C_lo_E C_lo_Ep ≤ max C_lo_E C_lo_Ep / c_step_g :=
          (le_div_iff₀ hcStepPos).mpr (mul_le_of_le_one_right hMax0 hCs1)
        linarith only [hDiv, le_max_right C_lo_E C_lo_Ep]
      have h3 : (1 : ℝ) ≤ 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
      exact le_trans hM (le_mul_of_one_le_left (add_nonneg (div_nonneg (le_trans hCloE0 (le_max_left C_lo_E C_lo_Ep)) hcStepPos.le) zero_le_one) h3)
    have hProd1 : C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win ≤ 1 := by
      have h1 : C_lo_Ep * (egloL n) ^ (7 * q.Mfac) ≤ (n : ℝ) ^ (δ / 2) :=
        le_trans (mul_le_mul hC1 hL7 hL70 hCkv0) hKv
      have h2 : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [hδPos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 hEps0) h2
    exact le_trans hProd1 (le_trans hClo1 hCloLeLoE)
  -- Shared geometric/combinatorial facts:
  have hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact (Finset.mem_filter.mp h).2.1; exact (Finset.mem_filter.mp h).2.1
    · intro h; by_cases hO : j ∈ P_old
      · exact Or.inl hO
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hO⟩)
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hRoot0 : r.root ∉ st₀.placed := fun hR => hNotRet0 (Or.inl hR)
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
  have hDisjFO : Disjoint r.template.nonRootOpenSlots (P_new.image (midSlot (m := r.pathLen))) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
      have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at this
      rw [(Finset.mem_filter.mp this).2] at hF; cases hF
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
  have hCardPlS1 : r.template.nonRootPlacedSlots.card + S1.card ≤ q.Mfac := by
    have hPlLe : r.template.nonRootPlacedSlots.card ≤ p.Mstk := by
      rw [r.template.nonRootPlacedSlots_eq_placedSlots]; exact le_trans r.template.placedSlots_card_le r.len.2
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
  have hPNewLePl : P_new.card ≤ r.template.nonRootPlacedSlots.card := by
    rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
  have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
  have hPtFacLo : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    rcases hPtApprox j hj with ⟨hcA, _, hUpJ⟩
    set c := band3RegionResCell (r.template.region (midSlot j))
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr
      ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨c, hcA⟩ x hxF hxA
    rw [show loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA = loPtCoord spec st₀ m₁ A_win false x hxA from rfl]; dsimp only [pLo]; rw [hEqP]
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
    calc seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩))
        ≤ (1 + 10 * ε_win) * _ := hUpJ
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
          mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Shared `hPtSumMax` bound for `D34_self` (`≤ 2 * C_pt * (m₁ / n) * n^{-0.96 certEps0} ≤ 2 * C_pt * ε_win`):
  have hPtSumMax : ∀ (u : Fin n × Fin n) (hu : u ∈ seqGridActiveOpen spec st₀ A_win),
      (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu)) ≤ (2 * C_pt) * ε_win := fun u hu => by
    rcases (mem_seqGridActiveOpen_iff spec st₀ A_win u).mp hu with ⟨⟨c, hcA⟩, huC⟩
    have hW := hPtWtSum c hcA u huC
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hcA)
    have hQLo : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k₀ c :=
      hQSlLo c hcP.2.2.1 k₀ hcP.2.2.2
    have hDen : (n : ℝ) ≤ ((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c := by
      have h1 : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) = ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        rw [← Real.rpow_two (n : ℝ), ← Real.rpow_add hnPos]; congr 1; ring
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      exact le_trans (h1 ▸ h2) (mul_le_mul_of_nonneg_left hQLo (sq_nonneg _))
    calc (∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b u hu))
        ≤ (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := hW
      _ ≤ (2 * C_pt * (m₁ : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hnPos hDen
      _ = (2 * C_pt) * ((m₁ : ℝ) / (n : ℝ)) := by ring
      _ ≤ (2 * C_pt) * ε_win := mul_le_mul_of_nonneg_left hm₁DivEps (by positivity)
  -- Shared `hGBSum` bound for `D34_old` (`≤ K_ref * C_gb * (2 * C_pt) * ε_win`):
  have hGBSum : ∀ x : Fin n × Fin n, x ∉ st₀.placed →
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤
      ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := fun x hxNP => by
    let fW : Fin n × Fin n → ℝ := fun w₁ =>
      if h : w₁ ∈ seqGridActiveOpen spec st₀ A_win then ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁ h) else 0
    have hEqS : (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) =
        ∑ w₁ ∈ (seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x, fW w₁ := by
      rw [← Finset.sum_attach ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x)]
      exact Finset.sum_congr rfl fun w₁ _ => by dsimp [fW]; rw [dif_pos (Finset.mem_filter.mp w₁.2).1]
    rw [hEqS]
    have hSub : ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x) ⊆
        A_win.biUnion fun c => (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x := fun w₁ hw₁ => by
      rcases Finset.mem_filter.mp hw₁ with ⟨hA, hGB⟩
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win w₁).mp hA with ⟨⟨c, hcA⟩, hwC⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcA, Finset.mem_inter.mpr ⟨hwC, hGB⟩⟩
    have hfW0 : ∀ w₁, 0 ≤ fW w₁ := fun w₁ => by dsimp [fW]; split_ifs; exact Finset.sum_nonneg fun _ _ => hpLo0 _; exact le_rfl
    have hPerC : ∀ c ∈ A_win, (∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁) ≤
        (C_gb * (2 * C_pt)) * ε_win := fun c hcA => by
      have hCardGB := card_activeCell_geomBlocked_le hn3 hR0RB2 hRB2Pos (le_trans hRB2LeRbdy hRbdyLeN) hm hRB2Graz
        (fun d b => hBetaCap k₀ hk0LtN.le d b) hCstk1_0 hk0LtN hDisj0 hInv1_0
        hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hStk1_0 (fun c' hL hEx => hQSlLo c' hL k₀ hEx) hMomRB2 c (hASub hcA) x hxNP
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
      calc ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁
          ≤ ∑ _w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x,
              (2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c) := Finset.sum_le_sum fun w₁ hw₁ => by
            have hwC := (Finset.mem_inter.mp hw₁).1
            have hwA : w₁ ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hcA, hwC⟩
            dsimp only [fW]; rw [dif_pos hwA]; exact hPtWtSum c hcA w₁ hwC
        _ = ((((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x).card : ℝ)) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_gb * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c) *
              ((2 * C_pt * (m₁ : ℝ)) / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) :=
            mul_le_mul_of_nonneg_right hCardGB (by positivity)
        _ = (C_gb * (2 * C_pt)) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by field_simp [hnPos.ne', hQPos.ne'] <;> ring
        _ ≤ (C_gb * (2 * C_pt)) * ε_win := mul_le_mul_of_nonneg_left hm₁LogDivN (by positivity)
    have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
      exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1
    calc ∑ w₁ ∈ (seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x, fW w₁
        ≤ ∑ c ∈ A_win, ∑ w₁ ∈ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) ∩ geometricBlocked st₀.placed x, fW w₁ :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hfW0 _) (Finset.sum_biUnion_le fun _ _ => hfW0 _)
      _ ≤ ∑ _c ∈ A_win, (C_gb * (2 * C_pt)) * ε_win := Finset.sum_le_sum hPerC
      _ = (A_win.card : ℝ) * ((C_gb * (2 * C_pt)) * ε_win) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K_ref : ℝ) * C_gb * (2 * C_pt)) * ε_win := by
          exact (mul_le_mul_of_nonneg_right hACard (show 0 ≤ (C_gb * (2 * C_pt)) * ε_win by positivity)).trans_eq (by ring)
  -- Shared polymorphic 9-polynomial compiler + bounder parameterized by `(m_l1, s1Slot, s1Dir, Base_good)`!
  set S_sav_g : ℝ := C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V
  have hSavG0 : 0 ≤ S_sav_g := mul_nonneg (mul_nonneg (mul_nonneg hCsav0_top hL70) (Real.rpow_nonneg hnPos.le _)) hV0
  have hCwM0 : (0 : ℝ) ≤ C_w ^ p.Mstk := pow_nonneg hCw0 p.Mstk
  have hCgbCw0 : (0 : ℝ) ≤ C_gbAll * C_w ^ p.Mstk := mul_nonneg hCgbAll0 hCwM0
  have hSavLeEps_g : S_sav_g ≤ C_sav0 * ε_win * V := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEta12ToDelta hCsav0_top) hV0
    dsimp only [S_sav_g, ε_win]; exact le_trans (le_of_eq (by ring)) h1
  have hBaseNEFac_g : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) *
      (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * V ≤ S_sav_g := by
    have hM1R0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
    have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv hM1R0) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_ep_base C_pin_sav) hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    have hM1' : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) *
        (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * V ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * V :=
      hM1.trans_eq (by dsimp only [C_ep_base]; ring)
    exact le_trans hM1' hM2
  have hPinLowSav_g : C_pin_pref * (3 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V ≤ S_sav_g / (RB2 : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
    have hCLe : C_pin_pref * (3 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav)
      dsimp only [C_pin_sav]
      have h1 : 3 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hCbadRaw0, hBpt0, hCwM0, hCgbCw0]
      have h2 : 8 * (2 * C_rat) ^ q.Mfac ≤ 16 * (2 * C_rat) ^ q.Mfac := by linarith only [hC2rat0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) h2 (mul_nonneg (by norm_num) hC2rat0) (mul_nonneg hCpinPref0 hPinSum0)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLowBinv (mul_nonneg hCpinPref0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCwM0))) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) hM2))
  have hPinB1Sav_g : C_pin_pref * (C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * B_inv * V ≤ S_sav_g / (RB2 : ℝ) := by
    have h1 : C_w ^ p.Mstk ≤ 3 * C_w ^ p.Mstk := by linarith only [hCwM0]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCpinPref0)
      (mul_nonneg (sq_nonneg (m_micro : ℝ)) (Real.rpow_nonneg hnPos.le (-(955 / 1000 : ℝ) * certEps0)))) hBinv0) hV0
    exact le_trans h2 hPinLowSav_g
  have hCollSav_g : (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V ≤ S_sav_g / (RB2 : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hRB2Pos)]
    have hCLe : C_pin_pref * B_pt * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav)
      dsimp only [C_pin_sav]
      have h1 : B_pt ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hCbadRaw0, hCwM0, hCgbCw0]
      have h2 : (2 * C_rat) ^ q.Mfac ≤ 16 * (2 * C_rat) ^ q.Mfac := by linarith only [hC2rat0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) h2 hC2rat0 (mul_nonneg hCpinPref0 hPinSum0)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCollBinv (mul_nonneg hCpinPref0 hBpt0)) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) hM2))
  have hPinAnySav_g : C_pin_pref * (4096 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav_g := by
    have hCLe : C_pin_pref * (4096 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav)
      dsimp only [C_pin_sav]
      have h1 : 4096 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hCbadRaw0, hBpt0, hCwM0, hCgbCw0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [hC2rat0]) (mul_nonneg (by norm_num) hC2rat0) (mul_nonneg hCpinPref0 hPinSum0)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (mul_nonneg hCpinPref0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) hCwM0))) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) hM2))
  have hPinColSav_g : C_pin_pref * (8192 * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav_g := by
    have hCLe : C_pin_pref * (8192 * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav)
      dsimp only [C_pin_sav]
      have h1 : 8192 * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hCbadRaw0, hBpt0, hCwM0, hCgbCw0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [hC2rat0]) (mul_nonneg (by norm_num) hC2rat0) (mul_nonneg hCpinPref0 hPinSum0)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (mul_nonneg hCpinPref0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8192) hCwM0))) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) hM2))
  have hPinGBSav_g : C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav_g := by
    have hCLe : C_pin_pref * (C_gbAll * C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav)
      dsimp only [C_pin_sav]
      have h1 : C_gbAll * C_w ^ p.Mstk ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        linarith only [hCbadRaw0, hBpt0, hCwM0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) (by linarith only [hC2rat0]) (mul_nonneg (by norm_num) hC2rat0) (mul_nonneg hCpinPref0 hPinSum0)
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (mul_nonneg hCpinPref0 hCgbCw0)) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM (le_trans (le_of_eq (by ring)) hM2))
  have hCsavLeEp_g : C_sav0 ≤ C_lo_Ep := by
    dsimp only [C_lo_Ep]
    refine le_trans ?_ (hCloBody ())
    have h2Cpt0 : 0 ≤ 2 * C_pt := mul_nonneg zero_le_two hCpt0
    have hCS0 : 0 ≤ C_S := by
      dsimp only [C_S]
      have h1 : 0 ≤ C_th + C_b1_late + 2 * C_pt + (K_ref : ℝ) * C_gb * (2 * C_pt) + C_d4 * (2 * C_pt) ^ 2 + (K_ref : ℝ) * C_line * (2 * C_pt) + 1 :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hCth0 hCb10) h2Cpt0)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCgb0) h2Cpt0)) (mul_nonneg hCd40 (sq_nonneg _)))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCline0) h2Cpt0)) zero_le_one
      exact mul_nonneg (mul_nonneg hKsl0_top (add_nonneg (Nat.cast_nonneg _) zero_le_one)) h1
    have h1_sq : (1 : ℝ) ≤ (C_S + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left hCS0)
    have h1 : C_sav0 ≤ (C_S + 1) ^ 2 * C_sav0 := le_mul_of_one_le_left hCsav0_top h1_sq
    have h2 : (C_S + 1) ^ 2 * C_sav0 ≤ (C_S + 1) ^ 2 * C_e0 + (C_S + 1) ^ 2 * C_sav0 + 1 :=
      le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg (C_S + 1)) hCe0_0_top))
        (le_add_of_nonneg_right zero_le_one)
    have h50 : (1 : ℝ) ≤ 50 * wtMax * ((d : ℝ) ^ 2 + 1) * (K_sl ^ 3 + 1) * ((D : ℝ) ^ 2 + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left 1 _))
        (le_add_of_nonneg_left (sq_nonneg (d : ℝ)))) (le_add_of_nonneg_left (pow_nonneg hKsl0_top 3)))
        (le_add_of_nonneg_left (sq_nonneg (D : ℝ)))
    exact le_trans h1 (le_trans h2 (le_mul_of_one_le_left
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (C_S + 1)) hCe0_0_top) (mul_nonneg (sq_nonneg (C_S + 1)) hCsav0_top)) zero_le_one) h50))
  have hKvCore_g : kvConst d * Real.sqrt ((C_lo_E * V) * (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)) * lam ^ d ≤ (1 / 36 : ℝ) * G :=
    hKvLo (C_lo_E * V) (C_lo_Ep * (egloL n) ^ (7 * q.Mfac) * ε_win * V)
      (mul_nonneg hCloE0 hV0) (mul_nonneg (mul_nonneg (mul_nonneg hClo0 hL70) hEps0) hV0) le_rfl le_rfl
  have hSavTo64 : ((q.Mfac : ℝ) ^ q.Mfac + 1) * S_sav_g ≤ (1 / 64 : ℝ) * G := by
    have hSav := hNsav n hnSav
    have hL71 : (egloL n) ^ (7 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
      calc (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
        _ ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
    have hCs0 : 0 ≤ C_sav0 := hCsav0_top
    have hC1 : 64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n) ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) :=
      le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hL71 (by positivity) (by positivity)) hSav
    have hExp : (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      rw [← Real.rpow_add hnPos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [hδPos])
    have hFrac : ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g) ≤ 1 / 64 := by
      have h1 : 64 * (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g)) ≤ 1 := by
        calc _ = (64 * ((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 / c_step_g * ((egloL n) ^ (7 * q.Mfac) * egloL n)) * (n : ℝ) ^ (-(p.eta1 / 12)) := by ring
          _ ≤ (n : ℝ) ^ (p.eta1 / 12 - δ) * (n : ℝ) ^ (-(p.eta1 / 12)) := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hnPos.le _)
          _ ≤ 1 := hExp
      linarith only [h1]
    calc ((q.Mfac : ℝ) ^ q.Mfac + 1) * S_sav_g
        ≤ ((q.Mfac : ℝ) ^ q.Mfac + 1) * (C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVToG (mul_nonneg (mul_nonneg hCsav0_top hL70) (Real.rpow_nonneg hnPos.le _))) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
      _ = (((q.Mfac : ℝ) ^ q.Mfac + 1) * C_sav0 * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (egloL n / c_step_g)) * G := by ring
      _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
  have hBadSav : C_pin_pref * C_bad_raw * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * V ≤ S_sav_g := by
    have hCLe : C_pin_pref * C_bad_raw * (8 * (2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
      refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
      have h1 : C_bad_raw ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
        have hCwM0 : (0 : ℝ) ≤ C_w ^ p.Mstk := pow_nonneg hCw0 p.Mstk
        linarith only [hBpt0, hCwM0, mul_nonneg hCgbAll0 hCwM0]
      have h2 : 8 * (2 * C_rat) ^ q.Mfac ≤ 16 * (2 * C_rat) ^ q.Mfac := by linarith only [hC2rat0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) h2 (mul_nonneg (by norm_num) hC2rat0) (mul_nonneg hCpinPref0 hPinSum0)
    have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicroBinv (mul_nonneg hCpinPref0 hCbadRaw0)) hV0
    have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
    dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM1 (le_trans (le_of_eq (by ring)) hM2))
  have hSavG64 : S_sav_g ≤ (1 / 64 : ℝ) * G := le_trans (le_mul_of_one_le_left hSavG0 (by linarith only [show (0 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac by positivity])) hSavTo64
  by_cases hk0Z : k₀ = 0
  · -- **BRANCH 1: `k₀ = 0` (`m_l1 = S1.card`, `st₀ = initFullState`)**
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j => r.template.midPlaced j = true := by
      ext j; simp [P_new, hPoldEmp]
    let m_l1 : ℕ := S1.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1} := S1.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.template.nonRootOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)))
    have hS1Zero : k₀ = 0 → ∀ i ∈ r.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
        ∃ e : Fin m_l1, s1Slot e = i ∧ s1Dir e = d_i := fun _ i hi d_i hT => by
      have hM : (⟨i, d_i⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) ∈ S1 :=
        Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
      exact ⟨eS1.symm ⟨⟨i, d_i⟩, hM⟩, by dsimp [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply], by dsimp [s1Slot, s1Dir]; rw [Equiv.apply_symm_apply]⟩
    let Base_all := stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r
    let Base_good := Base_all.filter fun f => ¬ IsStkBaseBad st₀ P_new f
    have hBallSub : Base_all ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i (f i) := fun f hf =>
      Finset.mem_filter.mpr ⟨hf, fun i _ => by
        dsimp only [IsSlotActiveAt]; split_ifs with hO
        · rcases hO with ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j)
        · rw [hSt0Eq]; exact Finset.mem_univ _⟩
    have hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsStkBaseBad st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hG, hNB⟩
      exact Finset.mem_filter.mpr ⟨hG, (Finset.mem_filter.mp (hBallSub hG)).2, hNB⟩
    have hWitSumLoAll : ∀ (e : Fin m_l1) f, f ∈ Base_all →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st₀ A_win)).attach,
          pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := fun e f hf => by
      have hUp := (hWitApprox0 hk0Z (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2 f hf).2
      exact le_trans hUp (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _))
        ((hAllReg k hk0Lt hkLeAct).2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
    -- `E_bad` bound on `Base_all` via `stkRes_lo_pin_bundle`:
    have hPin7All := (stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hCstk1_0
      q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win s1Slot s1Dir hS1Mem hS1Inj
      Base_all hBallSub pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hPtFacLo hWitSumLoAll
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩).2.2.2.2.2.2
    -- Clean `stZ = initFullState` transport for `stk_diag_partialExpect_le` & `stk_base_singleWit_collapse_le`!
    have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
        pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
      have hSum := hPtWtSum c hcA x hxC
      rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hSum
      have hLeSum : pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA) ≤
          ∑ b : Bool, pLo (loWitCoord spec st₀ m₁ A_win b (Sum.inl x) hxA) :=
        Finset.single_le_sum (fun _ _ => hpLo0 _) (Finset.mem_univ false)
      have hm1LeN : (m₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (by omega : m₁ ≤ n / certMassDen) (Nat.div_le_self n certMassDen)
      calc pLo (loWitCoord spec st₀ m₁ A_win false (Sum.inl x) hxA)
          ≤ (2 * C_pt * (m₁ : ℝ)) / ((n : ℝ) ^ 2) := le_trans hLeSum hSum
        _ ≤ (2 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1LeN (by positivity)) (sq_nonneg _)
        _ = (2 * C_pt) / (n : ℝ) := by field_simp [hnPos.ne']
        _ ≤ B_pt / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right 1 _) hnPos.le
    have hZeroBundle :
        let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
          seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
        let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
          (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
        (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g ∧
        (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
          (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
          (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
          (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤
            (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V) := by
      let P_flt : Finset (Fin r.pathLen) := Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true
      have hPnewFlt : P_new = P_flt := by
        ext j; simp only [P_new, P_flt, Finset.mem_filter, Finset.mem_univ, true_and, hPoldEmp, Finset.notMem_empty, not_false_eq_true, and_true]
      have hGen : ∀ (stZ : FullProcessState n (PaperBand1LineIdx n p.R0))
          (hZ : stZ = initFullState n (PaperBand1LineIdx n p.R0))
          (pLoZ : Fin (Fintype.card (SeqGridLoIdx spec stZ m₁ A_win)) → ℝ)
          (hpLoZ0 : ∀ a, 0 ≤ pLoZ a)
          (hPtMaxZ : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
          (hPtFacZ : ∀ (j : Fin r.pathLen), r.template.midPlaced j = true → ∀ (x : Fin n × Fin n)
            (hxA : x ∈ seqGridActiveOpen spec stZ A_win),
            x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
            pLoZ (loWitCoord spec stZ m₁ A_win false (Sum.inl x) hxA) ≤
              K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
          (hWitSumZ : ∀ (e : Fin m_l1) f, f ∈ Base_all →
            (∑ w ∈ ((seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec stZ A_win)).attach,
              pLoZ (loWitCoord spec stZ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)) ≤
            K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)),
          let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
            seqGridCandWit spec stZ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
          let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ u ∈ P_flt.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ u ∈ P_flt.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec stZ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec stZ A_win (fw.2 e))
          (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win (P_flt.image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g ∧
          (∀ (e₀ : Fin m_l1) (I_sub : Finset _), I_sub ⊆ I_all →
            (∀ fw ∈ I_sub, ∃ x : Fin n × Fin n, fw.2 e₀ = Sum.inl x) →
            (∀ fw₁ ∈ I_sub, ∀ fw₂ ∈ I_sub, fw₁.1 = fw₂.1 → (∀ e, e ≠ e₀ → fw₁.2 e = fw₂.2 e) → fw₁.2 e₀ = fw₂.2 e₀) →
            (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec stZ m₁ A_win (P_flt.image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) ≤
              (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V) := by
        intro stZ hZ; rcases hZ with rfl
        intro pLoZ hpLoZ0 hPtMaxZ hPtFacZ hWitSumZ candWit I_all I_diag
        have hU_NE : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
          ⟨loThinCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
        let eLoR : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
            Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win))) := fun fw =>
          if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridLoIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
            ((P_flt.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
              (fun (j : {x // x ∈ P_flt}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then
                loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (Sum.inl (fw.1 (midSlot j.1)))
                  (show seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (Sum.inl (fw.1 (midSlot j.1))) from h') else h.choose)) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
              (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then
                loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false (fw.2 e) h' else h.choose) else ∅
        have hEdgeEq : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)
            (S : Finset (Fin n × Fin n)), (∀ u, u ∈ S ↔ ∃ j ∈ P_flt, fw.1 (midSlot j) = u) →
            seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win S fw.2 = eLoR fw := fun fw S hS => by
          dsimp only [eLoR]; rw [dif_pos hU_NE]; ext a; unfold seqGridLoBaseEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases (hS u.1).mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), (hS _).mpr ⟨j.1, j.2, rfl⟩⟩, hjA, ?_⟩; rw [dif_pos hjA, dif_pos hjA]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
        have hIallEq : I_all = (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_flt, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_all]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hIdiagEq : I_diag = (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ P_flt, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) := by
          ext fw; dsimp only [I_diag]; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hQSlLo0 : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c → 0 ≤ paperRefinedCellExitTick n p.R0 c →
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c := fun c hL hEx => by
          have h := hQSlLo c hL k₀ (by rw [hk0Z]; exact hEx); rw [hk0Z] at h; exact h
        have hQSlWinK0 : ∀ c : PaperRefinedCell p.R0,
            (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 0 c ≤ concreteQSlCell hn M_dir RB2 k c := fun c => by
          have h := hQSlWinK c; rw [hk0Z] at h; exact h
        have hHS0_Z : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hHS0; rw [hk0Z, hSt0Eq] at h; exact h
        have hStk1_Z : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hStk1_0; rw [hk0Z, hSt0Eq] at h; exact h
        have hPre0_Z : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
          have h := hPre0; rw [hk0Z, hSt0Eq] at h; exact h
        have hLive0 : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
            paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
            0 ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
          have h := hLive i hi (fun ⟨j, hj, _⟩ => by rw [hPoldEmp] at hj; exact Finset.notMem_empty j hj)
          rw [hk0Z] at h; exact h
        constructor
        · have hDiag := (stk_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
            hm hmRB2LeN hRB2955 hCstk1_0 q hQD
            hQSlLo0 hMomMicro hMomBdy hQSlWinK0 hHS0_Z hStk1_Z hPre0_Z r hLive0
            A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj pLoZ hpLoZ0 (le_trans (by norm_num) (le_max_left 2 _)) (le_max_left 1 _)
            hPtMaxZ hPtFacZ hWitSumZ hBinv1 ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ ∅).1 rfl
          let S_diagR := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
            (∀ j ∈ P_flt, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))
          have hSumEq : (∑ fw ∈ I_diag, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (P_flt.image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ S_diagR, ∏ a ∈ eLoR fw, pLoZ a :=
            Finset.sum_congr hIdiagEq fun fw _ => Finset.prod_congr (hEdgeEq fw _ fun _ => Finset.mem_image) fun _ _ => rfl
          rw [hSumEq]
          refine le_trans hDiag ?_
          have hCollSavG : (C_pin_pref * B_pt) * ((1 / (n : ℝ)) * B_inv) * V ≤ S_sav_g := by
            have hRB1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2Pos
            have hCwM0 : (0 : ℝ) ≤ C_w ^ p.Mstk := pow_nonneg hCw0 p.Mstk
            have hCLe : C_pin_pref * B_pt * ((2 * C_rat) ^ q.Mfac) ≤ C_sav0 := by
              refine le_trans ?_ (le_max_right C_ep_base C_pin_sav); dsimp only [C_pin_sav]
              have h1 : B_pt ≤ C_bad_raw + 8192 * C_w ^ p.Mstk + C_gbAll * C_w ^ p.Mstk + 4096 * C_w ^ p.Mstk + 3 * C_w ^ p.Mstk + B_pt := by
                linarith only [hCbadRaw0, hCwM0, mul_nonneg hCgbAll0 hCwM0]
              have h2 : (2 * C_rat) ^ q.Mfac ≤ 16 * (2 * C_rat) ^ q.Mfac := by linarith only [hC2rat0]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCpinPref0) h2 hC2rat0 (mul_nonneg hCpinPref0 hPinSum0)
            have hCB := le_trans (le_mul_of_one_le_left (mul_nonneg (div_nonneg zero_le_one hnPos.le) hBinv0) hRB1) hCollBinv
            have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB (mul_nonneg hCpinPref0 hBpt0)) hV0
            have hM2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hL70) (Real.rpow_nonneg hnPos.le (-(p.eta1 / 12)))) hV0
            dsimp only [S_sav_g]; exact le_trans (le_of_eq (by ring)) (le_trans hM1 (le_trans (le_of_eq (by ring)) hM2))
          have hM := mul_le_mul_of_nonneg_left hCollSavG (pow_nonneg (Nat.cast_nonneg q.Mfac) q.Mfac)
          dsimp only [C_pin_pref, V, P_fac, S1] at hM ⊢; exact le_trans (le_of_eq (by ring)) hM
        · intro e₀ I_sub hSub hR hU
          have hColl := stk_base_singleWit_collapse_le (k_eval := k) (m₁ := m₁) hn3 hm q hQD hQSlWinK0
            r A_win (loWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win false)
            (fun h1 h2 hEq => (loWitCoord_injective h1 h2 hEq).2)
            s1Slot s1Dir hS1Mem hS1Inj Base_all Finset.Subset.rfl pLoZ hpLoZ0 (le_trans (by norm_num) (le_max_left 2 _))
            hBpt0 hPtMaxZ hPtFacZ hWitSumZ hBinv1
            ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
            e₀ I_sub (hIallEq ▸ hSub) hR hU
          have hSumEq : (∑ fw ∈ I_sub, ∏ a ∈ seqGridLoBaseEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (P_flt.image (fun j => fw.1 (midSlot j))) fw.2, pLoZ a) =
              ∑ fw ∈ I_sub, ∏ a ∈ eLoR fw, pLoZ a :=
            Finset.sum_congr rfl fun fw _ => Finset.prod_congr (hEdgeEq fw _ fun _ => Finset.mem_image) fun _ _ => rfl
          rw [hSumEq]; refine le_trans hColl (le_of_eq ?_); dsimp only [C_pin_pref, V, P_fac, S1]; ring
      have hG := hGen st₀ hSt0Eq pLo hpLo0 hPtMax0 (fun j hj x hxA hxC => by
        have h1 := hPtFacLo j (by rw [hPnewFlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC
        rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at h1) hWitSumLoAll
      intro candWit I_all I_diag
      dsimp only [candWit, I_all, I_diag]
      rw [hPnewFlt]
      exact hG
    -- Split `I_all` + `E_diag'` for `stk_k0_zero_mean_match` and subtract `E_bad`!
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let I_all := (Base_all.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_diag := (Base_all.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ := fun f i =>
      if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pLo (loPtCoord spec st₀ m₁ A_win false (f i) h) else 0
    let wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)
    have hNewInAO : ∀ f ∈ Base_all, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      exact Finset.mem_biUnion.mpr ⟨band3RegionResCell (r.template.region (midSlot j)), hcA,
        Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    let E_diag' : ℝ := ∑ fw ∈ I_diag, (∏ j ∈ P_new, pF fw.1 (midSlot j)) *
      (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0)
    have hEdiag'0 : 0 ≤ E_diag' := Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => by dsimp [pF]; split_ifs; exact hpLo0 _; exact le_rfl)
      (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpLo0 _; exact le_rfl)
    have hEdiag'Le : E_diag' ≤ ((q.Mfac : ℝ) ^ q.Mfac) * S_sav_g := by
      refine le_trans ?_ hZeroBundle.1
      refine Finset.sum_le_sum fun fw hfw => ?_
      rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
      have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
      have hR0Gt := (Finset.mem_filter.mp hfB).2.2.2.2.1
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
      let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
      let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
      have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
        ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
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
        exact loPtCoord_ne_loWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
      rw [hEqEd, Finset.prod_union hDisjSW]
      have hEqSp : ∏ j ∈ P_new, pF fw.1 (midSlot j) = ∏ a ∈ S_p, pLo a := by
        dsimp only [S_p]
        rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
      have hLeSw : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) ≤ ∏ a ∈ S_w, pLo a := by
        let fMap : Fin m_l1 → Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) := fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
        have hEqF : (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) =
            ∏ e : Fin m_l1, pLo (fMap e) := Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
        rw [hEqF, show (Finset.univ : Finset (Fin m_l1)) = S_w.biUnion (fun a => Finset.univ.filter fun e => fMap e = a) from by
          ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          exact ⟨fMap e, Finset.mem_image_of_mem _ (Finset.mem_univ e), rfl⟩]
        rw [Finset.prod_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) fun a ha => ?_
        rcases Finset.mem_image.mp ha with ⟨e₀, _, rfl⟩
        have hMem : e₀ ∈ Finset.univ.filter fun e => fMap e = fMap e₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [← Finset.mul_prod_erase _ _ hMem]
        exact mul_le_of_le_one_right (hpLo0 _) (Finset.prod_le_one₀ (fun _ _ => hpLo0 _) fun _ _ => hpLo1 _)
      rw [hEqSp]; exact mul_le_mul_of_nonneg_left hLeSw (Finset.prod_nonneg fun _ _ => hpLo0 _)
    have hValSplitEq : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) + E_diag' =
        ∑ f ∈ Base_all, (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e) := by
      have hDistEq : ∀ fw ∈ I_all, (∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∏ j ∈ P_new, pF fw.1 (midSlot j)) * (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
        rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfB).2.1
        have hwInj : Function.Injective fw.2 := (mem_distinctWitTuples_parts hwD).2
        have hR0Gt := (Finset.mem_filter.mp hfB).2.2.2.2.1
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
        let S_p := P_new.attach.image fun j => loPtCoord spec st₀ m₁ A_win false (fw.1 (midSlot j.1)) (hNewInAO fw.1 hfB j.1 j.2)
        let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e => loWitCoord spec st₀ m₁ A_win false (fw.2 e) (hWA e)
        have hEqEd : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2 = S_p ∪ S_w := by
          ext a; unfold seqGridLoBaseEdge; dsimp only [S_p, S_w]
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
          exact loPtCoord_ne_loWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
        rw [hEqEd, Finset.prod_union hDisjSW]
        congr 1
        · dsimp only [S_p]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
          rw [← Finset.prod_attach P_new]
          exact Finset.prod_congr rfl fun j _ => by dsimp [pF]; rw [dif_pos (hNewInAO fw.1 hfB j.1 j.2)]
        · dsimp only [S_w]
          rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (loWitCoord_injective _ _ h).2)]
          exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      refine (congrArg (· + E_diag') (Finset.sum_congr rfl hDistEq)).trans ?_
      have hDisjID : Disjoint I_all I_diag := Finset.disjoint_left.mpr fun fw h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).2
          (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).2
      rw [← Finset.sum_union hDisjID]
      have hUnionEq : I_all ∪ I_diag = (Base_all.sigma fun f => Fintype.piFinset (candWit f)).filter fun fw =>
          (∀ u ∈ P_new.image fun j => fw.1 (midSlot j), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
        ext fw; simp only [Finset.mem_union, I_all, I_diag, distinctWitTuples, Finset.mem_filter, Finset.mem_sigma]
        constructor
        · rintro (⟨⟨h1, h2, _⟩, h3⟩ | ⟨⟨h1, h2, _⟩, h3⟩) <;> exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; by_cases hI : Function.Injective fw.2
          · exact Or.inl ⟨⟨h1, h2, hI⟩, h3⟩
          · exact Or.inr ⟨⟨h1, h2, hI⟩, h3⟩
      rw [hUnionEq]
      have hDropF : (∑ fw ∈ (Base_all.sigma fun f => Fintype.piFinset (candWit f)).filter (fun fw =>
            (∀ u ∈ P_new.image fun j => fw.1 (midSlot j), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
            (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))),
            (∏ j ∈ P_new, pF fw.1 (midSlot j)) * (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0)) =
          ∑ fw ∈ Base_all.sigma fun f => Fintype.piFinset (candWit f),
            (∏ j ∈ P_new, pF fw.1 (midSlot j)) * (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pLo (loWitCoord spec st₀ m₁ A_win false (fw.2 e) h) else 0) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
        have hfB := (Finset.mem_sigma.mp hfw).1
        have hP : ∀ u ∈ P_new.image fun j => fw.1 (midSlot j), u ∈ seqGridActiveOpen spec st₀ A_win := fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩; exact hNewInAO fw.1 hfB j hj
        have hNW : ¬ ∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e) := fun hw => hNot (Finset.mem_filter.mpr ⟨hfw, hP, hw⟩)
        push Not at hNW; rcases hNW with ⟨e, he⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ e) (dif_neg he), mul_zero]
      rw [hDropF, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only
      refine (Finset.mul_sum
        (Fintype.piFinset (candWit f))
        (fun s => ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (s e) then pLo (loWitCoord spec st₀ m₁ A_win false (s e) h) else 0)
        (∏ j ∈ P_new, pF f (midSlot j))).symm.trans ?_
      congr 1
      · rw [hPlEq, hPoldEmp, Finset.empty_union]; symm
        exact (Finset.prod_congr (by ext i; simp only [Finset.mem_image]) fun _ _ => rfl).trans
          (Finset.prod_image (s := P_new) (f := pF f) (g := midSlot (m := r.pathLen)) (fun _ _ _ _ h => hMidInj h))
      · rw [(Finset.prod_univ_sum (candWit f)
            (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pLo (loWitCoord spec st₀ m₁ A_win false w h) else 0)).symm, ← Finset.prod_attach S1]
        refine Fintype.prod_equiv eS1 _ _ fun e => ?_
        dsimp only [wF, candWit, s1Slot, s1Dir]
        symm
        calc ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
              pLo (loWitCoord spec st₀ m₁ A_win false w.1 (Finset.mem_filter.mp w.2).2)
            = ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
                if h : seqGridWitActive spec st₀ A_win w.1 then pLo (loWitCoord spec st₀ m₁ A_win false w.1 h) else 0 :=
              Finset.sum_congr rfl fun w _ => by rw [dif_pos (Finset.mem_filter.mp w.2).2]
          _ = ∑ x ∈ (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win),
                if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0 :=
              Finset.sum_attach ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1}).filter (seqGridWitActive spec st₀ A_win))
                (fun x => if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0)
          _ = ∑ x ∈ seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (eS1 e).1.2 (f (eS1 e).1.1)) {f (eS1 e).1.1},
                if h : seqGridWitActive spec st₀ A_win x then pLo (loWitCoord spec st₀ m₁ A_win false x h) else 0 :=
              Finset.sum_subset (Finset.filter_subset _ _) fun x hx hNot => dif_neg fun hA => hNot (Finset.mem_filter.mpr ⟨hx, hA⟩)
    have hBase0All : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V := by
      have hKfac1 : (1 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
      have hSumB : (∑ f ∈ Base_all, (∏ i ∈ r.template.nonRootPlacedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ≤
          (Base_all.card : ℝ) * ((∏ i ∈ r.template.nonRootPlacedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun f hf => mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => by dsimp [pF]; split_ifs; exact hpLo0 _; exact le_rfl) fun i hi => by
            have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
            rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
            have hxA := hNewInAO f hf j hj
            dsimp only [pF]; rw [dif_pos hxA]
            have hPF := hPtFacLo j hj (f (midSlot j)) hxA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot])))
            rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hpLo0 _) fun e he =>
            le_trans (hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf).2
              (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hEpsSmall]) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpLo0 _)
          (Finset.prod_nonneg fun _ _ => mul_nonneg hKfac0 (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hQ1Lo : (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
        have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
        calc (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (1 / 2 : ℝ) ^ r.template.nonRootOpenSlots.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hOpLe
          _ = ∏ _i ∈ r.template.nonRootOpenSlots, (1 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have hW := hQSlWinK (band3RegionResCell (r.template.region i)); rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW; exact hW
      have hBaseLeVS : (Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) ≤
          (2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
        have hFl0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
          stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r
        have h2Inv : (2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) = 1 := by rw [← mul_pow]; norm_num
        unfold stkResVScale
        have hProdInv0 : 0 ≤ ∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ) :=
          Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
        have hM := mul_le_mul (mul_le_mul_of_nonneg_right
          (by linarith only [hFl0] : (Base_all.card : ℝ) ≤ (Base_all.card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
          hProdInv0) hQ1Lo (pow_nonneg (by norm_num) _)
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hProdInv0)
        have hM2 := mul_le_mul_of_nonneg_left hM (pow_nonneg zero_le_two (2 * p.Mstk + 1))
        have hEq : (Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) =
            (2 : ℝ) ^ (2 * p.Mstk + 1) * (((Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
              (1 / 2 : ℝ) ^ (2 * p.Mstk + 1)) := by
          have h1 : (Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) =
              ((Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) *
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
      have hMain : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤
          (Base_all.card : ℝ) * ((K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) *
            (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * P_fac) := by rw [← hFac]; linarith only [hValSplitEq, hSumB, hEdiag'0]
      calc _ ≤ (K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) * ((Base_all.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) * P_fac := hMain.trans_eq (by ring)
        _ ≤ (K_fac ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k) * P_fac :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKPow hBaseLeVS (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (pow_nonneg hKfac0 _)) hPfac0
        _ = ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * V := by dsimp only [V]; ring
        _ ≤ C_e0 * V := mul_le_mul_of_nonneg_right (le_max_left _ _) hV0
    have hMeanGood0 : |(∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) -
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G := by
      have hB0Close : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0,
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) := fun i _ d_i => by
        set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
        have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
        have hΛCap : Λ ≤ 2 - 0.45 * certEpsDir := hBetaCap k hkLeN d_i _
        have hSumEq : band1Cap (band1ParamOfLoad Λ) = 2 - Λ :=
          band1Cap_band1ParamOfLoad hΛ0 (by unfold certEpsDir at hΛCap; linarith only [hΛCap])
        have hTotLe1 : band1BetaTotStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) ≤ 1 :=
          betaTotOf_band1ParamOfLoad_le_one Λ
        have hLamLe : Λ ≤ ε_win := by
          have hStep := band1CumLoadStep_le_steps_mul_rate hn3 M_dir k hkLeN d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
          have hQslB := hNqsl n hnQsl
          have hCLe : certMaxStageRate * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have h1 : certMaxStageRate ≤ C_qsl_b + 1 := by dsimp [C_qsl_b]; linarith only [h20Pos_llo, hDerivMax0, hStepLip0]
            have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
            exact le_trans (mul_le_mul h1 h2 hLogPos.le (by positivity)) hQslB
          have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
            have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
            have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
            rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc Λ ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := hStep.trans_eq (by ring)
            _ ≤ (certMaxStageRate * Real.log (n : ℝ)) * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right certMaxStageRate_pos.le hLogGe1) (by positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hCLe hkDiv (by positivity) (by positivity)
            _ = ε_win := h2
        unfold band1Cap at hSumEq
        unfold band1BetaTotStep band1BetaTotStepGen betaTotOf at hTotLe1
        unfold band1Beta0Step band1Beta0StepGen beta0Of
        dsimp only [Λ] at hSumEq hLamLe; unfold band1CumLoadStep at hSumEq hLamLe; linarith only [hSumEq, hTotLe1, hLamLe]
      have hQSlClose : ∀ i ∈ r.template.nonRootOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r.template.region i))
        rw [zero_add] at hW
        have h0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 (band3RegionResCell (r.template.region i)) = 1 :=
          concreteQSlCell_zero_eq_one hn M_dir RB2 _
        dsimp only at hW; rw [h0, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith only [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
          have hkLeMhi : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
          have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkLeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hQslB := hNqsl n hnQsl
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := hStepLip0
            linarith only [div_le_self hL0 (by linarith only [hn1] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have hC0 : 0 ≤ C_qsl_b := hCqslb0
            have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
            exact le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 hLogPos.le (by linarith only [hC0])) hQslB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (by positivity) (by positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith only [hSmall]) (le_trans hExp hW)
      have hMM := stk_k0_zero_mean_match hn3 hM hDiv80k hMSize hm q hQD r hk0Z (by omega) hkLeN (by dsimp [m₁] at hm₁LeGap; omega)
        hElig.2.2.1 (fun i hi => stkGeo_nonempty_phase1_consistent hn hm r hElig.1 i (Finset.mem_filter.mp hi).2)
        Base_all Finset.Subset.rfl (ε_m := 10 * ε_win) (by dsimp [ε_win]; positivity)
        (by
          have hB := hNmm n hnMm
          have h1 : 40 * (q.Mfac : ℝ) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1))
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hQ0 : (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := (by positivity); have hT0 : 0 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 64 * C_lo_loss / c_step_g := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)) hcStepPos.le) (div_nonneg (mul_nonneg (by norm_num) hClo0) hcStepPos.le); linarith only [hT0, hM0, hQ0]) (by positivity)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (q.Mfac : ℝ)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1])
        (δ_b0 := ε_win) (by dsimp [ε_win]; positivity)
        (by
          have hB := hNmm n hnMm
          have h1 : 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1))
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hQ0 : (0 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := (by positivity); have hT0 : 0 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 64 * C_lo_loss / c_step_g := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)) hcStepPos.le) (div_nonneg (mul_nonneg (by norm_num) hClo0) hcStepPos.le); linarith only [hT0, hM0, hQ0]) (by positivity)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1])
        (fun i hi d _ => hB0Close i hi d) hQSlClose (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) E_diag' 0 hEdiag'0 le_rfl
        ⟨pF, wF, hValSplitEq, fun f hf i hi => by
          have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
          rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
          rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
          have hxA := hNewInAO f hf j hj
          have hxCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (by simp [midSlot]))
          have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j))) :=
            Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, hxCell⟩
          have hEqP : pF f (midSlot j) = 1 - (1 - p_c ⟨_, hcA⟩) ^ (L_lo ⟨_, hcA⟩) := by
            dsimp only [pF, pLo]; rw [dif_pos hxA, pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, hcA⟩ _ hxF hxA]; rfl
          have hBeta0 : ∀ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) = 1 := fun d => by
            rw [hk0Z]; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
          rw [hEqP]; rw [Finset.prod_eq_one (fun d _ => hBeta0 d), one_mul, hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hLoJ hUpJ
          exact ⟨hLoJ, hUpJ⟩,
          fun f hf e he => hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf⟩
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul])
      have hLinErr : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) *
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤ (1 / 64 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hB := hNmm n hnMm
        have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by
          have hSq := egloL_sq_eq_log (by omega : 1 ≤ n)
          calc egloL n ≤ Real.log (n : ℝ) := by rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
            _ ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
        have hCLe : 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g ≤ C_mm := by
          dsimp [C_mm]
          have h1 := div_le_div_of_nonneg_right (by linarith only [show 0 ≤ 32 * (p.Mstk : ℝ) + 12 by positivity, show 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity] :
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
          have hT2 : (0 : ℝ) ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) := (by positivity); linarith only [h1, div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hClo0) hcStepPos.le, hT2]
        have h1 : 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul hCLe hLLog hLPos.le (by positivity)) hB
        have hCoef : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (8 * (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * (1 / (n : ℝ) ^ δ))) * (egloL n / c_step_g) =
            ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) / (n : ℝ) ^ δ by ring,
            div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith only [h1, show 64 * ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) =
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n by ring]
        calc _ ≤ (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVToG (by dsimp [ε_win]; positivity)
          _ = ((8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 64 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
      have hSplitGoodBad : (∑ fw ∈ I_all, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_all.filter fun fw => ¬ IsStkBaseBad st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_all, Base_good, Finset.mem_filter, Finset.mem_sigma]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
          · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        refine (Finset.sum_filter_add_sum_filter_not I_all (fun fw => IsStkBaseBad st₀ P_new fw.1) _).symm.trans ?_
        rw [add_comm]
        exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl)
      have hBadLe : (∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G :=
        le_trans hPin7All (le_trans hBadSav hSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_all.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _
      have hEdiag64 : E_diag' ≤ (1 / 64 : ℝ) * G := le_trans hEdiag'Le (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hSavG0) hSavTo64)
      rw [abs_le] at hMM ⊢; constructor <;> linarith only [hMM.1, hMM.2, hLinErr, hSplitGoodBad, hBadLe, hBad0, hEdiag64, hEdiag'0, hGPos]
    have hIgoodSub : I_good ⊆ I_all := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact stkRes_late_lo_build9 (C_lo_Ep := C_lo_Ep) hn100 hn hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRB2Graz hRB2955
      q hQD rStop rk pref₀ hk0LtN (fun d b => hBetaCap k₀ hk0LtN.le d b) hInit0 hInv0 hDisj0 hInv1_0
      hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hStk1_0 hQSlLo hMomMicro hMomBdy hQSlWinK
      hRoot0 P_old P_new hPartP hDisjP hPlEq hDisjFO hLive hCardPlS1 hPNewLePl
      A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
      s1Slot s1Dir hS1Mem hS1Inj hS1Zero (fun h => absurd hk0Z h) Base_good hBgSub (fun h => absurd hk0Z h)
      (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hCe0_0_top hCsav0_top hClo1 hCloLeLoE le_rfl (hCe0LeLoE ()) hCsavLeEp_g
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
      hPtFacLo (fun e f hf => hWitSumLoAll e f (Finset.mem_filter.mp hf).1) hPtWtSum hWitSumAll hThinMax hPtSumMax hGBSum hEnvS
      ⟨hm₁LogDivN, hm₁DivEps, hEpsLe1, hSavLeEps_g, hBaseNEFac_g, hPinLowSav_g, hPinB1Sav_g, hCollSav_g,
       hPinAnySav_g, hPinColSav_g, hPinGBSav_g, hCloBody (), hEpToELo, hLossTo64, hKvCore_g⟩
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0All)
      hMeanGood0
      (fun e₀ I_sub hS hR hU => hZeroBundle.2 e₀ I_sub (Finset.Subset.trans hS hIgoodSub) hR hU)
  · -- **BRANCH 2: `k₀ > 0` (`m_l1 = 0`, `Base_k0` filtered by `¬ IsStkBaseBad`)**
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    let Base_all := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
    let Base_good := Base_k0.filter fun f => ¬ IsStkBaseBad st₀ P_new f
    have hBk0Sub : Base_k0 ⊆ Base_all := Finset.filter_subset _ _
    have hBgSub : Base_good ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st₀ P_old i (f i)) ∧ ¬ IsStkBaseBad st₀ P_new f := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfK, hNB⟩
      rcases Finset.mem_filter.mp (hBk0Sub hfK) with ⟨hG, hA⟩
      exact Finset.mem_filter.mpr ⟨hG, hA, hNB⟩
    have hPin7K0 := (stkRes_lo_pin_bundle hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hCstk1_0
      q hQD hk0LtN.le hInv0 hDisj0 hHS0 hStk1_0 hPre0 hNotHaz0 (fun c hL hEx => hQSlLo c hL k₀ hEx)
      hMomMicro hMomBdy hQSlWinK r hRoot0 P_old P_new hPartP hDisjP hLive A_win
      (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      Base_k0 hBk0Sub pLo hpLo0 (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hPtFacLo (fun e => Fin.elim0 e)
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩).2.2.2.2.2.2
    -- Exact `V_k0 = (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j` identity for `m_l1 = 0`:
    let pFac : Fin r.pathLen → ℝ := fun j =>
      if hj : j ∈ P_new then 1 - (1 - p_c ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose⟩) ^
        (L_lo ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose⟩) else 1
    let candWit0 := fun (_ : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin 0) =>
      seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (Fin.elim0 e) (Fin.elim0 e)) {Fin.elim0 e}
    let I_k0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_good := (Base_good.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    have hNewAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      have hfAll := hBk0Sub hf
      have hAct := (Finset.mem_filter.mp hfAll).2 (midSlot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj))] at hAct
      exact Finset.mem_biUnion.mpr ⟨_, (hPtApprox j hj).choose,
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hfAll).1).2.2.2.1 (midSlot j) (by simp [midSlot]))⟩⟩
    have hVk0Eq : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
        (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j := by
      have hBij : I_k0 = Base_k0.image (fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → _)) := by
        ext fw; simp only [I_k0, distinctWitTuples, Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_image]
        constructor
        · rintro ⟨⟨hf, _⟩, _⟩; exact ⟨fw.1, hf, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
        · rintro ⟨f, hf, rfl⟩
          exact ⟨⟨hf, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩,
            fun u ⟨j, hj, hjEq⟩ => hjEq ▸ hNewAO f hf j hj, fun e => Fin.elim0 e⟩
      have hSumBij : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          ∑ f ∈ Base_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0, pLo a :=
        (Finset.sum_congr hBij fun _ _ => rfl).trans
          (Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁))
            (fun f₁ _ f₂ _ h => congrArg Sigma.fst h))
      rw [hSumBij]
      have hPer : ∀ f ∈ Base_k0, (∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0, pLo a) = ∏ j ∈ P_new, pFac j := by
        intro f hf
        have hfG := (Finset.mem_filter.mp (hBk0Sub hf)).1
        have hfInj : Function.Injective f := (Finset.mem_filter.mp hfG).2.1
        have hEdEq : seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => f (midSlot j)) Fin.elim0 =
            P_new.attach.image (fun j => loPtCoord spec st₀ m₁ A_win false (f (midSlot j.1)) (hNewAO f hf j.1 j.2)) := by
          ext a; unfold seqGridLoBaseEdge
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewAO f hf j.1 j.2, ?_⟩
            rw [dif_pos (hNewAO f hf j.1 j.2)]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (loPtCoord_injective _ _ h).2)))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hAct := (Finset.mem_filter.mp (hBk0Sub hf)).2 (midSlot j.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => absurd h (Finset.notMem_empty _)⟩)
        dsimp only [IsSlotActiveAt] at hAct
        rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ j.2))] at hAct
        have hxF := Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))⟩
        dsimp only [pLo]; rw [pLo_loPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi false ⟨_, (hPtApprox j.1 j.2).choose⟩ _ hxF (hNewAO f hf j.1 j.2)]
        dsimp only [pFac]; rw [dif_pos j.2]; rfl
      exact (Finset.sum_congr rfl fun f hf => hPer f hf).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjPl : midSlot j ∈ r.template.nonRootPlacedSlots := by rw [hPlEq]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hj)
      have hLv := hElig.2.2.1 (midSlot j) hjPl
      have hEntLt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := (Finset.mem_filter.mp hj).2.2
      obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots ⟨midSlot j, hjPl⟩
        (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
      have hFrz := concreteRhoCell_frozen_of_lt_entryTick hnDen hLv (hElig.2.2.1 iStar hiStar)
        (stkGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (by simp [midSlot]))
        (by rw [← hSup]; exact hEntLt)
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hFrz.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN)
    have hS1Ge : ∀ e ∈ S1, c_old ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2 := fun e _ => by
      have hPlNE : r.template.nonRootPlacedSlots.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hE => by
          have hZ : k₀ = 0 := by dsimp [k₀]; unfold stkResK0; rw [hE, Finset.sup_empty]; rfl
          omega
      obtain ⟨iStarK0, hiStarK0, hSupK0⟩ := Finset.exists_mem_eq_sup r.template.nonRootPlacedSlots hPlNE
        (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
      have hEntEqK0 : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStarK0)) = k₀ := hSupK0.symm
      have hB := concreteBeta1Cell_ge_lo_of_pos_entryTick hn3 hM hDiv80k hMSize hSn hnDen
        (band3RegionResCell (r.template.region iStarK0)) (hElig.2.2.1 iStarK0 hiStarK0)
        (by rw [hEntEqK0]; exact hk0Pos) (band3RegionResCell (r.template.region e.1)) e.2
        (by rw [hEntEqK0]; exact hk0Lt.le) hkLeN
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hB
    have hBase0K0 : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ C_e0 * V := by
      rw [hVk0Eq]
      have hUnp := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k) hn3 hm hCstk0 q hQD
        hStk0 hQSlWinK r hElig.2.2.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        (Base_k0.filter fun _ => True) (fun f hf => by have hA := hBk0Sub (Finset.mem_filter.mp hf).1; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, fun i hi0 => (Finset.mem_filter.mp hA).2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun _ hj => absurd hj (Finset.notMem_empty _)⟩)⟩) (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hcOldPos (min_le_left _ _) hOldGe (fun i hi d hd => hS1Ge ⟨i, d⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩))
      simp only [Finset.filter_true] at hUnp
      have hProdLe : (∏ j ∈ P_new, pFac j) ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j hj => by dsimp [pFac]; rw [dif_pos hj]; exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [hpc1 ⟨_, (hPtApprox j hj).choose⟩]) (by linarith only [hpc0 ⟨_, (hPtApprox j hj).choose⟩]))) fun j hj => by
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
                mul_le_mul (by linarith only [hEpsSmall]) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
            _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
            _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
      exact le_trans (mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)) (le_trans hUnp (mul_le_mul_of_nonneg_right (le_max_right _ _) hV0))
    have hMeanGoodPos : |(∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) -
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G := by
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
          have hB := hNmm n hnMm
          have hPathLeR' : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
          have h1 : 40 * (2 * (p.Mstk : ℝ) + 1) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLogGe1))
            (le_trans (mul_le_mul_of_nonneg_right (by
              dsimp only [C_mm]
              have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _
              have hQ : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) := by positivity
              have hT : (0 : ℝ) ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 64 * C_lo_loss / c_step_g := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)) hcStepPos.le) (div_nonneg (mul_nonneg (by norm_num) hClo0) hcStepPos.le)
              linarith only [hM0, hQ, hT]) (by positivity)) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (2 * (r.pathLen : ℝ) + 1) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (2 * (r.pathLen : ℝ) + 1)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1, hPathLeR'])
        (st₀ := st₀) pFac (fun j => by
          dsimp only [pFac]; split_ifs with h
          · exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [hpc1 ⟨_, (hPtApprox j h).choose⟩]) (by linarith only [hpc0 ⟨_, (hPtApprox j h).choose⟩]))
          · exact zero_le_one)
        (fun j hjT hjEnt => by
          have hjN : j ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, fun hO => by have hLt := (Finset.mem_filter.mp hO).2.2; dsimp only [p, k₀] at hLt; omega⟩
          dsimp only [pFac]; rw [dif_pos hjN]; exact (hPtApprox j hjN).choose_spec)
        (by
          have hS := hNsig n hnSig; rw [pow_one] at hS
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          have hClip0 : 0 ≤ C_lip_s := by dsimp [C_lip_s, c_min_s]; have := certBeta1LoConst_pos; unfold certEpsDir certMassDen; positivity
          have hDLe : 2 * (D : ℝ) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
            (le_trans (mul_le_mul_of_nonneg_right (by linarith only [hClip0]) hLogPos.le) hS)
          constructor
          · calc 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ))
                ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hDLe hmDiv (by positivity) (by positivity)
              _ = ε_win := h2
              _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith only [Real.rpow_pos_of_pos hnPos (-δ)]
          · have hD1Le : 2 * ((D : ℝ) + 1) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
              (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hLogPos.le) hS)
            have hNG : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [δ]; linarith only [hγPos])
            have hInv : (n : ℝ) ^ (-δ) = 1 / (n : ℝ) ^ δ := by rw [Real.rpow_neg hnPos.le, one_div]
            calc C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ C_lip_s * (1 / (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hInv ▸ le_trans hmDiv hNG) hClip0
              _ ≤ C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) := by
                  by_cases hC0 : C_lip_s = 0; · rw [hC0]; simp
                  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hD1Le) hClip0
              _ ≤ 1 / (2 * ((D : ℝ) + 1)) := by
                  by_cases hC0 : C_lip_s = 0; · rw [hC0, zero_mul]; positivity
                  · rw [show C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) = 1 / (2 * ((D : ℝ) + 1)) by field_simp [hC0]])
        (by
          have hQslB := hNqsl n hnQsl
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := hStepLip0
            linarith only [div_le_self hL0 (by linarith only [hn1] : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have hC0 : 0 ≤ C_qsl_b := hCqslb0
            have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
            exact le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 hLogPos.le (by linarith only [hC0])) hQslB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))
              = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hmDiv (by positivity) (by positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
            _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith only [Real.rpow_pos_of_pos hnPos (-δ)])
        hLBig hCg (fun τ => hTrack0 _ (fun h0 => hElig.2.2.2 (Finset.mem_filter.mp (of_decide_eq_true h0)).2.1) (by
          rintro (hR | ⟨i, hiOp, hBadI⟩)
          · exact hRoot0 hR
          · by_cases hiOld : i ∈ r.template.nonRootOpenSlots
            · rcases hBadI with hNL | hLt
              · exact hNotRet0 (Or.inr ⟨i, hiOld, Or.inl hNL⟩)
              · exact hNotRet0 (Or.inr ⟨i, hiOld, Or.inr (lt_trans hLt hk0Lt)⟩)
            · have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hiOp).2
              have hPlT : r.template.isPlaced i = true := by
                by_contra hF; exact hiOld (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hF⟩, hi0⟩)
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
          stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k ≤ (1 / 32 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hPathLeR' : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
        have hT1 : (32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) ≤ 1 / 64 := by
          have hB := hNmm n hnMm
          have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by
            have hSq := egloL_sq_eq_log (by omega : 1 ≤ n)
            calc egloL n ≤ Real.log (n : ℝ) := by rw [← hSq, sq]; exact le_mul_of_one_le_right hLPos.le hLGe1
              _ ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLogPos.le hLogGe1
          have hCLe : 64 * (32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g ≤ C_mm := by
            dsimp [C_mm]
            have h1 := div_le_div_of_nonneg_right (by linarith only [show 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity] :
              64 * (32 * (p.Mstk : ℝ) + 12) * 10 ≤ 64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
            have hT2 : (0 : ℝ) ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) := (by positivity); linarith only [h1, div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hClo0) hcStepPos.le, hT2]
          have h1 : 64 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul (le_trans (div_le_div_of_nonneg_right (by linarith only [hPathLeR']) hcStepPos.le) hCLe) hLLog hLPos.le (by positivity)) hB
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (32 * (r.pathLen : ℝ) + 12) * (10 * (1 / (n : ℝ) ^ δ)) * (egloL n / c_step_g) =
            ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith only [h1, show 64 * ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) = 64 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n by ring]
        have hT2 : C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤ 1 / 64 := by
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
          have h1 : 64 * C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤ 1 := by
            have hS : 64 * C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g) ≤
                (64 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) * (Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
              unfold stkResFV
              calc 64 * C_par * (stkCV q n r.pathLen * egloEClock p n k₀) * (egloL n / c_step_g)
                  ≤ 64 * C_par * (((egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk)) * (n : ℝ) ^ (-(p.eta1 / 8))) * (egloL n / c_step_g) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hCVLe hClock (egloEClock_pos _ _ _).le (by positivity)) (by positivity)) (by positivity)
                _ = (64 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g) * ((egloL n) ^ 15 * egloL n) * (n : ℝ) ^ (-(p.eta1 / 8)) := by ring
                _ ≤ (64 * C_par * ((q.Bstk : ℝ) ^ p.Mstk) / c_step_g + 1) * (Real.log (n : ℝ)) ^ 8 * (n : ℝ) ^ (-(p.eta1 / 8)) := by
                    rw [hL16]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            refine le_trans hS ?_
            have hM := mul_le_mul_of_nonneg_right hFvB (Real.rpow_nonneg hnPos.le (-(p.eta1 / 8)))
            rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM; exact hM
          linarith only [h1]
        have hCpar0 : 0 ≤ C_par := hCpar0_top
        have hFv0 : 0 ≤ stkResFV q n r.pathLen k₀ := by unfold stkResFV stkCV; exact mul_nonneg (by positivity) (egloEClock_pos _ _ _).le
        calc ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * stkResFV q n r.pathLen k₀) * V
            ≤ ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * stkResFV q n r.pathLen k₀) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVToG (by dsimp [ε_win]; positivity)
          _ = ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) + C_par * stkResFV q n r.pathLen k₀ * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 32 : ℝ) * G := mul_le_mul_of_nonneg_right (by linarith only [hT1, hT2]) hGPos
      have hSplitGoodBad : (∑ fw ∈ I_k0, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) =
          (∑ fw ∈ I_good, ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) +
          (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) := by
        have hEqG : I_good = I_k0.filter fun fw => ¬ IsStkBaseBad st₀ P_new fw.1 := by
          ext fw; simp only [I_good, I_k0, Base_good, Finset.mem_filter, Finset.mem_sigma]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
          · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        refine (Finset.sum_filter_add_sum_filter_not I_k0 (fun fw => IsStkBaseBad st₀ P_new fw.1) _).symm.trans ?_
        rw [add_comm]
        exact congrArg (· + _) (Finset.sum_congr hEqG.symm fun _ _ => rfl)
      have hBadLe : (∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a) ≤ (1 / 64 : ℝ) * G :=
        le_trans hPin7K0 (le_trans hBadSav hSavG64)
      have hBad0 : 0 ≤ ∑ fw ∈ I_k0.filter (fun fw => IsStkBaseBad st₀ P_new fw.1), ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image fun j => fw.1 (midSlot j)) fw.2, pLo a :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _
      have hBk0Eq : Base_k0 = (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)) ∧
          (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) := by
        ext f; simp only [Base_k0, Base_all, walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_implies, implies_true, and_true, and_assoc]
      dsimp only at hPM; rw [← hBk0Eq] at hPM
      have hVk0Err := le_trans hPM hLinErr
      rw [← hVk0Eq] at hVk0Err
      rw [abs_le] at hVk0Err ⊢; constructor <;> linarith only [hVk0Err.1, hVk0Err.2, hSplitGoodBad, hBadLe, hBad0, hGPos]
    have hIgoodSub : I_good ⊆ I_k0 := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hSig, hA⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfG, hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hfG).1, hw⟩, hA⟩
    exact stkRes_late_lo_build9 (m_l1 := 0) (C_lo_Ep := C_lo_Ep) hn100 hn hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN hm hmRB2LeN hRB219 hRB2Graz hRB2955
      q hQD rStop rk pref₀ hk0LtN (fun d b => hBetaCap k₀ hk0LtN.le d b) hInit0 hInv0 hDisj0 hInv1_0
      hNotB1_0 hNotHaz0 hNotSubst0 hNotGraz0 hHS0 hPre0 hStk1_0 hQSlLo hMomMicro hMomBdy hQSlWinK
      hRoot0 P_old P_new hPartP hDisjP hPlEq hDisjFO hLive hCardPlS1 hPNewLePl
      A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi
      Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
      (fun h => absurd h hk0Z) (fun _ => rfl) Base_good hBgSub
      (fun _ f hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
      (le_trans (by norm_num) (le_max_left 2 _)) hBinv1 hCe0_0_top hCsav0_top hClo1 hCloLeLoE le_rfl (hCe0LeLoE ()) hCsavLeEp_g
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩
      hPtFacLo (fun e => Fin.elim0 e) hPtWtSum hWitSumAll hThinMax hPtSumMax hGBSum hEnvS
      ⟨hm₁LogDivN, hm₁DivEps, hEpsLe1, hSavLeEps_g, hBaseNEFac_g, hPinLowSav_g, hPinB1Sav_g, hCollSav_g,
       hPinAnySav_g, hPinColSav_g, hPinGBSav_g, hCloBody (), hEpToELo, hLossTo64, hKvCore_g⟩
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIgoodSub fun _ _ _ => Finset.prod_nonneg fun _ _ => hpLo0 _) hBase0K0)
      hMeanGoodPos (fun e₀ => Fin.elim0 e₀)


end NoThreeInLine.Closure
