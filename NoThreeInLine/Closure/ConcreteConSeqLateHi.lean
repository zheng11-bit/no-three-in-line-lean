import NoThreeInLine.Closure.ConcreteConSeqCore

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

noncomputable def conResLateHiProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_stk
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ N_lhi : ℕ, 100 ≤ N_lhi ∧ ∀ n ≥ N_lhi, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let ε_win : ℝ := (n : ℝ) ^ (-δ)
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        ∀ {M : ℕ} (hMLo : p.Maux ≤ M) (hMHi : M ≤ p.Mstk)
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
            0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N) k₀Fin pref₀ →
            HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ →
            PreExtBoundAt hn M_dir RB2 k₀ st₀ →
            ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀ →
            StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
            (0 < k₀ → ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
              let rPar := conResMkParent r P_old P_new τ
              conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ ≤
                conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
                conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
                C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀) →
            ¬ conResRetired r k st₀ →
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
              (∀ j ∈ P_new,
                let c := band3RegionResCell (r.template.region (midSlot j))
                ∃ (hcA : c ∈ A_win),
                  let p_j := 1 - (1 - p_c ⟨c, hcA⟩) ^ (L_lo ⟨c, hcA⟩ + L_mid ⟨c, hcA⟩)
                  let ideal := (concreteRhoCell n k c / (n : ℝ)) /
                    ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
                  (1 - 10 * ε_win) * ideal ≤ p_j ∧ p_j ≤ (1 + 10 * ε_win) * ideal) →
              (∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
                k₀ = 0 → pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ (2 * C_pt) / (n : ℝ)) →
              (k₀ = 0 → ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
                ∀ (d_i : PaperBand1DirIdx p.R0), r.template.sig i d_i = true →
                ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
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
                  pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v)) →
              ∃ (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
                (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
                (E_hi E'_hi : Fin 3 → ℝ),
                (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
                (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
                (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
                (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
                (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 36 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                (partialExpect pHi (H_hi 0) (w_hi 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                ((0 < k₀ → ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
                    let rPar := conResMkParent r P_old P_new τ
                    |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ -
                      conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀| ≤
                      conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
                      C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀) →
                  |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k) ∧
                (∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
                  0 < μ_grid.prob s →
                  k ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
                  ¬ conResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                  ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                  conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st ≤
                    hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                    hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                    hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s))

set_option maxHeartbeats 3200000 in
/-- **POLYMORPHIC LATE-WINDOW (`k₁ < k ≤ k_act`) UPPER 3-POLYNOMIAL DISCHARGE FOR `ConResIdx`
    (`conRes_late_hi_discharge`)**:
    Works uniformly across ALL `p.Maux ≤ M ≤ p.Mstk`!
    Requires ONLY one-sided parent upper tracking `hParUp` (zero circularity for `E_con^+`),
    and exports BOTH the unconditional one-sided mean bound `E[H_hi 0] - VRef ≤ (1/8) G` AND
    the conditional two-sided mean bound `|E[H_hi 0] - VRef| ≤ (1/8) G` whenever two-sided
    parent tracking is supplied (used by `E_con` at `M = p.Mstk`)! -/
theorem conRes_late_hi_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) (C_g : ℝ) (hCg : 2 ≤ C_g) :
    conResLateHiProp hM hDiv80k hMSize q hQD D₀ C_g hCg := by
  unfold conResLateHiProp
  intro p d C_con C_stk C_stk1 γ δ
  have hCg0 : 0 ≤ C_g := by linarith
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hcStepPos : 0 < c_step_g := by dsimp [c_step_g]; positivity
  obtain ⟨c_area, C_area, N_cal4, _, _, hNcal100, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := conRes_window_regime_data hM hDiv80k hMSize q hQD
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_b1_late : ℝ := 2 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + 2 * (certMaxStageRate / (0.225 * certEpsDir))
  let K_fac : ℝ := max 2 (2 / ((0.225 * certEpsDir) ^ D))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_pin_max : ℝ := max
    ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2)
    (40000 * (max 64 C_stk1) ^ p.Mstk)
  let B_pt : ℝ := max 1 (2 * C_pt)
  let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
  let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
  let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
    (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
  let C_e0_l : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_e1_l : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_l : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_late
  let C_ep_l : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    C_pin_max * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCpinMax0 : 0 ≤ C_pin_max := le_trans (by have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
  have hCrat0_l : 0 ≤ C_rat := le_trans zero_le_one (le_max_left 1 _)
  have hCg0_l : 0 ≤ C_g := by linarith
  have hCpt0_l : 0 ≤ C_pt := by dsimp only [C_pt]; unfold certEpsDir; positivity
  have hCb10_l : 0 ≤ C_b1_late := by dsimp only [C_b1_late]; unfold certEpsDir; positivity
  have hKfac0_l : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
  have hBpt0_l : 0 ≤ B_pt := le_trans zero_le_one (le_max_left 1 _)
  have hCcon0_l : 0 ≤ C_con := by dsimp only [C_con]; positivity
  have hCstk10_l : 0 ≤ C_stk1 := by dsimp only [C_stk1, C_stk]; positivity
  have hCpar0_l : 0 ≤ C_par := by dsimp only [C_par, c_min_rho, c_min_b1]; have := certBeta1LoConst_pos; unfold certEpsDir certMassDen; positivity
  have hCe0_0_l : 0 ≤ C_e0_l := le_trans (by positivity) (le_max_left _ _)
  have hCe1_0_l : 0 ≤ C_e1_l := by dsimp only [C_e1_l]; positivity
  have hCe2_0_l : 0 ≤ C_e2_l := by dsimp only [C_e2_l]; positivity
  have hCep0_l : 0 ≤ C_ep_l := by dsimp only [C_ep_l]; positivity
  obtain ⟨C_tot_l, hCtotl_def⟩ : ∃ x : ℝ, x = max 1 (max (C_e0_l + C_e1_l + C_e2_l) C_ep_l) := ⟨_, rfl⟩
  have hCtot0_top : 0 ≤ C_tot_l := hCtotl_def ▸ le_trans zero_le_one (le_max_left _ _)
  have hCepLeTot : C_ep_l ≤ C_tot_l := hCtotl_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hCe0LeTot : C_e0_l ≤ C_tot_l := hCtotl_def ▸ le_trans (by linarith only [hCe1_0_l, hCe2_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCe1LeTot : C_e1_l ≤ C_tot_l := hCtotl_def ▸ le_trans (by linarith only [hCe0_0_l, hCe2_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCe2LeTot : C_e2_l ≤ C_tot_l := hCtotl_def ▸ le_trans (by linarith only [hCe0_0_l, hCe1_0_l]) (le_trans (le_max_left _ _) (le_max_right _ _))
  clear hCtotl_def
  -- Asymptotic thresholds:
  let C_mm : ℝ := 16 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g + 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1
  have hCmmTerm1 : 0 ≤ 16 * (80 * (q.Mfac : ℝ) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) + 32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g := by positivity
  obtain ⟨N_mm, _, hNmm⟩ := exists_N_const_mul_log_pow_le_rpow (C := C_mm) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 1
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_par / c_step_g + 1) (δ := p.eta1 / 800) (by have := p.eta1_pos; positivity) 1
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1) (δ := 1 - p.eta1 / 4) (by linarith [p.eta1_lt_one_div_seven]) (4 * q.Mfac + 1)
  let C_qsl_b : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip + certMaxStageRate + 1
  obtain ⟨N_e2, _, hNe2⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1)) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 2
  let C_kv_l : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_tot_l / c_step_g + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_l) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac + 1)
  let c_min_s : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
  let C_lip_s : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min_s
  obtain ⟨N_sig, _, hNsig⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * ((D : ℝ) + 1) * C_lip_s + 1) (δ := δ) (by dsimp [δ, γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity) 1
  let N_lhi : ℕ := max (max N_cal4 N_reg) (max (max N_mm N_fv) (max (max N_e1 N_e2) (max N_kv N_sig)))
  refine ⟨N_lhi, le_trans hNcal100 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 R_bdy spec lam ε_win rStop hQSlLo M hMLo hMHi r hElig kFin hk0Lt hkLeAct hk1Lt k₀ k k₀Fin pref₀ st₀ m₁ hmLe P_old P_new hPos0 hHS0 hPre0 hCon0 hStk1_0 hParUp hNotRet0 A_win hAWin hASub hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 ρ_min D_lo D_hi μ_grid pHi _ _ hPtApprox hPtMax0 hWitApprox0 hWitUnif hEnvS
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hnL : max N_cal4 N_reg ≤ n := le_trans (le_max_left _ _) hnGe
  have hnR : max (max N_mm N_fv) (max (max N_e1 N_e2) (max N_kv N_sig)) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) hnL
  have hnReg : N_reg ≤ n := le_trans (le_max_right _ _) hnL
  have hnMm : N_mm ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR)
  have hnFv : N_fv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR)
  have hnR2 : max (max N_e1 N_e2) (max N_kv N_sig) ≤ n := le_trans (le_max_right _ _) hnR
  have hnE1 : N_e1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnR2)
  have hnE2 : N_e2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnR2)
  have hnKv : N_kv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnR2)
  have hnSig : N_sig ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnR2)
  have hn100 : 100 ≤ n := le_trans hNcal100 hnCal
  have hn3 : 3 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  rcases hCal4 n hnCal hn with ⟨hR0RB2, hRB2Pos, hRB2LeRbdy, hRbdyLeN, hmRB2LeN, _, hRB219, _,
    hMicroSqDiv, hMomMicro, hMomBdy, _, hSn, hnDen, hLBig, _, _, _, hBetaCap, _, hQslSmall, _, _, hRbdyLo, hRbdyHi, _⟩
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith [le_max_left 1 (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  rcases hReg n hnReg hn hm hMHi r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, _, hAllReg, _, hInvProdAll⟩
  change conResKAct (N := N) q r ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁, m_hi]; omega
  have hm₁LeGap : m₁ + 2 ≤ n / certMassDen := by dsimp only [m_hi, γ, p] at hm₁LeMhi; exact le_trans (Nat.add_le_add_right hm₁LeMhi 2) hmGap
  have hkLeN : k ≤ N := le_trans hkLeAct (le_trans hkActLe hk0AddN)
  have hk0LtN : k₀ < N := by omega
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hCpinLeMax : max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤ C_pin_max := by
    refine max_le_max ?_ ?_
    · have h1 : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
      have h2 : (24 : ℝ) ^ M ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) hMHi
      have hC0 : 0 ≤ C_con := by positivity
      have hM1 := mul_le_mul_of_nonneg_right h1 hC0
      have hM2 := mul_le_mul hM1 (show 600 * (24 : ℝ) ^ M + 1 ≤ 600 * (24 : ℝ) ^ p.Mstk + 1 by linarith) (by positivity) (by positivity)
      linarith
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi) (by norm_num)
  have hCpin0LeMax : max ((2 : ℝ) ^ (D * (2 * M + 1)) * 1 * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) ≤ C_pin_max := by
    refine le_trans (max_le_max ?_ le_rfl) hCpinLeMax
    have h1LeC : (1 : ℝ) ≤ C_con := by dsimp [C_con]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 330000) p.Mstk]
    have hM := mul_le_mul_of_nonneg_left h1LeC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)))
    have hM2 := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ (600 * (24 : ℝ) ^ M + 1) * 2)
    exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).1
  set S1 := r.freeOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set P_fac : ℝ := (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  set G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hVScale0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
    unfold conResVScale; exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hPfac0 : 0 ≤ P_fac := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
    (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
  have hPfacVS0 : 0 ≤ P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := mul_nonneg hPfac0 hVScale0
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    exact mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1) hPfacVS0
  have hVSFToG : P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k ≤ (egloL n / c_step_g) * G := by
    have hGVLo : c_step_g / egloL n ≤ conResGV q r k := (hAllReg k hk0Lt hkLeAct).2.2.1
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hM := mul_le_mul_of_nonneg_right hGVLo hPfacVS0
    have hM2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ egloL n / c_step_g by positivity)
    have hEq : (egloL n / c_step_g) * (c_step_g / egloL n * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)) =
        P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by field_simp [hcStepPos.ne', hLPos.ne']
    linarith
  have hQSlWinK : ∀ c : PaperRefinedCell p.R0, (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ m₁ (by dsimp [m₁]; omega) c (by
      have h1 : (m₁ : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hm₁LeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k (by omega) (by dsimp [m₁]; omega)).1
  have hInvRB2Binv : (1 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have h1LeM : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have hInvLe : 1 / (RB2 : ℝ) ≤ (m_micro : ℝ) ^ 2 / (RB2 : ℝ) := div_le_div_of_nonneg_right h1LeM (Nat.cast_nonneg RB2)
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc (1 / (RB2 : ℝ)) * B_inv
        ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right (le_trans hInvLe hMicroSqDiv) (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by dsimp [B_inv]; ring
      _ = _ := by rw [hExp]
  have hKvLate : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' →
      E ≤ C_tot_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) →
      E' ≤ C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 36 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hEpLe : C_ep_l ≤ C_tot_l := hCepLeTot
    have hCtot0 : 0 ≤ C_tot_l := hCtot0_top
    have hL2 : (egloL n) ^ (7 * q.Mfac + 2) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by
      calc (egloL n) ^ (7 * q.Mfac + 2) ≤ (egloL n) ^ (2 * (8 * q.Mfac + 2)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac + 2) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [egloL_sq_eq_log (by omega)]
    have hE_G : E ≤ (C_tot_l / c_step_g) * egloL n * G := by
      have := le_trans hEB (mul_le_mul_of_nonneg_left hVSFToG hCtot0); exact this.trans_eq (by ring)
    have hE'_G : E' ≤ (C_tot_l / c_step_g) * (egloL n) ^ (7 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by
      have h1 := le_trans hE'B (mul_le_mul_of_nonneg_left hVSFToG (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)))
      have h2 := mul_le_mul_of_nonneg_right hEpLe (show 0 ≤ (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G) by positivity)
      have hPow : (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
      calc E' ≤ C_tot_l * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * ((egloL n / c_step_g) * G)) := (h1.trans_eq (by ring)).trans h2
        _ = (C_tot_l / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by ring
        _ = _ := by rw [hPow]
    have hProd : E * E' ≤ ((C_tot_l / c_step_g) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(p.eta1 / 24))) ^ 2 = (n : ℝ) ^ (-(p.eta1 / 12)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p.eta1 / 24))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac + 2) := by rw [← pow_mul]; congr 1; ring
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
            dsimp only [C_kv_l]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 hKvB) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 36 : ℝ) * G := by rw [mul_assoc ((1 / 36 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hEpToTot : C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_tot_l := by
    have hEpLe : C_ep_l ≤ C_tot_l := hCepLeTot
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
      have h12 : (1 : ℝ) ≤ 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) := by have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
      exact one_le_mul_of_one_le_of_one_le h12 h3
    have hR1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac + 1) ≤ (n : ℝ) ^ (p.eta1 / 24) := le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = C_ep_l * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ C_ep_l * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hR1) (by positivity)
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
  have hNotRetInfo := conRes_bdyLive_of_not_retired r k st₀ hNotRet0
  have hBdyLive0 : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2 := by
    cases r <;> exact hNotRetInfo.2
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hT, Fin.ext (by dsimp [midSlot]; omega)⟩
      · cases hT
    · rintro ⟨j, hjT, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT
  have hNewEqK0 : ∀ j ∈ P_new, paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ := fun j hj => by
    have hjT := (Finset.mem_filter.mp hj).2.1
    have hjMem : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
    have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
      Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hjMem
    have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀ := fun hLt =>
      (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    omega
  have hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNotO => by
    have hNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r.template.isPlaced i = true
    · have hiMem : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
      have hL := hElig.2.2 i hiMem
      have hEnt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) = k₀ := by
        have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) ≤ k₀ :=
          Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i'))) hiMem
        have hNotLt : ¬ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) < k₀ := fun hLt => by
          unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
          · exact hNotO ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, by
              have hEq : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
              rwa [hEq]⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · cases hPl
        omega
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (band3RegionResCell (r.template.region i)) hL
      have hEntI : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)) = k₀ := by omega
      exact ⟨hL, hEntI ▸ le_trans (Nat.le_add_right _ _) hGapI⟩
    · have hiOp : i ∈ r.freeOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
      have hL := hNotRetInfo.1 i hiOp
      exact ⟨hL.1, le_trans hk0Lt.le hL.2⟩
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMHi r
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
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
    have hIdealLe : (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ (1 + 10 * ε_win) * _ := hUpJ
      _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
          mul_le_mul (by linarith) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
      _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Split on `k₀ = 0` vs `k₀ > 0`:
  by_cases hk0Z : k₀ = 0
  · as_aux_lemma => -- **CASE 1: `k₀ = 0`** (`st₀ = initFullState`, `Base = conResGeo r`, `m_l1 = S1.card`, `I_prom = ∅`)!
    have hSt0Eq : st₀ = initFullState n (PaperBand1LineIdx n p.R0) := hInit0 hk0Z
    have hPoldEmp : P_old = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by have := (Finset.mem_filter.mp hj).2.2; omega
    have hPnewEq : P_new = Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true := by
      rw [← hPartP, hPoldEmp, Finset.empty_union]
    let m_l1 : ℕ := S1.card
    let eS1 : Fin m_l1 ≃ {x // x ∈ S1} := S1.equivFin.symm
    let s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1) := fun e => (eS1 e).1.1
    let s1Dir : Fin m_l1 → PaperBand1DirIdx p.R0 := fun e => (eS1 e).1.2
    have hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true := fun e =>
      ⟨(Finset.mem_sigma.mp (eS1 e).2).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp (eS1 e).2).2).2⟩
    have hS1Inj : Function.Injective (fun e : Fin m_l1 => (s1Slot e, s1Dir e)) := fun a b h =>
      eS1.injective (Subtype.ext (Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)))
    let Base := conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) := fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 := fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) := fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r.template.placedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]; exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw => pairAct (fw.1, fw.2)
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct (fw.1, fw.2)
    let edgeFW := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases conSeq_compile_seqGrid_upper_polys_ex (PromIdx := Unit) spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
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
      exact le_trans hW (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 ⟨s1Slot e, s1Dir e⟩ (eS1 e).2).le)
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
        (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)) ∧
        (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
          ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
            C_pin_max * (1 / (RB2 : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)) := by
      intro st' hEqSt; subst hEqSt; intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A'
      have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hHS0; change HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hStk1_0; change StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
        have h := hPre0; change PreExtBoundAt hn M_dir RB2 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
      have hD := con_diag_partialExpect_le (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) q hQD
        (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy
        (fun c => by have := hQSlWinK c; rwa [hk0Z] at this)
        hHS0' hStk1_0' hPre0' hMLo hMHi r
        (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (hPoldEmp ▸ Finset.notMem_empty j)); rwa [hk0Z] at this)
        A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
        (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_trans (by norm_num) (le_max_left 2 _)) (le_max_left 1 _)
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
        ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
        exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
      have hEdEq' : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁), (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) →
          (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) →
          seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2 =
          if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
            ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
              (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
            ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
              (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
          else ∅ := fun fw _ _ => by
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
            (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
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
        rw [hEqSum]
        have hStep := hD.2 hANE
        have hMono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpin0LeMax
          (show 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) by positivity))
          (show 0 ≤ (1 / (RB2 : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) by positivity)
        exact le_trans hStep ((le_of_eq (by ring)).trans (hMono.trans_eq (by ring)))
    have hE1B0 : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
      rw [hCompPE1 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
      have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
        (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
        hWitSumK ∅).1 rfl
      simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
    have hE1SmallG : C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) ≤ (1 / 16 : ℝ) * G := by
      have hB := hNe1 n hnE1
      have hL8 : (egloL n) ^ (7 * q.Mfac) * egloL n ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by
        calc (egloL n) ^ (7 * q.Mfac) * egloL n = (egloL n) ^ (7 * q.Mfac + 1) := (pow_succ _ _).symm
          _ ≤ (egloL n) ^ (2 * (4 * q.Mfac + 1)) := pow_le_pow_right₀ hLGe1 (by omega)
          _ = ((egloL n) ^ 2) ^ (4 * q.Mfac + 1) := by rw [pow_mul]
          _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) := by rw [egloL_sq_eq_log (by omega)]
      have hNsp : (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := by rw [← Real.rpow_add hnPos]; simp
      have hCoef : 16 * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) ≤ 1 := by
        have hNum : 16 * C_e1_l * B_inv * egloL n / c_step_g ≤ (n : ℝ) := by
          calc 16 * C_e1_l * B_inv * egloL n / c_step_g
              = (16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g) * ((egloL n) ^ (7 * q.Mfac) * egloL n) * (n : ℝ) ^ (p.eta1 / 4) := by dsimp [B_inv]; ring
            _ ≤ (16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g + 1) * (Real.log (n : ℝ)) ^ (4 * q.Mfac + 1) * (n : ℝ) ^ (p.eta1 / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hL8 (by positivity) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnPos.le _)
            _ = (n : ℝ) := hNsp.symm
        have hEq : 16 * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g) = (16 * C_e1_l * B_inv * egloL n / c_step_g) / (n : ℝ) := by ring
        rw [hEq, div_le_one hnPos]; exact hNum
      calc C_e1_l * (1 / (n : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
          ≤ C_e1_l * (1 / (n : ℝ)) * B_inv * ((egloL n / c_step_g) * G) := mul_le_mul_of_nonneg_left hVSFToG (by positivity)
        _ = (1 / 16 : ℝ) * (16 * C_e1_l * (1 / (n : ℝ)) * B_inv * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 16 : ℝ) * 1 * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef (by norm_num)) hGPos
        _ = (1 / 16 : ℝ) * G := by ring
    -- Mean-matching at `k₀ = 0` via `con_k0_zero_mean_match`!
    have hNewInAO : ∀ f ∈ Base, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      rcases hPtApprox j hj with ⟨hcA, _, _⟩
      have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j))
      exact Finset.mem_biUnion.mpr ⟨_, hcA, Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, hCell⟩⟩
    let pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ := fun f i =>
      if h : f i ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl (f i)) h) else 0
    let wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) → ℝ := fun f e =>
      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e.2 (f e.1)) {f e.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)
    set E_diag' : ℝ := ∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)),
      (∏ j ∈ P_new, pF f (midSlot j)) * ∏ e : Fin m_l1,
        if hw : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) hw) else 0
    have hEdiag'0 : 0 ≤ E_diag' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [pF]; split_ifs; exact hpHi0 _; exact le_rfl)
        (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
    have hEdiag'Le : E_diag' ≤ partialExpect pHi (H_hi 1) (w_hi 1) ∅ := by
      rw [hCompPE1 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
      have hSigmaEq : I_diag = Base.sigma fun f => (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)) := by
        ext fw; simp only [I_diag, Finset.mem_filter, Finset.mem_sigma, pairAct, placedNewPts, Finset.mem_image]
        constructor
        · rintro ⟨⟨hfB, hwPi, hNI⟩, _, hWA⟩; exact ⟨hfB, hwPi, hNI, hWA⟩
        · rintro ⟨hfB, hwPi, hNI, hWA⟩; exact ⟨⟨hfB, hwPi, hNI⟩, fun _ ⟨j, hj, hEq⟩ => hEq ▸ hNewInAO fw.1 hfB j hj, hWA⟩
      rw [hSigmaEq, Finset.sum_sigma]
      refine Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w hw => ?_
      have hWA := (Finset.mem_filter.mp hw).2.2
      have hPlSub : (P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)) ⊆ edgeFW ⟨f, w⟩ := by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hNewInAO f hf j.1 j.2⟩, by rw [dif_pos (hNewInAO f hf j.1 j.2)]; rfl⟩)
      have hWSub : ((Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) ⊆ edgeFW ⟨f, w⟩ := by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨e, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWA e⟩, by rw [dif_pos (hWA e)]⟩)
      have hDisjPW : Disjoint (P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2))
          ((Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
          have hW := hiWitCoord_injective _ _ hEq
          have hwMem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 e
          rcases Finset.mem_union.mp hwMem with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
            have hxEq' := Sum.inl.inj (hxEq.trans hW); subst hxEq'
            have hxL := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
            have hNe := conGeo_band1Line_ne_of_ne hn hm r hf (show midSlot j.1 ≠ s1Slot e from fun hE => by
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
              rw [← hE, Band3PathTemplateRes.isPlaced_midSlot] at hF
              have : j.1 ∈ P_old ∪ P_new := Finset.mem_union_right _ j.2; rw [hPartP] at this
              rw [(Finset.mem_filter.mp this).2] at hF; cases hF)
              (fun ⟨h1, _⟩ => hMidNP j.1 h1) (s1Dir e)
            exact hNe hxL
          · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC.trans hW
      have hProdP : (∏ j ∈ P_new, pF f (midSlot j)) =
          ∏ a ∈ P_new.attach.image (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)), pHi a := by
        have hfInj := (Finset.mem_filter.mp hf).2.1
        rw [Finset.prod_image (g := fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)) (fun a _ b _ h => Subtype.ext (hMidInj (hfInj (Sum.inl.inj (hiWitCoord_injective _ _ h)))))]
        rw [← Finset.prod_attach P_new]
        exact Finset.prod_congr rfl fun j _ => by dsimp only [pF]; rw [dif_pos (hNewInAO f hf j.1 j.2)]
      have hProdW : (∏ e : Fin m_l1, if hw' : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) hw') else 0) ≤
          ∏ a ∈ (Finset.univ : Finset (Fin m_l1)).image (fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)), pHi a := by
        have hpLe1 : ∀ a, pHi a ≤ 1 := fun a => (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 _).2
        let S_img := (Finset.univ : Finset (Fin m_l1)).image (fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e))
        let pick : {a // a ∈ S_img} → Fin m_l1 := fun a => (Finset.mem_image.mp a.2).choose
        have hPickInj : Function.Injective pick := fun a b hEq => Subtype.ext (by
          have ha := (Finset.mem_image.mp a.2).choose_spec.2
          have hb := (Finset.mem_image.mp b.2).choose_spec.2
          rw [← ha, ← hb]; exact coordOf_congr (hiWitCoord spec st₀ m₁ A_win) _ _ (congrArg w hEq))
        calc _ = ∏ e : Fin m_l1, pHi (hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) := Finset.prod_congr rfl fun e _ => dif_pos (hWA e)
          _ ≤ ∏ e ∈ Finset.univ.image pick, pHi (hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) := by
              have hS : Finset.univ = Finset.univ.image pick ∪ (Finset.univ \ Finset.univ.image pick) := (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
              rw [hS, Finset.prod_union Finset.disjoint_sdiff]
              exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => hpHi0 _) (Finset.prod_le_one₀ (fun _ _ => hpHi0 _) (fun _ _ => hpLe1 _))
          _ = ∏ a ∈ S_img, pHi a := by
              rw [Finset.prod_image (fun a _ b _ h => hPickInj h), ← Finset.prod_coe_sort S_img pHi]
              exact Finset.prod_congr rfl fun a _ => congrArg pHi (Finset.mem_image.mp a.2).choose_spec.2
      have hUeq : edgeFW ⟨f, w⟩ = (P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)) ∪
          ((Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) := by
        refine Finset.Subset.antisymm ?_ (Finset.union_subset hPlSub hWSub)
        intro a ha; unfold edgeFW seqGridHiEdge at ha
        rcases Finset.mem_union.mp ha with h1 | h2
        · refine Finset.mem_union_left _ ?_; rcases Finset.mem_image.mp h1 with ⟨u, huF, rfl⟩
          rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
          have huA := (Finset.mem_filter.mp huF).2
          refine Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
          rw [dif_pos huA]; simp_rw [← hjEq]; rfl
        · refine Finset.mem_union_right _ ?_; rcases Finset.mem_image.mp h2 with ⟨e, heF, rfl⟩
          rw [dif_pos (Finset.mem_filter.mp heF).2]; exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      rw [hUeq, Finset.prod_union hDisjPW, hProdP]
      exact mul_le_mul_of_nonneg_left hProdW (Finset.prod_nonneg fun _ _ => hpHi0 _)
    have hValSplitEq : partialExpect pHi (H_hi 0) (w_hi 0) ∅ + E_diag' =
        ∑ f ∈ Base, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) := by
      rw [hCompPE0 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
      have hSigDist : I_dist = Base.sigma fun f => (Fintype.piFinset (candWit f)).filter (fun w => Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)) := by
        ext fw; simp only [I_dist, distinctWitTuples, Finset.mem_filter, Finset.mem_sigma, pairAct, placedNewPts, Finset.mem_image]
        constructor
        · rintro ⟨⟨hfB, hwPi, hInj⟩, _, hWA⟩; exact ⟨hfB, hwPi, hInj, hWA⟩
        · rintro ⟨hfB, hwPi, hInj, hWA⟩; exact ⟨⟨hfB, hwPi, hInj⟩, fun _ ⟨j, hj, hEq⟩ => hEq ▸ hNewInAO fw.1 hfB j hj, hWA⟩
      rw [hSigDist, Finset.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hDistProd : ∀ w ∈ (Fintype.piFinset (candWit f)).filter (fun w => Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)),
          (∏ i ∈ edgeFW ⟨f, w⟩, pHi i) =
          (∏ j ∈ P_new, pF f (midSlot j)) * ∏ e : Fin m_l1,
            if hw : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) hw) else 0 := fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨hInjW, hWA⟩
        have hfInj := (Finset.mem_filter.mp hf).2.1
        have hDisjPW : Disjoint (P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2))
            ((Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) :=
          Finset.disjoint_left.mpr fun a h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
            have hW := hiWitCoord_injective _ _ hEq
            have hwMem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 e
            rcases Finset.mem_union.mp hwMem with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
              have hxEq' := Sum.inl.inj (hxEq.trans hW); subst hxEq'
              exact conGeo_band1Line_ne_of_ne hn hm r hf (show midSlot j.1 ≠ s1Slot e from fun hE => by
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
                rw [← hE, Band3PathTemplateRes.isPlaced_midSlot] at hF
                have : j.1 ∈ P_old ∪ P_new := Finset.mem_union_right _ j.2; rw [hPartP] at this
                rw [(Finset.mem_filter.mp this).2] at hF; cases hF)
                (fun ⟨h1, _⟩ => hMidNP j.1 h1) (s1Dir e) (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC.trans hW
        have hUeq : edgeFW ⟨f, w⟩ = (P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)) ∪
            ((Finset.univ : Finset (Fin m_l1)).image fun e => hiWitCoord spec st₀ m₁ A_win (w e) (hWA e)) := by
          ext a; unfold edgeFW seqGridHiEdge; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; refine ⟨⟨f (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hNewInAO f hf j.1 j.2, ?_⟩
              rw [dif_pos (hNewInAO f hf j.1 j.2)]; rfl
            · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
        rw [hUeq, Finset.prod_union hDisjPW]
        rw [Finset.prod_image (g := fun (j : {j : Fin r.pathLen // j ∈ P_new}) => hiWitCoord spec st₀ m₁ A_win (Sum.inl (f (midSlot (m := r.pathLen) j.1))) (hNewInAO f hf j.1 j.2)) (fun a _ b _ h => Subtype.ext (hMidInj (hfInj (Sum.inl.inj (hiWitCoord_injective _ _ h)))))]
        rw [Finset.prod_image (fun a _ b _ h => hInjW (hiWitCoord_injective _ _ h)), ← Finset.prod_attach P_new]
        congr 1
        · exact Finset.prod_congr rfl fun j _ => by dsimp only [pF]; rw [dif_pos (hNewInAO f hf j.1 j.2)]
        · exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      rw [Finset.sum_congr rfl hDistProd]
      have hPartW : (Fintype.piFinset (candWit f)).filter (fun w => ∀ e, seqGridWitActive spec st₀ A_win (w e)) =
          ((Fintype.piFinset (candWit f)).filter fun w => Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)) ∪
          ((Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => (Classical.em (Function.Injective w)).imp (fun h => ⟨h1, h, h2⟩) (fun h => ⟨h1, h, h2⟩),
               fun h => h.elim (fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩) (fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩)⟩
      have hDisjDI : Disjoint
          ((Fintype.piFinset (candWit f)).filter fun w => Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e))
          ((Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w ∧ ∀ e, seqGridWitActive spec st₀ A_win (w e)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      rw [← Finset.sum_union hDisjDI, ← hPartW, ← Finset.mul_sum]
      have hActEq : (Fintype.piFinset (candWit f)).filter (fun w => ∀ e, seqGridWitActive spec st₀ A_win (w e)) =
          Fintype.piFinset (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win)) := by
        ext w; simp only [Finset.mem_filter, Fintype.mem_piFinset]; exact ⟨fun ⟨h1, h2⟩ e => ⟨h1 e, h2 e⟩, fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩⟩
      rw [hActEq]
      have hProdF : (∏ j ∈ P_new, pF f (midSlot j)) = ∏ i ∈ r.template.placedSlots, pF f i := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.prod_image (fun a _ b _ h => hMidInj h)]
      rw [hProdF]; congr 1
      rw [(Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
        (fun _ w => if hw : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w hw) else 0)).symm]
      have hS1Eq : (∏ e : Fin m_l1, ∑ w ∈ (candWit f e).filter (seqGridWitActive spec st₀ A_win),
            if hw : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w hw) else 0) =
          ∏ e : Fin m_l1, wF f (eS1 e).1 := by
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp only [wF]; rw [← Finset.sum_attach ((candWit f e).filter (seqGridWitActive spec st₀ A_win))]
        exact Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
      rw [hS1Eq]; exact (Equiv.prod_comp eS1 (fun x : {x // x ∈ S1} => wF f x.1)).trans (Finset.prod_coe_sort S1 (wF f))
    have hMeanMatchTwo : |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * G := by
      have hkDiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
        have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - γ) := by
          have : k ≤ m_hi := by dsimp [m₁] at hm₁LeMhi; omega
          exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
        rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
      have hB0Close : ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = false →
          1 - ε_win ≤ band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) := fun i _ d_i _ => by
        have hLam := band1CumLoadStep_le_steps_mul_rate hn3 M_dir k hkLeN d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
        have hExp : 1 - band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) ≤
            band1Beta0Step M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i) := by
          set Λ := band1CumLoadStep M_dir n k d_i.1 ((band3RegionResCell (r.template.region i)).band1Band d_i)
          have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
          by_cases hLt2 : Λ < 2
          · have hCap := band1Cap_band1ParamOfLoad hΛ0 hLt2
            have hTot := betaTotOf_band1ParamOfLoad_le_one Λ
            have hDiff : beta0Of (band1ParamOfLoad Λ) = band1Cap (band1ParamOfLoad Λ) - betaTotOf (band1ParamOfLoad Λ) := by
              unfold beta0Of band1Cap betaTotOf; ring
            unfold band1Beta0Step band1Beta0StepGen
            dsimp only [Λ] at hCap hTot hDiff ⊢; unfold band1CumLoadStep at hCap hTot hDiff ⊢; linarith [hCap, hTot, hDiff]
          · unfold band1Beta0Step band1Beta0StepGen beta0Of
            have hE : 0 ≤ Real.exp (-band1ParamOfLoad Λ) := (Real.exp_pos _).le
            dsimp only [Λ] at hLt2 hE; unfold band1CumLoadStep at hE; linarith
        have hRateE : certMaxStageRate * ((k : ℝ) / (n : ℝ)) ≤ ε_win := by
          have hB := hNe2 n hnE2
          have hCLe : certMaxStageRate ≤ (n : ℝ) ^ δ := by
            have h1 : certMaxStageRate ≤ max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1) :=
              le_trans (by dsimp [C_qsl_b]; have h20 : 0 ≤ 20 * p.C0 * p.uMax * p.eta1 := (by have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity); have hD0 : 0 ≤ certAlphaDiscDerivMax := (by unfold certAlphaDiscDerivMax; positivity); have hL0 : 0 ≤ certAlphaDiscStepLip := (by unfold certAlphaDiscStepLip; positivity); linarith) (le_max_right _ _)
            exact le_trans (le_mul_of_one_le_right certMaxStageRate_pos.le (one_le_pow₀ hLogGe1)) (le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) hB)
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          exact le_trans (mul_le_mul hCLe hkDiv (by positivity) (by positivity)) h2.le
        linarith
      have hQSlClose : ∀ i ∈ r.freeOpenSlots, 1 - ε_win ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := fun i _ => by
        have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 k (by simpa using hkLeN) (band3RegionResCell (r.template.region i))
        rw [zero_add] at hW
        have hQ0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 (band3RegionResCell (r.template.region i)) = 1 :=
          concreteQSlCell_zero_eq_one hn M_dir RB2 _
        dsimp only at hW; rw [hQ0, mul_one] at hW
        have hExp : 1 - (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤
            Real.exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) := by
          linarith [Real.add_one_le_exp (-((k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ)))))]
        have hSmall : (k : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_win := by
          have hB := hNe2 n hnE2
          have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
            dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
            linarith [div_le_self hL0 (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
          have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have h1 : C_qsl_b ≤ max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1) := le_trans (by linarith) (le_max_right _ _)
            exact le_trans (mul_le_mul h1 (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (le_trans (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCe2_0_l) hcStepPos.le]) (le_max_left _ _))) hB
          have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
          calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hkDiv (by positivity) (by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity)
            _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
            _ = ε_win := h2
        exact le_trans (by linarith) (le_trans hExp hW)
      have hMM := con_k0_zero_mean_match hn3 hM hDiv80k hMSize hm hMHi q hQD r Base Finset.Subset.rfl
        (ε_m := 10 * ε_win) (by dsimp [ε_win]; positivity)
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
            (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hQD0 : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) := (by positivity); have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _; linarith only [hCmmTerm1, hM0, hQD0, hMstk0]) hLogPos.le) hB)
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith)
        hB0Close hQSlClose (partialExpect pHi (H_hi 0) (w_hi 0) ∅) E_diag' 0 hEdiag'0 le_rfl
        ⟨pF, wF, hValSplitEq, fun f hf i hi => by
          have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
          rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
          rcases hPtApprox j hj with ⟨hcA, hLoJ, hUpJ⟩
          have hxA := hNewInAO f hf j hj
          have hxCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j))
          have hxF : f (midSlot j) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j))) :=
            Finset.mem_inter.mpr ⟨by rw [hSt0Eq]; exact Finset.mem_univ _, hxCell⟩
          have hEqP : pF f (midSlot j) = 1 - (1 - p_c ⟨_, hcA⟩) ^ (L_lo ⟨_, hcA⟩ + L_mid ⟨_, hcA⟩) := by
            dsimp only [pF, pHi]; rw [dif_pos hxA]; exact pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, hcA⟩ _ hxF hxA
          have hBeta0 : ∀ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) = 1 := fun d => by
            rw [hk0Z]; exact band1BetaTotStepGen_zero _ _ _ _ _ _ _
          rw [hEqP]; rw [Finset.prod_eq_one (fun d _ => hBeta0 d), one_mul, hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hLoJ hUpJ
          exact ⟨hLoJ, hUpJ⟩,
          fun f hf e he => hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf⟩
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul])
      have hLinErr : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) *
          conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 16 : ℝ) * G := by
        rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
        have hB := hNmm n hnMm; rw [pow_one] at hB
        have hCoef : (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g) ≤ 1 / 16 := by
          have hLLog : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
          have hCLe : 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g ≤ C_mm := by
            dsimp [C_mm]
            have hM := div_le_div_of_nonneg_right (by linarith [show 0 ≤ (32 * (p.Mstk : ℝ) + 12) by positivity, show 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity] :
              16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) ≤
              16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
            linarith [show 0 ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1 by positivity]
          have h1 : 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
            le_trans (mul_le_mul hCLe hLLog hLPos.le (by dsimp [C_mm]; positivity)) hB
          have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
          rw [hEq, show (8 * (q.Mfac : ℝ) * (10 * (1 / (n : ℝ) ^ δ)) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * (1 / (n : ℝ) ^ δ))) * (egloL n / c_step_g) =
            ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) / (n : ℝ) ^ δ by ring,
            div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
          linarith [show 16 * ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) =
            16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n by ring,
            show 64 * ((80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n) =
            64 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ)) / c_step_g * egloL n by ring]
        calc _ ≤ (8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * ((egloL n / c_step_g) * G) :=
              mul_le_mul_of_nonneg_left hVSFToG (by dsimp [ε_win]; positivity)
          _ = ((8 * (q.Mfac : ℝ) * (10 * ε_win) + 4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * ε_win)) * (egloL n / c_step_g)) * G := by ring
          _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hCoef hGPos
      linarith [hMM, hEdiag'Le, hE1B0, hE1SmallG]
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
      have hKfac1 : (1 : ℝ) ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
      have hSumB : (∑ f ∈ Base, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ≤
          (Base.card : ℝ) * ((∏ i ∈ r.template.placedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun f hf => mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => by dsimp [pF]; split_ifs; exact hpHi0 _; exact le_rfl) fun i hi => by
            have hiImg : i ∈ P_new.image (midSlot (m := r.pathLen)) := by rwa [hPlEq, hPoldEmp, Finset.empty_union] at hi
            rcases Finset.mem_image.mp hiImg with ⟨j, hj, rfl⟩
            have hxA := hNewInAO f hf j hj
            dsimp only [pF]; rw [dif_pos hxA]
            have hPF := hPtFac j hj (f (midSlot j)) hxA (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf).2.2.2.1 (midSlot j) (hMidNP j)))
            rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF)
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hpHi0 _) fun e he => by
            have hW := (hWitApprox0 hk0Z e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2 f hf).2
            exact le_trans hW (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left 2 _)) ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpHi0 _)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hQ1Lo : (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
        have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
        calc (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (1 / 2 : ℝ) ^ r.freeOpenSlots.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hOpLe
          _ = ∏ _i ∈ r.freeOpenSlots, (1 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have hW := hQSlWinK (band3RegionResCell (r.template.region i))
              rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW; exact hW
      have hBaseLeVS : (Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) ≤
          (2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k := by
        have h2Inv : (2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) = 1 := by rw [← mul_pow]; norm_num
        unfold conResVScale
        calc (Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))
            = ((Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * (1 / 2 : ℝ) ^ (2 * p.Mstk + 1)) := by rw [h2Inv, mul_one]
          _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ((((Base.card : ℝ) + conResGeoFloor r) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
              have hProdInv0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
              have hM := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : (Base.card : ℝ) ≤ (Base.card : ℝ) + conResGeoFloor r)
                hProdInv0) hQ1Lo (by positivity) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hProdInv0)
              have hM2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1))
              exact (le_of_eq (by ring)).trans (hM2.trans_eq (by ring))
      have hKPow : K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card ≤ K_fac ^ q.Mfac := by rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 hCardPlS1
      have hFac : (∏ i ∈ r.template.placedSlots, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
            (∏ e ∈ S1, K_fac * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) =
          (K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_fac := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        have hDiv : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * ∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        rw [hDiv]; dsimp only [P_fac]; ring
      have hMain : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (Base.card : ℝ) * ((K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) *
          (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * P_fac) := by rw [← hFac]; linarith [hValSplitEq, hSumB, hEdiag'0]
      calc partialExpect pHi (H_hi 0) (w_hi 0) ∅
          ≤ (K_fac ^ r.template.placedSlots.card * K_fac ^ S1.card) * ((Base.card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) * P_fac := hMain.trans_eq (by ring)
        _ ≤ (K_fac ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) * P_fac :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKPow hBaseLeVS (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)) hPfac0
        _ = ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by ring
        _ ≤ C_e0_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := mul_le_mul_of_nonneg_right (le_max_left _ _) hPfacVS0
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hB := con_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
          hInv0 hDisj0 hHS0 hStk1_0 hPre0 hCon0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK hMLo hMHi
          r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win (hiWitCoord spec st₀ m₁ A_win)
          (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by
            dsimp only [IsSlotActiveAt]; rw [if_neg (by rintro ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j))]; change f i ∈ st₀.openSet; rw [hSt0Eq]; exact Finset.mem_univ _⟩)
          pHi hpHi0 (le_trans (by norm_num) (le_max_left 2 _)) hPtFac hWitSumK hBinv1
          ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A hANE
        have hIeq : I_dist = (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist, Finset.mem_filter, pairAct, placedNewPts, Finset.mem_image]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj => h2 (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, h3⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨h1, by rintro u ⟨j, hj, rfl⟩; exact h2 j hj, h3⟩⟩
        have hEdEq : ∀ fw ∈ I_dist, edgeFW fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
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
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          rw [← hIeq]; exact and_congr_right fun h1 => by rw [hEdEq fw h1]
        rw [hSumEq]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        refine le_trans hB ?_
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard q.Mfac
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have hKfac0' : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0' _)
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) hCpinLeMax hMaxL0 (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l) hPfacVS0
        dsimp only [C_ep_l]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    have hE1NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := fun A hANE => by
      rw [hCompPE1 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hRes := (hDiagGen st₀ hSt0Eq pHi hpHi0 (fun x hxA => le_trans (hPtMax0 x hxA hk0Z) (div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le))
          (fun j hj x hxA hxC => by have := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC; rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at this)
          hWitSumK A).2 hANE
        simp only [one_mul]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        have hStep1 : ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * C_pin_max ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard q.Mfac
          have h3 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hCb1
          have hQ2K0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hQ2K0) hCpinMax0
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hQ2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l1 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l1) hPfacVS0
        have hRes' : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
              C_pin_max * (1 / (RB2 : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
          simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes
        dsimp only [C_ep_l]; exact hRes'.trans ((le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    let eHiVal : ℝ := C_tot_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
    let e'HiVal : ℝ := C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
    have heHi0 : 0 ≤ eHiVal := mul_nonneg hCtot0_top hPfacVS0
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
    have he'HiLe : e'HiVal ≤ eHiVal := mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
    let E_hi : Fin 3 → ℝ := ![eHiVal, eHiVal, 0]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, e'HiVal, 0]
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    have hE'0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact he'Hi0; exact le_rfl
    have hE'Le : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact he'HiLe; exact le_rfl
    have hCe0Le : C_e0_l ≤ C_tot_l := hCe0LeTot
    have hCe1Le : C_e1_l ≤ C_tot_l := hCe1LeTot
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
                have hM := le_mul_of_one_le_left (by positivity : 0 ≤ (2 * C_rat) ^ q.Mfac) hCe1
                linarith [show (16 * C_e1_l / c_step_g) * (2 * C_rat) ^ q.Mfac = 16 * C_e1_l * (2 * C_rat) ^ q.Mfac / c_step_g by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul hC hL7 (by positivity) (by positivity)) (Real.rpow_nonneg hnPos.le _)
          _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hE1B (Real.rpow_nonneg hnPos.le _)
          _ = (n : ℝ) := hNsp.symm
      rw [one_div, inv_mul_le_one₀ hnPos]; exact hBLN
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'0, hE'Le, ?_, ?_, ?_, (abs_le.mp hMeanMatchTwo).2, (fun _ => hMeanMatchTwo), ?_, ?_⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ _; exact le_trans hE0Empty (mul_le_mul_of_nonneg_right hCe0Le hPfacVS0)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ _
        calc partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_e1_l * ((1 / (n : ℝ)) * B_inv) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := hE1B0.trans_eq (by ring)
          _ ≤ C_e1_l * 1 * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBinvLeN (by positivity)) hPfacVS0
          _ ≤ C_tot_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCe1Le hPfacVS0
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ _; exact hE0NE A hANE
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ _; exact hE1NE A hANE
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; fin_cases j
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · rw [hEHi2Z ∅, add_zero]; exact le_trans hE1B0 (le_trans hE1SmallG (by linarith))
    · intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hUS := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun _ _ u _ => by rw [hSt0Eq]; exact Finset.notMem_empty u) reqLine1 exclPts
        (fun _ _ _ => by rw [hSt0Eq]; rfl) stEnd rfl (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
        (fun f _ hV u hu => by
          have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun f _ hV e => ((conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV).2.2.1 (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2)
        (fun f _ hV e x hx => by
          rw [Finset.mem_singleton.mp hx]
          exact Finset.disjoint_left.mp hInvEnd.1 (((conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV).1 _ (Finset.mem_image_of_mem _ (hS1Mem e).1)))
      have hC := hCompEval s
      have hH2NN : 0 ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        rw [← hC.2.2]; exact Finset.sum_nonneg fun _ h => absurd h (Finset.notMem_empty _)
      rw [conResRawCount_eq_sum_filter hn hm r stEnd, ← hC.1, ← hC.2.1]; linarith
  · as_aux_lemma => -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base = Base_k0`, `H_hi 1 = ∅`, `H_hi 2 = I_prom`, `con_parent_mean_match_upper` + `con_parent_mean_match`!)
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    have hPlNE : r.template.placedSlots.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have : k₀ = 0 := by dsimp [k₀]; unfold conResK0; rw [hEmp]; simp
      omega
    obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
      (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
    have hk0GeDiv : n / certMassDen ≤ k₀ := by
      have hEqS : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
      rw [← hEqS]; exact stage_entryTick_ge_div_of_pos _ (hElig.2.2 iStar hiStar) (by omega)
    have hOldFrozen : ∀ j ∈ P_old,
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ ∧
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjPl : midSlot j ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2 (midSlot j) hjPl) (hElig.2.2 iStar hiStar)
        (conResGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (hMidNP j))
        (by rw [← hSup]; exact (Finset.mem_filter.mp hj).2.2)
      exact ⟨(by have h := hFr.1; rwa [← hSup] at h), hFr.2 k (by rw [← hSup]; exact hk0Lt.le) hkLeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r.freeOpenSlots, ∀ d_i : PaperBand1DirIdx p.R0, r.template.sig i d_i = true →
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
        have hD0 : (0 : ℝ) ≤ 2 * (certMassDen : ℝ) := by unfold certMassDen; positivity
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) (by unfold certMassDen; positivity)
        linarith only [hM, hEq, mul_le_mul_of_nonneg_right hLe hD0]
      have hLo : certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ certBeta1LoConst * ((k : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hkFrac certBeta1LoConst_pos.le
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans hLo hB1)
    let Base_all := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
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
    have hPNewLePl : P_new.card ≤ r.template.placedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by
      have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le; dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card ≤ 1 := by
        by_cases hw : seqGridWitActive spec st₀ A_win x.2
        · rw [dif_pos hw, Finset.card_singleton]
        · rw [dif_neg hw, Finset.card_empty]; exact Nat.zero_le 1
      have h2 : ((P_new.attach.filter (fun j => x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hUFin.choose)).card ≤ P_new.card :=
        le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_attach]))
      dsimp only [d]; omega
    let candWit0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin 0 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ ((fun _ => Fin.elim0) f e) ((fun _ => Fin.elim0) f e)
    let pairAct0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist0 := (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw => pairAct0 (fw.1, fw.2)
    let I_diag0 := (Base_k0.sigma fun f => (Fintype.piFinset (candWit0 f)).filter fun w => ¬ Function.Injective w).filter fun fw => pairAct0 (fw.1, fw.2)
    let edgeFW0 := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
      seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    rcases conSeq_compile_seqGrid_upper_polys_ex spec st₀ n k₀ m₁ (N - k₀) A_win hDisjCells L_lo L_mid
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
    let pFac : Fin r.pathLen → ℝ := fun j =>
      if h : j ∈ P_new then
        let hcA := (hPtApprox j h).choose
        1 - (1 - p_c ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩) ^
          (L_lo ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩ + L_mid ⟨band3RegionResCell (r.template.region (midSlot j)), hcA⟩)
      else 0
    have hNewAO : ∀ f ∈ Base_k0, ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := fun f hf j hj => by
      have hfA := (Finset.mem_filter.mp hf).1
      have hfG := (Finset.mem_filter.mp hfA).1
      have hAct := (Finset.mem_filter.mp hfA).2 (midSlot j) (hMidNP j)
      dsimp only [IsSlotActiveAt] at hAct
      rw [if_neg (fun ⟨j', hj', hEq⟩ => Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ hj))] at hAct
      exact Finset.mem_biUnion.mpr ⟨band3RegionResCell (r.template.region (midSlot j)), (hPtApprox j hj).choose,
        Finset.mem_inter.mpr ⟨hAct, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))⟩⟩
    have hE0EqProd : partialExpect pHi (H_hi 0) (w_hi 0) ∅ = (Base_k0.card : ℝ) * ∏ j ∈ P_new, pFac j := by
      rw [hCompPE0 pHi ∅]
      rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]
      have hBi : I_dist0 = Base_k0.image (fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) := by
        ext fw; simp only [I_dist0, Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, pairAct0, placedNewPts, Finset.mem_image]
        constructor
        · rintro ⟨⟨hfB, _, _⟩, _, _⟩; exact ⟨fw.1, hfB, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
        · rintro ⟨f, hfB, rfl⟩; exact ⟨⟨hfB, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, fun _ ⟨j, hj, hjEq⟩ => hjEq ▸ hNewAO f hfB j hj, fun e => Fin.elim0 e⟩
      refine ((Finset.sum_congr hBi fun _ _ => rfl).trans (Finset.sum_image (g := fun f => (⟨f, Fin.elim0⟩ : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁)) (fun f₁ _ f₂ _ h => congrArg Sigma.fst h))).trans ?_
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
        rw [hEdEq, Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hxCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (hMidNP j.1))
        have hxF : f (midSlot j.1) ∈ st₀.openSet ∩ spec.cellPts (band3RegionResCell (r.template.region (midSlot j.1))) :=
          Finset.mem_inter.mpr ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win _).mp (hNewAO f hf j.1 j.2) |>.elim fun _ h => (Finset.mem_inter.mp h).1, hxCell⟩
        dsimp only [pHi]; rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨_, (hPtApprox j.1 j.2).choose⟩ _ hxF (hNewAO f hf j.1 j.2)]
        dsimp only [pFac]; rw [dif_pos j.2]; rfl
      exact (Finset.sum_congr rfl fun f hf => hPer f hf).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    -- Shared hypotheses for `con_parent_mean_match_upper` & `con_parent_mean_match`!
    have hmDiv : ((k - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-γ) := by
      have h1 : ((k - k₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
      rw [div_le_iff₀ hnPos, ← Real.rpow_add_one hnPos.ne']; simpa [sub_eq_add_neg, add_comm] using h1
    have hQSlSmallK : ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁LeMhi) (by unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity))
        (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num))
    have hεpSmallK : (2 * (r.pathLen : ℝ) + 1) * (10 * ε_win) ≤ 1 / 4 := by
      have hB := hNmm n hnMm; rw [pow_one] at hB
      have hPathLeR : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
      have h1 : 40 * (2 * (p.Mstk : ℝ) + 1) ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
        (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [C_mm]; have hM0 : (0 : ℝ) ≤ (q.Mfac : ℝ) := Nat.cast_nonneg _; have hQD0 : (0 : ℝ) ≤ (2 * (p.Mstk : ℝ) + 1) * (q.D : ℝ) := (by positivity); have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg _; linarith only [hCmmTerm1, hM0, hQD0, hMstk0]) hLogPos.le) hB)
      have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
      rw [hEq, show (2 * (r.pathLen : ℝ) + 1) * (10 * (1 / (n : ℝ) ^ δ)) = (10 * (2 * (r.pathLen : ℝ) + 1)) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; nlinarith only [h1, hPathLeR]
    have hpFac0 : ∀ j, 0 ≤ pFac j := fun j => by
      dsimp only [pFac]; split_ifs with h
      · exact sub_nonneg.mpr (pow_le_one₀ (by linarith [hpc1 ⟨_, (hPtApprox j h).choose⟩]) (by linarith [hpc0 ⟨_, (hPtApprox j h).choose⟩]))
      · exact le_rfl
    have hpFacApprox : ∀ j : Fin r.pathLen, r.template.midPlaced j = true →
        paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ →
        let c := band3RegionResCell (r.template.region (midSlot j))
        let ideal := (concreteRhoCell n k c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c)
        (1 - 10 * ε_win) * ideal ≤ pFac j ∧ pFac j ≤ (1 + 10 * ε_win) * ideal := fun j hjT hjEnt => by
      have hjN : j ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, fun hO => by have hLt := (Finset.mem_filter.mp hO).2.2; dsimp only [p, k₀] at hLt hjEnt; omega⟩
      dsimp only [pFac]; rw [dif_pos hjN]; exact (hPtApprox j hjN).choose_spec
    have hSigSmallK : 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ 10 * ε_win ∧
        C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (2 * ((D : ℝ) + 1)) := by
      have hS := hNsig n hnSig; rw [pow_one] at hS
      have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
      have hClip0 : 0 ≤ C_lip_s := by dsimp [C_lip_s, c_min_s]; have := certBeta1LoConst_pos; unfold certEpsDir certMassDen; positivity
      have hDLe : 2 * (D : ℝ) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
        (le_trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip_s]; linarith) hLogPos.le) hS)
      constructor
      · calc 2 * (D : ℝ) * C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul hDLe hmDiv (by positivity) (by positivity)
          _ = ε_win := h2
          _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith [Real.rpow_pos_of_pos hnPos (-δ)]
      · have hD1Le : 2 * ((D : ℝ) + 1) * C_lip_s ≤ (n : ℝ) ^ δ := le_trans (le_mul_of_one_le_right (by positivity) hLogGe1)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith) hLogPos.le) hS)
        have hNG : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [δ, γ]; have hγ : 0 < p.eta1 / (16 * (q.Mfac : ℝ)) := (by have := p.eta1_pos; have := q.Mfac_pos; positivity); linarith)
        have hInv : (n : ℝ) ^ (-δ) = 1 / (n : ℝ) ^ δ := by rw [Real.rpow_neg hnPos.le, one_div]
        calc C_lip_s * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ C_lip_s * (1 / (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hInv ▸ le_trans hmDiv hNG) hClip0
          _ ≤ C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) := by
              by_cases hC0 : C_lip_s = 0; · rw [hC0]; simp
              · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hD1Le) hClip0
          _ ≤ 1 / (2 * ((D : ℝ) + 1)) := by
              by_cases hC0 : C_lip_s = 0; · rw [hC0, zero_mul]; positivity
              · rw [show C_lip_s * (1 / (2 * ((D : ℝ) + 1) * C_lip_s)) = 1 / (2 * ((D : ℝ) + 1)) by rw [one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul, one_div]]
    have hQSlEpsK : ((k - k₀ : ℕ) : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 10 * ε_win := by
      have hB := hNe2 n hnE2
      have hBLe : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ)) ≤ C_qsl_b := by
        dsimp [C_qsl_b]; have hL0 : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; positivity
        linarith [div_le_self hL0 (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ)), certMaxStageRate_pos]
      have hCLe : C_qsl_b * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
        have h1 : C_qsl_b ≤ max (16 * C_e2_l / c_step_g + 1) (C_qsl_b + 1) := le_trans (by linarith) (le_max_right _ _)
        exact le_trans (mul_le_mul h1 (by nlinarith only [hLogGe1] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) hLogPos.le (le_trans (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCe2_0_l) hcStepPos.le]) (le_max_left _ _))) hB
      have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
      calc _ = (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * Real.log (n : ℝ) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ (C_qsl_b * Real.log (n : ℝ)) * (n : ℝ) ^ (-γ) := mul_le_mul (mul_le_mul_of_nonneg_right hBLe hLogPos.le) hmDiv (by positivity) (by dsimp [C_qsl_b]; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity)
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hnPos.le _)
        _ = ε_win := h2
        _ ≤ 10 * ε_win := by dsimp [ε_win]; linarith [Real.rpow_pos_of_pos hnPos (-δ)]
    have hLinErrK : ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀) *
        conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 8 : ℝ) * G := by
      rw [(hAllReg k hk0Lt hkLeAct).2.2.2.2]
      have hPathLeR : (r.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast hPathLe
      have hLLog : egloL n ≤ Real.log (n : ℝ) := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
      have hT1 : (32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) ≤ 1 / 16 := by
        have hB := hNmm n hnMm; rw [pow_one] at hB
        have hCLe : 16 * (32 * (p.Mstk : ℝ) + 12) * 10 / c_step_g ≤ C_mm := by
          dsimp [C_mm]
          have hM := div_le_div_of_nonneg_right (by linarith [show 0 ≤ 80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) by positivity] :
            16 * (32 * (p.Mstk : ℝ) + 12) * 10 ≤ 16 * (80 * (q.Mfac : ℝ) + 4 * ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) + 32 * (p.Mstk : ℝ) + 12) * 10) hcStepPos.le
          linarith [show 0 ≤ 160 * ((q.Mfac : ℝ) + (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 2) + 1 by positivity]
        have h1 : 16 * (32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n ≤ (n : ℝ) ^ δ :=
          le_trans (mul_le_mul (le_trans (div_le_div_of_nonneg_right (by linarith) hcStepPos.le) hCLe) hLLog hLPos.le (by dsimp [C_mm]; positivity)) hB
        have hEq : ε_win = 1 / (n : ℝ) ^ δ := by dsimp [ε_win]; rw [Real.rpow_neg hnPos.le, one_div]
        have h1' : 16 * ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) ≤ (n : ℝ) ^ δ := (le_of_eq (by ring)).trans h1
        rw [hEq, show (32 * (r.pathLen : ℝ) + 12) * (10 * (1 / (n : ℝ) ^ δ)) * (egloL n / c_step_g) =
          ((32 * (r.pathLen : ℝ) + 12) * 10 / c_step_g * egloL n) / (n : ℝ) ^ δ by ring, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]; linarith only [h1']
      have hT2 : C_par * conResFV n k₀ * (egloL n / c_step_g) ≤ 1 / 16 := by
        have hFvB := hNfv n hnFv; rw [pow_one] at hFvB
        have hClock : egloEClock p n k₀ ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
          (egloEClock_bounds p (k := k₀) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hk0LtN.le)).2.1
        have hFVLe : conResFV n k₀ ≤ (n : ℝ) ^ (-(p.eta1 / 800)) := by
          unfold conResFV
          calc (egloEClock p n k₀) ^ ((1 : ℝ) / 100) ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((1 : ℝ) / 100) :=
                Real.rpow_le_rpow (egloEClock_pos _ _ _).le hClock (by norm_num)
            _ = (n : ℝ) ^ (-(p.eta1 / 800)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
        have hCpar0 : 0 ≤ C_par := by positivity
        have h1 : 16 * C_par * conResFV n k₀ * (egloL n / c_step_g) ≤ 1 := by
          have hS : 16 * C_par * conResFV n k₀ * (egloL n / c_step_g) ≤
              (16 * C_par / c_step_g + 1) * Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 800)) := by
            calc 16 * C_par * conResFV n k₀ * (egloL n / c_step_g)
                = (16 * C_par / c_step_g) * egloL n * conResFV n k₀ := by ring
              _ ≤ (16 * C_par / c_step_g + 1) * Real.log (n : ℝ) * (n : ℝ) ^ (-(p.eta1 / 800)) :=
                  mul_le_mul (mul_le_mul (by linarith) hLLog hLPos.le (by positivity)) hFVLe (Real.rpow_nonneg (egloEClock_pos _ _ _).le _) (by positivity)
          refine le_trans hS ?_
          have hM := mul_le_mul_of_nonneg_right hFvB (Real.rpow_nonneg hnPos.le (-(p.eta1 / 800)))
          rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero] at hM; exact hM
        linarith
      calc ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
          ≤ ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) + C_par * conResFV n k₀) * ((egloL n / c_step_g) * G) :=
            mul_le_mul_of_nonneg_left hVSFToG (by
              have : 0 ≤ C_par := by positivity
              have : 0 ≤ conResFV n k₀ := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
              dsimp [ε_win]; positivity)
        _ = ((32 * (r.pathLen : ℝ) + 12) * (10 * ε_win) * (egloL n / c_step_g) + C_par * conResFV n k₀ * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 8 : ℝ) * G := mul_le_mul_of_nonneg_right (by linarith) hGPos
    have hLivePlK : ∀ i ∈ r.template.placedSlots,
        paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
        (∀ j₁ : Fin 10000, (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
          (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150) := fun i hi =>
      ⟨hElig.2.2 i hi, conResGeo_nonempty_phase1_consistent hn hm r hElig.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi)⟩
    have hBaseK0Eq : Base_k0 = (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
        (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) := by
      ext f; simp only [Base_k0, Base_all, Finset.mem_filter, and_assoc]
    have hMeanUp : partialExpect pHi (H_hi 0) (w_hi 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤ (1 / 8 : ℝ) * G := by
      rw [hE0EqProd]
      have hPM := con_parent_mean_match_upper hn3 hM hDiv80k hMSize hSn hnDen hm hMHi q hQD r hLivePlK
        k hk0Pos hk0Lt hkLeN hQSlSmallK (ε_p := 10 * ε_win) (by dsimp [ε_win]; positivity) hεpSmallK
        (st₀ := st₀) pFac hpFac0 hpFacApprox hSigSmallK hQSlEpsK hLBig hCg (hParUp hk0Pos)
      dsimp only at hPM; rw [← hBaseK0Eq] at hPM
      exact le_trans hPM hLinErrK
    have hMeanTwo : (0 < k₀ → ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        let rPar := conResMkParent r P_old P_new τ
        |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ -
          conResVRef hn M_dir RB2 R_bdy hm D₀ rPar k₀| ≤
          conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
          C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀) →
        |partialExpect pHi (H_hi 0) (w_hi 0) ∅ - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤ (1 / 8 : ℝ) * G := fun hParTwo => by
      rw [hE0EqProd]
      have hPM := con_parent_mean_match hn3 hM hDiv80k hMSize hSn hnDen hm hMHi q hQD r hLivePlK
        k hk0Pos hk0Lt hkLeN hQSlSmallK (ε_p := 10 * ε_win) (by dsimp [ε_win]; positivity) hεpSmallK
        (st₀ := st₀) pFac hpFac0 hpFacApprox hSigSmallK hQSlEpsK hLBig hCg (hParTwo hk0Pos)
      dsimp only at hPM; rw [← hBaseK0Eq] at hPM
      exact le_trans hPM hLinErrK
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
      have hUnp := con_base_unpinned_expect_le hn3 hm hMHi (by positivity) q hQD hCon0 hQSlWinK r (by cases r <;> exact hBdyLive0)
        P_old P_new hPartP hDisjP (fun i hNP hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNO)
        Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_trans (by norm_num) (le_max_left 2 _)) hcOldPos (min_le_left _ _) hOldGe hS1Ge
      rw [hE0EqProd]
      have hProdLe : (∏ j ∈ P_new, pFac j) ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
        Finset.prod_le_prod₀ (fun j _ => hpFac0 j) fun j hj => by
          dsimp only [pFac]; rw [dif_pos hj]
          have hU := (hPtApprox j hj).choose_spec.2
          set c := band3RegionResCell (r.template.region (midSlot j))
          have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
              betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
          have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
          have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
          have hIdealLe : (concreteRhoCell n k c / (n : ℝ)) /
                ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
              (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
            calc _ ≤ (concreteRhoCell n k c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
                  div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity) (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
              _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
          calc _ ≤ (1 + 10 * ε_win) * _ := hU
            _ ≤ 2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c) :=
                mul_le_mul (by linarith) hIdealLe (div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) (by norm_num)
            _ = (2 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
            _ ≤ K_fac * (concreteRhoCell n k c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
      exact le_trans (mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)) (le_trans hUnp (mul_le_mul_of_nonneg_right (le_max_right _ _) hPfacVS0))
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _) (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · have hB := con_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
          hInv0 hDisj0 hHS0 hStk1_0 hPre0 hCon0
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK hMLo hMHi
          r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP hLive A_win (hiWitCoord spec st₀ m₁ A_win)
          (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (le_trans (by norm_num) (le_max_left 2 _)) hPtFac (fun e => Fin.elim0 e) hBinv1
          ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A hANE
        have hIeq : I_dist0 = (Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist0, Finset.mem_filter, pairAct0, placedNewPts, Finset.mem_image]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun j hj => h2 (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, h3⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨h1, by rintro u ⟨j, hj, rfl⟩; exact h2 j hj, h3⟩⟩
        have hEdEq : ∀ fw ∈ I_dist0, edgeFW0 fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw _ => by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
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
            ∑ fw ∈ ((Base_k0.sigma fun f => distinctWitTuples (candWit0 f)).filter fun fw =>
                (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e))).filter
              (fun fw => A ⊆ edgeR fw), ∏ i ∈ edgeR fw \ A, pHi i := by
          refine Finset.sum_congr ?_ fun fw hfw => by rw [one_mul, hEdEq fw (hIeq.symm ▸ (Finset.mem_filter.mp hfw).1)]
          ext fw; rw [Finset.mem_filter]; conv_rhs => rw [Finset.mem_filter]
          rw [← hIeq]; exact and_congr_right fun h1 => by rw [hEdEq fw h1]
        rw [hSumEq]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_late := by linarith only [hCb10_l]
        refine le_trans hB ?_
        have hStep1 : ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard q.Mfac
          have h3 : (1 : ℝ) ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 (by linarith [Nat.cast_nonneg (α := ℝ) d])) hCb1
          have hKfac0' : 0 ≤ K_fac := le_trans (by norm_num) (le_max_left 2 _)
          have h2K0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0' _)
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h2K0) hCpinLeMax hMaxL0 (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac))
          have h5 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h2K0 (pow_nonneg (Nat.cast_nonneg d) q.Mfac)) hCpinMax0) h3
          exact (le_of_eq (by ring)).trans ((le_trans h4 h5).trans_eq (by ring))
        have hRhs0_l : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l) hPfacVS0
        dsimp only [C_ep_l]; exact (le_of_eq (by ring)).trans (hM.trans_eq (by ring))
    -- `H_hi 2` (`I_prom`) bounds via `con_prom_partialExpect_le` (`B_wit = C_b1_late * (m₁ / n)`)!
    have hm₁DivLe1 : (m₁ : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 : (m₁ : ℝ) ≤ (n : ℝ) := le_trans (Nat.cast_le.mpr hm₁LeMhi)
        (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
          (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (show 1 - γ ≤ 1 by dsimp [γ]; linarith [div_pos p.eta1_pos (show (0 : ℝ) < 16 * (q.Mfac : ℝ) by have := q.Mfac_pos; positivity)])) (by rw [Real.rpow_one])))
      exact (div_le_one hnPos).mpr h1
    have hPromAll := fun A => con_prom_partialExpect_le (k₀ := k₀) (k_eval := k) (m₁ := m₁) hn8 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
      hm hmRB2LeN hRB219 hRbdyLo hRbdyHi (by positivity) (by positivity) q hQD
      hInv0 hDisj0 hHS0 hCon0 hStk1_0 hPre0 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWinK hMLo hMHi
      r (by cases r <;> exact hBdyLive0) P_old P_new hPartP hDisjP
      (fun i hNP hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNP, fun _ h => (Finset.notMem_empty _ h).elim⟩) hNO)
      A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
      Base_all Finset.Subset.rfl pHi hpHi0 (le_trans (by norm_num) (le_max_left 2 _))
      (mul_nonneg hCb10_l (div_nonneg (Nat.cast_nonneg _) hnPos.le))
      hPtFac hWitUnif hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge
      ⟨(hAllReg k hk0Lt hkLeAct).1, (hAllReg k hk0Lt hkLeAct).2.1, hInvProdAll k hk1Lt.le hkLeAct⟩ A
    have hE2Empty : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := by
      rw [hCompPE2 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [one_mul, Finset.sdiff_empty]
      have hP := (hPromAll ∅).1 rfl; dsimp only at hP; exact hP.trans_eq (by dsimp only [C_e2_l]; ring)
    have hE2SmallG : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * G := by
      have hB := hNe2 n hnE2
      have hLLog : egloL n ≤ (Real.log (n : ℝ)) ^ 2 := by have hSq := egloL_sq_eq_log (by omega : 1 ≤ n); nlinarith only [hSq, hLGe1, hLogGe1]
      have hCLe : (16 * C_e2_l / c_step_g) * egloL n ≤ (n : ℝ) ^ δ :=
        le_trans (mul_le_mul (le_trans (by linarith) (le_max_left _ _)) hLLog hLPos.le (le_trans (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCe2_0_l) hcStepPos.le]) (le_max_left _ _))) hB
      have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ (-γ) = ε_win := by dsimp only [ε_win, δ]; rw [← Real.rpow_add hnPos]; congr 1; ring
      have hProd8 : C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g) ≤ 1 / 8 := by
        have h1 : (16 * C_e2_l / c_step_g * egloL n) * ((m₁ : ℝ) / (n : ℝ)) ≤ ε_win := by
          rw [← h2]; exact mul_le_mul hCLe (by simpa [m₁] using hmDiv) (by positivity) (by positivity)
        have hEq : C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g) = (1 / 16 : ℝ) * ((16 * C_e2_l / c_step_g * egloL n) * ((m₁ : ℝ) / (n : ℝ))) := by ring
        rw [hEq]; linarith [hEpsSmall]
      calc partialExpect pHi (H_hi 2) (w_hi 2) ∅
          ≤ C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * ((egloL n / c_step_g) * G) :=
            le_trans hE2Empty (mul_le_mul_of_nonneg_left hVSFToG (mul_nonneg hCe2_0_l (div_nonneg (Nat.cast_nonneg _) hnPos.le)))
        _ = (C_e2_l * ((m₁ : ℝ) / (n : ℝ)) * (egloL n / c_step_g)) * G := by ring
        _ ≤ (1 / 8 : ℝ) * G := mul_le_mul_of_nonneg_right hProd8 hGPos
    have hE2NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
        C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) := fun A hANE => by
      rw [hCompPE2 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have := Finset.card_le_card (Finset.mem_filter.mp hx).2
          have := hDegProm x (Finset.mem_filter.mp hx).1; omega
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
      · simp only [one_mul]
        have hP := (hPromAll A).2 hANE; dsimp only at hP
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hM1 : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
        have hBwLe : 1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ)) ≤ 1 + C_b1_late := by
          linarith only [mul_le_of_le_one_right hCb10_l hm₁DivLe1]
        have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_late * ((m₁ : ℝ) / (n : ℝ))) *
            ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M)) ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard q.Mfac
          have hA := mul_le_mul hM1 (by linarith : (A.card : ℝ) + 1 ≤ (d : ℝ) + 1) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)
          have hA0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          have hB := mul_le_mul hA hBwLe (add_nonneg zero_le_one (mul_nonneg hCb10_l (div_nonneg (Nat.cast_nonneg _) hnPos.le))) hA0
          have h2K0 : 0 ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKfac0_l _)
          have hC := mul_le_mul_of_nonneg_right hB h2K0
          have hC0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * K_fac ^ q.Mfac) :=
            mul_nonneg (mul_nonneg hA0 (add_nonneg zero_le_one hCb10_l)) h2K0
          have hMaxL0 : 0 ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * (max 64 C_stk1) ^ M) :=
            le_trans (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)) (le_max_right _ _)
          have hD' := mul_le_mul (mul_le_mul hC h1 (pow_nonneg (Nat.cast_nonneg _) _) hC0) hCpinLeMax hMaxL0 (mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg _) _))
          exact (le_of_eq (by ring)).trans (hD'.trans_eq (by ring))
        have hRhs0_l2 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_late) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * C_pin_max :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (add_nonneg zero_le_one hCb10_l)) (pow_nonneg (by norm_num) _)) (pow_nonneg hKfac0_l _)) (pow_nonneg (Nat.cast_nonneg _) _)) hCpinMax0
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hInvRB2Binv (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (le_trans zero_le_one hBinv1)) hRhs0_l2) hPfacVS0
        dsimp only [C_ep_l]; exact hP.trans ((le_of_eq (by ring)).trans (hM.trans_eq (by ring)))
    let eHiVal : ℝ := C_tot_l * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
    let e'HiVal : ℝ := C_ep_l * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k)
    have heHi0 : 0 ≤ eHiVal := mul_nonneg hCtot0_top hPfacVS0
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg hCep0_l (pow_nonneg hLPos.le _)) (Real.rpow_nonneg hnPos.le _)) hPfacVS0
    have he'HiLe : e'HiVal ≤ eHiVal := mul_le_mul_of_nonneg_right hEpToTot hPfacVS0
    let E_hi : Fin 3 → ℝ := ![eHiVal, 0, eHiVal]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, 0, e'HiVal]
    have hE'0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact le_rfl; exact he'Hi0
    have hE'Le : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact le_rfl; exact he'HiLe
    have hCe0Le : C_e0_l ≤ C_tot_l := hCe0LeTot
    have hCe2Le : C_e2_l ≤ C_tot_l := hCe2LeTot
    refine ⟨H_hi, w_hi, E_hi, E'_hi, hCompW0, hCompDeg, hE'0, hE'Le, ?_, ?_, ?_, hMeanUp, hMeanTwo, ?_, ?_⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ _; exact le_trans hE0Empty (mul_le_mul_of_nonneg_right hCe0Le hPfacVS0)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ _; exact le_trans hE2Empty (mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right hCe2_0_l hm₁DivLe1) hCe2Le) hPfacVS0)
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ _; exact hE0NE A hANE
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ _; exact hE2NE A hANE
    · intro j; fin_cases j
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvLate _ _ heHi0 he'Hi0 le_rfl le_rfl
    · rw [hEHi1Z ∅, zero_add]; exact hE2SmallG
    · intro s hPosS hStop _ hNotFailS
      rcases hEnvS s hPosS hStop with ⟨hGoodS, hVE_s, hTE_s⟩
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      rcases seqGridSample_deterministic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s with
        ⟨hGoal1, hGoal2, _, hGoal4, _, _, _⟩
      have hValidInAll : ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
          IsBand3StateValidRes r.template r.isPinnedSlot stEnd f → f ∈ Base_all ∧ f ∈ BaseAct := fun f hfG hV => by
        have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
        have hNewAct : ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win ∧ f (midSlot j) ∈ SeqGridPlacedHi s := fun j hj => by
          have hPl := hMic.2.1 (f (midSlot j)) (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩)
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
          have hNot0 : f (midSlot j) ∉ st₀.placed := fun hIn0 =>
            Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hInHi : f (midSlot j) ∈ SeqGridPlacedHi s := (Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0
          have hPtT : seqGridPtHi s (f (midSlot j)) = true := (mem_seqGridPlacedHi_iff_ptHi s _).mp hInHi
          have hAct : f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win := by
            by_contra hNA; rw [seqGridPtHi_eq_false_of_notMem_activeOpen s hNA] at hPtT; cases hPtT
          exact ⟨hAct, hInHi⟩
        have hfAll : f ∈ Base_all := Finset.mem_filter.mpr ⟨hfG, fun i hNP => by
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
              have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
              have hEqC : c' = band3RegionResCell (r.template.region (midSlot j)) :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hCell).2
              exact notMem_activeCells_of_ge_exitTick hk0LtN (hOldFrozen j hjO).1 (hEqC ▸ hASub hc'A)
          · by_cases hPl : r.template.isPlaced i = true
            · unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
              · have hjN : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) ∈ P_new :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl, fun hInO => hO ⟨⟨i.1 / 2, by have := i.2; omega⟩, hInO, Fin.ext (by dsimp [midSlot]; omega)⟩⟩
                have hEqI : midSlot (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) = i := Fin.ext (by dsimp [midSlot]; omega)
                have hAct := (hNewAct _ hjN).1; rw [hEqI] at hAct
                rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨_, hxC⟩; exact (Finset.mem_inter.mp hxC).1
              · cases hPl
            · have hiOp : i ∈ r.freeOpenSlots :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hNP⟩
              have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
              have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
                congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
              dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))⟩
        exact ⟨hfAll, Finset.mem_filter.mpr ⟨hfAll, fun j hj => (hNewAct j hj).1⟩⟩
      have hPartA := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base_k0 (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun f hf u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j) (hMidNP j))
          exact fun hIn0 => Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j hj).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩))
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ _ e => Fin.elim0 e)
        stEnd rfl (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
        (fun f _ hV u hu => by
          have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun _ _ _ e => Fin.elim0 e) (fun _ _ _ e => Fin.elim0 e)
      let PromF := (Base_all \ Base_k0).filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd)
      have hPromEx : ∀ f ∈ PromF, ∃ x ∈ I_prom, x.1.2 = f ∧ (∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i)) = 1 := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfSD, hV⟩
        rcases Finset.mem_sdiff.mp hfSD with ⟨hfAll, hfNotK0⟩
        have hfG := (Finset.mem_filter.mp hfAll).1
        have hfAct : f ∈ BaseAct := (hValidInAll f hfG hV).2
        have hMic := (conRes_isBand3StateValidRes_iff hn r stEnd hInvEnd.2.1 f).mp hV
        have hExDiff : ∃ i ∈ r.freeOpenSlots, ∃ d_i : PaperBand1DirIdx p.R0, siteStateSig st₀ (f i) d_i ≠ r.template.sig i d_i := by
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
          have hCell := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (hMidNP j.1))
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
      have hSubSplit : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd) ⊆
          Base_k0.filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd) ∪ PromF := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfG, hV⟩
        have hfAll := (hValidInAll f hfG hV).1
        by_cases hfK0 : f ∈ Base_k0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfK0, hV⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfAll, hfK0⟩, hV⟩)
      have hCountLe : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r stEnd ≤
          (∑ _f ∈ Base_k0.filter (IsBand3StateValidRes r.template r.isPinnedSlot stEnd), (1 : ℝ)) + (∑ _f ∈ PromF, (1 : ℝ)) := by
        rw [conResRawCount_eq_sum_filter hn hm r stEnd]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubSplit fun _ _ _ => zero_le_one) (Finset.sum_union_le fun _ _ => zero_le_one)
      have hC := hCompEval s
      rw [← hC.1, ← hC.2.1]; linarith


end NoThreeInLine.Closure
