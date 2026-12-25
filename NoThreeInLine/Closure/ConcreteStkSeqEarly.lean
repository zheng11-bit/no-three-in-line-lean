import NoThreeInLine.Closure.ConcreteStkSeqCore

/-! # ConcreteStkSeqEarly -/

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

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


private lemma biUnion_range_subset_of_const {α : Type*} [DecidableEq α]
    (f : ℕ → Finset α) (S : Finset α) (k₀ m₁ m₂ : ℕ) (hm : m₁ ≤ m₂)
    (h0 : f k₀ = S) (h : ∀ t : Fin m₂, f (k₀ + t.1) = S) :
    (Finset.range m₁).biUnion (fun t => f (k₀ + t)) ⊆ f k₀ :=
  Finset.biUnion_subset.mpr fun t ht =>
    ((h ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hm⟩).trans h0.symm).subset

private lemma sum_if_const_active_le {α : Type*} [DecidableEq α]
    (A_cur : ℕ → Finset α) (pCell : ℕ → α → ℝ) (S : Finset α) (pS : α → ℝ)
    (k₀ m₁ m₂ : ℕ) (hm : m₁ ≤ m₂)
    (h0A : A_cur k₀ = S) (h0P : pCell k₀ = pS)
    (h : ∀ t : Fin m₂, A_cur (k₀ + t.1) = S ∧ pCell (k₀ + t.1) = pS)
    (c : α) (hc : c ∈ A_cur k₀) (hp0 : 0 ≤ pCell k₀ c) :
    (∑ t : Fin m₁, if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) ≤
      (m₂ : ℝ) * pCell k₀ c := by
  have hEq : ∀ t : Fin m₁, (if c ∈ A_cur (k₀ + t.1) then pCell (k₀ + t.1) c else 0) = pCell k₀ c := fun t => by
    have htLt : t.1 < m₂ := lt_of_lt_of_le t.2 hm
    rw [(h ⟨t.1, htLt⟩).1, ← h0A, if_pos hc, (h ⟨t.1, htLt⟩).2, ← h0P]
  rw [Finset.sum_congr rfl (fun t _ => hEq t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp0

noncomputable def stkResEarlySeqGridProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_stk
    ∃ N_early : ℕ, 100 ≤ N_early ∧ ∀ n ≥ N_early, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let N_hi := 2 * (n * n) + N * Fintype.card (PaperBand1LineIdx n p.R0)
      let N_lo := 3 * (n * n) + 2 * (N * Fintype.card (PaperBand1LineIdx n p.R0))
      let lam : ℝ := (2 * (d : ℝ) + 20) * Real.log (n : ℝ)
      let p_coup : ℝ := (n : ℝ) ^ (-20 : ℝ)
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
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
          PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1))) →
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
          k ≤ k₁ →
          (∀ j : Fin (N + 1), (hj : j ≤ stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) →
            ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N)
            (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ →
          StkResBoundAt hn M_dir RB2 m_micro D₀ p.Mstk hm C_stk k₀ st₀ →
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
          ¬ stkResRetired r k st₀ →
          ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell p.R0))
            (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
            (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
            (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
            (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
            (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
            (p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ)
            (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
            (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ)
            (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
            (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
            (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
            (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
            (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
            (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
            (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
            (H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
            (w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
            (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (8 + 1) → ℝ),
            let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
            let μ_grid := seqGridProbSpace spec st₀ R_rej k₀ m₁ (N - k₀) A_win hAWin hFNe
              L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
            let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
            let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
            let G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
            μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
            (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
            (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
            (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
            (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
            (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
            (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
            (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
            (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
            (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 36 : ℝ) * G) ∧
            (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ (1 / 36 : ℝ) * G) ∧
            (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G) ∧
            (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * G) ∧
            (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k| ≤ (1 / 8 : ℝ) * G) ∧
            ((∑ j : Fin 8, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ (1 / 8 : ℝ) * G) ∧
            (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
              ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
              ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
              stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
                (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) ≤
                hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
            (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ (N - k₀) A_win L_lo L_mid,
              0 < μ_grid.prob s →
              k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
              ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
              ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
              hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
                (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
                stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
                  (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2))

set_option maxHeartbeats 12000000 in
/-- **LEMMA 5.1 (`stkRes_early_seqGrid_discharge`)**:
    Discharges EVERY early-window check `(r, k)` with `stkResK0 r < k ≤ k₁` using
    `seqGrid_upperOnly_params_discharge` (`μ_hi c = (k₁ - k₀) * pCell k₀ c`), `H_lo ≡ ∅`,
    `compile_seqGrid_upper_polys`, `abstract_gv_early_lower_cube`, `stk_base_partialExpect_nonempty_le`,
    `stk_diag_partialExpect_le`, and `stk_prom_partialExpect_le`! -/
theorem stkRes_early_seqGrid_discharge
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) :
    stkResEarlySeqGridProp hM hDiv80k hMSize q hQD D₀ := by
  unfold stkResEarlySeqGridProp
  intro p d C_stk C_stk1
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
  set δ : ℝ := γ / 2
  set C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
  set c_cube : ℝ := 1 / (64 * C_rat * (C_rat * Real.exp q.K1) ^ (2 * q.Mfac))
  set C_eq : ℝ := 4 * (2 * Real.exp q.K1) ^ q.Mfac
  have hcCubePos : 0 < c_cube := by dsimp [c_cube, C_rat]; positivity
  have hCeqPos : 0 < C_eq := by dsimp [C_eq]; positivity
  obtain ⟨c_area, C_area, N_cal4, hcAreaPos, _, hNcal100, hcAreaMin, hCal4⟩ :=
    exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨cOpen, N_gd, hcOpenPos, _, hGD⟩ := seqGrid_goodDens_of_not_gloFull hM hDiv80k hMSize q
  obtain ⟨N_reg, _, hReg⟩ := stkRes_window_regime_data hM hDiv80k hMSize q hQD
  obtain ⟨N_opA, _, hOpA⟩ := exists_N_openCellCard_approx_qRef_of_not_egloQ hM hDiv80k hMSize q
  -- Pure `n`-independent constants for early-window `pHi` factors and polynomial bounds:
  let C_pt : ℝ := (400000 : ℝ) / ((0.225 * certEpsDir) ^ D)
  let C_tgt : ℝ := certMaxStageRate / (0.225 * certEpsDir)
  let C_b1_tot : ℝ := 17 * (K_ref : ℝ) * (10 / (0.225 * certEpsDir)) * C_pt + C_tgt
  let K_fac : ℝ := max 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))
  let c_old : ℝ := min 1 (min (1 / (20000 * (certMassDen : ℝ))) (certBeta1LoConst / (2 * (certMassDen : ℝ))))
  let C_w : ℝ := max 64 C_stk1
  let B_pt : ℝ := max 1 (17 * C_pt)
  let C_e0_base : ℝ := max ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac)
    (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac))
  let C_e1_base : ℝ := ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt
  let C_e2_base : ℝ := (q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * C_b1_tot
  let C_ep_base : ℝ := (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) *
    ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) *
    (C_w ^ p.Mstk) * (8 * (2 * C_rat) ^ q.Mfac)
  have hcOldPos : 0 < c_old := by dsimp [c_old]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
  have hCmsrPos : 0 < certMaxStageRate := certMaxStageRate_pos
  have hCb1LoPos : 0 < certBeta1LoConst := certBeta1LoConst_pos
  have hCrat0 : 0 ≤ C_rat := le_trans zero_le_one (le_max_left _ _)
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCpt0 : 0 ≤ C_pt := by dsimp only [C_pt]; positivity
  have hCtgt0 : 0 ≤ C_tgt := by dsimp only [C_tgt]; have := certMaxStageRate_pos; unfold certEpsDir; positivity
  have hCb10 : 0 ≤ C_b1_tot := by dsimp only [C_b1_tot]; unfold certEpsDir; positivity
  have hKfac0 : 0 ≤ K_fac := le_trans zero_le_one (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hBpt0 : 0 ≤ B_pt := le_trans zero_le_one (le_max_left _ _)
  have hCstk0 : 0 ≤ C_stk := by dsimp only [C_stk]; positivity
  have hCstk1_0 : 0 ≤ C_stk1 := by dsimp only [C_stk1]; positivity
  have hCe0_0 : 0 ≤ C_e0_base := le_trans (by positivity) (le_max_left _ _)
  have hCe1_0 : 0 ≤ C_e1_base := by dsimp only [C_e1_base]; positivity
  have hCe2_0 : 0 ≤ C_e2_base := by dsimp only [C_e2_base]; positivity
  have hCep0 : 0 ≤ C_ep_base := by dsimp only [C_ep_base]; positivity
  obtain ⟨C_early_tot, hCearlyTot_def⟩ : ∃ x : ℝ, x = max 1 (max (C_e0_base + C_e1_base + C_e2_base) C_ep_base) := ⟨_, rfl⟩
  have hCearlyPos : 0 < C_early_tot := by rw [hCearlyTot_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCeSumLe : Unit → C_e0_base + C_e1_base + C_e2_base ≤ C_early_tot := fun _ => by
    rw [hCearlyTot_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCepLeEarly : Unit → C_ep_base ≤ C_early_tot := fun _ => by
    rw [hCearlyTot_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  clear hCearlyTot_def
  -- Thresholds for `p_coup`, `(egloL n)^3`, and `kvConst d * sqrt(E * E') * lam^d ≤ (1/36) * G`:
  -- 1. `c_area / 20000 * n^{1 - 0.31 * eta1} ≥ max 2 (16 * (20 * ln n + ln (4 * K_ref + 4)))`
  obtain ⟨N_mu, _, hNmu⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2))
    (δ := 1 - (31 / 100 : ℝ) * p.eta1) (by linarith [p.eta1_lt_one_div_seven]) 1
  -- 2. `2 * n * (1/2)^n ≤ (1/2) * n^{-20}` (via `n * ln 2 ≥ 21 * ln n + ln 4`)
  obtain ⟨N_rej, _, hNrej⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := (21 + Real.log 4) / Real.log 2 + 1) (δ := 1) zero_lt_one 1
  -- 3. `16 * max (1 / c_cube) (C_early_tot * C_eq / c_cube) ≤ (egloL n)^3`
  have hL3Ev := ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (16 * max (1 / c_cube) (C_early_tot * C_eq / c_cube)))
  obtain ⟨N_l3, hNl3⟩ := Filter.eventually_atTop.mp hL3Ev
  -- 4. `kvConst d * (2 * d + 20)^d * sqrt(C_early_tot * C_eq / c_cube * C_ep_base * C_eq / c_cube) * (ln n)^{d + 4 * q.Mfac} ≤ (1/36) * n^{p.eta1 / 24}`
  let C_kv_e : ℝ := 36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube + 1)
  obtain ⟨N_kv, _, hNkv⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := C_kv_e) (δ := p.eta1 / 24) (by have := p.eta1_pos; positivity) (d + 4 * q.Mfac)
  -- 5. `16 * C_e1_base * (2 * C_rat)^Mfac * (ln n)^{4 Mfac} ≤ n^{1 - p.eta1 / 4}`
  obtain ⟨N_e1, _, hNe1⟩ := exists_N_const_mul_log_pow_le_rpow
    (C := 16 * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) + 1)
    (δ := 1 - p.eta1 / 4) (by linarith [p.eta1_lt_one_div_seven]) (4 * q.Mfac)
  let N_early : ℕ := max (max (max N_cal4 N_gd) (max N_reg N_opA))
    (max (max N_mu N_rej) (max (max N_l3 N_kv) N_e1))
  refine ⟨N_early, by omega, fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec N_hi N_lo lam p_coup rStop hQSlLo hCovGlo hCovHSPE rk pref₀ r k₀ k k_act k₁ st₀ m₁ hkLe1 hNotStop0 hPos0 hStk0 hStk1_0 hNotRet0
  rcases prefixFiberProb_pos_invariants hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 le_rfl hPos0 with
    ⟨hInit0, hInv0, hDisj0, hInv1_0, hPlEmp0⟩
  have hNL1 : max (max N_cal4 N_gd) (max N_reg N_opA) ≤ n := le_trans (le_max_left _ _) hnGe
  have hNR1 : max (max N_mu N_rej) (max (max N_l3 N_kv) N_e1) ≤ n := le_trans (le_max_right _ _) hnGe
  have hnCal : N_cal4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNL1)
  have hnGd : N_gd ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNL1)
  have hnReg : N_reg ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNL1)
  have hnOpA : N_opA ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hNL1)
  have hnMu : N_mu ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNR1)
  have hnRej : N_rej ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNR1)
  have hnL3 : N_l3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNR1))
  have hnKv : N_kv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNR1))
  have hnE1 : N_e1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hNR1)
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
    hMicroSqDiv, hMomMicro, hMomBdy, hMomRB2, hSn, hnDen, hLBig, hCareaSmall, hAreaAcc, hPosNE, hBetaCap, hTgtHalf,
    hQslSmall, hRateSmall, hPCellLo, _, _, _⟩
  set R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
  set m_hi := Nat.floor ((n : ℝ) ^ (1 - γ))
  set ε_win : ℝ := (n : ℝ) ^ (-δ)
  set B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hBinv1 : 1 ≤ B_inv := by
    have h1 : (1 : ℝ) ≤ (2 * C_rat) ^ q.Mfac := one_le_pow₀ (by dsimp [C_rat]; linarith [le_max_left 1 (certMaxStageRate / certBeta1LoConst)])
    have h2 : (1 : ℝ) ≤ (egloL n) ^ (7 * q.Mfac) := one_le_pow₀ hLGe1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 4) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    dsimp only [B_inv]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  -- Extract regime bounds for `r`:
  have hElig : StkResIsEligible (RB2 := RB2) hn hm r := rk.2.1
  have hk0Lt : k₀ < k := rk.2.2.1
  have hkLeAct : k ≤ k_act := rk.2.2.2
  rcases hReg n hnReg hn hm r hElig with ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, hAllReg, hEarlyReg, hInvProd1⟩
  change m_hi + 2 ≤ n / certMassDen at hmGap
  change k₀ + m_hi ≤ N at hk0AddN
  change k₀ < k₁ at hk0Lt1
  change k₁ ≤ k_act at hk1LeAct
  change k_act ≤ k₀ + m_hi at hkActLe
  have hm₁LeMhi : m₁ ≤ m_hi := by dsimp only [m₁]; omega
  have hm₁LeR : (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) :=
    le_trans (Nat.cast_le.mpr hm₁LeMhi) (Nat.floor_le (Real.rpow_nonneg hnPos.le _))
  have hk0AddM1 : k₀ + m₁ ≤ N := by dsimp only [m₁]; omega
  have hk0LtN : k₀ < N := by omega
  have hk1LeN : k₁ ≤ N := le_trans hk1LeAct (le_trans hkActLe hk0AddN)
  have hk1SubLeMhi : k₁ - k₀ ≤ m_hi := by omega
  -- Extract `A_win`, `hAWin`, `hFNe`, and `SeqGridGoodDensAll` from `seqGrid_goodDens_of_not_gloFull`!
  let A_win := (Finset.range m₁).biUnion fun t => spec.A_cur (k₀ + t)
  have hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win := fun t c hc =>
    Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_range.mpr t.2, hc⟩
  have hNotGlo0 := hCovGlo (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀
    (hNotStop0 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) le_rfl)
  have hGDn := hGD n hnGd hn RB2 k₀ m₁ hm₁LeR hk0AddM1 hQSlLo
  have hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty := fun c hc =>
    (hGDn.2.2.1 pref₀ hNotGlo0.2.1 c hc).2
  -- Single-stage constancy: `spec.A_cur (k₀ + t) = spec.A_cur k₀` and `spec.pCell (k₀ + t) c = spec.pCell k₀ c`!
  obtain ⟨stK0, hStK0Eq⟩ := exists_stage_of_sup_entryTick (n := n) r.template.nonRootPlacedSlots
    (fun i => band3RegionResCell (r.template.region i)) hElig.2.2.1
  have hStgConst := singleStage_window_A_cur_const_and_mem (R0 := p.R0) (M_dir := M_dir) (RB2 := RB2) (k₀ := k₀) (m₁ := k₁ - k₀)
    hn hnDen p.C0 p.uMax p.eta1 stK0 hStK0Eq (by omega) (by omega)
  have hStg0A : spec.A_cur k₀ = unifiedStageActiveCells p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, by omega⟩).1; simpa only [add_zero] using this
  have hStg0P : spec.pCell k₀ = unifiedStagePCell p.R0 M_dir stK0 := by
    have := (hStgConst.1 ⟨0, by omega⟩).2; simpa only [add_zero] using this
  have hASub : A_win ⊆ spec.A_cur k₀ :=
    biUnion_range_subset_of_const spec.A_cur (unifiedStageActiveCells p.R0 M_dir stK0) k₀ m₁ (k₁ - k₀)
      (Nat.sub_le_sub_right hkLe1 k₀) hStg0A (fun t => (hStgConst.1 t).1)
  have hAWinEq : A_win = spec.A_cur k₀ := Finset.Subset.antisymm hASub
    (by have h0 : 0 < m₁ := by dsimp [m₁]; omega
        exact fun c hc => hAWin ⟨0, h0⟩ (by simpa using hc))
  -- Disjointness & fixed-size cardinality bounds `hCardHi`, `hCardLo`:
  have hDisjCells : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hCards := card_seqGridIdx_le_of_disjoint spec st₀ m₁ A_win hDisjCells
  have hm₁LeN : m₁ ≤ N := by omega
  have hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi :=
    le_trans hCards.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm₁LeN) _)
  have hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo :=
    le_trans hCards.2 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm₁LeN)) _)
  -- Envelopes: `early_band1_virt_env_k0_pos` (valid unconditionally!) and `concrete_thin_env`:
  let pVirtLo : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun _ _ => 0
  let pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l => min 1 (max 0 (spec.targetRate (k₀ + t.1) l))
  have hVE := early_band1_virt_env_k0_pos spec k₀ m₁
  let pThinHi := concretePThinHi p.C0 p.uMax p.eta1 n m₁
  have hTE := concrete_thin_env hn3 p.R0 M_dir RB2 k₀ m₁ hk0AddM1 p.C0_pos.le p.uMax_pos.le p.eta1_pos.le
  -- Upper-only grid parameters (`μ_hi c = (k₁ - k₀) * pCell k₀ c`, `R_rej = n`):
  let μ_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c => ((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c.1
  let μ_lo_min : ℝ := (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
  have hμMin2 : 2 ≤ μ_lo_min := by
    have hB := hNmu n hnMu
    have hPos : 0 < c_area / 20000 := by positivity
    have h1 : (20000 / c_area) * 2 ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) := by
      have hLn : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
      have hP1 : (20000 / c_area) * 2 ≤ (20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by
        have h20k : (0 : ℝ) ≤ 20000 / c_area := div_nonneg (by norm_num) hcAreaPos.le
        have h320 : (2 : ℝ) ≤ (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by nlinarith only [hLn, hLogGe1]
        exact (mul_le_mul_of_nonneg_left h320 h20k).trans_eq (by ring)
      linarith [pow_one (Real.log (n : ℝ)) ▸ hB]
    have h2 := mul_le_mul_of_nonneg_left h1 hPos.le
    have hEq : (c_area / 20000) * ((20000 / c_area) * 2) = 2 := by field_simp [hcAreaPos.ne']
    dsimp only [μ_lo_min]; linarith
  have hμLo : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win}, μ_lo_min ≤ μ_hi c := fun c => by
    have hP := hPCellLo k₀ (k₁ - k₀) hk1SubLeMhi (by omega) c.1 (hASub c.2)
    dsimp only [μ_lo_min, μ_hi]
    calc (c_area / 20000) * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1)
        = (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (c_area / 20000) := by ring
      _ ≤ ((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c.1 := mul_le_mul hk1Gap hP (by positivity) (Nat.cast_nonneg _)
  have hμDom : ∀ c : {c : PaperRefinedCell p.R0 // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ μ_hi c := fun c =>
    sum_if_const_active_le spec.A_cur spec.pCell (unifiedStageActiveCells p.R0 M_dir stK0)
      (unifiedStagePCell p.R0 M_dir stK0) k₀ m₁ (k₁ - k₀) (Nat.sub_le_sub_right hkLe1 k₀)
      hStg0A hStg0P hStgConst.1 c.1 (hASub c.2) (spec.hp0 k₀ c.1 (hASub c.2))
  let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ rk.1.2.2) k₀
  have hUP := seqGrid_upperOnly_params_discharge spec st₀ k₀ m₁ (N - k₀) hmLe A_win hAWin hFNe
    pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
    (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
    pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)
    (le_trans (by decide : 10 ≤ 100) hn100) μ_hi hμMin2 hμLo hμDom n
  -- Construct `L_lo, L_mid, p_c, hpc0, hpc1` with pure term proofs (ZERO `positivity` on concrete `spec.cellPts`)!
  let L_lo : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun _ => 0
  let L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ := fun c => Nat.ceil (16 * μ_hi c * ((n : ℝ) ^ (100 : ℕ)))
  let p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ := fun c =>
    1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))
  have hpc0 : ∀ c, 0 ≤ p_c c := fun c =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hnPos.le 100))
  have hpc1 : ∀ c, p_c c ≤ 1 := fun c => by
    dsimp only [p_c]
    have hF1 : (1 : ℝ) ≤ ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := Nat.one_le_cast.mpr (hFNe c.1 c.2).card_pos
    have hn100' : (1 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := one_le_pow₀ hn1
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hF1 hn100')
      (mul_nonneg (zero_le_one.trans hF1) (zero_le_one.trans hn100'))
  -- Verify `μ_grid.probOf (SeqGridFailEvent ...) ≤ p_coup = n^{-20}`!
  have hFailLe : (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1
      pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).probOf
      (SeqGridFailEvent hmLe (1 / 2 : ℝ) (fun _ => 0) (fun c => Nat.ceil (8 * μ_hi c))) ≤ p_coup := by
    refine le_trans hUP.1 ?_
    have hT1 : (m₁ : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * p_coup := by
      have hmLe2n : (m₁ : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (m₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₁LeN
        have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
        have h3 : certMass ≤ 2 := by unfold certMass; norm_num
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 hnPos.le))
      have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hExpArg : 21 * Real.log (n : ℝ) + Real.log 4 ≤ (n : ℝ) * Real.log 2 := by
        have hB := hNrej n hnRej; rw [Real.rpow_one, pow_one] at hB
        have h1 : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) ≤ (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) hLogPos.le) hB
        have hM := mul_le_mul_of_nonneg_right h1 hLog2Pos.le
        have hC : ((21 + Real.log 4) / Real.log 2) * Real.log (n : ℝ) * Real.log 2 = (21 + Real.log 4) * Real.log (n : ℝ) := by
          field_simp [hLog2Pos.ne']
        have hLog4 : Real.log 4 ≤ Real.log 4 * Real.log (n : ℝ) := le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hLogGe1
        linarith
      have hHalfPow : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            ← Real.exp_neg]; congr 1; ring
      have hRhs : (1 / 2 : ℝ) * p_coup / (2 * (n : ℝ)) = Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) := by
        dsimp only [p_coup]
        rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            show Real.exp (21 * Real.log (n : ℝ)) = Real.exp (20 * Real.log (n : ℝ)) * (n : ℝ) by
              rw [show 21 * Real.log (n : ℝ) = 20 * Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add, Real.exp_log hnPos],
            show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
        field_simp [(Real.exp_pos _).ne', hnPos.ne'] <;> ring
      calc (m₁ : ℝ) * (1 / 2 : ℝ) ^ n ≤ (2 * (n : ℝ)) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hmLe2n (by positivity)
        _ = (2 * (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log 2)) := by rw [hHalfPow]
        _ ≤ (2 * (n : ℝ)) * Real.exp (-(21 * Real.log (n : ℝ) + Real.log 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by rw [← hRhs]; field_simp [hnPos.ne']
    have hT2 : 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8)) ≤ (1 / 2 : ℝ) * p_coup := by
      have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
        exact_mod_cast Finset.card_le_card fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hc)).1
      have hArg : 20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4) ≤ μ_lo_min / 8 := by
        have hB := hNmu n hnMu; rw [pow_one] at hB
        have hPos : 0 < c_area / 20000 := by positivity
        have hM := mul_le_mul_of_nonneg_left hB hPos.le
        have hEq : (c_area / 20000) * ((20000 / c_area) * (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ)) =
            (320 + 16 * Real.log (4 * (K_ref : ℝ) + 4) + 2) * Real.log (n : ℝ) := by field_simp [hcAreaPos.ne']
        have hLn0 : 0 ≤ Real.log (4 * (K_ref : ℝ) + 4) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ref])
        have hLnMul : Real.log (4 * (K_ref : ℝ) + 4) ≤ Real.log (4 * (K_ref : ℝ) + 4) * Real.log (n : ℝ) := le_mul_of_one_le_right hLn0 hLogGe1
        dsimp only [μ_lo_min]; linarith
      have hExp : Real.exp (-(μ_lo_min / 8)) ≤ p_coup / (4 * (K_ref : ℝ) + 4) := by
        have hEq : p_coup / (4 * (K_ref : ℝ) + 4) = Real.exp (-(20 * Real.log (n : ℝ) + Real.log (4 * (K_ref : ℝ) + 4))) := by
          dsimp only [p_coup]
          rw [Real.rpow_def_of_pos hnPos, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 4 * (K_ref : ℝ) + 4),
              show Real.exp (Real.log (n : ℝ) * -20) = (Real.exp (20 * Real.log (n : ℝ)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
          field_simp [(Real.exp_pos _).ne']
        rw [hEq]; exact Real.exp_le_exp.mpr (by linarith)
      calc 2 * (A_win.card : ℝ) * Real.exp (-(μ_lo_min / 8))
          ≤ (2 * (K_ref : ℝ) + 2) * (p_coup / (4 * (K_ref : ℝ) + 4)) :=
            mul_le_mul (by linarith) hExp (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) * p_coup := by
            have h2Ne : (2 * (K_ref : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K_ref]
            rw [show 4 * (K_ref : ℝ) + 4 = 2 * (2 * (K_ref : ℝ) + 2) by ring, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h2Ne]; ring
    linarith
  -- Construct `pHi`:
  let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
  have hpHi0 : ∀ i, 0 ≤ pHi i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel
      (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) _).1
  -- Extract cell open-card tracking at `k₀` (`hQAcc0` and `hCellLo0`):
  have hQAcc0 : ∀ c ∈ spec.A_cur k₀,
      |((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c| ≤
        (n : ℝ) ^ (-(p.eta1 / 8)) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c := fun c hc => by
    have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN hc
    exact hOpA n hnOpA hn RB2 k₀ hk0LtN.le pref₀ hNotGlo0.2.1 c hcP.1 hcP.2.2.1 hcP.2.1 hcP.2.2.2
  have hCellLo0 : ∀ c ∈ spec.A_cur k₀,
      (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c ≤
        ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := fun c hc => by
    have h1 := (abs_le.mp (hQAcc0 c hc)).1
    have hPowLe : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 / 2 := by
      have h2 := hGDn.2.1
      have hExp : -(p.eta1 / 8) ≤ -δ := by
        dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
        have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
        linarith [p.eta1_pos]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (by linarith)
    have hQ0 : 0 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c :=
      concreteQRef_nonneg hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c
    have hMul := mul_le_mul_of_nonneg_right hPowLe hQ0
    linarith only [h1, hMul]
  -- Key early-window scaling bridge: `P_fac k₁ * stkResVScale r k₁ ≤ (C_eq / (c_cube * L_n^3)) * G`!
  set S1 := r.template.nonRootOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set P_fac1 : ℝ := (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i))) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region e.1)) e.2)
  set G : ℝ := stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k
  have hGPos : 0 ≤ G := by
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]
    have hGV0 : 0 ≤ stkResGV q r k := le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1
    have hPf0 : 0 ≤ (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) :=
      mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
        (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le)
    have hVS0 : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
      stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k
    positivity
  have hVS1LeK : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k := by
    unfold stkResVScale
    have hFl0 : 0 ≤ stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (concreteQSlCell_pos _ _ _ _ _).le) fun i _ => ?_)
      (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
        (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le))
    exact (concreteQSlCell_window_ratio hn3 M_dir RB2 k (k₁ - k) (by omega) _ (by
      have h1 : ((k₁ - k : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr (by omega)
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).2
  have hL3Ge : 16 * max (1 / c_cube) (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 := by
    have hEq : (egloL n) ^ 3 = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      unfold egloL; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul hLogPos.le]; congr 1; norm_num
    rw [hEq]; exact hNl3 n hnL3
  have hScale1ToG : P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁ ≤
      (C_eq / (c_cube * (egloL n) ^ 3)) * G := by
    have hCube1 : c_cube * (egloL n) ^ 3 ≤ stkResGV q r k₁ := (hEarlyReg k₁ hk0Lt1 le_rfl).1
    have hEqK := (hEarlyReg k hk0Lt hkLe1).2
    have hPf1Pos : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
    have hPf1Le : P_fac1 ≤ (C_eq / (c_cube * (egloL n) ^ 3)) *
        (stkResGV q r k * ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2))) := by
      have hDenPos : 0 < c_cube * (egloL n) ^ 3 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hDenPos]
      calc P_fac1 * (c_cube * (egloL n) ^ 3) = (c_cube * (egloL n) ^ 3) * P_fac1 := by ring
        _ ≤ stkResGV q r k₁ * P_fac1 := mul_le_mul_of_nonneg_right hCube1 hPf1Pos
        _ ≤ _ := hEqK
    have hVS1NN : 0 ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁ :=
      stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k₁
    calc P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁
        ≤ ((C_eq / (c_cube * (egloL n) ^ 3)) *
            (stkResGV q r k * ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
              (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)))) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k :=
          mul_le_mul hPf1Le hVS1LeK hVS1NN
            (mul_nonneg (by positivity) (mul_nonneg (le_trans (by positivity) (hAllReg k hk0Lt hkLeAct).2.2.1)
              (mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k hk0Lt hkLeAct).1 i hi).le)
                (Finset.prod_nonneg fun e he => ((hAllReg k hk0Lt hkLeAct).2.1 e he).le))))
      _ = (C_eq / (c_cube * (egloL n) ^ 3)) * G := by
          dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1, (hAllReg k hk0Lt hkLeAct).2.2.2.2]; ring
  -- Also `stkResVRef r k ≤ (1 / 16) * G` directly from `hEarlyReg`!
  have hVRefLe16 : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k ≤ (1 / 16 : ℝ) * G := by
    have hLeFull := (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).2
    have hCubeK : c_cube * (egloL n) ^ 3 ≤ stkResGV q r k := (hEarlyReg k hk0Lt hkLe1).1
    have h16 : (16 : ℝ) ≤ c_cube * (egloL n) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hL3Ge) hcCubePos.le
      have hEq : c_cube * (16 * (1 / c_cube)) = 16 := by field_simp [hcCubePos.ne']
      linarith
    have hVSF0 : 0 ≤ stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k :=
      le_trans (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).1 hLeFull
    dsimp only [G]; rw [(hAllReg k hk0Lt hkLeAct).2.2.2.1]
    have hM := mul_le_mul_of_nonneg_right (le_trans h16 hCubeK) hVSF0
    linarith
  -- `qSl` window stability between `k₀` and `k₁`:
  have hQSlWin1 : ∀ c : PaperRefinedCell p.R0,
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k₁ c := fun c =>
    (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ (k₁ - k₀) (by omega) c (by
      have h1 : ((k₁ - k₀ : ℕ) : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr hk1SubLeMhi
      have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ)) := by
        unfold certAlphaDiscDerivMax certAlphaDiscStepLip; have := p.C0_pos; have := p.uMax_pos; have := p.eta1_pos; positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hB0) (le_trans (le_trans hQslSmall (min_le_left _ _)) (by norm_num)))
      k₁ (by omega) (by omega)).1
  -- `P_old / P_new` partition, `hLive`, `hPtFac`, `hWitSum`:
  let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
    r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
  let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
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
      k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := by
    intro i hi hNotO
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2.1
    by_cases hPl : r.template.isPlaced i = true
    · have hiMem : i ∈ r.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩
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
    · have hiOp : i ∈ r.template.nonRootOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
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
  -- Per-point `pHi` upper bound on `P_new` (`K_fac`!) and uniform Band-1 witness sum (`C_b1_tot * (k₁ - k₀) / n`!):
  have hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
      x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj x hxA hxCell => by
    set c := band3RegionResCell (r.template.region (midSlot j))
    have hcA : c ∈ A_win := by
      rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c', hc'A⟩, hxC'⟩
      have hEq : c' = c := (Finset.mem_filter.mp (Finset.mem_inter.mp hxC').2).2.symm.trans (Finset.mem_filter.mp hxCell).2
      exact hEq ▸ hc'A
    have hxF : x ∈ st₀.openSet ∩ spec.cellPts c := Finset.mem_inter.mpr ⟨(mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA |>.elim fun c' h => (Finset.mem_inter.mp h).1, hxCell⟩
    have hEqP := pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxF hxA
    rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]; rw [hEqP]
    have hUp := hUP.2 ⟨c, hcA⟩ ⟨x, hxF⟩
    have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk0LtN (hASub hcA)
    have hCardPos : 0 < (paperRefinedCellPts hn p.R0 M_dir c).card := Finset.card_pos.mpr ⟨x, hxCell⟩
    have hArea := hAreaAcc c hcProp.1 hCardPos.ne'
    have hConsC := stkGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (by simp [midSlot])
    have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) c hcProp.2.2.1
    have hEntC : paperRefinedCellEntryTick n p.R0 c = k₀ := hNewEqK0 j hj
    have hk1LeEx : k₁ ≤ paperRefinedCellExitTick n p.R0 c :=
      calc k₁ ≤ k₀ + (k₁ - k₀) := by omega
        _ ≤ k₀ + m_hi := Nat.add_le_add_left hk1SubLeMhi k₀
        _ ≤ k₀ + n / certMassDen := Nat.add_le_add_left (le_trans (Nat.le_add_right m_hi 2) hmGap) k₀
        _ = paperRefinedCellEntryTick n p.R0 c + n / certMassDen := by rw [hEntC]
        _ ≤ paperRefinedCellExitTick n p.R0 c := hGapI
    have hRat := (single_stage_pCell_ratio_approx hn hM hk1LeN hcProp.1 hArea.1 hcProp.2.2.1 hConsC
      hEntC hk0Lt1.le hk1LeEx hk0LtN (by positivity) (le_trans hCareaSmall (min_le_left _ _))
      (by positivity) (by
        have hExp : -(p.eta1 / 8) ≤ -δ := by
          dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
          have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
          linarith [p.eta1_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) (le_trans hGDn.2.1 (by norm_num)))
      hArea.2 (hQAcc0 c (hASub hcA)) hCardPos).2
    have hBetaProd : (0.225 * certEpsDir) ^ D ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := by
      rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
        betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBetaCap k₀ hk0LtN.le d (c.band1Band d))
    have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
    have h13 : 1 + 3 * (C_area / (n : ℝ) + (n : ℝ) ^ (-(p.eta1 / 8))) ≤ 2 := by
      have h1 : C_area / (n : ℝ) ≤ 1 / 4 := le_trans hCareaSmall (min_le_left _ _)
      have h2 : (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 / 16 := by
        have hExp : -(p.eta1 / 8) ≤ -δ := by
          dsimp only [δ, γ]; have : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
          have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by rw [div_div]; exact div_le_div_of_nonneg_left p.eta1_pos.le (by norm_num) (by linarith)
          linarith [p.eta1_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 hExp) hGDn.2.1
      linarith
    have hIdealLe : (concreteRhoCell n k₁ c / (n : ℝ)) /
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
        (1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by
      have hBtPos : 0 < (0.225 * certEpsDir) ^ D := by unfold certEpsDir; positivity
      calc _ ≤ (concreteRhoCell n k₁ c / (n : ℝ)) / ((0.225 * certEpsDir) ^ D * concreteQSlCell hn M_dir RB2 k₀ c) :=
            div_le_div_of_nonneg_left (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (by positivity)
              (mul_le_mul_of_nonneg_right hBetaProd hQPos.le)
        _ = _ := by field_simp [hBtPos.ne', hQPos.ne', hnPos.ne']
    have hKGe : 34 / ((0.225 * certEpsDir) ^ D) ≤ K_fac := le_trans (le_max_left _ _) (le_max_right _ _)
    calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxF⟩⟩)
        ≤ 17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) := by
          dsimp only [μ_hi] at hUp; linarith [show 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) =
            17 * ((((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ)) by ring]
      _ ≤ 17 * (2 * ((1 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c)) := by
          have hStep := le_trans hRat (mul_le_mul_of_nonneg_right h13 (by
            have : 0 < ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d) := Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _
            exact div_nonneg (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le) (mul_nonneg this.le hQPos.le)))
          exact mul_le_mul_of_nonneg_left (le_trans hStep (mul_le_mul_of_nonneg_left hIdealLe (by norm_num))) (by norm_num)
      _ = (34 / ((0.225 * certEpsDir) ^ D)) * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c := by ring
      _ ≤ K_fac * (concreteRhoCell n k₁ c / (n : ℝ)) / concreteQSlCell hn M_dir RB2 k₀ c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKGe (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hQPos.le
  -- Uniform Band-1 candidate witness sum `≤ C_b1_tot * ((k₁ - k₀) / n)` via `sum_pWit_band1Line_le`:
  have hWitSumUnif : ∀ (l : PaperBand1LineIdx n p.R0) (excl : Finset (Fin n × Fin n)),
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
      C_b1_tot * (((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ)) := fun l excl => by
    let pWit : SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ → ℝ := fun w =>
      if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0
    have hEqS : (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) =
        ∑ w ∈ (seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win), pWit w := by
      rw [← Finset.sum_attach ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win))]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [pWit]; rw [dif_pos (Finset.mem_filter.mp w.2).2]
    rw [hEqS]
    refine sum_pWit_band1Line_le hn3 hM hDiv80k hMSize hk0LtN A_win hASub hFNe hInv1_0
      (fun t d b _ ht => hBetaCap t (le_trans ht hk0AddM1) d b)
      (fun c hc hNe => ⟨(hAreaAcc c hc hNe).1, le_trans (hAreaAcc c hc hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩)
      hCellLo0
      (fun l' c hc hl => card_openCell_inter_band1Line_le_of_not_b1 hn3 hk0LtN hNotGlo0.2.2
        (fun d b => hBetaCap k₀ hk0LtN.le d b) c (hASub hc) l' hl)
      pWit (fun w => by dsimp only [pWit]; split_ifs; exact hpHi0 _; exact le_rfl)
      (K_pt := 17) (K_v := 1) (m_eff := ((k₁ - k₀ : ℕ) : ℝ)) (by norm_num) zero_le_one (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by dsimp [m₁]; omega)) ?_ ?_ l excl |> fun h => by simpa only [one_mul] using h
    · intro c hc x hx
      have hxA : x ∈ seqGridActiveOpen spec st₀ A_win := Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
      dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (m₁ := m₁) (Sum.inl x) from hxA)]
      rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]
      dsimp only [pHi]
      rw [pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hc⟩ x hx hxA]
      exact hUP.2 ⟨c, hc⟩ ⟨x, hx⟩
    · intro t l'
      dsimp only [pWit]; rw [dif_pos (show seqGridWitActive spec st₀ A_win (Sum.inr (t, l')) from trivial)]
      dsimp only [pHi, Function.comp_apply, hiWitCoord]; rw [Equiv.symm_apply_apply]
      change 1 - (1 - 0) * (1 - min 1 (max 0 (spec.targetRate (k₀ + t.1) l'))) ≤ 1 * spec.targetRate (k₀ + t.1) l'
      have hTgt0 : 0 ≤ spec.targetRate (k₀ + t.1) l' := by
        change 0 ≤ concreteTargetRateGen _ _ _ M_dir n p.R0 (k₀ + t.1) l'
        unfold concreteTargetRateGen band1BlockTargetRateGen
        exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le (mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le hnPos.le)
      rw [sub_zero, one_mul, sub_sub_cancel, one_mul, max_eq_right hTgt0]
      exact min_le_right _ _
  -- Empty lower polynomials `H_lo ≡ ∅`, `E_lo ≡ 0`, `E'_lo ≡ 0`:
  let H_lo : Fin (8 + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) := fun _ => ∅
  let w_lo : Fin (8 + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ := fun _ _ => 0
  let E_lo : Fin (8 + 1) → ℝ := fun _ => 0
  let E'_lo : Fin (8 + 1) → ℝ := fun _ => 0
  have hLoSand : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
        (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
        pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
      ¬ stkResRetired r k (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
      ¬ SeqGridFailEvent hmLe (1 / 2 : ℝ) (fun _ => 0) (fun c => Nat.ceil (8 * μ_hi c)) s →
      hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
        (∑ j : Fin 8, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
      stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
        (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) := fun s _ _ _ _ => by
    simp only [H_lo, hypergraphPoly, Finset.sum_empty, Finset.sum_const_zero, sub_zero]
    unfold stkResWinVPref stkResRawCount
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Shared KV deviation helper for ANY `E, E' ≥ 0` with `E ≤ (C_early_tot * C_eq / (c_cube * L_n^3)) * G`
  -- and `E' ≤ C_ep_base * (egloL n)^{7 * q.Mfac} * n^{-p.eta1 / 12} * (C_eq / (c_cube * L_n^3)) * G`:
  have hKvEarly : ∀ (E E' : ℝ), 0 ≤ E → 0 ≤ E' →
      E ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G →
      E' ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G →
      kvConst d * Real.sqrt (E * E') * lam ^ d ≤ (1 / 36 : ℝ) * G := fun E E' hE0 hE'0 hEB hE'B => by
    have hL3Ge1 : (1 : ℝ) ≤ (egloL n) ^ 3 := one_le_pow₀ hLGe1
    have hC1 : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ C_early_tot * C_eq / c_cube :=
      div_le_div_of_nonneg_left (by positivity) hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
    have hC2 : C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3)) ≤ C_early_tot * C_eq / c_cube := by
      have hEpLe : C_ep_base ≤ C_early_tot := hCepLeEarly ()
      have h1 : C_eq / (c_cube * (egloL n) ^ 3) ≤ C_eq / c_cube :=
        div_le_div_of_nonneg_left hCeqPos.le hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
      exact (mul_le_mul hEpLe h1 (by positivity) hCearlyPos.le).trans_eq (by ring)
    have hLog7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (16 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (8 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
        _ = (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
    have hProd : E * E' ≤ ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
      have hRpowSq : ((n : ℝ) ^ (-(p.eta1 / 24))) ^ 2 = (n : ℝ) ^ (-(p.eta1 / 12)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p.eta1 / 24))) 2, ← Real.rpow_mul hnPos.le]; congr 1; push_cast; ring
      have hLogSq : ((Real.log (n : ℝ)) ^ (4 * q.Mfac)) ^ 2 = (Real.log (n : ℝ)) ^ (8 * q.Mfac) := by
        rw [← pow_mul]; congr 1; ring
      have hE'Step : E' ≤ (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by
        have hA : (C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) ≤
            (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC2 hLog7 (pow_nonneg hLPos.le _) (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) hcCubePos.le))
            (mul_nonneg (Real.rpow_nonneg hnPos.le _) hGPos)
        calc E' ≤ C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G := hE'B
          _ = (C_ep_base * (C_eq / (c_cube * (egloL n) ^ 3))) * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) := by ring
          _ ≤ (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 12)) * G) := hA
          _ = (C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G := by ring
      calc E * E' ≤ ((C_early_tot * C_eq / c_cube) * G) *
              ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (8 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * G) :=
            mul_le_mul (le_trans hEB (mul_le_mul_of_nonneg_right hC1 hGPos)) hE'Step hE'0
              (mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) hcCubePos.le) hGPos)
        _ = ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hLogSq, hRpowSq]; ring
    have hSqrt := le_trans (Real.sqrt_le_sqrt hProd) (by rw [Real.sqrt_sq (by positivity)])
    have hLamEq : lam ^ d = ((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d := by dsimp only [lam]; rw [mul_pow]
    have hKvB := hNkv n hnKv
    have hKVPos : 0 ≤ kvConst d := kvConst_nonneg d
    calc kvConst d * Real.sqrt (E * E') * lam ^ d
        ≤ kvConst d * ((C_early_tot * C_eq / c_cube) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 24)) * G) *
            (((2 * (d : ℝ) + 20) ^ d) * (Real.log (n : ℝ)) ^ d) := by
          rw [hLamEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hKVPos) (by positivity)
      _ = (1 / 36 : ℝ) * ((36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) *
            (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac)) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by rw [pow_add]; ring
      _ ≤ (1 / 36 : ℝ) * (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 24)) * G := by
          have h1 : (36 * kvConst d * ((2 * (d : ℝ) + 20) ^ d) * (C_early_tot * C_eq / c_cube)) * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤
              C_kv_e * (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by
            dsimp only [C_kv_e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hKVPos) (pow_nonneg (by positivity) d))) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h1 hKvB) (by norm_num)) (Real.rpow_nonneg hnPos.le _)) hGPos
      _ = (1 / 36 : ℝ) * G := by
          rw [mul_assoc ((1 / 36 : ℝ)), ← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Extract `hHS0` and `hPreExt0` at `k₀`:
  have hHSPE0 := hCovHSPE (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀
    (hNotStop0 (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) le_rfl)
  -- Shared `m_micro² / RB2 * B_inv` bound:
  have hL70 : 0 ≤ (egloL n) ^ (7 * q.Mfac) := pow_nonneg hLPos.le _
  have hBinv0 : 0 ≤ B_inv := mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two hCrat0) _) hL70) (Real.rpow_nonneg hnPos.le _)
  have hMicroBinv0 : 0 ≤ ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv := mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hBinv0
  have hMicroBinv : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv ≤
      8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) := by
    have hExp : (n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4) = (n : ℝ) ^ (-(p.eta1 / 12)) := by
      rw [← Real.rpow_add hnPos]; congr 1; ring
    calc ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv
        ≤ (8 * (n : ℝ) ^ (-(p.eta1 / 3))) * B_inv := mul_le_mul_of_nonneg_right hMicroSqDiv (by positivity)
      _ = 8 * (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * ((n : ℝ) ^ (-(p.eta1 / 3)) * (n : ℝ) ^ (p.eta1 / 4)) := by
            dsimp only [B_inv]; ring
      _ = _ := by rw [hExp]
  have hPfac1VS1NN : 0 ≤ P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁ := by
    have hPf10 : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
      (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
    exact mul_nonneg hPf10 (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r k₁)
  have hEarly16 : (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G ≤ (1 / 16 : ℝ) * G := by
    have h16 : 16 * (C_early_tot * C_eq / c_cube) ≤ (egloL n) ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hL3Ge
    have hDiv : C_early_tot * C_eq / (c_cube * (egloL n) ^ 3) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have hM := mul_le_mul_of_nonneg_left h16 hcCubePos.le
      have hC : c_cube * (16 * (C_early_tot * C_eq / c_cube)) = 16 * (C_early_tot * C_eq) := by field_simp [hcCubePos.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hDiv hGPos
  have hEpToEarly : C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ C_early_tot := by
    have hEpLe : C_ep_base ≤ C_early_tot := hCepLeEarly ()
    have hKv := hNkv n hnKv
    have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by
      calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (2 * (d + 4 * q.Mfac)) := pow_le_pow_right₀ hLGe1 (by omega)
        _ = ((egloL n) ^ 2) ^ (d + 4 * q.Mfac) := by rw [pow_mul]
        _ = (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
    have hCkv1 : (1 : ℝ) ≤ C_kv_e := by
      dsimp only [C_kv_e]
      have h1 : (1 : ℝ) ≤ kvConst d := one_le_kvConst_of_pos (by dsimp only [d]; omega)
      have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 20) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ C_early_tot * C_eq / c_cube + 1 := by linarith [show 0 ≤ C_early_tot * C_eq / c_cube by positivity]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2) h3
    have hRpowLe1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
      have h1 : (Real.log (n : ℝ)) ^ (d + 4 * q.Mfac) ≤ (n : ℝ) ^ (p.eta1 / 24) :=
        le_trans (le_mul_of_one_le_left (by positivity) hCkv1) hKv
      have h2 : (n : ℝ) ^ (p.eta1 / 24) * (n : ℝ) ^ (-(p.eta1 / 12)) ≤ 1 := by
        rw [← Real.rpow_add hnPos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [p.eta1_pos])
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnPos.le _)) h2
    calc C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))
        = C_ep_base * ((egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) := by ring
      _ ≤ C_ep_base * 1 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hL7 (Real.rpow_nonneg hnPos.le _)) hRpowLe1) hCep0
      _ = C_ep_base := mul_one _
      _ ≤ C_early_tot := hEpLe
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
  -- Helper: on any positive-probability sample `s`, `k ≤ prefixStop` implies `SeqGridGoodDensAll hmLe (1/2) s`!
  have hGoodOfStop : ∀ s : SeqGridSample spec st₀ n k₀ m₁ (N - k₀) A_win L_lo L_mid,
      0 < (seqGridProbSpace spec st₀ n k₀ m₁ (N - k₀) A_win hAWin hFNe L_lo L_mid p_c hpc0 hpc1
        pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
        (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
        pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2)).prob s →
      k ≤ prefixStop rStop (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) →
      SeqGridGoodDensAll hmLe (1 / 2 : ℝ) s := fun s hPosS hStop => by
    have hG := hGDn.2.2.2 pref₀ n (N - k₀) hmLe hAWin hFNe L_lo L_mid p_c hpc0 hpc1
      pVirtLo pVirtDel (fun t l => (hVE.1 t l).1) (fun t l => (hVE.1 t l).2)
      (fun t l => (hVE.2.1 t l).1) (fun t l => (hVE.2.1 t l).2)
      pThinHi (fun t v => (hTE.1 t v).1) (fun t v => (hTE.1 t v).2) s hPosS
      (fun t => by
        have hNotR : ¬ rStop ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩
            (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st))
              ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩) :=
          stkSeq_not_rule_of_lt_prefixStop rStop _ (by have := t.2; omega) (lt_of_lt_of_le (by change k₀ + t.1 < k; dsimp [m₁] at t; omega) hStop)
        have hGlo := hCovGlo ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩ _ hNotR
        exact ⟨hGlo.1, hGlo.2.1⟩)
      hNotGlo0.2.1 hPos0
      (fun j hj => (hCovGlo j _ (hNotStop0 j (Fin.le_iff_val_le_val.mpr hj))).1)
    intro t
    have hGt := hG t
    exact ⟨hGt.1, hGt.2.1, fun c hc => ⟨(hGt.2.2 c hc).1,
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hGDn.2.1]) (Nat.cast_nonneg _)) (hGt.2.2 c hc).2⟩⟩
  -- Split on `k₀ = 0` vs `k₀ > 0`!
  by_cases hk0Z : k₀ = 0
  · as_aux_lemma => -- **CASE 1: `k₀ = 0`** (`st₀ = initFullState`, `P_old = ∅`, `m_l1 = S1.card`, `I_prom = ∅`)!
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
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) :=
      fun f => P_new.image fun j => f (midSlot j)
    let reqLine1 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → PaperBand1LineIdx n p.R0 :=
      fun f e => band1LineOfPtDir (s1Dir e) (f (s1Slot e))
    let exclPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 → Finset (Fin n × Fin n) :=
      fun f e => {f (s1Slot e)}
    have hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d := fun f _ => by
      have h1 : (placedNewPts f).card ≤ r.template.nonRootPlacedSlots.card := by
        rw [hPlEq, hPoldEmp, Finset.empty_union, Finset.card_image_of_injective _ hMidInj]
        exact Finset.card_image_le
      dsimp only [d, m_l1]; omega
    let candWit : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) × (Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop :=
      fun fw => (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
        (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw => pairAct (fw.1, fw.2)
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter fun w => ¬ Function.Injective w).filter
      fun fw => pairAct (fw.1, fw.2)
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
    -- Witness sum bound `≤ K_fac * concreteBeta1Cell k₁` at `k₀ = 0`:
    have hWitSumK1 : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), f ∈ Base →
        (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter
            (seqGridWitActive spec st₀ A_win)).attach,
          pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
        K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := fun e f _ => by
      have hU := hWitSumUnif (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
      rw [hk0Z, Nat.sub_zero] at hU
      have hB1Lo := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN
        (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)).1
      have hKGe : C_b1_tot / certBeta1LoConst ≤ K_fac := le_trans (le_max_right _ _) (le_max_right _ _)
      have hCb0 : 0 ≤ C_b1_tot := hCb10
      have hLoPos := certBeta1LoConst_pos
      calc _ ≤ C_b1_tot * ((k₁ : ℝ) / (n : ℝ)) := hU
        _ = (C_b1_tot / certBeta1LoConst) * (certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ))) := by field_simp [hLoPos.ne']
        _ ≤ K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) :=
            mul_le_mul hKGe hB1Lo (by positivity) (by linarith [le_max_left 1 (max (34 / ((0.225 * certEpsDir) ^ D)) (C_b1_tot / certBeta1LoConst))])
    -- `H_hi 0` empty-set bound `≤ C_e0_base * (P_fac1 * stkResVScale r k₁)`:
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_base * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := by
      rw [hCompPE0 pHi ∅, Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]
      simp only [Finset.sdiff_empty, one_mul]
      have hEdgeProd : ∀ fw ∈ I_dist,
          (∏ i ∈ edgeFW fw, pHi i) =
            (∏ j ∈ P_new.attach, if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) h) else 0) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0) := by
        intro fw hfw
        rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨hPA, hWA⟩⟩
        rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        have hfG := hfB
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
        have hR0Gt := (Finset.mem_filter.mp hfG).2.2.2.2.1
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
        let S_p := P_new.attach.image fun j =>
          hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA (fw.1 (midSlot j.1)) (Finset.mem_image_of_mem _ j.2))
        let S_w := (Finset.univ : Finset (Fin m_l1)).image fun e =>
          hiWitCoord spec st₀ m₁ A_win (fw.2 e) (hWA e)
        have hEqEd : edgeFW fw = S_p ∪ S_w := by
          ext a; dsimp only [edgeFW, seqGridHiEdge, S_p, S_w]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, ?_⟩
              rw [dif_pos huA]; simp_rw [← hjEq]
            · right; refine ⟨e, ?_⟩; rw [dif_pos heA]
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩,
                hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
              rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
            · right; refine ⟨e, hWA e, ?_⟩; rw [dif_pos (hWA e)]
        have hDisjSW : Disjoint S_p S_w := Finset.disjoint_left.mpr fun a ha1 ha2 => by
          rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨e, _, hEq⟩
          exact hiPtCoord_ne_hiWitCoord _ _ (hPtNeW j.1 j.2 e) hEq.symm
        rw [hEqEd, Finset.prod_union hDisjSW]
        congr 1
        · dsimp only [S_p]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
          exact Finset.prod_congr rfl fun j _ => by rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
        · dsimp only [S_w]
          rw [Finset.prod_image (fun e₁ _ e₂ _ h => hwInj (hiWitCoord_injective _ _ h))]
          exact Finset.prod_congr rfl fun e _ => by rw [dif_pos (hWA e)]
      refine (Finset.sum_congr rfl hEdgeProd).trans_le ?_
      have hSubPi : I_dist ⊆ Base.sigma fun f => Fintype.piFinset fun e : Fin m_l1 =>
          (candWit f e).filter (seqGridWitActive spec st₀ A_win) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hSig, ⟨_, hWA⟩⟩
        rcases Finset.mem_sigma.mp hSig with ⟨hfB, hwD⟩
        exact Finset.mem_sigma.mpr ⟨hfB, Fintype.mem_piFinset.mpr fun e =>
          Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts hwD).1) e, hWA e⟩⟩
      have hSumLe : (∑ fw ∈ I_dist,
            (∏ j ∈ P_new.attach, if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) h) else 0) *
            (∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (fw.2 e) then pHi (hiWitCoord spec st₀ m₁ A_win (fw.2 e) h) else 0)) ≤
          ∑ f ∈ Base, (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
            (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubPi fun _ _ _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
          (Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)) ?_
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun f hfB => ?_
        dsimp only
        refine le_trans (le_of_eq (Finset.mul_sum
          (Fintype.piFinset fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
          (fun s => ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (s e) then pHi (hiWitCoord spec st₀ m₁ A_win (s e) h) else 0)
          (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0)).symm) ?_
        have hPtLe : (∏ j ∈ P_new.attach, if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then pHi (hiPtCoord spec st₀ m₁ A_win (f (midSlot j.1)) h) else 0) ≤
            ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
          rw [← Finset.prod_attach P_new]
          refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun j _ => ?_
          split_ifs with hA
          · have hfReg : f (midSlot j.1) ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j.1))) :=
              band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfB).2.2.2.1 (midSlot j.1) (by simp [midSlot]))
            have hPF := hPtFac j.1 j.2 (f (midSlot j.1)) hA hfReg
            rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF
            exact hPF
          · exact mul_nonneg hKfac0
              (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
        have hWLe : (∑ w ∈ Fintype.piFinset (fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
              ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) ≤
            ∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := by
          have hFac : (∑ w ∈ Fintype.piFinset (fun e : Fin m_l1 => (candWit f e).filter (seqGridWitActive spec st₀ A_win)),
                ∏ e : Fin m_l1, if h : seqGridWitActive spec st₀ A_win (w e) then pHi (hiWitCoord spec st₀ m₁ A_win (w e) h) else 0) =
              ∏ e : Fin m_l1, ∑ w ∈ (candWit f e).filter (seqGridWitActive spec st₀ A_win),
                if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0 :=
            (Finset.prod_univ_sum (fun e => (candWit f e).filter (seqGridWitActive spec st₀ A_win))
              (fun _ w => if h : seqGridWitActive spec st₀ A_win w then pHi (hiWitCoord spec st₀ m₁ A_win w h) else 0)).symm
          rw [hFac]
          refine Finset.prod_le_prod₀ (fun e _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl) fun e _ => ?_
          rw [← Finset.sum_attach ((candWit f e).filter (seqGridWitActive spec st₀ A_win))]
          have hEqA : (∑ w ∈ ((candWit f e).filter (seqGridWitActive spec st₀ A_win)).attach,
              if h : seqGridWitActive spec st₀ A_win w.1 then pHi (hiWitCoord spec st₀ m₁ A_win w.1 h) else 0) =
              ∑ w ∈ ((candWit f e).filter (seqGridWitActive spec st₀ A_win)).attach,
                pHi (hiWitCoord spec st₀ m₁ A_win w.1 (Finset.mem_filter.mp w.2).2) :=
            Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
          rw [hEqA]; exact hWitSumK1 e f hfB
        exact mul_le_mul hPtLe hWLe
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs; exact hpHi0 _; exact le_rfl)
          (Finset.prod_nonneg fun _ _ => mul_nonneg hKfac0
            (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      refine le_trans hSumLe ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hKfac1 : (1 : ℝ) ≤ K_fac := le_max_left _ _
      have hPlProd : (∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) =
          K_fac ^ r.template.nonRootPlacedSlots.card *
            ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i)))) := by
        have hPlEq' : r.template.nonRootPlacedSlots = P_new.image (midSlot (m := r.pathLen)) := by
          ext i; rw [hPlEq, hPoldEmp, Finset.empty_union]
        have hCardP' : r.template.nonRootPlacedSlots.card = P_new.card := by
          rw [hPlEq', Finset.card_image_of_injective _ hMidInj]
        have hImg1 : (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) = ∏ _j ∈ P_new, (1 : ℝ) / (n : ℝ) :=
          (Finset.prod_congr hPlEq' fun _ _ => rfl).trans (Finset.prod_image fun _ _ _ _ h => hMidInj h)
        have hImg2 : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i))) =
            ∏ j ∈ P_new, concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) :=
          (Finset.prod_congr hPlEq' fun _ _ => rfl).trans (Finset.prod_image fun _ _ _ _ h => hMidInj h)
        rw [hCardP', hImg1, hImg2, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun j _ => by ring
      have hS1Prod : (∏ e : Fin m_l1, K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
          K_fac ^ S1.card * ∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region e.1)) e.2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [← Finset.prod_attach S1]
        exact Fintype.prod_equiv eS1 _ _ fun e => rfl
      have hQ1Lo : (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤
          ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k₁ (band3RegionResCell (r.template.region i)) := by
        have hOpLe : r.template.nonRootOpenSlots.card ≤ 2 * p.Mstk + 1 :=
          le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 r.len.2) 1)
        calc (1 / 2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (1 / 2 : ℝ) ^ r.template.nonRootOpenSlots.card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hOpLe
          _ = ∏ _i ∈ r.template.nonRootOpenSlots, (1 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
              have hW := hQSlWin1 (band3RegionResCell (r.template.region i))
              rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, mul_one] at hW; exact hW
      have hBaseLeVS : (Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) ≤
          (2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁ := by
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
      have hPf10 : 0 ≤ P_fac1 := mul_nonneg (Finset.prod_nonneg fun i hi => ((hAllReg k₁ hk0Lt1 hk1LeAct).1 i hi).le)
        (Finset.prod_nonneg fun e he => ((hAllReg k₁ hk0Lt1 hk1LeAct).2.1 e he).le)
      have hCe0 : (2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac ≤ C_e0_base := le_max_left _ _
      rw [hPlProd, hS1Prod]
      calc (Base.card : ℝ) *
            ((K_fac ^ r.template.nonRootPlacedSlots.card *
                ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                  (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k₁ (band3RegionResCell (r.template.region i))))) *
              (K_fac ^ S1.card * ∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region e.1)) e.2))
          = (K_fac ^ r.template.nonRootPlacedSlots.card * K_fac ^ S1.card) *
              ((Base.card : ℝ) * (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ))) * P_fac1 := by dsimp only [P_fac1]; ring
        _ ≤ (K_fac ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) * P_fac1 := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul hKPow hBaseLeVS (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)) (pow_nonneg hKfac0 _)) hPf10
        _ = ((2 : ℝ) ^ (2 * p.Mstk + 1) * K_fac ^ q.Mfac) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := by ring
        _ ≤ C_e0_base * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := mul_le_mul_of_nonneg_right hCe0 hPfac1VS1NN
    -- `H_hi 0` nonempty-`A` bound via `stk_base_partialExpect_nonempty_le`:
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _)
            (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 hCstk1_0 q hQD hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 r hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          s1Slot s1Dir hS1Mem hS1Inj Base (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i hi => by
            dsimp only [IsSlotActiveAt]; split_ifs with hO
            · rcases hO with ⟨j, hj, _⟩; exact absurd hj (hPoldEmp ▸ Finset.notMem_empty j)
            · change f i ∈ st₀.openSet; rw [hSt0Eq]; exact Finset.mem_univ _⟩)
          pHi hpHi0 (K_fac := K_fac) (le_max_left _ _) hPtFac hWitSumK1 hBinv1
          ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A hANE
        have hIeq : I_dist = (Base.sigma fun f => distinctWitTuples (candWit f)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist, Finset.mem_filter, pairAct, placedNewPts]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hEdEq : ∀ fw ∈ I_dist, edgeFW fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin m_l1) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw hfw => by
          rcases (Finset.mem_filter.mp hfw).2 with ⟨hPA, hWA⟩
          ext a; dsimp only [edgeFW, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
          constructor
          · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
              refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩
              rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
            · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩
              rw [dif_pos hjA, dif_pos hjA]; rfl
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
          ext fw; simp only [Finset.mem_filter, ← hIeq]
          exact and_congr_right fun hfw => by rw [hEdEq fw hfw]
        rw [hSumEq]
        have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hMfac1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
        have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10]
        refine le_trans hB ?_
        have hStep1 := stkSeq_base_ne_step1 (Mfac := q.Mfac) (by have := q.Mfac_ge_66; omega) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfac1VS1NN
        exact (le_of_eq (by ring)).trans (hM.trans_eq (by dsimp only [C_ep_base]; ring))
    -- `H_hi 1` (`I_diag`) bounds via `stk_diag_partialExpect_le` (substituting `hSt0Eq : st₀ = initFullState`!):
    have hDiagB : (partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (1 / 16 : ℝ) * G ∧
        partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G) ∧
        (∀ A, A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
          C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁)) := by
      have hPtMax0 : ∀ (x : Fin n × Fin n) (hxA : x ∈ seqGridActiveOpen spec st₀ A_win),
          pHi (hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ) := fun x hxA => by
        rcases (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hxA with ⟨⟨c, hcA⟩, hxC⟩
        have hEqP := pHi_hiPtCoord_eq hDisjCells L_lo L_mid p_c pVirtLo pVirtDel pThinHi ⟨c, hcA⟩ x hxC hxA
        rw [show hiWitCoord spec st₀ m₁ A_win (Sum.inl x) hxA = hiPtCoord spec st₀ m₁ A_win x hxA from rfl]; dsimp only [pHi]; rw [hEqP]
        have hUp := hUP.2 ⟨c, hcA⟩ ⟨x, hxC⟩
        have hPtW := pCell_ptWt_le_div_n2_qSl hn3 hM hDiv80k hMSize hk0LtN
          (fun c' hc' hNe => ⟨(hAreaAcc c' hc' hNe).1, le_trans (hAreaAcc c' hc' hNe).2 (le_trans hCareaSmall (min_le_left _ _))⟩)
          (fun d b => hBetaCap k₀ hk0LtN.le d b)
          hCellLo0 (by norm_num : (0 : ℝ) ≤ 17) (Nat.cast_nonneg (k₁ - k₀)) c (hASub hcA) (hFNe c hcA)
        dsimp only at hPtW
        rw [show concreteQSlCell hn M_dir RB2 k₀ c = 1 by rw [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2], mul_one] at hPtW
        change 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ (17 * C_pt * ((k₁ - k₀ : ℕ) : ℝ)) / ((n : ℝ) ^ 2) at hPtW
        have hγPos' : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
        have hk1LeN' : ((k₁ - k₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          have : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
              _ = (n : ℝ) := Real.rpow_one _
          exact le_trans (Nat.cast_le.mpr hk1SubLeMhi) (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _)) this)
        calc seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨⟨c, hcA⟩, ⟨x, hxC⟩⟩)
            ≤ 17 * (((k₁ - k₀ : ℕ) : ℝ) * spec.pCell k₀ c) / ((st₀.openSet ∩ spec.cellPts c).card : ℝ) := hUp
          _ ≤ (17 * C_pt * ((k₁ - k₀ : ℕ) : ℝ)) / ((n : ℝ) ^ 2) := hPtW
          _ ≤ (17 * C_pt * (n : ℝ)) / ((n : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1LeN' (by positivity)) (sq_nonneg (n : ℝ))
          _ = (17 * C_pt) / (n : ℝ) := by field_simp [hnPos.ne']
          _ ≤ B_pt / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hnPos.le
      have hUFin : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))).Nonempty :=
        ⟨seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
      -- Transport `stk_diag_partialExpect_le` across `hSt0Eq : st₀ = initFullState` & `hk0Z : k₀ = 0`!
      have hCallDiag : ∀ A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))),
          (A = ∅ → partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁)) ∧
          (A.Nonempty → partialExpect pHi (H_hi 1) (w_hi 1) A ≤
            ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
              (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁)) := by
        intro A
        -- Note `hSt0Eq : st₀ = initFullState` lets us cast cleanly via `subst` on a local copy!
        have hDiagGen : ∀ (st' : FullProcessState n (PaperBand1LineIdx n p.R0)) (hEqSt : st' = initFullState n (PaperBand1LineIdx n p.R0))
            (pHi' : Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)) → ℝ)
            (hpHi0' : ∀ i, 0 ≤ pHi' i)
            (hPtMax' : ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win), pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ B_pt / (n : ℝ))
            (hPtFac' : ∀ j : Fin r.pathLen, r.template.midPlaced j = true → ∀ x (hxA : x ∈ seqGridActiveOpen spec st' A_win),
              x ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
              pHi' (hiWitCoord spec st' m₁ A_win (Sum.inl x) hxA) ≤ K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)))
            (hWitSum' : ∀ (e : Fin m_l1) f, f ∈ Base →
              (∑ w ∈ ((seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}).filter (seqGridWitActive spec st' A_win)).attach,
                pHi' (hiWitCoord spec st' m₁ A_win w.1 (Finset.mem_filter.mp w.2).2)) ≤
              K_fac * concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
            (A' : Finset (Fin (Fintype.card (SeqGridHiIdx spec st' m₁ A_win)))),
            let candWit' := fun (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) (e : Fin m_l1) =>
              seqGridCandWit spec st' m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
            let I_diag' := (Base.sigma fun f => (Fintype.piFinset (candWit' f)).filter fun w => ¬ Function.Injective w).filter fun fw =>
              (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec st' A_win) ∧
              (∀ e : Fin m_l1, seqGridWitActive spec st' A_win (fw.2 e))
            let edgeFW' := fun fw : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) =>
              seqGridHiEdge spec st' m₁ A_win ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2
            (A' = ∅ → (∑ fw ∈ I_diag', ∏ i ∈ edgeFW' fw, pHi' i) ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁)) ∧
            (A'.Nonempty → (∑ fw ∈ I_diag'.filter (fun fw => A' ⊆ edgeFW' fw), ∏ i ∈ edgeFW' fw \ A', pHi' i) ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
                (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁)) := by
          intro st' hEqSt
          rcases hEqSt with rfl
          intro pHi' hpHi0' hPtMax' hPtFac' hWitSum' A' 
          have hHS0' : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
            have h := hHSPE0.1; change HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
          have hStk1_0' : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
            have h := hStk1_0; change StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
          have hPre0' : PreExtBoundAt hn M_dir RB2 0 (initFullState n (PaperBand1LineIdx n p.R0)) := by
            have h := hHSPE0.2; change PreExtBoundAt hn M_dir RB2 k₀ st₀ at h; rwa [hk0Z, hSt0Eq] at h
          have hD := stk_diag_partialExpect_le (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
            hm hmRB2LeN hRB2955 hCstk1_0 q hQD
            (fun c hcL hcEx => hQSlLo c hcL 0 hcEx) hMomMicro hMomBdy
            (fun c => by have := hQSlWin1 c; rwa [hk0Z] at this)
            hHS0' hStk1_0' hPre0' r
            (fun i hi => by have := hLive i hi (fun ⟨j, hj, _⟩ => absurd hj (hPoldEmp ▸ Finset.notMem_empty j)); rwa [hk0Z] at this)
            A_win (hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)
            (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
            s1Slot s1Dir hS1Mem hS1Inj pHi' hpHi0' (le_max_left _ _) (le_max_left _ _)
            hPtMax' hPtFac' hWitSum' hBinv1
            ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A'
          have hUNe' : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty :=
            ⟨seqGridHiEquivFin spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inr (Sum.inr (⟨0, hn⟩, ⟨0, hn⟩))), Finset.mem_univ _⟩
          have hIeq' : (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
              (fun fw => (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
                (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) =
              (Base.sigma fun f => (Fintype.piFinset (fun e => seqGridCandWit spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)})).filter fun w => ¬ Function.Injective w).filter
              (fun fw => (∀ j ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true, fw.1 (midSlot j) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) ∧
                (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))) := by
            ext fw; rw [Finset.mem_filter, Finset.mem_filter]
            exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
          have hEdEq' : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
              (∀ u ∈ (Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j)), u ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win) →
              (∀ e : Fin m_l1, seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e)) →
              seqGridHiEdge spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win
                ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).image (fun j => fw.1 (midSlot j))) fw.2 =
              if h : (Finset.univ : Finset (Fin (Fintype.card (SeqGridHiIdx spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win)))).Nonempty then
                ((Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true).attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win)).image
                  (fun (j : {x // x ∈ Finset.univ.filter fun j : Fin r.pathLen => r.template.midPlaced j = true}) => if h' : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h' else h.choose) ∪
                ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e))).image
                  (fun e => if h' : seqGridWitActive spec (initFullState n (PaperBand1LineIdx n p.R0)) A_win (fw.2 e) then hiWitCoord spec (initFullState n (PaperBand1LineIdx n p.R0)) m₁ A_win (fw.2 e) h' else h.choose)
              else ∅ := fun fw hPA hWA => by
            rw [dif_pos hUNe']; ext a; unfold seqGridHiEdge
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            constructor
            · rintro (⟨u, huA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
                refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩
                rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
              · right; refine ⟨e, heA, ?_⟩; rw [dif_pos heA, dif_pos heA]
            · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
              · left; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩
                rw [dif_pos hjA, dif_pos hjA]; rfl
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
            dsimp only [C_e1_base]; change (∑ fw ∈ S_L, ∏ i ∈ eL fw, pHi' i) ≤ _; rw [hEqSum]; exact hD.1 hAE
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
            exact hD.2 hANE
        have hRes := hDiagGen st₀ hSt0Eq pHi hpHi0 hPtMax0
          (fun j hj x hxA hxC => by
            have hPF := hPtFac j (hPnewEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) x hxA hxC
            rwa [hk0Z, concreteQSlCell_zero_eq_one hn M_dir RB2, div_one] at hPF)
          hWitSumK1 A
        constructor
        · intro hAE
          rw [hCompPE1 pHi ∅]
          have hEq : (∑ fw ∈ I_diag.filter (fun fw => ∅ ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ ∅, pHi i) =
              ∑ fw ∈ I_diag, ∏ i ∈ edgeFW fw, pHi i :=
            Finset.sum_congr (by ext fw; simp only [Finset.mem_filter, Finset.empty_subset, and_true])
              fun _ _ => by rw [one_mul, Finset.sdiff_empty]
          rw [hEq]
          simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes.1 hAE
        · intro hANE
          rw [hCompPE1 pHi A]
          have hEq : (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), (1 : ℝ) * ∏ i ∈ edgeFW fw \ A, pHi i) =
              ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), ∏ i ∈ edgeFW fw \ A, pHi i := by
            simp only [one_mul]
          rw [hEq]
          simpa only [I_diag, pairAct, placedNewPts, hPnewEq, edgeFW, candWit, reqLine1, exclPts] using hRes.2 hANE
      -- Clean direct bound for `A = ∅` on `H_hi 1`:
      have hE1EmptyClean : partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (1 / 16 : ℝ) * G ∧
          partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G := by
        have h1 := (hCallDiag ∅).1 rfl
        have hE1B := hNe1 n hnE1
        have hL7 : (egloL n) ^ (7 * q.Mfac) ≤ (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by
          calc (egloL n) ^ (7 * q.Mfac) ≤ (egloL n) ^ (8 * q.Mfac) := pow_le_pow_right₀ hLGe1 (by omega)
            _ = ((egloL n) ^ 2) ^ (4 * q.Mfac) := by rw [← pow_mul]; congr 1; ring
            _ = (Real.log (n : ℝ)) ^ (4 * q.Mfac) := by rw [egloL_sq_eq_log (by omega)]
        have hNsplit : (n : ℝ) = (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := by
          rw [← Real.rpow_add hnPos]; simp
        have h16Binv : 16 * C_e1_base * (C_eq / c_cube) * B_inv ≤ (n : ℝ) := by
          have hBinvLe : B_inv ≤ (2 * C_rat) ^ q.Mfac * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
            dsimp only [B_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL7 (by positivity)) (Real.rpow_nonneg hnPos.le _)
          have hC0 : 0 ≤ 16 * C_e1_base * (C_eq / c_cube) := by positivity
          calc 16 * C_e1_base * (C_eq / c_cube) * B_inv
              ≤ (16 * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube)) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
                exact (mul_le_mul_of_nonneg_left hBinvLe hC0).trans_eq (by ring)
            _ ≤ (16 * C_e1_base * (2 * C_rat) ^ q.Mfac * (C_eq / c_cube) + 1) * (Real.log (n : ℝ)) ^ (4 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.rpow_nonneg hnPos.le _)
            _ ≤ (n : ℝ) ^ (1 - p.eta1 / 4) * (n : ℝ) ^ (p.eta1 / 4) := mul_le_mul_of_nonneg_right hE1B (Real.rpow_nonneg hnPos.le _)
            _ = (n : ℝ) := hNsplit.symm
        have hFrac : C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / (c_cube * (egloL n) ^ 3)) ≤ (1 / 16 : ℝ) := by
          have hL3Ge1 : (1 : ℝ) ≤ (egloL n) ^ 3 := one_le_pow₀ hLGe1
          have h1 : C_eq / (c_cube * (egloL n) ^ 3) ≤ C_eq / c_cube :=
            div_le_div_of_nonneg_left hCeqPos.le hcCubePos (le_mul_of_one_le_right hcCubePos.le hL3Ge1)
          have h2 : C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / c_cube) ≤ 1 / 16 := by
            rw [show C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / c_cube) = (C_e1_base * (C_eq / c_cube) * B_inv) / (n : ℝ) by ring,
                div_le_iff₀ hnPos]
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        have hBinvLeN : (1 / (n : ℝ)) * B_inv ≤ 1 := by
          have h1 : (1 : ℝ) ≤ 16 * C_e1_base * (C_eq / c_cube) := by
            have hCe1 : (1 : ℝ) ≤ C_e1_base := by
              dsimp only [C_e1_base]
              have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := one_le_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac))
              have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) := one_le_pow₀ (by norm_num)
              have hK1 : (1 : ℝ) ≤ K_fac ^ q.Mfac := one_le_pow₀ (le_max_left _ _)
              have hB1 : (1 : ℝ) ≤ B_pt := le_max_left _ _
              exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h21) hK1) hB1
            have hRatio : (1 : ℝ) ≤ C_eq / c_cube := by
              have hCeq4 : (4 : ℝ) ≤ C_eq := by dsimp [C_eq]; have : (1 : ℝ) ≤ (2 * Real.exp q.K1) ^ q.Mfac := one_le_pow₀ (by linarith [Real.one_le_exp q.K1_pos.le]); linarith
              have hCc1 : c_cube ≤ 1 := by
                dsimp only [c_cube]
                have h1 : (1 : ℝ) ≤ C_rat := le_max_left _ _
                have h2 : (1 : ℝ) ≤ (C_rat * Real.exp q.K1) ^ (2 * q.Mfac) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp q.K1_pos.le))
                have hProd := one_le_mul_of_one_le_of_one_le (by linarith only [h1] : (1 : ℝ) ≤ 64 * C_rat) h2
                rw [div_le_one (by positivity)]; exact hProd
              rw [one_le_div hcCubePos]; linarith only [hCeq4, hCc1]
            exact one_le_mul_of_one_le_of_one_le (by linarith only [hCe1] : (1 : ℝ) ≤ 16 * C_e1_base) hRatio
          have h2 : B_inv ≤ (n : ℝ) := le_trans (le_mul_of_one_le_left (by positivity) h1) h16Binv
          rw [one_div, inv_mul_le_one₀ hnPos]; exact h2
        constructor
        · calc partialExpect pHi (H_hi 1) (w_hi 1) ∅
              ≤ C_e1_base * (1 / (n : ℝ)) * B_inv * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) :=
                le_trans h1 (mul_le_mul_of_nonneg_left hScale1ToG (by positivity))
            _ = (C_e1_base * (1 / (n : ℝ)) * B_inv * (C_eq / (c_cube * (egloL n) ^ 3))) * G := by ring
            _ ≤ (1 / 16 : ℝ) * G := mul_le_mul_of_nonneg_right hFrac hGPos
        · have hCe1Le : C_e1_base ≤ C_early_tot := le_trans (by linarith only [hCe0_0, hCe2_0]) (hCeSumLe ())
          calc partialExpect pHi (H_hi 1) (w_hi 1) ∅
              ≤ C_e1_base * ((1 / (n : ℝ)) * B_inv) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := h1.trans_eq (by ring)
            _ ≤ C_e1_base * 1 * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hBinvLeN (by positivity)) hScale1ToG hPfac1VS1NN (by positivity)
            _ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G := by
                rw [mul_one]; exact (mul_le_mul_of_nonneg_right hCe1Le (mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))) hGPos)).trans_eq (by ring)
      refine ⟨hE1EmptyClean, fun A hANE => ?_⟩
      by_cases hAd : d < A.card
      · rw [hCompPE1 pHi A]
        have hEmp : I_diag.filter (fun fw => A ⊆ edgeFW fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _)
            (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
        have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
        have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
        have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10]
        refine le_trans ((hCallDiag A).2 hANE) ?_
        have hStep1 := stkSeq_diag_ne_step1 (Mfac := q.Mfac) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfac1VS1NN
        rw [show ((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) =
            (((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen)) *
              (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) by ring]
        exact hM.trans_eq (by dsimp only [C_ep_base]; ring)
    -- Define `E_hi, E'_hi` for Case 1:
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have hCeqDiv0 : 0 ≤ C_eq / (c_cube * (egloL n) ^ 3) := div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hCeqDiv0) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))) hGPos)
      rw [show C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, eHiVal, 0]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, e'HiVal, 0]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact he'Hi0; exact le_rfl
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact he'HiLe; exact le_rfl
    have hEHi2Z : ∀ A, partialExpect pHi (H_hi 2) (w_hi 2) A = 0 := fun A => by rw [hCompPE2 pHi A]; simp
    have hE0Le16 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 16 : ℝ) * G := by
      have hCe0Le : C_e0_base ≤ C_early_tot := le_trans (by linarith only [hCe1_0, hCe2_0]) (hCeSumLe ())
      have h1 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo, ?_⟩
    intro hmLe_g μ_grid_g pHi_g pLo_g G_g
    try rw [show G_g = G from rfl]
    try rw [show pHi_g = pHi from rfl]
    refine ⟨hFailLe, hCompW0, hCompDeg,
      (fun _ _ h => absurd h (Finset.notMem_empty _)), (fun _ _ h => absurd h (Finset.notMem_empty _)),
      hE'Hi0, hE'HiLe, (fun _ => le_rfl), (fun _ => le_rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLoSand⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ eHiVal
        have hCe0Le : C_e0_base ≤ C_early_tot := le_trans (by linarith only [hCe1_0, hCe2_0]) (hCeSumLe ())
        exact (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ eHiVal; exact hDiagB.1.2
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ 0; rw [hEHi2Z ∅]
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ e'HiVal
        exact (le_trans (hE0NE A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ e'HiVal
        exact (le_trans (hDiagB.2 A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ 0; rw [hEHi2Z A]
    · intro j; simp [H_lo, E_lo, partialExpect]
    · intro j A _; simp [H_lo, E'_lo, partialExpect]
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 2 * E'_hi 2) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
    · intro j; have hZ : kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d = 0 := by simp [E_lo, E'_lo]
      rw [hZ]; exact mul_nonneg (by norm_num) (show 0 ≤ stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k from hGPos)
    · have hPE0NN : 0 ≤ partialExpect pHi (H_hi 0) (w_hi 0) ∅ := by
        rw [hCompPE0 pHi ∅]; exact Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hVR0 : 0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k := (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).1
      rw [abs_le]; constructor <;> linarith
    · rw [hEHi2Z ∅, add_zero]; linarith [hDiagB.1.1]
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg]
      rw [abs_of_nonneg (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).1]; linarith
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]; exact mul_nonneg (by norm_num) hGPos
    · -- Deterministic upper sandwich `hSandHi` at `k₀ = 0`:
      intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hGlueAtK : pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2
          (Fin.last (stkResWinK1 hn M_dir RB2 m_micro D₀ hm q rk).1) = stEnd := by
        dsimp only [pathPrefix, gluePrefixSuffix, stkResWinK1, stkResWinK0, stEnd]
        have hNotLe : ¬ rk.1.2.1 ≤ stkResK0 rk.1.1 := by dsimp only [k, k₀, r] at hk0Lt; omega
        simp only [Fin.val_last]
        rw [dif_neg hNotLe]
      have hVE_s : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
            1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) := fun t l hl => hVE.2.2 t l _ hl
      have hTE_s : ∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v :=
        fun t v => hTE.2.1 t v _
      have hUS := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
        Base (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) placedNewPts
        (fun _ _ u _ => by rw [hSt0Eq]; exact Finset.notMem_empty u) reqLine1 exclPts
        (fun _ _ _ => by rw [hSt0Eq]; rfl) stEnd rfl (IsStkStateValidRes r.template stEnd)
        (fun f _ hV u hu => by
          have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          exact hMic.2.1 _ (Finset.mem_image.mpr ⟨midSlot j, hPlEq ▸ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hj), rfl⟩))
        (fun f _ hV e =>
          ((isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV).2.2.1
            (s1Slot e) (hS1Mem e).1 (s1Dir e) (hS1Mem e).2)
        (fun f _ hV e x hx => by
          rw [Finset.mem_singleton.mp hx]
          have hOp := ((isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV).1
            (f (s1Slot e)) (Finset.mem_image_of_mem _ (hS1Mem e).1)
          exact Finset.disjoint_left.mp hInvEnd.1 hOp)
      have hCountEq : stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) =
          ∑ f ∈ Base.filter (IsStkStateValidRes r.template stEnd), (1 : ℝ) := by
        unfold stkResWinVPref stkResRawCount; rw [hGlueAtK, Finset.sum_filter]
      have hC := hCompEval s
      have hH2NN : 0 ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        rw [← hC.2.2]; exact Finset.sum_nonneg fun _ h => absurd h (Finset.notMem_empty _)
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith
  · as_aux_lemma => -- **CASE 2: `k₀ > 0`** (`m_l1 = 0`, `Base = Base_k0`, `H_hi 1 = ∅`, `H_hi 2 = I_prom` over `Base_all`)!
    have hk0Pos : 0 < k₀ := Nat.pos_of_ne_zero hk0Z
    -- Extract `iStar` achieving `k₀`, giving `n / certMassDen ≤ k₀`, `exitTick ≤ k₀` on `P_old`, and `c_old` lower bounds!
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
        1 / (20000 * (certMassDen : ℝ)) ≤ concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
      have hjT := (Finset.mem_filter.mp hj).2.1
      have hjLt := (Finset.mem_filter.mp hj).2.2
      have hjPl : midSlot j ∈ r.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩, by simp [midSlot]⟩
      have hFr := concreteRhoCell_frozen_of_lt_entryTick hnDen (hElig.2.2.1 (midSlot j) hjPl) (hElig.2.2.1 iStar hiStar)
        (stkGeo_nonempty_phase1_consistent hn hm r hElig.1 (midSlot j) (by simp [midSlot]))
        (by rw [← hSup]; exact hjLt)
      exact ⟨by have h1 := hFr.1; rwa [← hSup] at h1, hFr.2 k₁ (by rw [← hSup]; exact hk0Lt1.le) hk1LeN⟩
    have hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) := fun j hj =>
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hOldFrozen j hj).2
    have hS1Ge : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0, r.template.sig i d = true →
        c_old ≤ concreteBeta1Cell M_dir n k₁ (band3RegionResCell (r.template.region i)) d := fun i _ d _ => by
      have hB1 := (concreteBeta1Cell_bounds hn hM hDiv80k hMSize hSn hk1LeN (band3RegionResCell (r.template.region i)) d).1
      have hDivLo : (n : ℝ) / (2 * (certMassDen : ℝ)) ≤ ((n / certMassDen : ℕ) : ℝ) := by
        have h1 : n - certMassDen ≤ (n / certMassDen) * certMassDen := by
          have hDM := Nat.div_add_mod n certMassDen; have hML := Nat.mod_lt n (by unfold certMassDen; omega : 0 < certMassDen); rw [mul_comm] at hDM; omega
        have h2 : (n : ℝ) - (certMassDen : ℝ) ≤ ((n / certMassDen : ℕ) : ℝ) * (certMassDen : ℝ) := by
          have hSub : ((n - certMassDen : ℕ) : ℝ) = (n : ℝ) - (certMassDen : ℝ) := Nat.cast_sub (by omega)
          rw [← hSub]; exact_mod_cast h1
        have hnGe2 : 2 * (certMassDen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnDen
        rw [div_le_iff₀ (by unfold certMassDen; positivity)]; linarith only [h2, hnGe2]
      have hk1Frac : 1 / (2 * (certMassDen : ℝ)) ≤ (k₁ : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by unfold certMassDen; positivity) hnPos]
        have hLe : ((n / certMassDen : ℕ) : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (by omega)
        have hM := mul_le_mul_of_nonneg_right hDivLo (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        have hEq : (n : ℝ) / (2 * (certMassDen : ℝ)) * (2 * (certMassDen : ℝ)) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) (by unfold certMassDen; positivity)
        have hM2 := mul_le_mul_of_nonneg_right hLe (by unfold certMassDen; positivity : (0 : ℝ) ≤ 2 * (certMassDen : ℝ))
        linarith only [hM, hM2, hEq]
      have hLo : certBeta1LoConst / (2 * (certMassDen : ℝ)) ≤ certBeta1LoConst * ((k₁ : ℝ) / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hk1Frac certBeta1LoConst_pos.le
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans hLo hB1)
    -- Define `Base_all`, `Base_k0`, `BaseAct`, `I_prom`, `edge_prom`, and compile `(H_hi, w_hi)` with `m_l1 = 0`!
    let Base_all := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      ∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)
    let Base_k0 := Base_all.filter fun f =>
      ∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i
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
          (fun (j : {x // x ∈ P_new}) => if h : x.1.2 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              hiWitCoord spec st₀ m₁ A_win (Sum.inl (x.1.2 (midSlot j.1))) h else hU.choose)
      else ∅
    let placedNewPts : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset (Fin n × Fin n) :=
      fun f => P_new.image fun j => f (midSlot j)
    have hPNewLePl : P_new.card ≤ r.template.nonRootPlacedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hCardP : ∀ f ∈ Base_k0, (placedNewPts f).card + 0 ≤ d := fun f _ => by
      have : (placedNewPts f).card ≤ P_new.card := Finset.card_image_le
      dsimp only [d]; omega
    have hDegProm : ∀ x ∈ I_prom, (edge_prom x).card ≤ d := fun x _ => by
      dsimp only [edge_prom]; rw [dif_pos hUFin]
      calc _ ≤ (if hw : seqGridWitActive spec st₀ A_win x.2 then ({hiWitCoord spec st₀ m₁ A_win x.2 hw} : Finset _) else ∅).card +
              ((P_new.attach.filter _).image _).card := Finset.card_union_le _ _
        _ ≤ 1 + P_new.card := Nat.add_le_add (by split_ifs <;> simp) (le_trans Finset.card_image_le (by simpa using Finset.card_filter_le P_new.attach _))
        _ ≤ d := by dsimp only [d]; omega
    let candWit0 : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin 0 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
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
    have hEHi1Z : ∀ A, partialExpect pHi (H_hi 1) (w_hi 1) A = 0 := fun A => by
      rw [hCompPE1 pHi A, hDiag0Emp]; simp
    -- `H_hi 0` empty-set bound via `stk_base_unpinned_expect_le`:
    have hE0Empty : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ C_e0_base * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := by
      rw [hCompPE0 pHi ∅]
      have hUnp := stk_base_unpinned_expect_le (k₀ := k₀) (k_eval := k₁) hn3 hm hCstk0 q hQD
        hStk0 hQSlWin1 r hElig.2.2.2 hRoot0 P_old P_new hPartP hDisjP (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        Base_k0 (Finset.filter_subset _ _) (K_fac := K_fac) (le_max_left _ _) hcOldPos (min_le_left _ _) hOldGe hS1Ge
      -- Bound each `fw ∈ I_dist0` term by `∏ j ∈ P_new, K_fac * (ρ / n) / qSl`:
      have hCardLe : (I_dist0.card : ℝ) ≤ (Base_k0.card : ℝ) := by
        have hNat : I_dist0.card ≤ Base_k0.card := by
          refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
          rw [Finset.card_sigma]
          calc ∑ f ∈ Base_k0, (distinctWitTuples (candWit0 f)).card
              ≤ ∑ _f ∈ Base_k0, 1 := Finset.sum_le_sum fun f _ => by
                  have hC1 : (distinctWitTuples (candWit0 f)).card ≤ Fintype.card (Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := Finset.card_le_univ _
                  simpa using hC1
            _ = Base_k0.card := by simp
        exact_mod_cast hNat
      have hPerFW : ∀ fw ∈ I_dist0, (1 : ℝ) * (∏ i ∈ edgeFW0 fw \ ∅, pHi i) ≤
          ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun fw hfw => by
        rw [one_mul, Finset.sdiff_empty]
        have hfB : fw.1 ∈ Base_k0 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfB).1).1
        have hfInj : Function.Injective fw.1 := (Finset.mem_filter.mp hfG).2.1
        have hPA : ∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win := (Finset.mem_filter.mp hfw).2.1
        have hEdEq : edgeFW0 fw = P_new.attach.image (fun j =>
            hiPtCoord spec st₀ m₁ A_win (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2))) := by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, ?_⟩; rw [dif_pos huA]; simp_rw [← hjEq]
          · rintro ⟨j, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hPA _ (Finset.mem_image_of_mem _ j.2), ?_⟩
            rw [dif_pos (hPA _ (Finset.mem_image_of_mem _ j.2))]
        rw [hEdEq, Finset.prod_image (fun j₁ _ j₂ _ h => Subtype.ext (hMidInj (hfInj (hiPtCoord_injective _ _ h))))]
        rw [← Finset.prod_attach P_new]
        refine Finset.prod_le_prod₀ (fun _ _ => hpHi0 _) fun j _ => ?_
        have hfReg := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j.1) (by simp [midSlot]))
        exact hPtFac j.1 j.2 (fw.1 (midSlot j.1)) (hPA _ (Finset.mem_image_of_mem _ j.2)) hfReg

      have hProdNN : 0 ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k₁ (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
        Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg hKfac0
          (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (concreteQSlCell_pos _ _ _ _ _).le
      calc (∑ fw ∈ I_dist0.filter (fun fw => ∅ ⊆ edgeFW0 fw), (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ ∅, pHi i)
          = ∑ fw ∈ I_dist0, (1 : ℝ) * ∏ i ∈ edgeFW0 fw \ ∅, pHi i :=
            Finset.sum_congr (by ext fw; simp only [Finset.mem_filter, Finset.empty_subset, and_true]) fun _ _ => rfl
        _ ≤ ∑ _fw ∈ I_dist0, _ := Finset.sum_le_sum hPerFW
        _ = (I_dist0.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Base_k0.card : ℝ) * _ := mul_le_mul_of_nonneg_right hCardLe hProdNN
        _ ≤ (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_stk * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) *
              (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := hUnp
        _ ≤ C_e0_base * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hPfac1VS1NN
    -- `H_hi 0` nonempty-`A` bound via `stk_base_partialExpect_nonempty_le` (`m_l1 = 0`):
    have hE0NE : ∀ A, A.Nonempty → partialExpect pHi (H_hi 0) (w_hi 0) A ≤
        C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := fun A hANE => by
      rw [hCompPE0 pHi A]
      by_cases hAd : d < A.card
      · have hEmp : I_dist0.filter (fun fw => A ⊆ edgeFW0 fw) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun fw hfw => by
          have h1 := Finset.card_le_card (Finset.mem_filter.mp hfw).2
          have h2 : (edgeFW0 fw).card ≤ d := le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _)
            (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1)
          omega
        rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
      · have hB := stk_base_partialExpect_nonempty_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
          hm hmRB2LeN hRB2955 hCstk1_0 q hQD hInv0 hDisj0 hHSPE0.1 hStk1_0 hHSPE0.2
          (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1 r hRoot0 P_old P_new hPartP hDisjP hLive A_win
          (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
          (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
          Base_k0 (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
            fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i (Finset.mem_filter.mp hi).2.1⟩)
          pHi hpHi0 (K_fac := K_fac) (le_max_left _ _) hPtFac (fun e => Fin.elim0 e) hBinv1
          ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A hANE
        have hCand0Eq : ∀ f, candWit0 f = fun e : Fin 0 => Fin.elim0 e := fun _ => funext fun e => Fin.elim0 e
        have hIeq : I_dist0 = (Base_k0.sigma fun f => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
            (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧ (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)) := by
          ext fw; simp only [I_dist0, Finset.mem_filter, pairAct0, placedNewPts, hCand0Eq]
          exact and_congr_right fun _ => and_congr_left fun _ => by simp only [Finset.mem_image]; exact ⟨fun h j hj => h (fw.1 (midSlot j)) ⟨j, hj, rfl⟩, fun h u hu => by rcases hu with ⟨j, hj, rfl⟩; exact h j hj⟩
        have hEdEq : ∀ fw ∈ I_dist0, edgeFW0 fw =
            ((P_new.attach.filter (fun j => fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
                (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then hiWitCoord spec st₀ m₁ A_win (Sum.inl (fw.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
                (fun (e : Fin 0) => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then hiWitCoord spec st₀ m₁ A_win (fw.2 e) h else hANE.choose)) := fun fw hfw => by
          ext a; dsimp only [edgeFW0, seqGridHiEdge, placedNewPts]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ, IsEmpty.exists_iff, or_false]
          constructor
          · rintro ⟨u, huA, rfl⟩; rcases Finset.mem_image.mp u.2 with ⟨j, hj, hjEq⟩
            refine ⟨⟨j, hj⟩, hjEq.symm ▸ huA, ?_⟩; rw [dif_pos huA, dif_pos (hjEq.symm ▸ huA)]; simp_rw [← hjEq]; rfl
          · rintro ⟨j, hjA, rfl⟩; refine ⟨⟨fw.1 (midSlot j.1), Finset.mem_image_of_mem _ j.2⟩, hjA, ?_⟩
            rw [dif_pos hjA, dif_pos hjA]; rfl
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
        have hCb1 : (1 : ℝ) ≤ 1 + C_b1_tot := by linarith only [hCb10]
        refine le_trans hB ?_
        have hStep1 := stkSeq_base_ne_step1 (Mfac := q.Mfac) (by have := q.Mfac_ge_66; omega) hACard hPathLe hKfac0 hCw1 hCb10
        have hLhs0 : 0 ≤ ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfac1VS1NN
        rw [show ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) =
            (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen)) *
              (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) by ring]
        exact hM.trans_eq (by dsimp only [C_ep_base]; ring)
    -- `H_hi 2` (`I_prom`) bounds via `stk_prom_partialExpect_le`:
    have hK1SubLeN : ((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnPos]
      have hγPos' : 0 < γ := by dsimp [γ]; have := p.eta1_pos; have := q.Mfac_pos; positivity
      have : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      exact le_trans (Nat.cast_le.mpr hk1SubLeMhi) (le_trans (Nat.floor_le (Real.rpow_nonneg hnPos.le _)) this)
    have hPromB : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ C_e2_base * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) ∧
        ∀ A, A.Nonempty → partialExpect pHi (H_hi 2) (w_hi 2) A ≤
          C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) := by
      have hCall := fun A => stk_prom_partialExpect_le (k₀ := k₀) (k_eval := k₁) (m₁ := m₁) hn3 hR0RB2 hRB2Pos hRB2LeRbdy hRbdyLeN
        hm hmRB2LeN hRB2955 hCstk0 hCstk1_0 q hQD
        hInv0 hDisj0 hHSPE0.1 hStk0 hStk1_0 hHSPE0.2 (fun c hcL hcEx => hQSlLo c hcL k₀ hcEx) hMomMicro hMomBdy hQSlWin1
        r hElig.2.2.2 hRoot0 P_old P_new hPartP hDisjP
        (fun i hi hNO => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => absurd hj (Finset.notMem_empty j)⟩) hNO)
        A_win (hiWitCoord spec st₀ m₁ A_win) (fun h1 h2 hEq => hiWitCoord_injective h1 h2 hEq)
        Base_all Finset.Subset.rfl pHi hpHi0 (K_fac := K_fac) (B_wit := C_b1_tot) (le_max_left _ _)
        hCb10
        hPtFac (fun l excl => le_trans (hWitSumUnif l excl) (mul_le_of_le_one_right hCb10 hK1SubLeN))
        hcOldPos (min_le_left _ _) hBinv1 hOldGe hS1Ge
        ⟨(hAllReg k₁ hk0Lt1 hk1LeAct).1, (hAllReg k₁ hk0Lt1 hk1LeAct).2.1, hInvProd1 k₁ le_rfl hk1LeAct⟩ A
      constructor
      · rw [hCompPE2 pHi ∅]; rw [Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]; simp only [Finset.sdiff_empty, one_mul]
        have h1 := (hCall ∅).1 rfl; exact h1
      · intro A hANE
        rw [hCompPE2 pHi A]
        by_cases hAd : d < A.card
        · have hEmp : I_prom.filter (fun x => A ⊆ edge_prom x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := Finset.card_le_card (Finset.mem_filter.mp hx).2
            have := hDegProm x (Finset.mem_filter.mp hx).1; omega
          rw [hEmp, Finset.sum_empty]; exact mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hPfac1VS1NN
        · have hACard : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (not_lt.mp hAd)
          have hPathLe : r.pathLen ≤ p.Mstk := r.len.2
          have hCw1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left 64 C_stk1)
          have hMfacLe : (q.Mfac : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := le_self_pow₀ (by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)) (by have := q.Mfac_ge_66; omega)
          have hP2 := (hCall A).2 hANE
          dsimp only at hP2; simp only [one_mul]
          refine le_trans hP2 ?_
          have hStep1 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) ≤
              ((q.Mfac : ℝ) ^ q.Mfac) * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
                (K_fac ^ q.Mfac) * ((d : ℝ) ^ q.Mfac) * (C_w ^ p.Mstk) := by
            have h1 : (A.card : ℝ) ^ q.Mfac ≤ (d : ℝ) ^ q.Mfac := pow_le_pow_left₀ (Nat.cast_nonneg _) hACard _
            have h2 : C_w ^ r.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCw1 hPathLe
            have h3 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) :=
              mul_le_mul hMfacLe (by linarith) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)
            have h3R0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
            have h4 : (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) ≤
                (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
                (add_nonneg zero_le_one hCb10)) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)
            have h4R0 : 0 ≤ (q.Mfac : ℝ) ^ q.Mfac * ((d : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) :=
              mul_nonneg (mul_nonneg (mul_nonneg h3R0 (add_nonneg zero_le_one hCb10)) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)
            exact mul_le_mul (mul_le_mul h4 h1 (pow_nonneg (Nat.cast_nonneg _) _) h4R0)
              h2 (pow_nonneg hCw0 _) (mul_nonneg h4R0 (pow_nonneg (Nat.cast_nonneg _) _))
          have hLhs0 : 0 ≤ (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
              (add_nonneg zero_le_one hCb10)) (pow_nonneg zero_le_two _)) (pow_nonneg hKfac0 _)) (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hCw0 _)
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul hStep1 hMicroBinv hMicroBinv0 (le_trans hLhs0 hStep1)) hPfac1VS1NN
          rw [show (q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
              (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv *
              (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) =
              ((q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + C_b1_tot) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) *
                (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) * (C_w ^ r.pathLen)) *
                (((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * B_inv) * (P_fac1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k₁) by ring]
          exact hM.trans_eq (by dsimp only [C_ep_base]; ring)
    -- Define `E_hi, E'_hi` for Case 2:
    let eHiVal : ℝ := (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G
    let e'HiVal : ℝ := C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G
    have hCeqDiv0 : 0 ≤ C_eq / (c_cube * (egloL n) ^ 3) := div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))
    have heHi0 : 0 ≤ eHiVal := mul_nonneg (div_nonneg (mul_nonneg hCearlyPos.le hCeqPos.le) (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))) hGPos
    have he'Hi0 : 0 ≤ e'HiVal := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)) hCeqDiv0) hGPos
    have he'HiLe : e'HiVal ≤ eHiVal := by
      dsimp only [e'HiVal, eHiVal]
      have hTmp := mul_le_mul_of_nonneg_right hEpToEarly (mul_nonneg (div_nonneg hCeqPos.le (mul_nonneg hcCubePos.le (pow_nonneg hLPos.le 3))) hGPos)
      rw [show C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12)) * (C_eq / (c_cube * (egloL n) ^ 3)) * G =
        (C_ep_base * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (-(p.eta1 / 12))) * ((C_eq / (c_cube * (egloL n) ^ 3)) * G) by ring]
      exact hTmp.trans_eq (by ring)
    let E_hi : Fin 3 → ℝ := ![eHiVal, 0, eHiVal]
    let E'_hi : Fin 3 → ℝ := ![e'HiVal, 0, e'HiVal]
    have hE'Hi0 : ∀ j : Fin 3, 0 ≤ E'_hi j := fun j => by fin_cases j; exact he'Hi0; exact le_rfl; exact he'Hi0
    have hE'HiLe : ∀ j : Fin 3, E'_hi j ≤ E_hi j := fun j => by fin_cases j; exact he'HiLe; exact le_rfl; exact he'HiLe
    have hCe0Le : C_e0_base ≤ C_early_tot := le_trans (by linarith only [hCe1_0, hCe2_0]) (hCeSumLe ())
    have hCe2Le : C_e2_base ≤ C_early_tot := le_trans (by linarith only [hCe0_0, hCe1_0]) (hCeSumLe ())
    have hE0Le16 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 16 : ℝ) * G := by
      have h1 : partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    have hE2Le16 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 16 : ℝ) * G := by
      have h1 : partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (C_early_tot * C_eq / (c_cube * (egloL n) ^ 3)) * G :=
        (le_trans hPromB.1 (mul_le_mul hCe2Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by ring)
      exact le_trans h1 hEarly16
    refine ⟨n, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
      pVirtLo, pVirtDel, (fun t l => (hVE.1 t l).1), (fun t l => (hVE.1 t l).2),
      (fun t l => (hVE.2.1 t l).1), (fun t l => (hVE.2.1 t l).2),
      pThinHi, (fun t v => (hTE.1 t v).1), (fun t v => (hTE.1 t v).2),
      (1 / 2 : ℝ), (fun _ => 0), (fun c => Nat.ceil (8 * μ_hi c)),
      H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo, ?_⟩
    intro hmLe_g μ_grid_g pHi_g pLo_g G_g
    try rw [show G_g = G from rfl]
    try rw [show pHi_g = pHi from rfl]
    refine ⟨hFailLe, hCompW0, hCompDeg,
      (fun _ _ h => absurd h (Finset.notMem_empty _)), (fun _ _ h => absurd h (Finset.notMem_empty _)),
      hE'Hi0, hE'HiLe, (fun _ => le_rfl), (fun _ => le_rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLoSand⟩
    · intro j; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ eHiVal
        exact (le_trans hE0Empty (mul_le_mul hCe0Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) ∅ ≤ 0; rw [hEHi1Z ∅]
      · change partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ eHiVal
        exact (le_trans hPromB.1 (mul_le_mul hCe2Le hScale1ToG hPfac1VS1NN hCearlyPos.le)).trans_eq (by dsimp only [eHiVal]; ring)
    · intro j A hANE; fin_cases j
      · change partialExpect pHi (H_hi 0) (w_hi 0) A ≤ e'HiVal
        exact (le_trans (hE0NE A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
      · change partialExpect pHi (H_hi 1) (w_hi 1) A ≤ 0; rw [hEHi1Z A]
      · change partialExpect pHi (H_hi 2) (w_hi 2) A ≤ e'HiVal
        exact (le_trans (hPromB.2 A hANE) (mul_le_mul_of_nonneg_left hScale1ToG (mul_nonneg (mul_nonneg hCep0 hL70) (Real.rpow_nonneg hnPos.le _)))).trans_eq (by dsimp only [e'HiVal]; ring)
    · intro j; simp [H_lo, E_lo, partialExpect]
    · intro j A _; simp [H_lo, E'_lo, partialExpect]
    · intro j; fin_cases j
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
      · change kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d ≤ (1 / 36 : ℝ) * G
        have hZ : kvConst d * Real.sqrt (E_hi 1 * E'_hi 1) * lam ^ d = 0 := by simp [E_hi, E'_hi]
        rw [hZ]; exact mul_nonneg (by norm_num) hGPos
      · exact hKvEarly _ _ heHi0 he'Hi0 le_rfl le_rfl
    · intro j; have hZ : kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d = 0 := by simp [E_lo, E'_lo]
      rw [hZ]; exact mul_nonneg (by norm_num) (show 0 ≤ stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r k from hGPos)
    · have hPE0NN : 0 ≤ partialExpect pHi (H_hi 0) (w_hi 0) ∅ := by
        rw [hCompPE0 pHi ∅]; exact Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => hpHi0 _)
      have hVR0 : 0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k := (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).1
      rw [abs_le]; constructor <;> linarith
    · rw [hEHi1Z ∅, zero_add]; linarith
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg]
      rw [abs_of_nonneg (stkResVRef_le_vScaleFull hn3 M_dir RB2 hm D₀ p.Mstk r k).1]; linarith
    · simp only [H_lo, partialExpect, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]; exact mul_nonneg (by norm_num) hGPos
    · -- Deterministic upper sandwich `hSandHi` at `k₀ > 0` (`Base_k0` + `I_prom`)!
      intro s hPosS hStop _ hNotFailS
      have hGoodS := hGoodOfStop s hPosS hStop
      have hInvEnd := seqGridSample_disjoint_and_fullBand1Invariant hmLe hn hPosS hGoodS hNotFailS hDisj0 hInv1_0 m₁ le_rfl
      let stEnd := (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st
      have hGlueAtK : pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2
          (Fin.last (stkResWinK1 hn M_dir RB2 m_micro D₀ hm q rk).1) = stEnd := by
        dsimp only [pathPrefix, gluePrefixSuffix, stkResWinK1, stkResWinK0, stEnd]
        have hNotLe : ¬ rk.1.2.1 ≤ stkResK0 rk.1.1 := by dsimp only [k, k₀, r] at hk0Lt; omega
        simp only [Fin.val_last]
        rw [dif_neg hNotLe]
      have hVE_s : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
          (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st.lineState l).1 < 2) →
          pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ∧
          pVirtOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st l ≤
            1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) := fun t l hl => hVE.2.2 t l _ hl
      have hTE_s : ∀ (t : Fin m₁) (v : Fin n × Fin n),
          pThinOfState spec (k₀ + t.1) (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (le_trans t.2.le hmLe)⟩).st v ≤ pThinHi t v :=
        fun t v => hTE.2.1 t v _
      rcases seqGridSample_deterministic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s with
        ⟨hGoal1, hGoal2, _, hGoal4, _, _, _⟩
      -- Every valid `f ∈ stkGeoRealizationsRes r` lies in `Base_all` AND `BaseAct`!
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
              rcases (mem_seqGridActiveOpen_iff spec st₀ A_win _).mp hAct with ⟨_, hxC⟩
              exact (Finset.mem_inter.mp hxC).1
            · have hiOp : i ∈ r.template.nonRootOpenSlots :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩
              have hOpEnd := hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)
              have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
              have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
                congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
              dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 hOpEnd⟩
        exact ⟨hfAll, Finset.mem_filter.mpr ⟨hfAll, fun j hj => (hNewAct j hj).1⟩⟩
      -- Split `stkResRawCount r stEnd` into `Base_k0` (`≤ H_hi 0 + H_hi 1`) and `Base_all \ Base_k0` (`≤ H_hi 2`)!
      have hPartA := seqGridSample_upper_microscopic_sandwich hmLe hn hPosS hGoodS hNotFailS hVE_s hTE_s m₁ le_rfl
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
      -- Part B (`f ∈ Base_all \ Base_k0`, valid at `stEnd`): inject into `I_prom` with indicator `1`!
      let PromF := (Base_all \ Base_k0).filter (IsStkStateValidRes r.template stEnd)
      have hPromEx : ∀ f ∈ PromF, ∃ x ∈ I_prom, x.1.2 = f ∧ (∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i)) = 1 := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfSD, hV⟩
        rcases Finset.mem_sdiff.mp hfSD with ⟨hfAll, hfNotK0⟩
        have hfG := (Finset.mem_filter.mp hfAll).1
        have hfAct : f ∈ BaseAct := (hValidInAll f hfG hV).2
        have hMic := (isStkStateValidRes_iff_microscopic hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 r.template stEnd hInvEnd.2.1 f).mp hV
        have hExDiff : ∃ i ∈ r.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0, siteStateSig st₀ (f i) d ≠ r.template.sig i d := by
          by_contra hAll; push Not at hAll
          exact hfNotK0 (Finset.mem_filter.mpr ⟨hfAll, fun i hi => funext fun d => hAll i hi d⟩)
        rcases hExDiff with ⟨i, hiOp, d, hNeSig⟩
        set l := band1LineOfPtDir d (f i)
        have hOp0 : f i ∈ st₀.openSet := by
          have hSub0 := hGoal2 0 m₁ (Nat.zero_le m₁) le_rfl
          have hInitSt : (s.ω_seq ⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le m₁) hmLe)⟩).st = st₀ :=
            congrArg (fun x => x.st) (seqGridProbSpace_prob_pos_steps hmLe hPosS).1
          dsimp only at hSub0; rw [hInitSt] at hSub0; exact hSub0 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp))
        have hSt0Le1 : (st₀.lineState l).1 ≤ 1 := by
          by_contra hGt; have hLt3 := (st₀.lineState l).2
          have hEq2 : st₀.lineState l = 2 := Fin.ext (show (st₀.lineState l).1 = 2 by omega)
          exact Finset.disjoint_left.mp (hInv1_0.1 l hEq2) hOp0 (mem_latticeLinePts_band1LineOfPtDir d (f i))
        have hMonoL : (st₀.lineState l).1 ≤ (stEnd.lineState l).1 := (hGoal4 l).1 m₁ le_rfl
        have hSigT : r.template.sig i d = true := by
          cases hTd : r.template.sig i d
          · exfalso
            have hEnd0 : (stEnd.lineState l).1 = 0 := hMic.2.2.2 i hiOp d hTd
            have hSt0Z : (st₀.lineState l).1 = 0 := by omega
            have hSig0 : siteStateSig st₀ (f i) d = false := by
              unfold siteStateSig; rw [decide_eq_false_iff_not]; intro h; have h1V : (st₀.lineState l).1 = 1 := congrArg Fin.val h; omega
            exact hNeSig (hSig0.trans hTd.symm)
          · rfl
        have hEnd1 : (stEnd.lineState l).1 = 1 := hMic.2.2.1 i hiOp d hSigT
        have hSt0Z : (st₀.lineState l).1 = 0 := by
          have hNe1 : st₀.lineState l ≠ 1 := fun h1 => hNeSig (by unfold siteStateSig; rw [decide_eq_true_eq.mpr h1, hSigT])
          have : (st₀.lineState l).1 ≠ 1 := fun h => hNe1 (Fin.ext h)
          omega
        rcases (hGoal4 l).2.2.1 m₁ le_rfl (show (st₀.lineState l).1 < (stEnd.lineState l).1 by omega) with ⟨a, hWa, hWaPl⟩
        have hNotEx : ∀ u, a = Sum.inl u → u ∉ ({f i} : Finset (Fin n × Fin n)) := fun u hu hMem => by
          rw [Finset.mem_singleton.mp hMem] at hu
          exact Finset.disjoint_left.mp hInvEnd.1 (hMic.1 (f i) (Finset.mem_image_of_mem _ hiOp)) (hWaPl (f i) hu)
        have hCW := mem_seqGridCandWit_of_lineWitnessHi hWa hNotEx
        have hwAct : seqGridWitActive spec st₀ A_win (seqGridToWit l a) := by
          by_contra hNA; rw [seqGridWitHi_eq_false_of_not_active s hNA] at hCW; cases hCW.2
        let x : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
            SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := ⟨(⟨i, d⟩, f), seqGridToWit l a⟩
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
          have hNot0 : f (midSlot j.1) ∉ st₀.placed := fun hIn0 =>
            Finset.notMem_empty _ (hPlEmp0 _ (hNewEqK0 j.1 j.2).ge ▸ Finset.mem_inter.mpr ⟨hIn0, hCell⟩)
          have hPtT := (mem_seqGridPlacedHi_iff_ptHi s _).mp ((Finset.mem_union.mp (hGoal1 m₁ le_rfl hPl)).resolve_left hNot0)
          rw [hPtT]; rfl
      have hPartB : (∑ _f ∈ PromF, (1 : ℝ)) ≤ hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s) := by
        let pickX : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) →
            (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
              SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun f =>
          if h : f ∈ PromF then Classical.choose (hPromEx f h) else ⟨(⟨0, ⟨(paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose, (paperBand1DirFinset_nonempty_of_one_le p.R0_pos).choose_spec⟩⟩, f), Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
        have hPickInj : ∀ f₁ ∈ PromF, ∀ f₂ ∈ PromF, pickX f₁ = pickX f₂ → f₁ = f₂ := fun f₁ h1 f₂ h2 hEq => by
          dsimp only [pickX] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
          have hF1 := (Classical.choose_spec (hPromEx f₁ h1)).2.1
          have hF2 := (Classical.choose_spec (hPromEx f₂ h2)).2.1
          rw [← hF1, ← hF2, hEq]
        have hPickSub : PromF.image pickX ⊆ I_prom := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          dsimp only [pickX]; rw [dif_pos hf]; exact (Classical.choose_spec (hPromEx f hf)).1
        rw [← (hCompEval s).2.2]
        calc (∑ _f ∈ PromF, (1 : ℝ))
            = ∑ f ∈ PromF, (1 : ℝ) * ∏ i ∈ edge_prom (pickX f), bitReal (seqGridPiHiFin s i) :=
              Finset.sum_congr rfl fun f hf => by dsimp only [pickX]; rw [dif_pos hf, (Classical.choose_spec (hPromEx f hf)).2.2, mul_one]
          _ = ∑ x ∈ PromF.image pickX, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) := by
              rw [Finset.sum_image (fun a ha b hb h => hPickInj a ha b hb h)]
          _ ≤ ∑ x ∈ I_prom, (1 : ℝ) * ∏ i ∈ edge_prom x, bitReal (seqGridPiHiFin s i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPickSub fun _ _ _ => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
      have hCountEq : stkResWinVPref hn M_dir RB2 m_micro D₀ hm q rk
          (pathPrefix (gluePrefixSuffix (stkResWinK0 hn M_dir RB2 m_micro D₀ hm q rk) pref₀ (fun i => (s.ω_seq i).st)) rk.1.2) =
          (∑ _f ∈ Base_k0.filter (IsStkStateValidRes r.template stEnd), (1 : ℝ)) + (∑ _f ∈ PromF, (1 : ℝ)) := by
        unfold stkResWinVPref stkResRawCount; rw [hGlueAtK, ← Finset.sum_filter]
        have hSubA : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter (IsStkStateValidRes r.template stEnd) ⊆ Base_all.filter (IsStkStateValidRes r.template stEnd) :=
          fun f hf => Finset.mem_filter.mpr ⟨(hValidInAll f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2).1, (Finset.mem_filter.mp hf).2⟩
        have hEqA : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter (IsStkStateValidRes r.template stEnd) =
            Base_all.filter (IsStkStateValidRes r.template stEnd) :=
          Finset.Subset.antisymm hSubA (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        rw [hEqA, ← Finset.sum_union (Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
        congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, PromF]
        constructor
        · rintro ⟨hfA, hV⟩; by_cases hK : f ∈ Base_k0; exact Or.inl ⟨hK, hV⟩; exact Or.inr ⟨⟨hfA, hK⟩, hV⟩
        · rintro (⟨hK, hV⟩ | ⟨⟨hfA, _⟩, hV⟩); exact ⟨(Finset.mem_filter.mp hK).1, hV⟩; exact ⟨hfA, hV⟩
      have hC := hCompEval s
      rw [hCountEq, ← hC.1, ← hC.2.1]; linarith


end NoThreeInLine.Closure
