import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Continuum.CertM400ValPos
import NoThreeInLine.Closure.ConcreteConStkTypes
import NoThreeInLine.Closure.ConcreteFourRulesDef

/-!
# Concrete Frozen-Window `SeqGrid` Positive-Support Engine & Single-Stage Parameter Discharge (`ConcreteConSeqParams`)

Discharges the probabilistic coupling layer of **Theorem 8.5 (`SeqGridSample`)** directly on
`concretePaperSpecFull` with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**:

1. **`concretePaperSpecFull_seqGrid_frozenWindow_tail_pos`**:
   Upgrades `ConcreteConEnsembleInst.concretePaperSpecFull_seqGrid_frozenWindow_tail` by setting
   `FailCoup s := SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0` (leaving
   `μ_grid.probOf FailCoup = μ_grid.probOf (SeqGridFailEvent ...)` unchanged!), so BOTH the upper
   and lower deterministic sandwiches receive `0 < μ_grid.prob s` directly as required by
   `ConcreteConWindowBridge.seqGridSample_upper/lower_microscopic_sandwich`!
2. **Exact Single-Stage Window Permanence (`certStageOfStep_eq_of_short_window`)**:
   Uses `unifiedStageMassNum_pos` (`1 ≤ unifiedStageMassNum st` for every `st : Fin 10594`) to prove
   that every window `[k₀, k₁)` starting at a stage entry tick `k₀ = certTick (unifiedCumMassNum st.castSucc) n`
   of length `m₁ < n / certMassDen - 1` lies strictly inside stage `st`, with constant active cell
   set `A_win = unifiedStageActiveCells R0 M_dir st` and constant strictly positive cell probability
   `spec.pCell (k₀ + t) c = p_const c ≥ p_min > 0`!
3. **Elementary Bernoulli & Chernoff Bounds (`one_sub_pow_bounds`, `chernoff_lower_exp_le`,
   `chernoff_upper_exp_le`, `geom_mgf_ptr_exp_le`)**:
   Pure algebraic bounds (using only `Real.add_one_le_exp`) discharging all 6 terms of
   `ConcreteConSeqSandwich.seqGridProbSpace_failEvent_prob_le`!
4. **Master Single-Stage `SeqGridFailEvent` & Coordinate Probability Theorem
   (`seqGrid_singleStage_params_discharge`)**:
   Constructs `(R_rej, L_lo, L_mid, p_c, D_lo, D_hi, ρ_min)` with `|F_c| * p_c = n^{-100}`,
   proving `μ_grid.probOf (SeqGridFailEvent ...) ≤ p_fail` (superpolynomial + `n^{-99}`) AND exact
   two-sided coordinate firing probability envelopes `(1 ± 4 ε_win) * (μ_c c / |F_c|)`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

set_option maxRecDepth 4096

/-! ### 1. Positive-Support Upgrade of `concretePaperSpecFull_seqGrid_frozenWindow_tail` -/

lemma probOf_or_prob_zero_eq {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω) (P : Ω → Prop) :
    μ.probOf (fun ω => P ω ∨ μ.prob ω = 0) = μ.probOf P := by
  unfold FinProbSpace.probOf
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω
  · simp [hP]
  · by_cases hZ : μ.prob ω = 0
    · simp [hP, hZ]
    · simp [hP, hZ]

/-- **POSITIVE-SUPPORT `SeqGridSample` FROZEN-WINDOW ENGINE (`concretePaperSpecFull_seqGrid_frozenWindow_tail_pos`)**:
    Identical bound to `concretePaperSpecFull_seqGrid_frozenWindow_tail`, but exposes
    `0 < μ_grid.prob s` directly to both deterministic sandwich hypotheses `hSandHi` and `hSandLo`! -/
theorem concretePaperSpecFull_seqGrid_frozenWindow_tail_pos
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam p_coup : ℝ}
    (hLam : 1 ≤ lam) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hSeqGrid : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let st₀ := pref₀ (Fin.last (k₀ r).1)
      let m₁ := (k₁ r).1 - (k₀ r).1
      ∀ (_hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell R0))
          (hAWin : ∀ t : Fin m₁, spec.A_cur ((k₀ r).1 + t.1) ⊆ A_win)
          (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
          (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
          (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
          (L_lo L_mid : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (p_c : {c : PaperRefinedCell R0 // c ∈ A_win} → ℝ)
          (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
          (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n R0 → ℝ)
          (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
          (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
          (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
          (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
          (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
          (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
          (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
          let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
            L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
          let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
          let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
          μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ dev r) ∧
          (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref r| ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_ref r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ ε_D r) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            0 < μ_grid.prob s →
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            0 < μ_grid.prob s →
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
              V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  refine concretePaperSpecFull_frozenWindow_tail_coupled hn R0 M_dir RB2 C0 uMax eta1 rStop
    k₀ k₁ hkLt V_pref v_ref hLam hpCoup0 ε_mean ε_exc ε_D dev ?_
  intro r pref₀ hG spec μ hPos
  let st₀ := pref₀ (Fin.last (k₀ r).1)
  let m₁ := (k₁ r).1 - (k₀ r).1
  let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
  rcases hSeqGrid r pref₀ hG hPos with
    ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
     pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
     H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
     hFailLe, hwHi, hDegHi, hwLo, hDegLo, hE'0Hi, hE'EHi, hE'0Lo, hE'ELo,
     hE0Hi, hE'Hi, hE0Lo, hE'Lo, hDevHi, hDevLo, hMeanHi, hExc, hMeanLo, hErrD, hSandHi, hSandLo⟩
  let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
    L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
  let eHi := seqGridHiEquivFin spec st₀ m₁ A_win
  let eLo := seqGridLoEquivFin spec st₀ m₁ A_win
  let pHiSmall := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eHi.symm
  let pLoSmall := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eLo.symm
  have hpHiSmall0 : ∀ i, 0 ≤ pHiSmall i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).1
  have hpHiSmall1 : ∀ i, pHiSmall i ≤ 1 := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).2
  have hpLoSmall0 : ∀ i, 0 ≤ pLoSmall i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).1
  have hpLoSmall1 : ∀ i, pLoSmall i ≤ 1 := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).2
  let pHiPad := padBernProb hCardHi pHiSmall
  let pLoPad := padBernProb hCardLo pLoSmall
  have hpHiPad0 : ∀ i, 0 ≤ pHiPad i := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).1
  have hpHiPad1 : ∀ i, pHiPad i ≤ 1 := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).2
  have hpLoPad0 : ∀ i, 0 ≤ pLoPad i := fun i => (padBernProb_bounds hCardLo hpLoSmall0 hpLoSmall1 i).1
  have hpLoPad1 : ∀ i, pLoPad i ≤ 1 := fun i => (padBernProb_bounds hCardLo hpLoSmall0 hpLoSmall1 i).2
  let H_hiPad := fun j => padHypergraph hCardHi (H_hi j)
  let w_hiPad := fun j => padHyperWeight hCardHi (w_hi j)
  let H_loPad := fun j => padHypergraph hCardLo (H_lo j)
  let w_loPad := fun j => padHyperWeight hCardLo (w_lo j)
  have hEmptyHi : ∀ j, partialExpect pHiPad (H_hiPad j) (w_hiPad j) ∅ = partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
    have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall ∅
    change partialExpect (padBernProb hCardHi pHiSmall) (padHypergraph hCardHi (H_hi j)) (padHyperWeight hCardHi (w_hi j)) ∅ = _
    rw [hP]
    split_ifs with hA
    · simp only [Finset.attach_empty, Finset.image_empty]
    · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
  have hEmptyLo : ∀ j, partialExpect pLoPad (H_loPad j) (w_loPad j) ∅ = partialExpect pLoSmall (H_lo j) (w_lo j) ∅ := fun j => by
    have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall ∅
    change partialExpect (padBernProb hCardLo pLoSmall) (padHypergraph hCardLo (H_lo j)) (padHyperWeight hCardLo (w_lo j)) ∅ = _
    rw [hP]
    split_ifs with hA
    · simp only [Finset.attach_empty, Finset.image_empty]
    · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
  have hExpPadHi : ∀ j,
      (bernProdSpace pHiPad hpHiPad0 hpHiPad1).expect (hypergraphPoly (H_hiPad j) (w_hiPad j)) =
      partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
    rw [expect_hypergraphPoly_eq_partialExpect_empty, hEmptyHi j]
  have hExpPadLo : ∀ j,
      (bernProdSpace pLoPad hpLoPad0 hpLoPad1).expect (hypergraphPoly (H_loPad j) (w_loPad j)) =
      partialExpect pLoSmall (H_lo j) (w_lo j) ∅ := fun j => by
    rw [expect_hypergraphPoly_eq_partialExpect_empty, hEmptyLo j]
  refine ⟨SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid, inferInstance,
    μ_grid,
    fun s => gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st),
    fun s => SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0,
    pHiPad, hpHiPad0, hpHiPad1, pLoPad, hpLoPad0, hpLoPad1,
    fun s => padBoolVec hCardHi (seqGridPiHiFin s),
    fun s => padBoolVec hCardLo (seqGridPiLoFin s),
    H_hiPad, w_hiPad, H_loPad, w_loPad, E_hi, E'_hi, E_lo, E'_lo,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE'0Hi, hE'EHi, hE'0Lo, hE'ELo,
    ?_, ?_, ?_, ?_, hDevHi, hDevLo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E
    exact seqGridProbSpace_glue_marginal_eq_condPrefix spec N R_rej m₁ (k₀ r) hmLe A_win hAWin
      pref₀ hFNe hPos L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · rw [probOf_or_prob_zero_eq]; exact hFailLe
  · intro E
    exact seqGridProbSpace_hi_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_hi A_win
      hCardHi hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · intro E
    exact seqGridProbSpace_lo_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_lo A_win
      hCardLo hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · intro j; exact (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.1 (hwHi j)
  · intro j; exact (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.2 d (hDegHi j)
  · intro j; exact (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.1 (hwLo j)
  · intro j; exact (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.2 d (hDegLo j)
  · intro j; rw [hEmptyHi j]; exact hE0Hi j
  · intro j A hANe
    have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall A
    change partialExpect pHiPad (H_hiPad j) (w_hiPad j) A ≤ E'_hi j
    rw [hP]
    split_ifs with hA
    · refine hE'Hi j _ ?_
      rcases hANe with ⟨a, ha⟩
      exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    · exact hE'0Hi j
  · intro j; rw [hEmptyLo j]; exact hE0Lo j
  · intro j A hANe
    have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall A
    change partialExpect pLoPad (H_loPad j) (w_loPad j) A ≤ E'_lo j
    rw [hP]
    split_ifs with hA
    · refine hE'Lo j _ ?_
      rcases hANe with ⟨a, ha⟩
      exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    · exact hE'0Lo j
  · rw [hExpPadHi 0]; exact hMeanHi
  · rw [hExpPadHi 1, hExpPadHi 2]; exact hExc
  · rw [hExpPadLo 0]; exact hMeanLo
  · simp_rw [hExpPadLo]; exact hErrD
  · intro s hStop hNF
    have hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s := fun h => hNF (Or.inl h)
    have hNe0 : μ_grid.prob s ≠ 0 := fun h => hNF (Or.inr h)
    have hPosS : 0 < μ_grid.prob s := lt_of_le_of_ne (μ_grid.prob_nonneg s) hNe0.symm
    have h0 := (padHypergraph_preserves_all hCardHi (H_hi 0) (w_hi 0)).1 (seqGridPiHiFin s)
    have h1 := (padHypergraph_preserves_all hCardHi (H_hi 1) (w_hi 1)).1 (seqGridPiHiFin s)
    have h2 := (padHypergraph_preserves_all hCardHi (H_hi 2) (w_hi 2)).1 (seqGridPiHiFin s)
    dsimp only [H_hiPad, w_hiPad]; rw [h0, h1, h2]
    exact hSandHi s hPosS hStop hNotFail
  · intro s hStop hNF
    have hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s := fun h => hNF (Or.inl h)
    have hNe0 : μ_grid.prob s ≠ 0 := fun h => hNF (Or.inr h)
    have hPosS : 0 < μ_grid.prob s := lt_of_le_of_ne (μ_grid.prob_nonneg s) hNe0.symm
    have h0 := (padHypergraph_preserves_all hCardLo (H_lo 0) (w_lo 0)).1 (seqGridPiLoFin s)
    have hS : ∀ j : Fin K_loss,
        hypergraphPoly (padHypergraph hCardLo (H_lo j.succ)) (padHyperWeight hCardLo (w_lo j.succ))
          (padBoolVec hCardLo (seqGridPiLoFin s)) =
        hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
      fun j => (padHypergraph_preserves_all hCardLo (H_lo j.succ) (w_lo j.succ)).1 (seqGridPiLoFin s)
    dsimp only [H_loPad, w_loPad]; rw [h0]
    simp_rw [hS]
    exact hSandLo s hPosS hStop hNotFail

/-! ### 2. Exact Single-Stage Window Permanence & Positive `pCell` Lower Bound -/

/-- Every unified stage `st : Fin 10594` spans at least `n / certMassDen` integer ticks! -/
theorem certStage_tick_gap_ge (st : Fin 10594) (n : ℕ) :
    certTick (unifiedCumMassNum st.castSucc) n + n / certMassDen ≤
      certTick (unifiedCumMassNum st.succ) n := by
  have hMass1 : 1 ≤ unifiedStageMassNum st := unifiedStageMassNum_pos st
  have hDenPos : 0 < certMassDen := by unfold certMassDen; omega
  have hSucc : unifiedCumMassNum st.castSucc + 1 ≤ unifiedCumMassNum st.succ := by
    rw [unifiedCumMassNum_succ st]; omega
  have hDivMul : (n / certMassDen) * certMassDen ≤ n := Nat.div_mul_le_self n certMassDen
  unfold certTick
  have h1 : (unifiedCumMassNum st.castSucc * n + certMassDen - 1) + (n / certMassDen) * certMassDen ≤
      unifiedCumMassNum st.succ * n + certMassDen - 1 := by
    have hMul := Nat.mul_le_mul_right n hSucc
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  have h2 := Nat.div_le_div_right (c := certMassDen) h1
  rwa [Nat.add_mul_div_right _ _ hDenPos] at h2

/-- Any short window `[k₀, k₀ + m₁)` starting at stage entry tick `k₀ = certTick (unifiedCumMassNum st.castSucc) n`
    with `m₁ ≤ n / certMassDen` and `k₀ + m₁ ≤ ⌊certMass * n⌋` stays strictly inside stage `st`! -/
theorem certStageOfStep_eq_of_short_window {n : ℕ} (st : Fin 10594) {m₁ : ℕ}
    (hm₁ : m₁ ≤ n / certMassDen)
    (hEnd : certTick (unifiedCumMassNum st.castSucc) n + m₁ ≤ Nat.floor (certMass * (n : ℝ)))
    (t : Fin m₁) :
    certStageOfStep n (certTick (unifiedCumMassNum st.castSucc) n + t.1) = st := by
  have hkLtN : certTick (unifiedCumMassNum st.castSucc) n + t.1 < Nat.floor (certMass * (n : ℝ)) := by
    have := t.2; omega
  rw [certStageOfStep_eq_iff_window hkLtN]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hGap := certStage_tick_gap_ge st n
  have := t.2; omega

/-- Uniform `n`-independent strictly positive lower bound on `spec.pCell k c` across ALL
    `(st, c)` with `c ∈ unifiedStageActiveCells R0 M_dir st`! -/
theorem exists_pCell_pos_lower (R0 M_dir : ℕ) :
    ∃ p_min : ℝ, 0 < p_min ∧ ∀ (st : Fin 10594) (c : PaperRefinedCell R0),
      c ∈ unifiedStageActiveCells R0 M_dir st →
      p_min ≤ unifiedStagePCell R0 M_dir st c := by
  have hCellPos : ∀ (st : Fin 10594) (c : PaperRefinedCell R0),
      c ∈ unifiedStageActiveCells R0 M_dir st →
      0 < unifiedStagePCell R0 M_dir st c := by
    intro st c hc
    rcases unifiedStageActiveCellsGen_mem_cases (gridTreeGet certStageGrid) st hc with
      ⟨_, hArea, ⟨h1, _⟩ | ⟨hNot1, _, _, hStEq⟩⟩
    · unfold unifiedStagePCell unifiedStagePCellGen
      rw [if_pos h1]
      positivity
    · unfold unifiedStagePCell unifiedStagePCellGen
      rw [if_neg hNot1]
      have hsLt : st.1 - 10000 < 594 := by omega
      have hMassPos : (0 : ℝ) < (certStageMass (st.1 - 10000) : ℝ) :=
        Nat.cast_pos.mpr (certStageMass_pos _ hsLt)
      have hValPos : 0 < gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 :=
        certValGrid_pos_of_stage_pos c.coarseCell.2.1 c.coarseCell.1.1
          c.coarseCell.2.2 c.coarseCell.1.2 (by omega)
      have hValPosR : (0 : ℝ) < (gridTreeGet certValGrid c.coarseCell.2.1 c.coarseCell.1.1 : ℝ) :=
        Nat.cast_pos.mpr hValPos
      dsimp only
      positivity
  have hPerStage : ∀ (st : Fin 10594),
      ∃ p_st : ℝ, 0 < p_st ∧ ∀ c ∈ unifiedStageActiveCells R0 M_dir st,
        p_st ≤ unifiedStagePCell R0 M_dir st c := by
    intro st
    let A := unifiedStageActiveCells R0 M_dir st
    by_cases hNE : A.Nonempty
    · obtain ⟨c₀, hc₀A, hMin⟩ := A.exists_min_image (fun c => unifiedStagePCell R0 M_dir st c) hNE
      exact ⟨unifiedStagePCell R0 M_dir st c₀, hCellPos st c₀ hc₀A, fun c hc => hMin c hc⟩
    · refine ⟨1, zero_lt_one, fun c hc => ?_⟩
      exact absurd ⟨c, hc⟩ hNE
  suffices hInd : ∀ k : ℕ, k ≤ 10594 →
      ∃ p_min : ℝ, 0 < p_min ∧ ∀ (st : Fin 10594), st.1 < k →
        ∀ c ∈ unifiedStageActiveCells R0 M_dir st,
          p_min ≤ unifiedStagePCell R0 M_dir st c by
    obtain ⟨p_min, hpPos, hB⟩ := hInd 10594 le_rfl
    exact ⟨p_min, hpPos, fun st c hc => hB st st.2 c hc⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, zero_lt_one, fun st hlt => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨p₁, hp₁, hB₁⟩ := ih (by omega)
    let st₀ : Fin 10594 := ⟨k, by omega⟩
    obtain ⟨p₂, hp₂, hB₂⟩ := hPerStage st₀
    refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun st hlt c hc => ?_⟩
    by_cases hEq : st.1 = k
    · have hStEq : st = st₀ := Fin.ext hEq
      rw [hStEq] at hc ⊢
      exact le_trans (min_le_right p₁ p₂) (hB₂ c hc)
    · exact le_trans (min_le_left p₁ p₂) (hB₁ st (by omega) c hc)

/-! ### 3. Elementary Bernoulli & Chernoff Algebraic Bounds (Zero Calculus!) -/

lemma one_sub_pow_le_linear {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ L : ℕ, 1 - (1 - p) ^ L ≤ (L : ℝ) * p
  | 0 => by simp
  | L + 1 => by
    have hIH := one_sub_pow_le_linear hp0 hp1 L
    have hPowNN : 0 ≤ (1 - p) ^ L := pow_nonneg (by linarith) L
    have hPowLe1 : (1 - p) ^ L ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma linear_sub_sq_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ L : ℕ, (L : ℝ) * p - ((L : ℝ) * p) ^ 2 ≤ 1 - (1 - p) ^ L
  | 0 => by simp
  | L + 1 => by
    have hIH := linear_sub_sq_le_one_sub_pow hp0 hp1 L
    have hLNN : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hPowStep : (1 - p) ^ (L + 1) ≤ (1 - p) * (1 - (L : ℝ) * p + ((L : ℝ) * p) ^ 2) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [Nat.cast_add, Nat.cast_one]
    have hCube : 0 ≤ (L : ℝ) ^ 2 * p ^ 3 := by positivity
    have hSq : 0 ≤ (L : ℝ) * p ^ 2 := by positivity
    have hP2 : 0 ≤ p ^ 2 := sq_nonneg p
    nlinarith

lemma exp_neg_le_one_sub_add_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hExpPos : 0 < Real.exp t := Real.exp_pos t
  have hProd : (1 + t) * Real.exp (-t) ≤ 1 := by
    calc (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1Pos : 0 < 1 + t := by linarith
  have hDiv : Real.exp (-t) ≤ 1 / (1 + t) := (le_div_iff₀' h1Pos).mpr hProd
  have hAlg : 1 ≤ (1 + t) * (1 - t + t ^ 2) := by
    have : 0 ≤ t ^ 3 := pow_nonneg ht 3
    nlinarith
  exact le_trans hDiv ((div_le_iff₀' h1Pos).mpr hAlg)

lemma exp_le_one_add_add_two_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + s + 2 * s ^ 2 := by
  have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hProd : (1 - s) * Real.exp s ≤ 1 := by
    calc (1 - s) * Real.exp s ≤ Real.exp (-s) * Real.exp s :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1Pos : 0 < 1 - s := by linarith
  have hDiv : Real.exp s ≤ 1 / (1 - s) := (le_div_iff₀' h1Pos).mpr hProd
  have hAlg : 1 ≤ (1 - s) * (1 + s + 2 * s ^ 2) := by
    have : 0 ≤ s ^ 2 * (1 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
    nlinarith
  exact le_trans hDiv ((div_le_iff₀' h1Pos).mpr hAlg)

/-- Lower Chernoff exponent bound at `η = δ / 2`: `(exp (-η) - 1) * μ + η * D ≤ -(δ^2 / 4) * μ`. -/
lemma chernoff_lower_exp_le {μ δ D : ℝ} (hμ : 0 ≤ μ) (hδ0 : 0 ≤ δ) (hD : D ≤ (1 - δ) * μ) :
    (Real.exp (-(δ / 2)) - 1) * μ + (δ / 2) * D ≤ -(δ ^ 2 / 4) * μ := by
  have hE := exp_neg_le_one_sub_add_sq (t := δ / 2) (by linarith)
  have h1 : (Real.exp (-(δ / 2)) - 1) * μ ≤ (-(δ / 2) + (δ / 2) ^ 2) * μ :=
    mul_le_mul_of_nonneg_right (by linarith) hμ
  have h2 : (δ / 2) * D ≤ (δ / 2) * ((1 - δ) * μ) :=
    mul_le_mul_of_nonneg_left hD (by linarith)
  linarith [show (-(δ / 2) + (δ / 2) ^ 2) * μ + (δ / 2) * ((1 - δ) * μ) = -(δ ^ 2 / 4) * μ by ring]

/-- Upper Chernoff exponent bound at `η = δ / 4`: `(exp η - 1) * μ - η * D ≤ -(δ^2 / 8) * μ`. -/
lemma chernoff_upper_exp_le {μ δ D : ℝ} (hμ : 0 ≤ μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hD : (1 + δ) * μ ≤ D) :
    (Real.exp (δ / 4) - 1) * μ - (δ / 4) * D ≤ -(δ ^ 2 / 8) * μ := by
  have hE := exp_le_one_add_add_two_sq (s := δ / 4) (by linarith) (by linarith)
  have h1 : (Real.exp (δ / 4) - 1) * μ ≤ (δ / 4 + 2 * (δ / 4) ^ 2) * μ :=
    mul_le_mul_of_nonneg_right (by linarith) hμ
  have h2 : (δ / 4) * ((1 + δ) * μ) ≤ (δ / 4) * D :=
    mul_le_mul_of_nonneg_left hD (by linarith)
  linarith [show (δ / 4 + 2 * (δ / 4) ^ 2) * μ - (δ / 4) * ((1 + δ) * μ) = -(δ ^ 2 / 8) * μ by ring]

/-- Geometric-MGF pointer exponent bound at `ρ_min = 1 - r` (`r ≤ ε / 8`, `lam = ε / 2`, `D_hi ≥ (1 + 2 ε) μ`). -/
lemma geom_mgf_ptr_exp_le {ρ_min ε μ D_hi : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hρLo : 1 - ε / 8 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    (hμ : 0 ≤ μ) (hD : (1 + 2 * ε) * μ ≤ D_hi) :
    (1 - ρ_min) * Real.exp (ε / 2) < 1 ∧
    -(ε / 2) * D_hi + ((ρ_min * Real.exp (ε / 2)) / (1 - (1 - ρ_min) * Real.exp (ε / 2)) - 1) * μ ≤
      -(ε ^ 2 / 4) * μ := by
  set lam := ε / 2
  have hExp : Real.exp lam ≤ 1 + lam + 2 * lam ^ 2 :=
    exp_le_one_add_add_two_sq (by dsimp only [lam]; linarith) (by dsimp only [lam]; linarith)
  have hExpLe2 : Real.exp lam ≤ 2 := by dsimp only [lam] at hExp; nlinarith
  have hR0 : 0 ≤ 1 - ρ_min := by linarith
  have hRLe : 1 - ρ_min ≤ ε / 8 := by linarith
  have hProd : (1 - ρ_min) * Real.exp lam ≤ ε / 4 := by
    calc (1 - ρ_min) * Real.exp lam ≤ (ε / 8) * 2 :=
          mul_le_mul hRLe hExpLe2 (Real.exp_pos _).le (by linarith)
      _ = ε / 4 := by ring
  have hDom : (1 - ρ_min) * Real.exp lam < 1 := by linarith
  refine ⟨hDom, ?_⟩
  have hDenPos : 0 < 1 - (1 - ρ_min) * Real.exp lam := by linarith
  have hMSub : (ρ_min * Real.exp lam) / (1 - (1 - ρ_min) * Real.exp lam) - 1 =
      (Real.exp lam - 1) / (1 - (1 - ρ_min) * Real.exp lam) := by
    rw [div_sub_one hDenPos.ne']; congr 1; ring
  rw [hMSub]
  have hLamPos : 0 < lam := by dsimp only [lam]; linarith
  have hNumLe : Real.exp lam - 1 ≤ ε / 2 + ε ^ 2 / 2 := by dsimp only [lam] at hExp; nlinarith
  have hNumNN : 0 ≤ Real.exp lam - 1 := by linarith [Real.add_one_le_exp lam, hLamPos]
  have hDenGe : 1 - ε / 4 ≤ 1 - (1 - ρ_min) * Real.exp lam := by linarith
  have hFrac : (Real.exp lam - 1) / (1 - (1 - ρ_min) * Real.exp lam) ≤ ε / 2 + (3 / 4) * ε ^ 2 := by
    rw [div_le_iff₀ hDenPos]
    have hAlg : ε / 2 + ε ^ 2 / 2 ≤ (ε / 2 + (3 / 4) * ε ^ 2) * (1 - ε / 4) := by nlinarith
    have hMono : (ε / 2 + (3 / 4) * ε ^ 2) * (1 - ε / 4) ≤
        (ε / 2 + (3 / 4) * ε ^ 2) * (1 - (1 - ρ_min) * Real.exp lam) :=
      mul_le_mul_of_nonneg_left hDenGe (by positivity)
    linarith
  have h1 : ((Real.exp lam - 1) / (1 - (1 - ρ_min) * Real.exp lam)) * μ ≤
      (ε / 2 + (3 / 4) * ε ^ 2) * μ := mul_le_mul_of_nonneg_right hFrac hμ
  have h2 : -lam * D_hi ≤ -lam * ((1 + 2 * ε) * μ) := by
    have hMul := mul_le_mul_of_nonneg_left hD hLamPos.le
    linarith only [hMul, show -lam * D_hi = -(lam * D_hi) by ring,
      show -lam * ((1 + 2 * ε) * μ) = -(lam * ((1 + 2 * ε) * μ)) by ring]
  have hAlg2 : -lam * ((1 + 2 * ε) * μ) + (ε / 2 + (3 / 4) * ε ^ 2) * μ = -(ε ^ 2 / 4) * μ := by
    dsimp only [lam]; ring
  linarith only [h1, h2, hAlg2]

/-! ### 4. Master Single-Stage `SeqGrid` Parameter Builder & `SeqGridFailEvent` Discharge -/

set_option maxHeartbeats 1600000 in
/-- **SINGLE-STAGE `SeqGridFailEvent` & COORDINATE PROBABILITY DISCHARGE**:
    Given ANY single-stage window `[k₀, k₀ + m₁)` with `m₁ ≤ N - k₀`, active cell set `A_win`,
    constant cell weights `spec.pCell (k₀ + t) c = p_const c`, `μ_min ≤ m₁ * p_const c` for all
    `c ∈ A_win`, and `ε_win ∈ (0, 1/16]` with `4 ≤ ε_win * μ_min`, `m₁ ≤ n^2`, `100 ≤ n`:
    explicitly constructs `(R_rej, L_lo, L_mid, p_c, D_lo, D_hi, ρ_min)` with `|F_c| * p_c = n^{-100}`
    and proves BOTH:
    1. `μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_fail` (closed-form vanishing bound), AND
    2. Tight coordinate firing probability sandwiches `(1 ± 4 ε_win) * (μ_c c / |F_c|)` on `seqGridProbHi`
       and `seqGridProbLo`! -/
theorem seqGrid_singleStage_params_discharge
    {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (k₀ m₁ mFull : ℕ) (hmLe : m₁ ≤ mFull) (A_win : Finset C)
    (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
    (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
    (pVirtLo pVirtDel : Fin m₁ → L_idx → ℝ)
    (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
    (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
    (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
    (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
    {ε_win μ_min : ℝ} (hn100 : 100 ≤ n) (hm₁Le : m₁ ≤ n ^ 2)
    (hε0 : 0 < ε_win) (hε1 : ε_win ≤ 1 / 16)
    (hεGeN : (n : ℝ) ^ (-50 : ℝ) ≤ ε_win)
    (hμMinPos : 0 < μ_min) (hεμ : 8 ≤ ε_win * μ_min)
    (hμLower : ∀ c : {c : C // c ∈ A_win},
      μ_min ≤ ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0)
    (hμUpper : ∀ c : {c : C // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) ≤ (m₁ : ℝ))
    (hSmallRatio : ∀ c : {c : C // c ∈ A_win},
      (∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0) /
        ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) ≤ ε_win / 4)
    (R_rej : ℕ) :
    let ρ_min : ℝ := 1 - ε_win / 8
    let μ_c : {c : C // c ∈ A_win} → ℝ := fun c =>
      ∑ t : Fin m₁, if c.1 ∈ spec.A_cur (k₀ + t.1) then spec.pCell (k₀ + t.1) c.1 else 0
    let p_c : {c : C // c ∈ A_win} → ℝ := fun c =>
      1 / (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * ((n : ℝ) ^ (100 : ℕ)))
    let D_lo : {c : C // c ∈ A_win} → ℕ := fun c => Nat.floor ((1 - 2 * ε_win) * μ_c c)
    let D_hi : {c : C // c ∈ A_win} → ℕ := fun c => Nat.ceil ((1 + 2 * ε_win) * μ_c c)
    let L_lo : {c : C // c ∈ A_win} → ℕ := fun c =>
      Nat.floor ((1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)))
    let L_mid : {c : C // c ∈ A_win} → ℕ := fun c =>
      Nat.ceil (7 * ε_win * μ_c c * ((n : ℝ) ^ (100 : ℕ)))
    have hpc0 : ∀ c, 0 ≤ p_c c := fun c => by dsimp only [p_c]; positivity
    have hpc1 : ∀ c, p_c c ≤ 1 := fun c => by
      dsimp only [p_c]
      have hF1 : (1 : ℝ) ≤ ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
        Nat.one_le_cast.mpr (hFNe c.1 c.2).card_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (100 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hF1 hn1)
        (mul_nonneg (zero_le_one.trans hF1) (zero_le_one.trans hn1))
    let μ_grid := seqGridProbSpace spec st₀ R_rej k₀ m₁ mFull A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
    μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤
      (m₁ : ℝ) * (ε_win / 8) ^ R_rej +
      4 * (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) +
      (A_win.card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ∧
    (∀ (c : {c : C // c ∈ A_win}) (x : {x : Fin n × Fin n // x ∈ st₀.openSet ∩ spec.cellPts c.1}),
      let r_c := μ_c c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
      (1 - 4 * ε_win) * r_c ≤ seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨c, x⟩)) ∧
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inl ⟨c, x⟩)) ≤ (1 - 2 * ε_win) * r_c ∧
      seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl (Sum.inr ⟨c, x⟩)) ≤ 8 * ε_win * r_c ∧
      (1 - 4 * ε_win) * r_c ≤ seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ∧
      seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi (Sum.inl ⟨c, x⟩) ≤ (1 + 5 * ε_win) * r_c) := by
  intro ρ_min μ_c p_c D_lo D_hi L_lo L_mid hpc0 hpc1 μ_grid
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn100Pos : (0 : ℝ) < (n : ℝ) ^ (100 : ℕ) := pow_pos hnPos 100
  have hInvN100 : (1 : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ ε_win / 16 := by
    have hPow : (16 : ℝ) * ((n : ℝ) ^ (50 : ℕ)) ≤ (n : ℝ) ^ (100 : ℕ) := by
      have h50 : (16 : ℝ) ≤ (n : ℝ) ^ (50 : ℕ) :=
        calc (16 : ℝ) ≤ (n : ℝ) ^ (1 : ℕ) := by rw [pow_one]; exact_mod_cast (by omega : 16 ≤ n)
          _ ≤ (n : ℝ) ^ (50 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
      have hMul := mul_le_mul_of_nonneg_right h50 (pow_nonneg hnPos.le 50)
      rwa [← pow_add] at hMul
    have hRpow : (n : ℝ) ^ (-50 : ℝ) = 1 / ((n : ℝ) ^ (50 : ℕ)) := by
      rw [Real.rpow_neg hnPos.le, show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have h1 : 1 / ((n : ℝ) ^ (100 : ℕ)) ≤ (1 / ((n : ℝ) ^ (50 : ℕ))) / 16 := by
      rw [div_div, one_div_le_one_div hn100Pos (by positivity)]
      linarith
    linarith [hRpow ▸ hεGeN]
  have hInvN100_le1 : (1 : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ 1 / 256 := by linarith
  -- Per-cell auxiliary inequalities:
  have hCellAux : ∀ c : {c : C // c ∈ A_win},
      let F := ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
      let q_sf := F * (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))
      0 < F ∧
      (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) / ((n : ℝ) ^ (100 : ℕ)) ≤ q_sf ∧
      q_sf ≤ 1 / ((n : ℝ) ^ (100 : ℕ)) ∧
      (1 - 3 * ε_win) * μ_c c - 1 / ((n : ℝ) ^ (100 : ℕ)) ≤ (L_lo c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ∧
      (L_lo c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ (1 - 3 * ε_win) * μ_c c ∧
      7 * ε_win * μ_c c ≤ (L_mid c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ∧
      (L_mid c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ 7 * ε_win * μ_c c + 1 / ((n : ℝ) ^ (100 : ℕ)) := by
    intro c F q_sf
    have hFPos : 0 < F := Nat.cast_pos.mpr (hFNe c.1 c.2).card_pos
    have hμNN : 0 ≤ μ_c c := le_trans hμMinPos.le (hμLower c)
    have hFp : F * p_c c = 1 / ((n : ℝ) ^ (100 : ℕ)) := by
      dsimp only [F, p_c]; field_simp [hFPos.ne', hn100Pos.ne']
    have hPowLe1 : (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1) ≤ 1 :=
      pow_le_one₀ (by linarith [hpc1 c]) (by linarith [hpc0 c])
    have hPowGe : 1 - 1 / ((n : ℝ) ^ (100 : ℕ)) ≤
        (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1) := by
      have h1 := one_sub_pow_le_linear (hpc0 c) (hpc1 c) ((st₀.openSet ∩ spec.cellPts c.1).card - 1)
      have hLeF : (((st₀.openSet ∩ spec.cellPts c.1).card - 1 : ℕ) : ℝ) ≤ F := by
        dsimp only [F]; exact_mod_cast Nat.sub_le _ 1
      have h2 : (((st₀.openSet ∩ spec.cellPts c.1).card - 1 : ℕ) : ℝ) * p_c c ≤ F * p_c c :=
        mul_le_mul_of_nonneg_right hLeF (hpc0 c)
      linarith
    have hQsfHi : q_sf ≤ 1 / ((n : ℝ) ^ (100 : ℕ)) := by
      dsimp only [q_sf]; rw [← mul_assoc, hFp]
      exact le_trans (mul_le_mul_of_nonneg_left hPowLe1 (by positivity)) (by rw [mul_one])
    have hQsfLo : (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) / ((n : ℝ) ^ (100 : ℕ)) ≤ q_sf := by
      dsimp only [q_sf]; rw [← mul_assoc, hFp]
      calc (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) / ((n : ℝ) ^ (100 : ℕ))
          = (1 / ((n : ℝ) ^ (100 : ℕ))) * (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) := by ring
        _ ≤ (1 / ((n : ℝ) ^ (100 : ℕ))) * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1) :=
            mul_le_mul_of_nonneg_left hPowGe (div_nonneg zero_le_one hn100Pos.le)
    have hLo1 : (L_lo c : ℝ) ≤ (1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)) :=
      Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) hμNN) hn100Pos.le)
    have hLo2 : (1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)) - 1 ≤ (L_lo c : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)))]
    have hMid1 : 7 * ε_win * μ_c c * ((n : ℝ) ^ (100 : ℕ)) ≤ (L_mid c : ℝ) := Nat.le_ceil _
    have hMid2 : (L_mid c : ℝ) ≤ 7 * ε_win * μ_c c * ((n : ℝ) ^ (100 : ℕ)) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by linarith) hμNN) hn100Pos.le)).le
    refine ⟨hFPos, hQsfLo, hQsfHi, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hn100Pos]; linarith [show ((1 - 3 * ε_win) * μ_c c - 1 / ((n : ℝ) ^ (100 : ℕ))) * ((n : ℝ) ^ (100 : ℕ)) =
        (1 - 3 * ε_win) * μ_c c * ((n : ℝ) ^ (100 : ℕ)) - 1 by field_simp [hn100Pos.ne']]
    · exact (div_le_iff₀ hn100Pos).mpr hLo1
    · exact (le_div_iff₀ hn100Pos).mpr hMid1
    · rw [div_le_iff₀ hn100Pos]; linarith [show (7 * ε_win * μ_c c + 1 / ((n : ℝ) ^ (100 : ℕ))) * ((n : ℝ) ^ (100 : ℕ)) =
        7 * ε_win * μ_c c * ((n : ℝ) ^ (100 : ℕ)) + 1 by field_simp [hn100Pos.ne']]
  constructor
  · -- Part 1: Bound `μ_grid.probOf (SeqGridFailEvent ...)` via `seqGridProbSpace_failEvent_prob_le`!
    have hFail := seqGridProbSpace_failEvent_prob_le spec st₀ R_rej k₀ m₁ mFull hmLe A_win hAWin hFNe
      L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      (ρ_min := ρ_min) (by dsimp only [ρ_min]; linarith) (by dsimp only [ρ_min]; linarith)
      D_lo D_hi
      (fun _ => ε_win / 2) (fun _ => ε_win / 2) (fun _ => ε_win) (fun _ => (3 / 16 : ℝ) * ε_win)
      (fun _ => by linarith)
      (fun c => (geom_mgf_ptr_exp_le hε0 (by linarith) le_rfl (by linarith)
        (le_trans hμMinPos.le (hμLower c)) (Nat.le_ceil _)).1)
      (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
    dsimp only at hFail
    have hT1 : (m₁ : ℝ) * (1 - ρ_min) ^ R_rej = (m₁ : ℝ) * (ε_win / 8) ^ R_rej := by
      dsimp only [ρ_min]; ring_nf
    have hExpDec : ∀ c : {c : C // c ∈ A_win}, Real.exp (-(ε_win ^ 2 / 32) * μ_c c) ≤
        Real.exp (-(ε_win ^ 2 / 32) * μ_min) := fun c =>
      Real.exp_le_exp.mpr (by
        have := hμLower c; have hSq : 0 ≤ ε_win ^ 2 / 32 := by positivity
        nlinarith)
    have hT2 : (∑ c : {c : C // c ∈ A_win},
        Real.exp (-(ε_win / 2) * (D_hi c : ℝ) +
          ((ρ_min * Real.exp (ε_win / 2)) / (1 - (1 - ρ_min) * Real.exp (ε_win / 2)) - 1) * μ_c c)) ≤
        (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              refine Finset.sum_le_sum fun c _ => le_trans (Real.exp_le_exp.mpr ?_) (hExpDec c)
              have hG := (geom_mgf_ptr_exp_le hε0 (by linarith) le_rfl (by linarith)
                (le_trans hμMinPos.le (hμLower c)) (Nat.le_ceil _)).2
              have hμPos : 0 < μ_c c := lt_of_lt_of_le hμMinPos (hμLower c)
              have h0 : 0 ≤ ε_win ^ 2 * μ_c c := mul_nonneg (sq_nonneg ε_win) hμPos.le
              linarith only [hG, h0,
                show -(ε_win ^ 2 / 4) * μ_c c = -(1 / 4 : ℝ) * (ε_win ^ 2 * μ_c c) by ring,
                show -(ε_win ^ 2 / 32) * μ_c c = -(1 / 32 : ℝ) * (ε_win ^ 2 * μ_c c) by ring]
        _ = (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hT3 : (∑ c : {c : C // c ∈ A_win},
        Real.exp ((Real.exp (-(ε_win / 2)) - 1) *
          (((L_lo c + L_mid c : ℕ) : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
            (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)))) +
          (ε_win / 2) * (D_hi c : ℝ))) ≤
        (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              refine Finset.sum_le_sum fun c _ => le_trans (Real.exp_le_exp.mpr ?_) (hExpDec c)
              rcases hCellAux c with ⟨_, hQsfLo, _, hLoLo, _, hMidLo, _⟩
              have hμGe : μ_min ≤ μ_c c := hμLower c
              have hμPos : 0 < μ_c c := lt_of_lt_of_le hμMinPos hμGe
              have hSumL : (1 + 4 * ε_win) * μ_c c - 1 / ((n : ℝ) ^ (100 : ℕ)) ≤
                  (((L_lo c + L_mid c : ℕ) : ℝ)) / ((n : ℝ) ^ (100 : ℕ)) := by
                push_cast; rw [add_div]; linarith
              have hProdGe : (1 + 3.5 * ε_win) * μ_c c ≤
                  (((L_lo c + L_mid c : ℕ) : ℝ)) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                    (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))) := by
                have h1 : (((L_lo c + L_mid c : ℕ) : ℝ) / ((n : ℝ) ^ (100 : ℕ))) * (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) ≤
                    (((L_lo c + L_mid c : ℕ) : ℝ)) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                      (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))) := by
                  have := mul_le_mul_of_nonneg_left hQsfLo (Nat.cast_nonneg (L_lo c + L_mid c))
                  linarith [show (((L_lo c + L_mid c : ℕ) : ℝ) / ((n : ℝ) ^ (100 : ℕ))) * (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) =
                    ((L_lo c + L_mid c : ℕ) : ℝ) * ((1 - 1 / ((n : ℝ) ^ (100 : ℕ))) / ((n : ℝ) ^ (100 : ℕ))) by ring]
                have h2 : (1 + 3.5 * ε_win) * μ_c c ≤
                    ((1 + 4 * ε_win) * μ_c c - 1 / ((n : ℝ) ^ (100 : ℕ))) * (1 - 1 / ((n : ℝ) ^ (100 : ℕ))) := by
                  have hEpsμ : 8 ≤ ε_win * μ_c c := le_trans hεμ (mul_le_mul_of_nonneg_left hμGe hε0.le)
                  nlinarith only [hInvN100, hInvN100_le1, hε0, hε1, hμPos, hEpsμ]
                exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_right hSumL (by linarith)) h1)
              have hDhiLe : (D_hi c : ℝ) ≤ (1 + 2.25 * ε_win) * μ_c c := by
                have hC := (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ 1 + 2 * ε_win) hμPos.le)).le
                have hEpsμ : 8 ≤ ε_win * μ_c c := le_trans hεμ (mul_le_mul_of_nonneg_left hμGe hε0.le)
                linarith only [hC, hEpsμ]
              have hExpNeg : Real.exp (-(ε_win / 2)) - 1 ≤ 0 := by
                have := Real.exp_le_one_iff.mpr (show -(ε_win / 2) ≤ 0 by linarith); linarith
              have hStep1 : (Real.exp (-(ε_win / 2)) - 1) *
                    (((L_lo c + L_mid c : ℕ) : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                      (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)))) ≤
                  (Real.exp (-(ε_win / 2)) - 1) * ((1 + 3.5 * ε_win) * μ_c c) :=
                mul_le_mul_of_nonpos_left hProdGe hExpNeg
              have hDLe : (D_hi c : ℝ) ≤ (1 - ε_win) * ((1 + 3.5 * ε_win) * μ_c c) := by
                have h1 : 1 + 2.25 * ε_win ≤ (1 - ε_win) * (1 + 3.5 * ε_win) := by nlinarith only [hε0, hε1]
                have hM := mul_le_mul_of_nonneg_right h1 hμPos.le
                linarith only [hDhiLe, hM,
                  show (1 - ε_win) * (1 + 3.5 * ε_win) * μ_c c = (1 - ε_win) * ((1 + 3.5 * ε_win) * μ_c c) by ring]
              have hCh := chernoff_lower_exp_le (μ := (1 + 3.5 * ε_win) * μ_c c) (δ := ε_win)
                (D := (D_hi c : ℝ)) (by positivity) hε0.le hDLe
              have hScale : -(ε_win ^ 2 / 4) * ((1 + 3.5 * ε_win) * μ_c c) ≤ -(ε_win ^ 2 / 32) * μ_c c := by
                have h1 : (1 / 32 : ℝ) ≤ (1 / 4) * (1 + 3.5 * ε_win) := by linarith only [hε0]
                have hM := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ε_win) hμPos.le)
                linarith only [hM,
                  show (1 / 32 : ℝ) * (ε_win ^ 2 * μ_c c) = (ε_win ^ 2 / 32) * μ_c c by ring,
                  show ((1 / 4 : ℝ) * (1 + 3.5 * ε_win)) * (ε_win ^ 2 * μ_c c) = (ε_win ^ 2 / 4) * ((1 + 3.5 * ε_win) * μ_c c) by ring]
              linarith only [hStep1, hCh, hScale]
        _ = (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hT4 : (∑ c : {c : C // c ∈ A_win},
        Real.exp ((Real.exp (-ε_win) - 1) * μ_c c + ε_win * (D_lo c : ℝ))) ≤
        (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              refine Finset.sum_le_sum fun c _ => le_trans (Real.exp_le_exp.mpr ?_) (hExpDec c)
              have hμPos : 0 < μ_c c := lt_of_lt_of_le hμMinPos (hμLower c)
              have hDloLe : (D_lo c : ℝ) ≤ (1 - 2 * ε_win) * μ_c c :=
                Nat.floor_le (mul_nonneg (by linarith) hμPos.le)
              have hCh := chernoff_lower_exp_le (μ := μ_c c) (δ := 2 * ε_win) (D := (D_lo c : ℝ))
                hμPos.le (by linarith) hDloLe
              have hEq : (2 * ε_win) / 2 = ε_win := by ring
              rw [hEq] at hCh
              have h0 : 0 ≤ ε_win ^ 2 * μ_c c := mul_nonneg (sq_nonneg ε_win) hμPos.le
              linarith only [hCh, h0,
                show -((2 * ε_win) ^ 2 / 4) * μ_c c = -(ε_win ^ 2 * μ_c c) by ring,
                show -(ε_win ^ 2 / 32) * μ_c c = -(1 / 32 : ℝ) * (ε_win ^ 2 * μ_c c) by ring]
        _ = (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hT5 : (∑ c : {c : C // c ∈ A_win},
        Real.exp ((Real.exp ((3 / 16 : ℝ) * ε_win) - 1) *
          ((L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
            (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)))) -
          ((3 / 16 : ℝ) * ε_win) * (D_lo c : ℝ))) ≤
        (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              refine Finset.sum_le_sum fun c _ => le_trans (Real.exp_le_exp.mpr ?_) (hExpDec c)
              rcases hCellAux c with ⟨_, _, hQsfHi, _, hLoHi, _, _⟩
              have hμGe : μ_min ≤ μ_c c := hμLower c
              have hμPos : 0 < μ_c c := lt_of_lt_of_le hμMinPos hμGe
              have hEpsμ : 8 ≤ ε_win * μ_c c := le_trans hεμ (mul_le_mul_of_nonneg_left hμGe hε0.le)
              have hProdLe : (L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                    (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1))) ≤
                  (1 - 3 * ε_win) * μ_c c := by
                have h1 := mul_le_mul_of_nonneg_left hQsfHi (Nat.cast_nonneg (L_lo c))
                have h2 : (L_lo c : ℝ) * (1 / ((n : ℝ) ^ (100 : ℕ))) = (L_lo c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) := by ring
                linarith only [h1, h2, hLoHi]
              have hDloGe : (1 - 2.25 * ε_win) * μ_c c ≤ (D_lo c : ℝ) := by
                have hF := Nat.lt_floor_add_one ((1 - 2 * ε_win) * μ_c c)
                linarith only [hF, hEpsμ]
              have hExpPos : 0 ≤ Real.exp ((3 / 16 : ℝ) * ε_win) - 1 := by
                linarith [Real.add_one_le_exp ((3 / 16 : ℝ) * ε_win), hε0]
              have hStep1 : (Real.exp ((3 / 16 : ℝ) * ε_win) - 1) *
                    ((L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) *
                      (p_c c * (1 - p_c c) ^ ((st₀.openSet ∩ spec.cellPts c.1).card - 1)))) ≤
                  (Real.exp ((3 / 16 : ℝ) * ε_win) - 1) * ((1 - 3 * ε_win) * μ_c c) :=
                mul_le_mul_of_nonneg_left hProdLe hExpPos
              have hDGe : (1 + (3 / 4 : ℝ) * ε_win) * ((1 - 3 * ε_win) * μ_c c) ≤ (D_lo c : ℝ) := by
                have h1 : (1 + (3 / 4 : ℝ) * ε_win) * (1 - 3 * ε_win) ≤ 1 - 2.25 * ε_win := by
                  nlinarith only [sq_nonneg ε_win]
                have hM := mul_le_mul_of_nonneg_right h1 hμPos.le
                linarith only [hDloGe, hM,
                  show (1 + (3 / 4 : ℝ) * ε_win) * (1 - 3 * ε_win) * μ_c c =
                    (1 + (3 / 4 : ℝ) * ε_win) * ((1 - 3 * ε_win) * μ_c c) by ring]
              have hCh := chernoff_upper_exp_le (μ := (1 - 3 * ε_win) * μ_c c) (δ := (3 / 4 : ℝ) * ε_win)
                (D := (D_lo c : ℝ)) (mul_nonneg (by linarith only [hε1]) hμPos.le) (by linarith only [hε0]) (by linarith only [hε1]) hDGe
              have hEq316 : ((3 / 4 : ℝ) * ε_win) / 4 = (3 / 16 : ℝ) * ε_win := by ring
              rw [hEq316] at hCh
              have hScale : -(((3 / 4 : ℝ) * ε_win) ^ 2 / 8) * ((1 - 3 * ε_win) * μ_c c) ≤ -(ε_win ^ 2 / 32) * μ_c c := by
                have h1 : (1 / 32 : ℝ) ≤ (9 / 128 : ℝ) * (1 - 3 * ε_win) := by linarith only [hε1]
                have hM := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ε_win) hμPos.le)
                linarith only [hM,
                  show (1 / 32 : ℝ) * (ε_win ^ 2 * μ_c c) = (ε_win ^ 2 / 32) * μ_c c by ring,
                  show ((9 / 128 : ℝ) * (1 - 3 * ε_win)) * (ε_win ^ 2 * μ_c c) =
                    (((3 / 4 : ℝ) * ε_win) ^ 2 / 8) * ((1 - 3 * ε_win) * μ_c c) by ring]
              linarith only [hStep1, hCh, hScale]
        _ = (A_win.card : ℝ) * Real.exp (-(ε_win ^ 2 / 32) * μ_min) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hT6 : (∑ c : {c : C // c ∈ A_win},
        (L_lo c : ℝ) * (((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c) ^ 2) ≤
        (A_win.card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ)) := by
      calc _ ≤ ∑ c : {c : C // c ∈ A_win}, (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ)) := by
              refine Finset.sum_le_sum fun c _ => ?_
              rcases hCellAux c with ⟨hFPos, _, _, _, hLoHi, _, _⟩
              have hFp : ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) * p_c c = 1 / ((n : ℝ) ^ (100 : ℕ)) := by
                dsimp only [p_c]; field_simp [hFPos.ne', hn100Pos.ne']
              rw [hFp]
              have hEq : (L_lo c : ℝ) * (1 / ((n : ℝ) ^ (100 : ℕ))) ^ 2 =
                  ((L_lo c : ℝ) / ((n : ℝ) ^ (100 : ℕ))) / ((n : ℝ) ^ (100 : ℕ)) := by ring
              rw [hEq]
              apply div_le_div_of_nonneg_right _ hn100Pos.le
              have hμNN : 0 ≤ μ_c c := le_trans hμMinPos.le (hμLower c)
              have h1 : (1 - 3 * ε_win) * μ_c c ≤ μ_c c := by nlinarith
              exact le_trans hLoHi (le_trans h1 (hμUpper c))
        _ = (A_win.card : ℝ) * (m₁ : ℝ) / ((n : ℝ) ^ (100 : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    linarith only [hFail, hT1, hT2, hT3, hT4, hT5, hT6]
  · -- Part 2: Exact coordinate firing probability sandwiches for `seqGridProbLo` and `seqGridProbHi`!
    intro c x r_c
    rcases hCellAux c with ⟨hFPos, _, _, hLoLo, hLoHi, hMidLo, hMidHi⟩
    have hμGe : μ_min ≤ μ_c c := hμLower c
    have hμPos : 0 < μ_c c := lt_of_lt_of_le hμMinPos hμGe
    have hrPos : 0 < r_c := div_pos hμPos hFPos
    have hrLe : r_c ≤ ε_win / 4 := hSmallRatio c
    have hEpsμ : 8 ≤ ε_win * μ_c c := le_trans hεμ (mul_le_mul_of_nonneg_left hμGe hε0.le)
    have hMulEq : ∀ L : ℕ, (L : ℝ) * p_c c = ((L : ℝ) / ((n : ℝ) ^ (100 : ℕ))) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) := fun L => by
      dsimp only [p_c]; field_simp [hFPos.ne', hn100Pos.ne']
    have hLoProdLo : (1 - 3.25 * ε_win) * r_c ≤ (L_lo c : ℝ) * p_c c := by
      rw [hMulEq]
      have h1 : (1 - 3.25 * ε_win) * μ_c c ≤ (L_lo c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) := by
        linarith only [hLoLo, hInvN100_le1, hEpsμ]
      dsimp only [r_c]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hFPos.le
    have hLoProdHi : (L_lo c : ℝ) * p_c c ≤ (1 - 3 * ε_win) * r_c := by
      rw [hMulEq]; dsimp only [r_c]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hLoHi hFPos.le
    have hMidProdHi : (L_mid c : ℝ) * p_c c ≤ 8 * ε_win * r_c := by
      rw [hMulEq]
      have h1 : (L_mid c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) ≤ 8 * ε_win * μ_c c := by
        linarith only [hMidHi, hInvN100_le1, hEpsμ]
      dsimp only [r_c]
      calc (L_mid c : ℝ) / ((n : ℝ) ^ (100 : ℕ)) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)
          ≤ (8 * ε_win * μ_c c) / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ) :=
            div_le_div_of_nonneg_right h1 hFPos.le
        _ = 8 * ε_win * (μ_c c / ((st₀.openSet ∩ spec.cellPts c.1).card : ℝ)) := by ring
    have hHiProdLo : (1 - 3.25 * ε_win) * r_c ≤ (((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c := by
      push_cast; rw [add_mul]
      linarith only [hLoProdLo, mul_nonneg (Nat.cast_nonneg (L_mid c)) (hpc0 c)]
    have hHiProdHi : (((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c ≤ (1 + 5 * ε_win) * r_c := by
      push_cast; rw [add_mul]; linarith only [hLoProdHi, hMidProdHi]
    have hLoB1 := linear_sub_sq_le_one_sub_pow (hpc0 c) (hpc1 c) (L_lo c)
    have hLoB2 := one_sub_pow_le_linear (hpc0 c) (hpc1 c) (L_lo c)
    have hMidB2 := one_sub_pow_le_linear (hpc0 c) (hpc1 c) (L_mid c)
    have hHiB1 := linear_sub_sq_le_one_sub_pow (hpc0 c) (hpc1 c) (L_lo c + L_mid c)
    have hHiB2 := one_sub_pow_le_linear (hpc0 c) (hpc1 c) (L_lo c + L_mid c)
    -- Both `seqGridProbLo` and `seqGridProbHi` simplify directly to `1 - (1 - p_c c)^L`!
    change (1 - 4 * ε_win) * r_c ≤ 1 - (1 - p_c c) ^ (L_lo c) ∧
      1 - (1 - p_c c) ^ (L_lo c) ≤ (1 - 2 * ε_win) * r_c ∧
      1 - (1 - p_c c) ^ (L_mid c) ≤ 8 * ε_win * r_c ∧
      (1 - 4 * ε_win) * r_c ≤ 1 - (1 - p_c c) ^ (L_lo c + L_mid c) ∧
      1 - (1 - p_c c) ^ (L_lo c + L_mid c) ≤ (1 + 5 * ε_win) * r_c
    have hEpsRPos : 0 ≤ ε_win * r_c := mul_nonneg hε0.le hrPos.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hSq : ((L_lo c : ℝ) * p_c c) ^ 2 ≤ (ε_win / 4) * r_c := by
        have h1 : (L_lo c : ℝ) * p_c c ≤ r_c := by linarith only [hLoProdHi, hEpsRPos]
        have h2 : 0 ≤ (L_lo c : ℝ) * p_c c := mul_nonneg (Nat.cast_nonneg _) (hpc0 c)
        nlinarith only [h1, h2, hrLe, hrPos]
      linarith only [hLoB1, hLoProdLo, hSq, hEpsRPos]
    · linarith only [hLoB2, hLoProdHi, hEpsRPos]
    · exact le_trans hMidB2 hMidProdHi
    · have hSq : ((((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c) ^ 2 ≤ (1 / 2) * ε_win * r_c := by
        have h1 : (((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c ≤ (21 / 16 : ℝ) * r_c := by
          have hC : 1 + 5 * ε_win ≤ (21 / 16 : ℝ) := by linarith only [hε1]
          have hM := mul_le_mul_of_nonneg_right hC hrPos.le
          exact le_trans hHiProdHi hM
        have h2 : 0 ≤ (((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c := mul_nonneg (Nat.cast_nonneg _) (hpc0 c)
        have h3 : ((((L_lo c + L_mid c : ℕ) : ℝ)) * p_c c) ^ 2 ≤ ((21 / 16 : ℝ) * r_c) ^ 2 := by
          nlinarith only [h1, h2]
        have h4 : ((21 / 16 : ℝ) * r_c) ^ 2 ≤ 2 * (r_c * r_c) := by
          nlinarith only [sq_nonneg r_c]
        have h5 : r_c * r_c ≤ (ε_win / 4) * r_c := mul_le_mul_of_nonneg_right hrLe hrPos.le
        linarith only [h3, h4, h5, show 2 * ((ε_win / 4) * r_c) = (1 / 2) * ε_win * r_c by ring]
      linarith only [hHiB1, hHiProdLo, hSq, hEpsRPos]
    · exact le_trans hHiB2 hHiProdHi

end NoThreeInLine.Closure
