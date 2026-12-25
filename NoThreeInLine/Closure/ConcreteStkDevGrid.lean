import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkDevWindows

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1600000 in
/-- **PREFIX-CENTERED ACTIVE-WINDOW `SeqGrid` TAIL ENGINE (`concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef`)**:
    Exact drop-in upgrade of `concretePaperSpecFull_seqGrid_frozenWindow_tail_active` allowing an
    `F_{k₀ r}`-measurable window center `v_ref r pref₀`! -/
theorem concretePaperSpecFull_seqGrid_frozenWindow_tail_active_prefRef
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (isRetired : ι_win → FullProcessState n (PaperBand1LineIdx n R0) → Prop)
    (hRetMono : ∀ (r : ι_win)
      (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).prob ω →
      isRetired r (ω (k₀ r)) → isRetired r (ω (k₁ r)))
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : (r : ι_win) → (Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam p_coup : ℝ}
    (hLam : 1 ≤ lam) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hSeqGrid : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      let tol : ι_win → ℝ := fun r' =>
        ε_mean r' + max (ε_exc r') (ε_D r') + max 3 ((K_loss : ℝ) + 1) * dev r'
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ ruleFrozenWindowActivePrefRef k₀ k₁ hkLt isRetired V_pref v_ref tol j
          (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      ¬ isRetired r (pref₀ (Fin.last (k₀ r).1)) →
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
          (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref r pref₀| ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_ref r pref₀| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ ε_D r) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            0 < μ_grid.prob s →
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ isRetired r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            0 < μ_grid.prob s →
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ isRetired r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
              V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindowActivePrefRef k₀ k₁ hkLt isRetired V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro spec μ tol rWin
  set B_kv : ℝ :=
    p_coup +
    6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
    2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)
  have hB0 : 0 ≤ B_kv := by dsimp only [B_kv]; positivity
  let GoodPref : (r : ι_win) → (Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
    fun r pref₀ =>
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) ∧
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rWin j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) ∧
      ¬ isRetired r (pref₀ (Fin.last (k₀ r).1))
  have hSub :
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => ∃ r : ι_win,
        GoodPref r (pathPrefix ω (k₀ r)) ∧
        ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
          tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))|)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · split_ifs with hL hR
      · exact le_rfl
      · exfalso; apply hR
        rcases hL with ⟨hWinN, hWinLe⟩
        have hEx := (firstFailure_le_iff (fun j => rWin j (pathPrefix ω j))
          ⟨prefixStop rWin ω, Nat.lt_succ_of_le hWinN⟩).mp le_rfl
        rcases hEx with ⟨j, hjLe, r, hjk1, hNotRet1, hTol⟩
        subst hjk1
        have hEndPt : pathPrefix ω (k₁ r) (Fin.last (k₁ r).1) = ω (k₁ r) := by unfold pathPrefix; congr 1
        rw [hEndPt] at hNotRet1
        have hStartPt : pathPrefix ω (k₀ r) (Fin.last (k₀ r).1) = ω (k₀ r) := by unfold pathPrefix; congr 1
        have hNotRet0 : ¬ isRetired r (pathPrefix ω (k₀ r) (Fin.last (k₀ r).1)) := fun hRet0 =>
          hNotRet1 (hRetMono r ω hP (hStartPt ▸ hRet0))
        have hk1Le : (k₁ r).1 ≤ prefixStop rStop ω := le_trans (Fin.le_iff_val_le_val.mp hjLe) hWinLe
        have hTol' : tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))| := by
          exact hTol
        refine ⟨r, ⟨?_, ?_, hNotRet0⟩, hk1Le, hNotRet1, hTol'⟩
        · intro j₀ hj₀ hBad
          have hStopLe : prefixStop rStop ω ≤ j₀.1 :=
            (firstFailure_le_iff (fun j => rStop j (pathPrefix ω j)) j₀).mpr ⟨j₀, le_rfl, by
              have hEqP : (fun i : Fin (j₀.1 + 1) => pathPrefix ω (k₀ r) ⟨i.1,
                  Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj₀))⟩) =
                  pathPrefix ω j₀ := by funext i; rfl
              rw [← hEqP]; exact hBad⟩
          have hj0Lt : j₀.1 < (k₁ r).1 :=
            lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₀) (Fin.lt_iff_val_lt_val.mp (hkLt r))
          omega
        · intro j₀ hj₀ hBad
          have hWinLe0 : prefixStop rWin ω ≤ j₀.1 :=
            (firstFailure_le_iff (fun j => rWin j (pathPrefix ω j)) j₀).mpr ⟨j₀, le_rfl, by
              have hEqP : (fun i : Fin (j₀.1 + 1) => pathPrefix ω (k₀ r) ⟨i.1,
                  Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj₀))⟩) =
                  pathPrefix ω j₀ := by funext i; rfl
              rw [← hEqP]; exact hBad⟩
          have hj0Lt : j₀.1 < (k₁ r).1 :=
            lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₀) (Fin.lt_iff_val_lt_val.mp (hkLt r))
          exact hj0Lt.not_ge ((Fin.le_iff_val_le_val.mp hjLe).trans hWinLe0)
      · exact μ.prob_nonneg ω
      · exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  calc μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ r : ι_win,
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))|)) := hSub
    _ ≤ ∑ r : ι_win, μ.probOf (fun ω =>
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))|)) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι_win, B_kv := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine probOf_prefGood_and_bad_le_of_cond μ (k₀ r) (GoodPref r)
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))|)
          hB0 fun pref₀ hG hPos => ?_
        let st₀ := pref₀ (Fin.last (k₀ r).1)
        let m₁ := (k₁ r).1 - (k₀ r).1
        let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
        rcases hSeqGrid r pref₀ hG.1 hG.2.1 hG.2.2 hPos with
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
          rw [hP]; split_ifs with hA
          · simp only [Finset.attach_empty, Finset.image_empty]
          · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
        have hEmptyLo : ∀ j, partialExpect pLoPad (H_loPad j) (w_loPad j) ∅ = partialExpect pLoSmall (H_lo j) (w_lo j) ∅ := fun j => by
          have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall ∅
          change partialExpect (padBernProb hCardLo pLoSmall) (padHypergraph hCardLo (H_lo j)) (padHyperWeight hCardLo (w_lo j)) ∅ = _
          rw [hP]; split_ifs with hA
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
        have hGlueEnd : ∀ (s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid),
            gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st) (k₁ r) =
            (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st := fun s => by
          unfold gluePrefixSuffix
          have hNotLe : ¬ ((k₁ r).1 ≤ (k₀ r).1) := Nat.not_le_of_lt (Fin.lt_iff_val_lt_val.mp (hkLt r))
          simp only [hNotLe, ↓reduceDIte]
          rfl
        have hMain := frozen_coupling_independent_split_prob_coupled
          (v := v_ref r pref₀) (ε_mean := ε_mean r) (ε_exc := ε_exc r) (ε_D := ε_D r)
          (condPrefixProbSpace μ (k₀ r) pref₀ hPos) μ_grid
          (fun s => gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st))
          (fun E => seqGridProbSpace_glue_marginal_eq_condPrefix spec N R_rej m₁ (k₀ r) hmLe A_win hAWin
            pref₀ hFNe hPos L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E)
          (fun s => SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0)
          (by rw [probOf_or_prob_zero_eq])
          pHiPad hpHiPad0 hpHiPad1 pLoPad hpLoPad0 hpLoPad1
          (fun s => padBoolVec hCardHi (seqGridPiHiFin s))
          (fun s => padBoolVec hCardLo (seqGridPiLoFin s))
          (fun E => seqGridProbSpace_hi_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_hi A_win
            hCardHi hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E)
          (fun E => seqGridProbSpace_lo_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_lo A_win
            hCardLo hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E)
          d H_hiPad w_hiPad H_loPad w_loPad
          (fun j => (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.1 (hwHi j))
          (fun j => (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.2 d (hDegHi j))
          (fun j => (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.1 (hwLo j))
          (fun j => (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.2 d (hDegLo j))
          E_hi E'_hi E_lo E'_lo hE'0Hi hE'EHi hE'0Lo hE'ELo hLam
          (fun j => by rw [hEmptyHi j]; exact hE0Hi j)
          (fun j A hANe => by
            have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall A
            change partialExpect pHiPad (H_hiPad j) (w_hiPad j) A ≤ E'_hi j
            rw [hP]; split_ifs with hA
            · refine hE'Hi j _ ?_
              rcases hANe with ⟨a, ha⟩
              exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
            · exact hE'0Hi j)
          (fun j => by rw [hEmptyLo j]; exact hE0Lo j)
          (fun j A hANe => by
            have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall A
            change partialExpect pLoPad (H_loPad j) (w_loPad j) A ≤ E'_lo j
            rw [hP]; split_ifs with hA
            · refine hE'Lo j _ ?_
              rcases hANe with ⟨a, ha⟩
              exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
            · exact hE'0Lo j)
          hDevHi hDevLo
          (fun ω => V_pref r (pathPrefix ω (k₁ r)))
          (fun ω => (k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)))
          (by rw [hExpPadHi 0]; exact hMeanHi)
          (by rw [hExpPadHi 1, hExpPadHi 2]; exact hExc)
          (by rw [hExpPadLo 0]; exact hMeanLo)
          (by simp_rw [hExpPadLo]; exact hErrD)
          (fun s ⟨hStop, hNotRet⟩ hNF => by
            have hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s := fun h => hNF (Or.inl h)
            have hNe0 : μ_grid.prob s ≠ 0 := fun h => hNF (Or.inr h)
            have hPosS : 0 < μ_grid.prob s := lt_of_le_of_ne (μ_grid.prob_nonneg s) hNe0.symm
            rw [hGlueEnd s] at hNotRet
            have h0 := (padHypergraph_preserves_all hCardHi (H_hi 0) (w_hi 0)).1 (seqGridPiHiFin s)
            have h1 := (padHypergraph_preserves_all hCardHi (H_hi 1) (w_hi 1)).1 (seqGridPiHiFin s)
            have h2 := (padHypergraph_preserves_all hCardHi (H_hi 2) (w_hi 2)).1 (seqGridPiHiFin s)
            dsimp only [H_hiPad, w_hiPad]; rw [h0, h1, h2]
            exact hSandHi s hPosS hStop hNotRet hNotFail)
          (fun s ⟨hStop, hNotRet⟩ hNF => by
            have hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s := fun h => hNF (Or.inl h)
            have hNe0 : μ_grid.prob s ≠ 0 := fun h => hNF (Or.inr h)
            have hPosS : 0 < μ_grid.prob s := lt_of_le_of_ne (μ_grid.prob_nonneg s) hNe0.symm
            rw [hGlueEnd s] at hNotRet
            have h0 := (padHypergraph_preserves_all hCardLo (H_lo 0) (w_lo 0)).1 (seqGridPiLoFin s)
            have hS : ∀ j : Fin K_loss,
                hypergraphPoly (padHypergraph hCardLo (H_lo j.succ)) (padHyperWeight hCardLo (w_lo j.succ))
                  (padBoolVec hCardLo (seqGridPiLoFin s)) =
                hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
              fun j => (padHypergraph_preserves_all hCardLo (H_lo j.succ) (w_lo j.succ)).1 (seqGridPiLoFin s)
            dsimp only [H_loPad, w_loPad]; rw [h0]; simp_rw [hS]
            exact hSandLo s hPosS hStop hNotRet hNotFail)
        -- On `condPrefixProbSpace μ (k₀ r) pref₀ hPos`, `pathPrefix ω (k₀ r) = pref₀` holds a.s.!
        have hEqCond : (condPrefixProbSpace μ (k₀ r) pref₀ hPos).probOf
            (fun ω => (k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
              tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r (pathPrefix ω (k₀ r))|) =
          (condPrefixProbSpace μ (k₀ r) pref₀ hPos).probOf
            (fun ω => ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
              tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r pref₀|) := by
          unfold FinProbSpace.probOf
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hEqP : pathPrefix ω (k₀ r) = pref₀
          · simp only [hEqP, and_assoc]
          · have hZero : (condPrefixProbSpace μ (k₀ r) pref₀ hPos).prob ω = 0 := by
              unfold condPrefixProbSpace; dsimp only; rw [if_neg hEqP]
            simp [hZero]
        rw [hEqCond]; exact hMain.trans (add_le_add (add_le_add hFailLe le_rfl) le_rfl)
    _ = (Fintype.card ι_win : ℝ) * B_kv := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 2b. Parent-Partition Identity, Tail Factor Bounds & Deterministic Center-Difference Theorem -/

attribute [local implicit_reducible] stkResParentIdx

private lemma stk_mid_inj {m : ℕ} : Function.Injective (midSlot (m := m)) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)

private lemma stk_parent_slot {n M m D S : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M m D S) (k : ℕ)
    (τ : {j : Fin r.pathLen // j ∈ stkResPNew r k} → Band1StateSig certScheduleBaseActual.R0)
    (i : Fin (2 * r.pathLen + 1)) :
    (stkResParentIdx r k τ).template.isPlaced i = true ↔
      ∃ j ∈ stkResPOld r k, i = midSlot j := by
  constructor
  · intro h
    unfold Band3PathTemplateRes.isPlaced at h
    split_ifs at h with hOdd
    · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, of_decide_eq_true h, Fin.ext (by dsimp [midSlot]; omega)⟩
  · rintro ⟨j,hj,rfl⟩
    exact ((stkResParentIdx r k τ).template.isPlaced_midSlot j).trans (decide_eq_true hj)

/-- Exact weighted parent-partition identity: for ANY `r : StkResIdx`, `k₀`, `st₀`, and weight `wt`,
    summing `∑ f ∈ stkResValidSet (stkResParentIdx r k₀ τ) st₀, wt f` over all
    `τ : {j // j ∈ stkResPNew r k₀} → Band1StateSig` equals the sum of `wt f` over `Base(r, k₀, st₀)`! -/
lemma stkRes_parent_base_partition {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k₀ : ℕ)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (wt : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → ℝ) :
    let p := certScheduleBaseActual
    let P_old := stkResPOld r k₀
    let Base := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
      (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i)
    (∑ τ : ({j : Fin r.pathLen // j ∈ stkResPNew r k₀} → Band1StateSig p.R0),
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ M_stk (stkResParentIdx r k₀ τ) st₀, wt f) =
    ∑ f ∈ Base, wt f := by
  intro p P_old Base
  set P_new := stkResPNew r k₀
  have hGeoEq : ∀ τ : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0),
      stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk (stkResParentIdx r k₀ τ) =
      stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r := fun _ => rfl
  have hPerF : ∀ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r,
      (∑ τ : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0),
        if IsStkStateValidRes (stkResParentIdx r k₀ τ).template st₀ f then wt f else 0) =
      if (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)) ∧
         (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) then wt f else 0 := fun f _ => by
    split_ifs with hB
    · let τ₀ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0 := fun j => siteStateSig st₀ (f (midSlot j.1))
      rw [Finset.sum_eq_single τ₀]
      · rw [if_pos]; refine ⟨fun i hi0 hT => ?_, fun i hi0 hF => ?_⟩
        · have hInOld := (stk_parent_slot r k₀ τ₀ i).mp hT
          have hA := hB.1 i hi0; unfold IsSlotActiveAt at hA; rwa [if_pos hInOld] at hA
        · have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            intro hO
            exact Bool.false_ne_true (hF.symm.trans ((stk_parent_slot r k₀ τ₀ i).mpr hO))
          have hA := hB.1 i hi0; unfold IsSlotActiveAt at hA; rw [if_neg hNotOld] at hA
          refine ⟨hA, ?_⟩
          dsimp only [stkResParentIdx]
          split_ifs with hEx
          · exact congrArg (fun u => siteStateSig st₀ (f u)) (Classical.choose_spec hEx)
          · have hiOp : i ∈ r.template.nonRootOpenSlots := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi0⟩
              by_contra hPlT; have hT : r.template.isPlaced i = true := Bool.eq_true_of_not_eq_false hPlT
              unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
              · let j0 : Fin r.pathLen := ⟨i.1 / 2, by have : i.1 < 2 * r.pathLen + 1 := i.2; omega⟩
                have hj0New : j0 ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, fun hO =>
                  hNotOld ⟨j0, hO, Fin.ext (by dsimp [midSlot, j0]; omega)⟩⟩
                exact hEx ⟨⟨j0, hj0New⟩, Fin.ext (by dsimp [midSlot, j0]; omega)⟩
            exact hB.2 i hiOp
      · intro τ _ hne; rw [if_neg]; intro hV; apply hne; funext j
        have hNotOld : j.1 ∉ P_old := (Finset.mem_filter.mp j.2).2.2
        have hF : (stkResParentIdx r k₀ τ).template.isPlaced (midSlot j.1) = false := by
          exact ((stkResParentIdx r k₀ τ).template.isPlaced_midSlot j.1).trans (decide_eq_false hNotOld)
        have hSig := (hV.2 (midSlot j.1) (by simp [midSlot]) hF).2
        have hEx : ∃ j' : {j : Fin r.pathLen // j ∈ P_new}, midSlot j.1 = midSlot j'.1 := ⟨j, rfl⟩
        dsimp only [stkResParentIdx] at hSig; rw [dif_pos hEx] at hSig
        have hCh : Classical.choose hEx = j := Subtype.ext (stk_mid_inj (Classical.choose_spec hEx).symm)
        rw [hCh] at hSig; exact hSig.symm
      · intro h; exact (h (Finset.mem_univ τ₀)).elim
    · refine Finset.sum_eq_zero fun τ _ => ?_; rw [if_neg]; intro hV; apply hB
      refine ⟨fun i hi0 => ?_, fun i hiOp => ?_⟩
      · unfold IsSlotActiveAt; split_ifs with hInOld
        · rcases hInOld with ⟨j, hj, rfl⟩
          exact hV.1 (midSlot j) hi0 ((stk_parent_slot r k₀ τ _).mpr ⟨j,hj,rfl⟩)
        · have hF : (stkResParentIdx r k₀ τ).template.isPlaced i = false := by
            exact Bool.eq_false_iff.mpr (fun h => hInOld ((stk_parent_slot r k₀ τ i).mp h))
          exact (hV.2 i hi0 hF).1
      · have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hiOp).2
        have hiF : r.template.isPlaced i = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
        have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
          rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hiF
          rw [(Finset.mem_filter.mp hj).2.1] at hiF; cases hiF
        have hNotNew : ¬ (∃ j : {j : Fin r.pathLen // j ∈ P_new}, i = midSlot j.1) := by
          rintro ⟨j, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hiF
          rw [(Finset.mem_filter.mp j.2).2.1] at hiF; cases hiF
        have hFPar : (stkResParentIdx r k₀ τ).template.isPlaced i = false := by
          exact Bool.eq_false_iff.mpr (fun h => hNotOld ((stk_parent_slot r k₀ τ i).mp h))
        have hSig := (hV.2 i hi0 hFPar).2
        dsimp only [stkResParentIdx] at hSig; rw [dif_neg hNotNew] at hSig; exact hSig
  calc (∑ τ : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0),
          ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ M_stk (stkResParentIdx r k₀ τ) st₀, wt f)
      = ∑ τ : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0),
          ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r,
            if IsStkStateValidRes (stkResParentIdx r k₀ τ).template st₀ f then wt f else 0 :=
        Finset.sum_congr rfl fun τ _ => by unfold stkResValidSet; erw [Finset.sum_filter]; rfl
    _ = ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r,
          ∑ τ : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0),
            if IsStkStateValidRes (stkResParentIdx r k₀ τ).template st₀ f then wt f else 0 := Finset.sum_comm
    _ = ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r,
          if (∀ i : Fin (2 * r.pathLen + 1), i.1 ≠ 0 → IsSlotActiveAt st₀ P_old i (f i)) ∧
             (∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) then wt f else 0 :=
        Finset.sum_congr rfl hPerF
    _ = ∑ f ∈ Base, wt f := by unfold Base; rw [Finset.sum_filter]

end NoThreeInLine.Closure
