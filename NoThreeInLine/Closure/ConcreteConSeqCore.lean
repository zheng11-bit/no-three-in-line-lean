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
import NoThreeInLine.Closure.ConcreteStkSeqDischarge

/-!
# Phase-4 Boundary Ensemble Activation-Window Discharges (`ConcreteConSeqDischarge`)

Discharges BOTH activation-window failure rules for the residue-refined 3-tier boundary ensemble
`ConResIdx` directly on `concretePaperSpecFull` with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **One-Sided Upper Active-Window `SeqGrid` Tail Engine (`ruleFrozenWindowActiveUpper`,
   `concretePaperSpecFull_seqGrid_frozenWindow_tail_active_upper`)**:
   - Uses ONLY `H_hi 0..2` via `kim_vu_family_concentration` (`K = 3`), discharging one-sided
     upper activation-window envelopes with ZERO lower sandwich (`H_lo`) and ZERO `M - 1` dependency.
2. **Auxiliary Subpath Lengths `M ∈ [M_aux, M_stk - 1]` (`ruleConUpWinActual`, `E_con^+`)**:
   - Discharges `conResRawCount r st ≤ conResVRef r k + (1/2) * conResGVVScaleFull q r k` across
     all eligible non-retired `(dM, r, k)` (`conResK0 r < k ≤ conResKAct q r`) with `O(n^{-10}) → 0`
     tail (`concretePaperSpecFull_conUpWinActual_tail_discharged`), exporting `ConTierBoundAt ... M' C_con`
     for EVERY `M' ∈ [p.Maux, p.Mstk - 1]` (`conUpBoundAt_of_not_win_and_post`).
3. **Top Path Length `M = M_stk` (`ruleConResWinActual`, `E_con`)**:
   - Uses `ConTierBoundAt ... M'` for all `M' ∈ [p.Maux, p.Mstk - 1]` (via `p.Mstk = 3 * p.Maux + 6`)
     to prove ZERO-loss (`1 / RB2`, NO `n^{+0.005 ε₀}`) static collision filter `card_conBase_bad_le`
     and `D4` collinear-pair pinning `card_conBase_colPair_pin_le`, completing all 8 lower losses
     (`D1, D2_one, D2_zero, D2_rej, D34_self, D34_old, D34_new, D5`) and discharging the full
     two-sided activation-window rule `ruleConResWinActual` with `O(n^{-10}) → 0` tail
     (`concretePaperSpecFull_conResWinActual_tail_discharged`).
-/

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] ConResIdx.pathLen

/-! ### 1. One-Sided Upper Active-Window `SeqGrid` Tail Engine -/

/-- Retirement-guarded ONE-SIDED UPPER frozen-window failure rule: fires at `k = k₁ r` iff `r`
    is NOT retired at `pref (Fin.last k.1)` and `v_ref r + tol r < V_pref r (hk ▸ pref)`. -/
def ruleFrozenWindowActiveUpper {S ι : Type*} {N : ℕ}
    (k₁ : ι → Fin (N + 1)) (isRetired : ι → S → Prop)
    (V_pref : (r : ι) → (Fin ((k₁ r).1 + 1) → S) → ℝ)
    (v_ref tol : ι → ℝ) : FailureRule S N :=
  fun k pref => ∃ r : ι, ∃ hk : k = k₁ r,
    ¬ isRetired r (pref (Fin.last k.1)) ∧ tol r < V_pref r (hk ▸ pref) - v_ref r

/-- **ONE-SIDED UPPER ACTIVE-WINDOW `SeqGrid` TAIL ENGINE (`concretePaperSpecFull_seqGrid_frozenWindow_tail_active_upper`)**:
    Requires ONLY the 3 upper hypergraph polynomials `H_hi 0..2`, with ZERO lower sandwich (`H_lo`),
    delivering exact Kim–Vu tail `|ι_win| * (p_coup + 6 * (N_hi + 2)^d * exp(-lam))`! -/
theorem concretePaperSpecFull_seqGrid_frozenWindow_tail_active_upper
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
    (v_ref : ι_win → ℝ)
    {N_hi d : ℕ} {lam p_coup : ℝ}
    (hLam : 1 ≤ lam) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc dev : ι_win → ℝ)
    (hSeqGrid : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      let tol : ι_win → ℝ := fun r' => ε_mean r' + ε_exc r' + 3 * dev r'
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ ruleFrozenWindowActiveUpper k₁ isRetired V_pref v_ref tol j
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
          (E_hi E'_hi : Fin 3 → ℝ),
          let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
          let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
            L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
          let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
          μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ dev r) ∧
          (partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref r ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            0 < μ_grid.prob s →
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ isRetired r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r => ε_mean r + ε_exc r + 3 * dev r
    let rWin := ruleFrozenWindowActiveUpper k₁ isRetired V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) * (p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  intro spec μ tol rWin
  set B_kv : ℝ := p_coup + 6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam)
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
        (((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
          tol r < V_pref r (pathPrefix ω (k₁ r)) - v_ref r)) := by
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
        have hk1EqWin : (k₁ r).1 = prefixStop rWin ω :=
          le_antisymm (Fin.le_iff_val_le_val.mp hjLe)
            ((firstFailure_le_iff (fun j => rWin j (pathPrefix ω j)) (k₁ r)).mpr
              ⟨k₁ r, le_rfl, r, rfl, by rw [hEndPt]; exact hNotRet1, hTol⟩)
        refine ⟨r, ⟨?_, ?_, hNotRet0⟩, ⟨hk1Le, hNotRet1⟩, hTol⟩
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
          omega
      · exact μ.prob_nonneg ω
      · exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  calc μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω)
      ≤ μ.probOf (fun ω => ∃ r : ι_win,
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          (((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
            tol r < V_pref r (pathPrefix ω (k₁ r)) - v_ref r)) := hSub
    _ ≤ ∑ r : ι_win, μ.probOf (fun ω =>
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          (((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
            tol r < V_pref r (pathPrefix ω (k₁ r)) - v_ref r)) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι_win, B_kv := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine probOf_prefGood_and_bad_le_of_cond μ (k₀ r) (GoodPref r)
          (fun ω => ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
            tol r < V_pref r (pathPrefix ω (k₁ r)) - v_ref r)
          hB0 fun pref₀ hG hPos => ?_
        let st₀ := pref₀ (Fin.last (k₀ r).1)
        let m₁ := (k₁ r).1 - (k₀ r).1
        let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
        rcases hSeqGrid r pref₀ hG.1 hG.2.1 hG.2.2 hPos with
          ⟨R_rej, A_win, hAWin, hFNe, hCardHi, L_lo, L_mid, p_c, hpc0, hpc1,
           pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
           H_hi, w_hi, E_hi, E'_hi,
           hFailLe, hwHi, hDegHi, hE'0Hi, hE'EHi, hE0Hi, hE'Hi, hDevHi, hMeanHi, hExc, hSandHi⟩
        let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
          L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
        let eHi := seqGridHiEquivFin spec st₀ m₁ A_win
        let pHiSmall := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eHi.symm
        have hpHiSmall0 : ∀ i, 0 ≤ pHiSmall i := fun i =>
          (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).1
        have hpHiSmall1 : ∀ i, pHiSmall i ≤ 1 := fun i =>
          (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).2
        let pHiPad := padBernProb hCardHi pHiSmall
        have hpHiPad0 : ∀ i, 0 ≤ pHiPad i := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).1
        have hpHiPad1 : ∀ i, pHiPad i ≤ 1 := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).2
        let H_hiPad := fun j => padHypergraph hCardHi (H_hi j)
        let w_hiPad := fun j => padHyperWeight hCardHi (w_hi j)
        have hEmptyHi : ∀ j, partialExpect pHiPad (H_hiPad j) (w_hiPad j) ∅ = partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
          have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall ∅
          change partialExpect (padBernProb hCardHi pHiSmall) (padHypergraph hCardHi (H_hi j)) (padHyperWeight hCardHi (w_hi j)) ∅ = _
          rw [hP]; split_ifs with hA
          · simp only [Finset.attach_empty, Finset.image_empty]
          · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
        have hExpPadHi : ∀ j,
            (bernProdSpace pHiPad hpHiPad0 hpHiPad1).expect (hypergraphPoly (H_hiPad j) (w_hiPad j)) =
            partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
          rw [expect_hypergraphPoly_eq_partialExpect_empty, hEmptyHi j]
        have hGlueEnd : ∀ (s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid),
            gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st) (k₁ r) =
            (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st := fun s => by
          unfold gluePrefixSuffix
          have hNotLe : ¬ ((k₁ r).1 ≤ (k₀ r).1) := Nat.not_le_of_lt (Fin.lt_iff_val_lt_val.mp (hkLt r))
          simp only [hNotLe, ↓reduceDIte]; rfl
        have hPresTraj := seqGridProbSpace_glue_marginal_eq_condPrefix spec N R_rej m₁ (k₀ r) hmLe A_win hAWin
          pref₀ hFNe hPos L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
        have hPresHi := seqGridProbSpace_hi_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_hi A_win
          hCardHi hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
        let μ_bern := bernProdSpace pHiPad hpHiPad0 hpHiPad1
        have hKV := kim_vu_family_concentration pHiPad hpHiPad0 hpHiPad1 d H_hiPad w_hiPad
          (fun j => (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.1 (hwHi j))
          (fun j => (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.2 d (hDegHi j))
          E_hi E'_hi hE'0Hi hE'EHi hLam
          (fun j => by rw [hEmptyHi j]; exact hE0Hi j)
          (fun j A hANe => by
            have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall A
            change partialExpect pHiPad (H_hiPad j) (w_hiPad j) A ≤ E'_hi j
            rw [hP]; split_ifs with hA
            · refine hE'Hi j _ ?_
              rcases hANe with ⟨a, ha⟩
              exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
            · exact hE'0Hi j)
        have hFailOr0 : μ_grid.probOf (fun s => SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0) ≤ p_coup := by
          rw [probOf_or_prob_zero_eq]; exact hFailLe
        have hImpKV : μ_grid.probOf (fun s =>
              ((k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) ∧
               ¬ isRetired r (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st) (k₁ r))) ∧
              tol r < V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) - v_ref r) ≤
            μ_grid.probOf (fun s => SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0) +
            μ_grid.probOf (fun s => ∃ j : Fin 3,
              kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d <
                |hypergraphPoly (H_hiPad j) (w_hiPad j) (padBoolVec hCardHi (seqGridPiHiFin s)) -
                  μ_bern.expect (hypergraphPoly (H_hiPad j) (w_hiPad j))|) := by
          refine le_trans (μ_grid.probOf_mono ?_) (μ_grid.probOf_or_le _ _)
          intro s ⟨⟨hStop, hNotRet⟩, hBad⟩
          by_cases hF : SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0
          · exact Or.inl hF
          · right; by_contra hAll; push Not at hAll
            have hNotFail : ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s := fun h => hF (Or.inl h)
            have hPosS : 0 < μ_grid.prob s := lt_of_le_of_ne (μ_grid.prob_nonneg s) (fun h => hF (Or.inr h.symm))
            rw [hGlueEnd s] at hNotRet
            have hS := hSandHi s hPosS hStop hNotRet hNotFail
            have h0 := (padHypergraph_preserves_all hCardHi (H_hi 0) (w_hi 0)).1 (seqGridPiHiFin s)
            have h1 := (padHypergraph_preserves_all hCardHi (H_hi 1) (w_hi 1)).1 (seqGridPiHiFin s)
            have h2 := (padHypergraph_preserves_all hCardHi (H_hi 2) (w_hi 2)).1 (seqGridPiHiFin s)
            have hBnd : ∀ j : Fin 3,
                hypergraphPoly (H_hi j) (w_hi j) (seqGridPiHiFin s) - partialExpect pHiSmall (H_hi j) (w_hi j) ∅ ≤ dev r := fun j => by
              have hA := (abs_le.mp (le_trans (hAll j) (hDevHi j))).2
              rw [hExpPadHi j] at hA
              have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).1 (seqGridPiHiFin s)
              dsimp only [H_hiPad, w_hiPad] at hA; rw [hP] at hA; exact hA
            have hB0' := hBnd 0; have hB1' := hBnd 1; have hB2' := hBnd 2
            dsimp only [tol] at hBad; linarith
        rw [← hPresTraj (fun ω => ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r))) ∧
            tol r < V_pref r (pathPrefix ω (k₁ r)) - v_ref r)]
        rw [hPresHi (fun ω_b => ∃ j : Fin 3,
            kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d <
              |hypergraphPoly (H_hiPad j) (w_hiPad j) ω_b - μ_bern.expect (hypergraphPoly (H_hiPad j) (w_hiPad j))|)] at hImpKV
        dsimp only [B_kv, μ_bern] at hImpKV hKV ⊢
        exact le_trans hImpKV (add_le_add hFailOr0 (le_trans hKV (le_of_eq (by push_cast; ring))))
    _ = (Fintype.card ι_win : ℝ) * B_kv := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 2. `ConResIdx` Retirement, Eligibility, Cardinality, Tracking Extraction & Window Regimes -/

/-- Exact retirement predicate for `ConResIdx`: retired at `(k, st)` iff some free open slot's
    refined cell is non-live or has passed its exit tick `< k`, OR a pinned endpoint is placed,
    OR a Tier-1/2 boundary line has closed (`≥ 2` placed points). -/
def conResRetired {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  (∃ i ∈ r.freeOpenSlots,
    ¬ paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∨
    paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) < k) ∨
  match r with
  | .tier0 v z _ => v ∈ st.placed ∨ z ∈ st.placed
  | .tier1 L₁ z _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ z ∈ st.placed
  | .tier2 L₁ L₂ _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ 2 ≤ (st.placed ∩ bdyLinePts L₂).card

/-- Retirement monotonicity for `ConResIdx` along any positive-probability trajectory (`k₁ ≤ k₂`). -/
lemma conResRetired_mono {n N M_dir RB2 m_micro D₀ M : ℕ} (hn : 0 < n)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N).prob ω)
    {j₁ j₂ : Fin (N + 1)} (h12 : j₁ ≤ j₂) {k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂)
    (hRet : conResRetired r k₁ (ω j₁)) :
    conResRetired r k₂ (ω j₂) := by
  have hSub := fullThreeBandKernel_placed_mono_fin_of_prob_pos _ ω hPos h12
  rcases hRet with ⟨i, hi, hNL | hLt⟩ | hBdy
  · exact Or.inl ⟨i, hi, Or.inl hNL⟩
  · exact Or.inl ⟨i, hi, Or.inr (lt_of_lt_of_le hLt hk12)⟩
  · right
    cases r with
    | tier0 v z _ => rcases hBdy with hv | hz; exact Or.inl (hSub hv); exact Or.inr (hSub hz)
    | tier1 L₁ z _ =>
      rcases hBdy with hL1 | hz
      · exact Or.inl (le_trans hL1 (Finset.card_le_card (Finset.inter_subset_inter_right hSub)))
      · exact Or.inr (hSub hz)
    | tier2 L₁ L₂ _ =>
      rcases hBdy with hL1 | hL2
      · exact Or.inl (le_trans hL1 (Finset.card_le_card (Finset.inter_subset_inter_right hSub)))
      · exact Or.inr (le_trans hL2 (Finset.card_le_card (Finset.inter_subset_inter_right hSub)))

/-- Extracts open-slot liveness and boundary-liveness from `¬ conResRetired r k st`. -/
lemma conRes_bdyLive_of_not_retired {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotRet : ¬ conResRetired r k st) :
    (∀ i ∈ r.freeOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) ∧
    (match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2) := by
  constructor
  · intro i hi
    refine ⟨by by_contra hNL; exact hNotRet (Or.inl ⟨i, hi, Or.inl hNL⟩),
      not_lt.mp fun hLt => hNotRet (Or.inl ⟨i, hi, Or.inr hLt⟩)⟩
  · cases r with
    | tier0 v z _ => exact ⟨fun hv => hNotRet (Or.inr (Or.inl hv)), fun hz => hNotRet (Or.inr (Or.inr hz))⟩
    | tier1 L₁ z _ => exact ⟨not_le.mp fun hL => hNotRet (Or.inr (Or.inl hL)), fun hz => hNotRet (Or.inr (Or.inr hz))⟩
    | tier2 L₁ L₂ _ => exact ⟨not_le.mp fun hL => hNotRet (Or.inr (Or.inl hL)), not_le.mp fun hL => hNotRet (Or.inr (Or.inr hL))⟩

/-- Exact eligibility predicate for `ConResIdx` activation-window checks (any length `M`):
    nonempty static geometry, at least one placed or state-1 factor (`1 ≤ s_pl + s_1`), and every
    placed slot's refined cell is live. -/
def ConResIsEligible {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) : Prop :=
  (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty ∧
  1 ≤ r.template.placedSlots.card + r.freeState1Count ∧
  ∀ i ∈ r.template.placedSlots,
    paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))

/-- Automatic Phase-1 consistency for every non-pinned slot of `r : ConResIdx` when `(conResGeo r).Nonempty`. -/
lemma conResGeo_nonempty_phase1_consistent {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNE : (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty)
    (i : Fin (2 * r.pathLen + 1)) (hNP : ¬ r.isPinnedSlot i) :
    ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150 := by
  rcases hNE with ⟨f, hf⟩
  have hfReg := (Finset.mem_filter.mp hf).2.2.2.1 i hNP
  have hCellMem : f i ∈ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region i)) :=
    band3RegionResPts_subset_cell hn certScheduleBaseActual.R0 M_dir hm D₀ _ hfReg
  exact fun j₁ hPh1 => paperRefinedCell_coarseY_lt_150_of_phase1_nonempty hn certScheduleBaseActual.R0 M_dir hPh1 ⟨f i, hCellMem⟩

/-- Automatic `IsValidBdyLine RB2 R_bdy` extraction from `(conResGeo r).Nonempty`. -/
lemma conResGeo_nonempty_validBdy {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNE : (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty) :
    match r with
    | .tier0 v z _ => v ≠ z
    | .tier1 L₁ _ _ => IsValidBdyLine RB2 R_bdy L₁
    | .tier2 L₁ L₂ _ => IsValidBdyLine RB2 R_bdy L₁ ∧ IsValidBdyLine RB2 R_bdy L₂ := by
  rcases hNE with ⟨f, hf⟩
  have hBdy := (Finset.mem_filter.mp hf).2.2.1
  cases r with
  | tier0 _ _ _ => exact hBdy.1
  | tier1 _ _ _ => exact hBdy.1
  | tier2 _ _ _ => exact ⟨hBdy.1, hBdy.2.1⟩

/-- For any `f ∈ conResGeo r` and any two distinct non-pinned slots `i₁ ≠ i₂`, `f i₁` does NOT lie on
    any Band-1 line through `f i₂` (since `R0 < bdyLineHeight (f i₁, f i₂)`). -/
lemma conGeo_band1Line_ne_of_ne {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    {f : Fin (2 * r.pathLen + 1) → Fin n × Fin n}
    (hf : f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r)
    {i₁ i₂ : Fin (2 * r.pathLen + 1)} (hNe : i₁ ≠ i₂)
    (hNP : ¬ (r.isPinnedSlot i₁ ∧ r.isPinnedSlot i₂))
    (d : PaperBand1DirIdx certScheduleBaseActual.R0) :
    f i₁ ∉ latticeLinePts (band1LineOfPtDir d (f i₂)).dir (band1LineOfPtDir d (f i₂)).toLatticeIntercept := by
  have hGt := (Finset.mem_filter.mp hf).2.2.2.2.1 i₂ i₁ hNe.symm (fun ⟨h2, h1⟩ => hNP ⟨h1, h2⟩)
  exact notMem_band1LineOfPtDir_of_height_gt d (f i₂) (f i₁) hGt

lemma ConResIdx.not_isPinnedSlot_of_mem_placedSlots {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) {i : Fin (2 * r.pathLen + 1)}
    (hi : i ∈ r.template.placedSlots) : ¬ r.isPinnedSlot i := by
  have h1 : i ∈ r.freePlacedSlots := r.freePlacedSlots_eq_placedSlots.symm ▸ hi
  unfold ConResIdx.freePlacedSlots at h1
  exact (Finset.mem_filter.mp h1).2

/-- Helper: `r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac` whenever `M ≤ p.Mstk`. -/
lemma conRes_fac_le_Mfac {n M_dir m_micro D₀ M : ℕ}
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac := by
  let p := certScheduleBaseActual
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hPlLe : r.template.placedSlots.card ≤ p.Mstk := le_trans r.template.placedSlots_card_le hPathLe
  have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
    le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
  have hS1B : r.freeState1Count ≤ r.freeOpenSlots.card * q.D := by
    unfold ConResIdx.freeState1Count
    calc _ ≤ ∑ _i ∈ r.freeOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  unfold ScheduleBase.DEMParams.Mfac; dsimp only [p] at *
  have := Nat.mul_le_mul_right q.D hOpLe
  nlinarith

/-- Window index type for `ruleConUpWinActual` (`E_con^+`, all auxiliary lengths `M ∈ [p.Maux, p.Mstk - 1]`):
    all eligible `(u, k)` with `conResK0 u.2 < k ≤ conResKAct q u.2`. -/
abbrev ConUpWinIdx {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) :=
  { uk : EconPlusResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Maux certScheduleBaseActual.Mstk ×
      Fin (Nat.floor (certMass * (n : ℝ)) + 1) //
    ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm uk.1.2 ∧
    conResK0 uk.1.2 < uk.2.1 ∧
    uk.2.1 ≤ conResKAct (N := Nat.floor (certMass * (n : ℝ))) q uk.1.2 }

noncomputable def conUpWinK0 {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) :
    Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  ⟨conResK0 uk.1.1.2, Nat.lt_succ_of_le (le_trans uk.2.2.1.le (Nat.le_of_lt_succ uk.1.2.2))⟩

def conUpWinK1 {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) :
    Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  uk.1.2

def conUpWinRetired {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  conResRetired uk.1.1.2 uk.1.2.1 st

noncomputable def conUpWinVPref {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (pref : Fin ((conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk).1 + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ uk.1.1.2
    (pref (Fin.last (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q uk).1))

noncomputable def conUpWinVRef {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ :=
  conResVRef hn M_dir RB2 R_bdy hm D₀ uk.1.1.2 uk.1.2.1

noncomputable def conUpWinTol {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (uk : ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ :=
  (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ uk.1.1.2 uk.1.2.1

/-- **ACTUAL `E_con^+` ONE-SIDED UPPER ACTIVATION-WINDOW STOPPING RULE (`ruleConUpWinActual`)**:
    Checks `conResRawCount u.2 st ≤ conResVRef u.2 k + (1/2) * conResGVVScaleFull q u.2 k` at
    every eligible non-retired `(u, k)` (`M ∈ [p.Maux, p.Mstk - 1]`, `conResK0 u.2 < k ≤ conResKAct q u.2`)! -/
noncomputable def ruleConUpWinActual {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  ruleFrozenWindowActiveUpper
    (conUpWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conUpWinRetired hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conUpWinVPref hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conUpWinVRef hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conUpWinTol hn M_dir RB2 R_bdy m_micro D₀ hm q)

/-- Window index type for `ruleConResWinActual` (`E_con` two-sided at length `M ≤ p.Mstk`,
    covering all `r : ConResIdx ... M` with `3 * p.Maux + 4 ≤ r.pathLen`):
    all eligible `(r, k)` with `conResK0 r < k ≤ conResKAct q r`. -/
abbrev ConResWinIdx {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (M : ℕ := certScheduleBaseActual.Mstk) :=
  { rk : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M ×
      Fin (Nat.floor (certMass * (n : ℝ)) + 1) //
    3 * certScheduleBaseActual.Maux + 4 ≤ rk.1.pathLen ∧
    ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm rk.1 ∧
    conResK0 rk.1 < rk.2.1 ∧
    rk.2.1 ≤ conResKAct (N := Nat.floor (certMass * (n : ℝ))) q rk.1 }

noncomputable def conResWinK0 {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) :
    Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  ⟨conResK0 rk.1.1, Nat.lt_succ_of_le (le_trans rk.2.2.2.1.le (Nat.le_of_lt_succ rk.1.2.2))⟩

def conResWinK1 {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) :
    Fin (Nat.floor (certMass * (n : ℝ)) + 1) :=
  rk.1.2

def conResWinRetired {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  conResRetired rk.1.1 rk.1.2.1 st

noncomputable def conResWinVPref {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M)
    (pref : Fin ((conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk).1 + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : ℝ :=
  conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ rk.1.1
    (pref (Fin.last (conResWinK1 hn M_dir RB2 R_bdy m_micro D₀ hm q rk).1))

noncomputable def conResWinVRef {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ :=
  conResVRef hn M_dir RB2 R_bdy hm D₀ rk.1.1 rk.1.2.1

noncomputable def conResWinTol {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) {M : ℕ} (rk : ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ :=
  (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rk.1.1 rk.1.2.1

/-- **ACTUAL `E_con` TWO-SIDED ACTIVATION-WINDOW STOPPING RULE (`ruleConResWinActual`)**:
    Checks `|conResRawCount r st - conResVRef r k| ≤ (1/2) * conResGVVScaleFull q r k` at every
    eligible non-retired `(r, k)` (`r : ConResIdx ... M`, `3 * p.Maux + 4 ≤ r.pathLen`, `conResK0 r < k ≤ conResKAct q r`)! -/
noncomputable def ruleConResWinActual {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
    (q : certScheduleBaseActual.DEMParams) (M : ℕ := certScheduleBaseActual.Mstk) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  ruleFrozenWindowActive
    (conResWinK1 (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conResWinRetired (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conResWinVPref (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conResWinVRef (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (conResWinTol (M := M) hn M_dir RB2 R_bdy m_micro D₀ hm q)

/-- Exact `O(n^10)` polynomial cardinality bounds for BOTH `ConResWinIdx` (any `M ≤ p.Mstk`) and `ConUpWinIdx` at
    `m_micro = egloMicroGridM p n` (using `p.C3_mul_Vmax_sq_mul_eta1_le` so `(1 + m_micro^2)^{2 M + 1} ≤ C * n`)! -/
theorem card_conResWinIdx_and_up_le (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    let p := certScheduleBaseActual
    let C_con_win : ℝ := 9 *
      ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
        (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
      (5 : ℝ) ^ (2 * p.Mstk + 1)
    ∀ {n RB2 R_bdy : ℕ} (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := by unfold m_micro egloMicroGridM; omega
      (∀ M ≤ p.Mstk, (Fintype.card (ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ) ≤ C_con_win * (n : ℝ) ^ 10) ∧
      (Fintype.card (ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ) ≤
        ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (n : ℝ) ^ 10 := by
  intro p C_con_win n RB2 R_bdy hn3 hn m_micro hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hNLe : ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    push_cast
    have h1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (by unfold certMass; positivity)
    have h2 : certMass ≤ 2 := by unfold certMass; norm_num
    nlinarith
  have hMicroLe : (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
    have hC := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) by positivity)).le
    unfold m_micro egloMicroGridM
    by_cases hM : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))
    · rw [max_eq_right hM]; linarith
    · rw [max_eq_left (by omega)]; push_cast; linarith
  have hPowMicro : ∀ M ≤ p.Mstk, ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * M + 1) ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := fun M hMLe => by
    have hOneM : (1 : ℝ) + (m_micro : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
      have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
            show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
        linarith
      have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
      linarith
    have hExpLe1 : ((2 / 3 : ℝ) * p.eta1) * ((2 * M + 1 : ℕ) : ℝ) ≤ 1 := by
      have hC3 := p.C3_mul_Vmax_sq_mul_eta1_le
      have hC3Ge := p.C3_ge_400
      have hEps1 := p.heps0_lt1
      have hVGe : ((2 * M + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by
        have h1 : 2 * M + 1 ≤ p.Vmax := by unfold ScheduleBase.Vmax; omega
        have h2 : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
        have h3 : ((2 * M + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast h1
        nlinarith
      have h400 : 400 * ((p.Vmax : ℝ) ^ 2 * p.eta1) ≤ 0.01 * p.eps0 := by
        have := mul_le_mul_of_nonneg_right hC3Ge (mul_nonneg (sq_nonneg (p.Vmax : ℝ)) p.eta1_pos.le)
        linarith
      have hM := mul_le_mul_of_nonneg_right hVGe p.eta1_pos.le
      nlinarith [p.eta1_pos]
    calc ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * M + 1)
        = (1 + (m_micro : ℝ) ^ 2) ^ (2 * M + 1) := by push_cast; rfl
      _ ≤ (5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ^ (2 * M + 1) := pow_le_pow_left₀ (by positivity) hOneM _
      _ = (5 : ℝ) ^ (2 * M + 1) * (n : ℝ) ^ (((2 / 3 : ℝ) * p.eta1) * ((2 * M + 1 : ℕ) : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) (2 * M + 1), ← Real.rpow_mul hnPos.le]
      _ ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (1 : ℝ) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (Real.rpow_le_rpow_of_exponent_le hn1 hExpLe1) (Real.rpow_nonneg hnPos.le _) (by positivity)
      _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by rw [Real.rpow_one]
  have hBase1 : (1 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ) := by
    have h1 : 1 ≤ (paperRefinedCellFinset p.R0 M_dir).card :=
      Finset.card_pos.mpr ⟨paperRefinedCellOfReal p.R0 M_dir (0, 0),
        paperRefinedCellOfReal_mem_finset p.R0 M_dir le_rfl zero_lt_one le_rfl zero_lt_one⟩
    have h2 : 1 ≤ Fintype.card (Band1StateSig p.R0) := Fintype.card_pos
    have h1R : (1 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) := by exact_mod_cast h1
    have h2R : (1 : ℝ) ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) := by exact_mod_cast h2
    have h3R : (1 : ℝ) ≤ 1 + (D₀ : ℝ) ^ 2 := by nlinarith
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul h1R h3R zero_le_one (by linarith)) h2R zero_le_one (by positivity))
  have hPerM : ∀ M ≤ p.Mstk,
      (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ) ≤ (C_con_win / 3) * (n : ℝ) ^ 9 := fun M hMLe => by
    have hIdx : (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ) ≤
        3 * (n : ℝ) ^ 8 *
          ((2 : ℝ) ^ M * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
            (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * M + 1)) *
          ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * M + 1) := by
      exact_mod_cast card_conResIdx_le n p.R0 M_dir m_micro D₀ M (by omega)
    have hTpl : (2 : ℝ) ^ M * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
          (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * M + 1) ≤
        (2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
          (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hMLe) (pow_le_pow_right₀ hBase1 (by omega)) (by positivity) (by positivity)
    calc (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ)
        ≤ 3 * (n : ℝ) ^ 8 *
            ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
              (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
            ((5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ)) :=
          le_trans hIdx (mul_le_mul (mul_le_mul_of_nonneg_left hTpl (by positivity))
            (hPowMicro M hMLe) (by positivity) (by positivity))
      _ = (C_con_win / 3) * (n : ℝ) ^ 9 := by dsimp only [C_con_win]; ring
  constructor
  · intro M hMLe
    have hSub : Fintype.card (ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) ≤
        Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) * (Nat.floor (certMass * (n : ℝ)) + 1) := by
      calc _ ≤ Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M × Fin (Nat.floor (certMass * (n : ℝ)) + 1)) :=
              Fintype.card_subtype_le _
        _ = _ := by rw [Fintype.card_prod, Fintype.card_fin]
    calc (Fintype.card (ConResWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q M) : ℝ)
        ≤ (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ) * ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hSub
      _ ≤ ((C_con_win / 3) * (n : ℝ) ^ 9) * (3 * (n : ℝ)) :=
          mul_le_mul (hPerM M hMLe) hNLe (Nat.cast_nonneg _) (by dsimp [C_con_win]; positivity)
      _ = C_con_win * (n : ℝ) ^ 10 := by ring
  · have hSub : Fintype.card (ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) ≤
        Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk) * (Nat.floor (certMass * (n : ℝ)) + 1) := by
      calc _ ≤ Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk × Fin (Nat.floor (certMass * (n : ℝ)) + 1)) :=
              Fintype.card_subtype_le _
        _ = _ := by rw [Fintype.card_prod, Fintype.card_fin]
    have hSum : (Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk) : ℝ) ≤
        ((p.Mstk - p.Maux : ℕ) : ℝ) * ((C_con_win / 3) * (n : ℝ) ^ 9) := by
      unfold EconPlusResIdx; rw [Fintype.card_sigma, Nat.cast_sum]
      calc ∑ dM : Fin (p.Mstk - p.Maux), (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ (p.Maux + dM.1)) : ℝ)
          ≤ ∑ _dM : Fin (p.Mstk - p.Maux), ((C_con_win / 3) * (n : ℝ) ^ 9) :=
            Finset.sum_le_sum fun dM _ => hPerM (p.Maux + dM.1) (by have := dM.2; omega)
        _ = ((p.Mstk - p.Maux : ℕ) : ℝ) * ((C_con_win / 3) * (n : ℝ) ^ 9) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (Fintype.card (ConUpWinIdx hn M_dir RB2 R_bdy m_micro D₀ hm q) : ℝ)
        ≤ (Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk) : ℝ) * ((Nat.floor (certMass * (n : ℝ)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hSub
      _ ≤ (((p.Mstk - p.Maux : ℕ) : ℝ) * ((C_con_win / 3) * (n : ℝ) ^ 9)) * (3 * (n : ℝ)) :=
          mul_le_mul hSum hNLe (Nat.cast_nonneg _) (by dsimp [C_con_win]; positivity)
      _ = ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win * (n : ℝ) ^ 10 := by ring

/-- **UNIFIED 3-REGIME UPPER TRACKING FOR `E_con^+` (`conUpTrackAt_of_not_win_and_post`)**:
    Along any positive-probability prefix `pref` at tick `k ≤ N`, combining `¬ ruleConUpWinActual`
    and post-activation upper tracking `hPost` yields
    `conResRawCount u.2 st ≤ conResVRef u.2 k + conResFV n k * conResVScaleFull u.2 k + 2 * conResGVVScaleFull q u.2 k`
    for EVERY `u : EconPlusResIdx` (`M ∈ [p.Maux, p.Mstk - 1]`) with `¬ conResRetired u.2 k st`! -/
theorem conUpTrackAt_of_not_win_and_post {n M_dir RB2 R_bdy m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams)
    {C_g : ℝ} (hCg : 2 ≤ C_g)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < prefixFiberProb
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (Nat.floor (certMass * (n : ℝ)))) k pref)
    (hNotWin : ¬ ruleConUpWinActual (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ hm q k pref)
    (hPost : ∀ u : EconPlusResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Maux certScheduleBaseActual.Mstk,
      conResKAct (N := Nat.floor (certMass * (n : ℝ))) q u.2 < k.1 →
      ¬ conResRetired u.2 k.1 (pref (Fin.last k.1)) →
      conResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) ≤
        conResVRef (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ u.2 k.1 +
        conResFV n k.1 * conResVScaleFull (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ u.2 k.1 +
        C_g * conResGVVScaleFull q (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ u.2 k.1)
    (u : EconPlusResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Maux certScheduleBaseActual.Mstk)
    (hNotRet : ¬ conResRetired u.2 k.1 (pref (Fin.last k.1))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) ≤
      conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
      conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
      C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 k.1 := by
  intro hn p
  let N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  have hExW : ∃ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0), pathPrefix ω k = pref ∧ 0 < μ.prob ω := by
    unfold prefixFiberProb at hPos
    by_contra hNone; push Not at hNone
    have hZ : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k = pref), μ.prob ω = 0 :=
      Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
    exact hPos.ne' hZ
  rcases hExW with ⟨ω, hPrefEq, hWPos⟩
  have hStEq : ω k = pref (Fin.last k.1) := by rw [← hPrefEq]; rfl
  have hBeta0 : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n k.1 c d := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ u.2 k.1 := by
    have hFl0 : 0 ≤ conResGeoFloor u.2 := by cases u.2 <;> unfold conResGeoFloor <;> positivity
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ u.2).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hVSFull0 : 0 ≤ conResVScaleFull hn M_dir RB2 R_bdy hm D₀ u.2 k.1 := by
    unfold conResVScaleFull
    exact mul_nonneg (mul_nonneg hVS0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hBeta0 _ _)
  have hFV0 : 0 ≤ conResFV n k.1 := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
  have hGVFull0 : 0 ≤ conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 k.1 := by
    unfold conResGVVScaleFull
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
      (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k.1 (band3RegionResCell (u.2.template.region i))])))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (u.2.template.region i)) d]))) hVS0
  by_cases hGeoNE : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ u.2).Nonempty
  · by_cases hLivePl : ∀ i ∈ u.2.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))
    · by_cases hkLe0 : k.1 ≤ conResK0 u.2
      · have hEq := conRes_eq_vRef_of_le_k0 hn M_dir RB2 R_bdy hm D₀ (p.Maux + u.1.1) le_rfl u.2
          (fun i hi => conResGeo_nonempty_phase1_consistent hn hm u.2 hGeoNE i (u.2.not_isPinnedSlot_of_mem_placedSlots hi))
          ω hWPos k hkLe0
        rw [← hStEq, hEq]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]
      · push Not at hkLe0
        by_cases hkLeAct : k.1 ≤ conResKAct (N := N) q u.2
        · have hCard1 : 1 ≤ u.2.template.placedSlots.card + u.2.freeState1Count := by
            by_contra h0; push Not at h0
            have hPl0 : u.2.template.placedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
            have hk0Z : conResK0 u.2 = 0 := by unfold conResK0; rw [hPl0]; simp
            have hkAct0 : conResKAct (N := N) q u.2 = 0 := by unfold conResKAct; rw [if_pos ⟨hk0Z, by omega, by omega⟩]
            omega
          have hWin : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) -
              conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 ≤
              (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 k.1 := by
            by_contra hGt; push Not at hGt
            exact hNotWin ⟨⟨(u, k), ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, hkLeAct⟩, rfl, hNotRet, hGt⟩
          have hCgGV := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ C_g by linarith) hGVFull0
          linarith [mul_nonneg hFV0 hVSFull0]
        · exact hPost u (not_le.mp hkLeAct) hNotRet
    · push Not at hLivePl; rcases hLivePl with ⟨i₀, hi0Mem, hNotL⟩
      rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ (p.Maux + u.1.1) u.2 i₀ hi0Mem hNotL ω hWPos k with ⟨hR0, hV0⟩
      rw [← hStEq, hR0, hV0]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hGeoNE
    have hR0 : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) = 0 := by
      unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ u.2, _ = 0; rw [hGeoNE]; simp
    have hV0 : conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 = 0 := by unfold conResVRef; rw [hGeoNE]; simp
    rw [hR0, hV0]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]

/-- **DETERMINISTIC EXTRACTION OF `ConTierBoundAt` FOR ALL AUXILIARY LENGTHS `M ∈ [p.Maux, p.Mstk - 1]`
    (`conUpBoundAt_of_not_win_and_post`)**:
    With pure `n, q`-independent constant **`C_con := (330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2`**,
    extracts `∀ M', p.Maux ≤ M' → M' < p.Mstk → ConTierBoundAt ... M' C_con k st`! -/
theorem conUpBoundAt_of_not_win_and_post
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (C_g : ℝ) (hCg : 2 ≤ C_g) :
    let p := certScheduleBaseActual
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    ∃ N_bd : ℕ, 8 ≤ N_bd ∧ ∀ n ≥ N_bd, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      ∀ (RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
        (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
        0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
          (initFullState n (PaperBand1LineIdx n p.R0)) N) k pref →
        ¬ ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref →
        (∀ u : EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk,
          conResKAct (N := N) q u.2 < k.1 → ¬ conResRetired u.2 k.1 (pref (Fin.last k.1)) →
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) ≤
            conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
            conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
            C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 k.1) →
        ∀ M' : ℕ, p.Maux ≤ M' → M' < p.Mstk →
          ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con k.1 (pref (Fin.last k.1)) := by
  intro p C_con
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_le_rpow
    (C := ((330000 : ℝ) ^ p.Mstk + C_g)) (δ := p.eta1 / 800) (div_pos p.eta1_pos (by norm_num))
  have hLBigEv := ((tendsto_rpow_atTop (show (0 : ℝ) < (3 * (q.Mfac : ℝ)) / 2 by have := q.Mfac_pos; positivity)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac))
  obtain ⟨N_lb, hNlb⟩ := Filter.eventually_atTop.mp hLBigEv
  let N_sn := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_bd := max (max 8 N_fv) (max N_lb N_sn)
  refine ⟨N_bd, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro n hnGe hn3 hn N RB2 R_bdy m_micro D₀ hm k pref hPos hNotWin hPost M' hMLo hMHi
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnFv : N_fv ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnLb : N_lb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnGe
  have hnSn : N_sn ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hSn : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have h1 : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
    have := (div_le_iff₀ hDenPos).mp h1; linarith
  have hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac) := by
    have h1 := hNlb n hnLb
    have hEq : (egloL n) ^ (3 * q.Mfac) = (Real.log (n : ℝ)) ^ ((3 * (q.Mfac : ℝ)) / 2) := by
      unfold egloL; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) (3 * q.Mfac),
        ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [hEq]; exact h1
  have hEClockLe : egloEClock p n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
    (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact Nat.le_of_lt_succ k.2)).2.1
  have hFVLe : conResFV n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 800)) := by
    unfold conResFV
    calc (egloEClock p n k.1) ^ ((1 : ℝ) / 100)
        ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow (egloEClock_pos _ _ _).le hEClockLe (by norm_num)
      _ = (n : ℝ) ^ (-(p.eta1 / 800)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
  have hEClockLeFV : egloEClock p n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 800)) :=
    le_trans hEClockLe (Real.rpow_le_rpow_of_exponent_le hn1 (by have := p.eta1_pos; linarith))
  have hFVSmall : ((330000 : ℝ) ^ p.Mstk + C_g) * (n : ℝ) ^ (-(p.eta1 / 800)) ≤ 1 := by
    rw [Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]
    exact hNfv n hnFv
  have hMEq : p.Maux + (M' - p.Maux) = M' := by omega
  intro r hLiveOp hBdyLive
  let dM : Fin (p.Mstk - p.Maux) := ⟨M' - p.Maux, by omega⟩
  have hNotRet : ¬ conResRetired r k.1 (pref (Fin.last k.1)) := by
    rintro (⟨i, hi, hNL | hLt⟩ | hBdy)
    · exact hNL (hLiveOp i hi).1
    · exact not_lt_of_ge (hLiveOp i hi).2 hLt
    · cases r with
      | tier0 _ _ _ => rcases hBdy with h1 | h2; exact hBdyLive.1 h1; exact hBdyLive.2 h2
      | tier1 _ _ _ => rcases hBdy with h1 | h2; exact not_le_of_gt hBdyLive.1 h1; exact hBdyLive.2 h2
      | tier2 _ _ _ => rcases hBdy with h1 | h2; exact not_le_of_gt hBdyLive.1 h1; exact not_le_of_gt hBdyLive.2 h2
  have hCastHelper : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (r₀ : ConResIdx n p.R0 M_dir m_micro D₀ m₂),
      (¬ conResRetired r₀ k.1 (pref (Fin.last k.1)) → ¬ conResRetired (h.symm ▸ r₀) k.1 (pref (Fin.last k.1))) ∧
      ((conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (h.symm ▸ r₀) (pref (Fin.last k.1)) ≤
          conResVRef hn M_dir RB2 R_bdy hm D₀ (h.symm ▸ r₀) k.1 +
          conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (h.symm ▸ r₀) k.1 +
          C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (h.symm ▸ r₀) k.1) →
       (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r₀ (pref (Fin.last k.1)) ≤
          conResVRef hn M_dir RB2 R_bdy hm D₀ r₀ k.1 +
          conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r₀ k.1 +
          C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r₀ k.1)) := by
    rintro m₁ _ rfl _; exact ⟨id, id⟩
  let rCast : ConResIdx n p.R0 M_dir m_micro D₀ (p.Maux + dM.1) := hMEq.symm ▸ r
  have hTrCast := conUpTrackAt_of_not_win_and_post hn3 hm q hCg k pref hPos hNotWin hPost ⟨dM, rCast⟩ ((hCastHelper hMEq r).1 hNotRet)
  have hTr : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) ≤
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 +
      conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
      C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    (hCastHelper hMEq r).2 hTrCast
  have hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac :=
    conRes_fac_le_Mfac q hQD hMHi.le r
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hPathLeM' : r.pathLen ≤ M' := by cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hPlLeM : r.template.placedSlots.card ≤ p.Mstk :=
    le_trans r.template.placedSlots_card_le (le_trans hPathLeM' hMHi.le)
  have hFullLe : conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      (330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    le_trans ((vScaleFull_le_const_mul_baseScale hn3 M_dir RB2 R_bdy hm D₀ p.Mstk M' hM hDiv80k hMSize hSn (Nat.le_of_lt_succ k.2)).2 r)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hPlLeM) hVS0)
  have hRefLe : conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      (330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M' r k.1).2 hFullLe
  have hGVLe : conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      egloEClock p n k.1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    conResGVVScaleFull_le_eClock_baseScale q hn3 M_dir RB2 R_bdy hm D₀ M' hM hDiv80k hMSize hSn (Nat.le_of_lt_succ k.2) r hFacLe hLBig
  have hErrLe : conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
        C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      2 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    calc _ ≤ (n : ℝ) ^ (-(p.eta1 / 800)) * ((330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1) +
            C_g * ((n : ℝ) ^ (-(p.eta1 / 800)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1) :=
          add_le_add
            (mul_le_mul hFVLe hFullLe (le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M' r k.1).1 (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M' r k.1).2) (Real.rpow_nonneg hnPos.le _))
            (mul_le_mul_of_nonneg_left (le_trans hGVLe (mul_le_mul_of_nonneg_right hEClockLeFV hVS0)) (by linarith))
      _ = (((330000 : ℝ) ^ p.Mstk + C_g) * (n : ℝ) ^ (-(p.eta1 / 800))) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by ring
      _ ≤ 1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := mul_le_mul_of_nonneg_right hFVSmall hVS0
      _ ≤ 2 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by linarith
  dsimp only [C_con]; linarith

/-- **UNIFIED 3-REGIME TWO-SIDED TRACKING FOR `E_con` (`M ≤ p.Mstk`, `3 * p.Maux + 4 ≤ r.pathLen`, `conResTrackAt_of_not_win_and_post`)**:
    Along any positive-probability prefix `pref` at tick `k ≤ N`, combining `¬ ruleConResWinActual ... M`
    and post-activation tracking `hPost` yields two-sided tracking for EVERY non-retired `r : ConResIdx ... M` with `3 * p.Maux + 4 ≤ r.pathLen`! -/
theorem conResTrackAt_of_not_win_and_post {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn3 : 3 ≤ n) (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams)
    {C_g : ℝ} (hCg : 2 ≤ C_g)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < prefixFiberProb
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (Nat.floor (certMass * (n : ℝ)))) k pref)
    (hNotWin : ¬ ruleConResWinActual (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ hm q M k pref)
    (hPost : ∀ r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M,
      3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen →
      conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < k.1 →
      ¬ conResRetired r k.1 (pref (Fin.last k.1)) →
      |conResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
        conResVRef (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ r k.1| ≤
        conResFV n k.1 * conResVScaleFull (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ r k.1 +
        C_g * conResGVVScaleFull q (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ r k.1)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hNotRet : ¬ conResRetired r k.1 (pref (Fin.last k.1))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
      conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
      C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
  intro hn p
  let N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  have hExW : ∃ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0), pathPrefix ω k = pref ∧ 0 < μ.prob ω := by
    unfold prefixFiberProb at hPos
    by_contra hNone; push Not at hNone
    have hZ : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k = pref), μ.prob ω = 0 :=
      Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
    exact hPos.ne' hZ
  rcases hExW with ⟨ω, hPrefEq, hWPos⟩
  have hStEq : ω k = pref (Fin.last k.1) := by rw [← hPrefEq]; rfl
  have hBeta0 : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n k.1 c d := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hVSFull0 : 0 ≤ conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    unfold conResVScaleFull
    exact mul_nonneg (mul_nonneg hVS0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hBeta0 _ _)
  have hFV0 : 0 ≤ conResFV n k.1 := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
  have hGVFull0 : 0 ≤ conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    unfold conResGVVScaleFull
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
      (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) k.1 (band3RegionResCell (r.template.region i))])))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [hBeta0 (band3RegionResCell (r.template.region i)) d]))) hVS0
  by_cases hGeoNE : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty
  · by_cases hLivePl : ∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
    · by_cases hkLe0 : k.1 ≤ conResK0 r
      · have hEq := conRes_eq_vRef_of_le_k0 hn M_dir RB2 R_bdy hm D₀ M le_rfl r
          (fun i hi => conResGeo_nonempty_phase1_consistent hn hm r hGeoNE i (r.not_isPinnedSlot_of_mem_placedSlots hi))
          ω hWPos k hkLe0
        rw [← hStEq, hEq, sub_self, abs_zero]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]
      · push Not at hkLe0
        by_cases hkLeAct : k.1 ≤ conResKAct (N := N) q r
        · have hCard1 : 1 ≤ r.template.placedSlots.card + r.freeState1Count := by
            by_contra h0; push Not at h0
            have hPl0 : r.template.placedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
            have hk0Z : conResK0 r = 0 := by unfold conResK0; rw [hPl0]; simp
            have hkAct0 : conResKAct (N := N) q r = 0 := by unfold conResKAct; rw [if_pos ⟨hk0Z, by omega, by omega⟩]
            omega
          have hWin : |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
              conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
              (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
            by_contra hGt; push Not at hGt
            exact hNotWin ⟨⟨(r, k), hrLen, ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, hkLeAct⟩, rfl, hNotRet, hGt⟩
          have hCgGV := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ C_g by linarith) hGVFull0
          linarith [mul_nonneg hFV0 hVSFull0]
        · exact hPost r hrLen (not_le.mp hkLeAct) hNotRet
    · push Not at hLivePl; rcases hLivePl with ⟨i₀, hi0Mem, hNotL⟩
      rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ M r i₀ hi0Mem hNotL ω hWPos k with ⟨hR0, hV0⟩
      rw [← hStEq, hR0, hV0, sub_self, abs_zero]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hGeoNE
    have hR0 : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) = 0 := by
      unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0; rw [hGeoNE]; simp
    have hV0 : conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 = 0 := by unfold conResVRef; rw [hGeoNE]; simp
    rw [hR0, hV0, sub_self, abs_zero]; linarith [mul_nonneg hFV0 hVSFull0, mul_nonneg (show (0 : ℝ) ≤ C_g by linarith) hGVFull0]

/-- **DETERMINISTIC EXTRACTION OF `ConTierBoundAt` AT TOP LENGTH `M = p.Mstk` (`conResBoundAt_of_not_win_and_post`)**:
    With pure `n, q`-independent constant **`C_con := (330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2`**,
    extracts `ConTierBoundAt ... p.Mstk C_con k st`! -/
theorem conResBoundAt_of_not_win_and_post
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (C_g : ℝ) (hCg : 2 ≤ C_g) :
    let p := certScheduleBaseActual
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    ∃ N_bd : ℕ, 8 ≤ N_bd ∧ ∀ n ≥ N_bd, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      ∀ (RB2 R_bdy m_micro D₀ : ℕ) (hm : 0 < m_micro)
        (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
        0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
          (initFullState n (PaperBand1LineIdx n p.R0)) N) k pref →
        ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk k pref →
        (∀ r : ConResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
          conResKAct (N := N) q r < k.1 → ¬ conResRetired r k.1 (pref (Fin.last k.1)) →
          |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
            conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
            conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
            C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1) →
        ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ p.Mstk hm C_con k.1 (pref (Fin.last k.1)) := by
  intro p C_con
  obtain ⟨N_fv, _, hNfv⟩ := exists_N_const_le_rpow
    (C := ((330000 : ℝ) ^ p.Mstk + C_g)) (δ := p.eta1 / 800) (div_pos p.eta1_pos (by norm_num))
  have hLBigEv := ((tendsto_rpow_atTop (show (0 : ℝ) < (3 * (q.Mfac : ℝ)) / 2 by have := q.Mfac_pos; positivity)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac))
  obtain ⟨N_lb, hNlb⟩ := Filter.eventually_atTop.mp hLBigEv
  let N_sn := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_bd := max (max 8 N_fv) (max N_lb N_sn)
  refine ⟨N_bd, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro n hnGe hn3 hn N RB2 R_bdy m_micro D₀ hm k pref hPos hNotWin hPost
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnFv : N_fv ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnLb : N_lb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnGe
  have hnSn : N_sn ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hSn : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have h1 : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
    have := (div_le_iff₀ hDenPos).mp h1; linarith
  have hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac) := by
    have h1 := hNlb n hnLb
    have hEq : (egloL n) ^ (3 * q.Mfac) = (Real.log (n : ℝ)) ^ ((3 * (q.Mfac : ℝ)) / 2) := by
      unfold egloL; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) (3 * q.Mfac),
        ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [hEq]; exact h1
  have hEClockLe : egloEClock p n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
    (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact Nat.le_of_lt_succ k.2)).2.1
  have hFVLe : conResFV n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 800)) := by
    unfold conResFV
    calc (egloEClock p n k.1) ^ ((1 : ℝ) / 100)
        ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow (egloEClock_pos _ _ _).le hEClockLe (by norm_num)
      _ = (n : ℝ) ^ (-(p.eta1 / 800)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
  have hEClockLeFV : egloEClock p n k.1 ≤ (n : ℝ) ^ (-(p.eta1 / 800)) :=
    le_trans hEClockLe (Real.rpow_le_rpow_of_exponent_le hn1 (by have := p.eta1_pos; linarith))
  have hFVSmall : ((330000 : ℝ) ^ p.Mstk + C_g) * (n : ℝ) ^ (-(p.eta1 / 800)) ≤ 1 := by
    rw [Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]
    exact hNfv n hnFv
  intro r hLiveOp hBdyLive
  have hNotRet : ¬ conResRetired r k.1 (pref (Fin.last k.1)) := by
    rintro (⟨i, hi, hNL | hLt⟩ | hBdy)
    · exact hNL (hLiveOp i hi).1
    · exact not_lt_of_ge (hLiveOp i hi).2 hLt
    · cases r with
      | tier0 _ _ _ => rcases hBdy with h1 | h2; exact hBdyLive.1 h1; exact hBdyLive.2 h2
      | tier1 _ _ _ => rcases hBdy with h1 | h2; exact not_le_of_gt hBdyLive.1 h1; exact hBdyLive.2 h2
      | tier2 _ _ _ => rcases hBdy with h1 | h2; exact not_le_of_gt hBdyLive.1 h1; exact not_le_of_gt hBdyLive.2 h2
  have hPathGe : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen := by
    have h1 : p.Mstk - 2 ≤ r.pathLen := by cases r <;> dsimp [ConResIdx.pathLen] <;> omega
    have h2 : p.Mstk = 3 * p.Maux + 6 := rfl
    dsimp only [p] at h1 h2 ⊢; omega
  have hTr := (abs_le.mp (conResTrackAt_of_not_win_and_post hn3 hm q hCg k pref hPos hNotWin
    (fun r' _ h1 h2 => hPost r' h1 h2) r hPathGe hNotRet)).2
  have hFacLe : r.template.placedSlots.card + r.freeState1Count ≤ q.Mfac :=
    conRes_fac_le_Mfac q hQD le_rfl r
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hPlLeM : r.template.placedSlots.card ≤ p.Mstk :=
    le_trans r.template.placedSlots_card_le (by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega)
  have hFullLe : conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      (330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    le_trans ((vScaleFull_le_const_mul_baseScale hn3 M_dir RB2 R_bdy hm D₀ p.Mstk p.Mstk hM hDiv80k hMSize hSn (Nat.le_of_lt_succ k.2)).2 r)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hPlLeM) hVS0)
  have hRefLe : conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      (330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ p.Mstk r k.1).2 hFullLe
  have hGVLe : conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      egloEClock p n k.1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 :=
    conResGVVScaleFull_le_eClock_baseScale q hn3 M_dir RB2 R_bdy hm D₀ p.Mstk hM hDiv80k hMSize hSn (Nat.le_of_lt_succ k.2) r hFacLe hLBig
  have hErrLe : conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
        C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      2 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    calc _ ≤ (n : ℝ) ^ (-(p.eta1 / 800)) * ((330000 : ℝ) ^ p.Mstk * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1) +
            C_g * ((n : ℝ) ^ (-(p.eta1 / 800)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1) :=
          add_le_add
            (mul_le_mul hFVLe hFullLe (le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ p.Mstk r k.1).1 (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ p.Mstk r k.1).2) (Real.rpow_nonneg hnPos.le _))
            (mul_le_mul_of_nonneg_left (le_trans hGVLe (mul_le_mul_of_nonneg_right hEClockLeFV hVS0)) (by linarith))
      _ = (((330000 : ℝ) ^ p.Mstk + C_g) * (n : ℝ) ^ (-(p.eta1 / 800))) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by ring
      _ ≤ 1 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := mul_le_mul_of_nonneg_right hFVSmall hVS0
      _ ≤ 2 * conResVScale hn M_dir RB2 R_bdy hm D₀ r k.1 := by linarith
  dsimp only [C_con]; linarith

/-- **UNIFIED `ConResIdx` ACTIVATION-WINDOW REGIME EXTRACTION (`conRes_window_regime_data`)**:
    Works uniformly for EVERY `M ≤ certScheduleBaseActual.Mstk` (covering BOTH `E_con^+` and `E_con`!),
    producing `k₁`, `c_step_g`, `C_rat`, `c_cube`, `C_eq`, `B_inv`, and ALL early + late scaling
    inequalities in ONE call! -/
theorem conRes_window_regime_data
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    let C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
    let c_cube : ℝ := 1 / (64 * C_rat * (C_rat * Real.exp q.K1) ^ (2 * q.Mfac))
    let C_eq : ℝ := 4 * (2 * Real.exp q.K1) ^ q.Mfac
    ∃ N_reg : ℕ, 8 ≤ N_reg ∧ ∀ n ≥ N_reg, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      let B_inv : ℝ := (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      ∀ {RB2 R_bdy m_micro D₀ M : ℕ} (hm : 0 < m_micro) (hMLe : M ≤ p.Mstk)
        (r : ConResIdx n p.R0 M_dir m_micro D₀ M),
        ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm r →
        let k₀ := conResK0 r
        let k_act := conResKAct (N := N) q r
        let k₁ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
        let S1 := r.freeOpenSlots.sigma fun i =>
          Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
        let P_fac : ℕ → ℝ := fun k =>
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
        m_hi + 2 ≤ n / certMassDen ∧
        k₀ + m_hi ≤ N ∧
        k₀ < k₁ ∧ k₁ ≤ k_act ∧ k_act ≤ k₀ + m_hi ∧
        (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((k₁ - k₀ : ℕ) : ℝ) ∧
        (∀ k, k₀ < k → k ≤ k_act →
          (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
          (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ∧
          c_step_g / egloL n ≤ conResGV q r k ∧
          conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k =
            conResGV q r k * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ∧
          conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k =
            P_fac k * conResVScale hn M_dir RB2 R_bdy hm D₀ r k) ∧
        (∀ k, k₀ < k → k ≤ k₁ →
          c_cube * (egloL n) ^ 3 ≤ conResGV q r k ∧
          conResGV q r k₁ * P_fac k₁ ≤ C_eq * (conResGV q r k * P_fac k)) ∧
        (∀ k, k₁ ≤ k → k ≤ k_act →
          ∀ (P_sub : Finset (Fin (2 * r.pathLen + 1)))
            (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)),
            P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
            (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
            (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv) := by
  intro p c_step_g C_rat c_cube C_eq
  obtain ⟨N_act, hN1, hAct⟩ := abstract_gV_activation_window_bounds hM hDiv80k hMSize q
  obtain ⟨N_el, hN2, hEl⟩ := abstract_gv_early_and_late_bounds hM hDiv80k hMSize q
  obtain ⟨N_ec, hN3, hEc⟩ := abstract_gv_early_lower_cube hM hDiv80k hMSize q
  let N_reg := max N_act (max N_el N_ec)
  refine ⟨N_reg, le_trans hN1 (le_max_left _ _), fun n hnGe hn => ?_⟩
  intro N m_hi B_inv RB2 R_bdy m_micro D₀ M hm hMLe r hElig k₀ k_act k₁ S1 P_fac
  have hnAct : N_act ≤ n := le_trans (le_max_left _ _) hnGe
  have hnEl : N_el ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnGe
  have hnEc : N_ec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hS1Card : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
  have hCard1 : 1 ≤ r.template.placedSlots.card + S1.card := by rw [hS1Card]; exact hElig.2.1
  have hCardLe : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    rw [hS1Card]; exact conRes_fac_le_Mfac q hQD hMLe r
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hBGe1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by
    have : 1 ≤ q.Bstk := by have := q.Bstk_pos; exact_mod_cast (show (0 : ℝ) < (q.Bstk : ℝ) from this)
    exact_mod_cast this
  have hCpreLe : (1 : ℝ) ≤ (egloL n) ^ 15 * ((q.Bstk : ℝ) ^ p.Mstk) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul (one_le_pow₀ hLGe1) (one_le_pow₀ hBGe1) zero_le_one (by positivity))
  have hConsPl : ∀ i ∈ r.template.placedSlots, ∀ j₁ : Fin 10000,
      (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
      (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150 := fun i hi =>
    conResGeo_nonempty_phase1_consistent hn hm r hElig.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi)
  have hGVEq : ∀ k, conResGV q r k =
      (1 : ℝ) * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.placedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) := fun k => by
    unfold conResGV; dsimp only [S1]; rw [Finset.prod_sigma, one_mul]
  have hNotZero : ¬ (conResK0 r = 0 ∧ r.template.placedSlots.card = 0 ∧ r.freeState1Count = 0) := by
    rintro ⟨_, h1, h2⟩; have := hElig.2.1; omega
  have hKActEq : k_act =
      (let S_act := (Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n
       if h : S_act.Nonempty then S_act.min' h else N) := by
    dsimp only [k_act]; unfold conResKAct; rw [if_neg hNotZero]
  have hA := hAct n hnAct hn r.template.placedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (1 : ℝ)
    hCard1 hCardLe le_rfl hCpreLe hElig.2.2 hConsPl
  rcases hA with ⟨hmGap, hk0AddN, hSActNE, hkActLe, hkActGap, _, hGtBefore, hAllK⟩
  have hGVEq' : ∀ k, (1 : ℝ) * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.placedSlots, localAmp q.K1 (Real.log (n : ℝ))
          (concreteRhoCell n k (band3RegionResCell (r.template.region i))) *
          (1 + 1 / concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
        (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ))
          (concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) = conResGV q r k :=
    fun k => (hGVEq k).symm
  have hK0Def : (r.template.placedSlots.sup fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i))) = k₀ := rfl
  dsimp +zeta only [p] at hGVEq' hK0Def hSActNE hkActLe hkActGap hGtBefore hAllK
  simp only [hGVEq', hK0Def] at hSActNE hkActLe hkActGap hGtBefore hAllK
  have hKActEq' : (if h : ((Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n).Nonempty then
      ((Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n).min' h else N) = k_act :=
    hKActEq.symm
  rw [hKActEq'] at hkActLe hkActGap hGtBefore hAllK
  have hkActMem : k_act ∈ (Finset.range (N + 1)).filter fun k => k₀ + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n := by
    rw [hKActEq, dif_pos hSActNE]; exact Finset.min'_mem _ hSActNE
  have hk0LtAct : k₀ < k_act := by have := (Finset.mem_filter.mp hkActMem).2.1; omega
  have hgVActLe : conResGV q r k_act ≤ 1 / egloL n := (Finset.mem_filter.mp hkActMem).2.2
  have hkActN : k_act ≤ N := le_trans hkActLe hk0AddN
  have hE := hEl n hnEl hn r.template.placedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (1 : ℝ)
    hCard1 hCardLe le_rfl hElig.2.2 hConsPl k_act hmGap hk0LtAct hkActLe hkActN hkActGap
    (by have h := hgVActLe; rw [hGVEq k_act] at h; exact h)
    (by intro k hk1 hk2; have h := hAllK k hk1 hk2; rw [hGVEq k] at h; exact h)
  rcases hE with ⟨hk0Lt1, hk1LeAct, hk1Gap, _, hInvL⟩
  have hPrevGt : 1 / egloL n < conResGV q r (k_act - 1) := by
    have h2 : k₀ + 2 ≤ k_act := by
      have hG2 : (2 : ℝ) ≤ ((k_act - k₀ : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) := by
          have : (2 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) := by
            have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
            have : (4 : ℝ) ≤ (n : ℝ) := by linarith
            calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt this
              _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith [p.eta1_lt_one_div_seven]))
        linarith
      have : 2 ≤ k_act - k₀ := by exact_mod_cast hG2
      omega
    exact hGtBefore (k_act - 1) (by omega) (by omega)
  have hC := hEc n hnEc hn r.template.placedSlots (fun i => band3RegionResCell (r.template.region i))
    S1 (fun e => band3RegionResCell (r.template.region e.1)) (fun e => e.2) (1 : ℝ)
    hCard1 hCardLe le_rfl hElig.2.2 hConsPl k_act hmGap hk0LtAct hkActLe hkActN hkActGap
    (by have h := hPrevGt; rw [hGVEq (k_act - 1)] at h; exact h)
  dsimp +zeta only [p] at hC
  simp only [hGVEq'] at hC
  refine ⟨hmGap, hk0AddN, hk0Lt1, hk1LeAct, hkActLe, hk1Gap, ?_, ?_, fun k hk1 hkLe => (hInvL k hk1 hkLe).2.2⟩
  · intro k hk0 hkLe
    have hPos : (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r.template.region i))) ∧
        (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) := by
      by_cases hk1 : k ≤ k₁
      · exact ⟨(hC.2.2 k hk0 hk1).1, (hC.2.2 k hk0 hk1).2.1⟩
      · exact ⟨(hInvL k (not_le.mp hk1).le hkLe).1, (hInvL k (not_le.mp hk1).le hkLe).2.1⟩
    refine ⟨hPos.1, hPos.2, (hAllK k hk0 hkLe).1, ?_, ?_⟩
    · exact conResGVVScaleFull_eq_mul q hn M_dir RB2 R_bdy hm D₀ M r k hPos.1
        (fun i hi d hd => hPos.2 ⟨i, d⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩))
    · unfold conResVScaleFull; dsimp only [P_fac, S1]; rw [Finset.prod_sigma]; ring
  · intro k hk0 hk1
    exact ⟨(hC.2.2 k hk0 hk1).2.2.1, (hC.2.2 k hk0 hk1).2.2.2⟩

/-! ### 3. `ConResIdx` Mean-Matching (`k₀ > 0` Upper & Two-Sided, `k₀ = 0`) and `H_hi 0..2` Partial Expectations -/

/-- Helper: for any `r : ConResIdx ... M`, builds the parent index `rParent` with `midPlaced := (· ∈ P_old)`
    and `sig` modified on `P_new` by `τ`. Preserves `pathLen`, `isPinnedSlot`, `conResGeo`, and `conResGeoFloor`! -/
noncomputable def conResMkParent {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old P_new : Finset (Fin r.pathLen))
    (τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig certScheduleBaseActual.R0) :
    ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M :=
  match r, P_old, P_new, τ with
  | .tier0 v z T, P_old, P_new, τ => .tier0 v z
      { midPlaced := fun j => decide (j ∈ P_old)
        region := T.region
        sig := fun i => if h : ∃ j : {j : Fin M // j ∈ P_new}, i = midSlot j.1 then
          τ (Classical.choose h) else T.sig i }
  | .tier1 L₁ z T, P_old, P_new, τ => .tier1 L₁ z
      { midPlaced := fun j => decide (j ∈ P_old)
        region := T.region
        sig := fun i => if h : ∃ j : {j : Fin (M - 1) // j ∈ P_new}, i = midSlot j.1 then
          τ (Classical.choose h) else T.sig i }
  | .tier2 L₁ L₂ T, P_old, P_new, τ => .tier2 L₁ L₂
      { midPlaced := fun j => decide (j ∈ P_old)
        region := T.region
        sig := fun i => if h : ∃ j : {j : Fin (M - 2) // j ∈ P_new}, i = midSlot j.1 then
          τ (Classical.choose h) else T.sig i }

lemma conResMkParent_pathLen {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old P_new : Finset (Fin r.pathLen))
    (τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig certScheduleBaseActual.R0) :
    (conResMkParent r P_old P_new τ).pathLen = r.pathLen := by cases r <;> rfl

lemma conResMkParent_conResGeo_card {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old P_new : Finset (Fin r.pathLen))
    (τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig certScheduleBaseActual.R0) :
    (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ)).card =
    (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card := by cases r <;> rfl

lemma conResMkParent_geoFloor {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old P_new : Finset (Fin r.pathLen))
    (τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig certScheduleBaseActual.R0) :
    conResGeoFloor (conResMkParent r P_old P_new τ) = conResGeoFloor r := by cases r <;> rfl

/-- Helper: `conResRawCount (conResMkParent r P_old P_new τ) st₀` sums over `τ` to `Base.card`! -/
private lemma sum_conResRawCount_mkParent_eq {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old : Finset (Fin r.pathLen))
    (hSubOld : ∀ j ∈ P_old, r.template.midPlaced j = true)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    let p := certScheduleBaseActual
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    let Base := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
      (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i)
    (Base.card : ℝ) = ∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) st₀ := by
  intro p P_new Base
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  let mkT : ({j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0) → Band3PathTemplateRes p.R0 M_dir m_micro D₀ r.pathLen := fun τ =>
    { midPlaced := fun j => decide (j ∈ P_old)
      region := r.template.region
      sig := fun i => if h : ∃ j : {j : Fin r.pathLen // j ∈ P_new}, i = midSlot j.1 then
        τ (Classical.choose h) else r.template.sig i }
  have hCore : ∀ (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n),
      (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        if IsBand3StateValidRes (mkT τ) r.isPinnedSlot st₀ f then (1 : ℝ) else 0) =
      if (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
         (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i) then 1 else 0 := fun f => by
    split_ifs with hB
    · let τ₀ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0 := fun j => siteStateSig st₀ (f (midSlot j.1))
      rw [Finset.sum_eq_single τ₀]
      · rw [if_pos]; refine ⟨fun i hNP hT => ?_, fun i hNP hF => ?_⟩
        · have hInOld : ∃ j ∈ P_old, i = midSlot j := by
            unfold Band3PathTemplateRes.isPlaced at hT; split at hT
            · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkT] using hT, Fin.ext (by dsimp [midSlot]; omega)⟩
            · cases hT
          have hA := hB.1 i hNP; unfold IsSlotActiveAt at hA; rwa [if_pos hInOld] at hA
        · have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
            rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot] at hF; simp [mkT, hj] at hF
          have hOpen : f i ∈ st₀.openSet := by
            have hA := hB.1 i hNP; unfold IsSlotActiveAt at hA; rwa [if_neg hNotOld] at hA
          refine ⟨hOpen, ?_⟩
          dsimp only [mkT]; split_ifs with hEx
          · dsimp only [τ₀]; exact congrArg (fun x => siteStateSig st₀ (f x)) (Classical.choose_spec hEx)
          · have hiOp : i ∈ r.freeOpenSlots := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hNP⟩
              by_contra hPlT; have hT : r.template.isPlaced i = true := Bool.eq_true_of_not_eq_false hPlT
              unfold Band3PathTemplateRes.isPlaced at hT; split at hT
              · let j0 : Fin r.pathLen := ⟨i.1 / 2, by have := i.2; omega⟩
                have hj0New : j0 ∈ P_new := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, fun hO =>
                  hNotOld ⟨j0, hO, Fin.ext (by dsimp [midSlot, j0]; omega)⟩⟩
                exact hEx ⟨⟨j0, hj0New⟩, Fin.ext (by dsimp [midSlot, j0]; omega)⟩
              · cases hT
            exact hB.2 i hiOp
      · intro τ _ hne; rw [if_neg]; intro hV; apply hne; funext j
        have hNotOld : j.1 ∉ P_old := (Finset.mem_filter.mp j.2).2.2
        have hF : (mkT τ).isPlaced (midSlot j.1) = false := by
          rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkT, hNotOld]
        have hSig := (hV.2 (midSlot j.1) (hMidNP j.1) hF).2
        have hEx : ∃ j' : {j : Fin r.pathLen // j ∈ P_new}, midSlot j.1 = midSlot j'.1 := ⟨j, rfl⟩
        dsimp only [mkT] at hSig; rw [dif_pos hEx] at hSig
        have hCh : Classical.choose hEx = j := Subtype.ext (Fin.ext (by
          have hVal := congrArg Fin.val (Classical.choose_spec hEx)
          change 2 * j.1.val + 1 = 2 * (Classical.choose hEx).1.val + 1 at hVal; omega))
        rw [hCh] at hSig; exact hSig.symm
      · intro h; exact (h (Finset.mem_univ τ₀)).elim
    · refine Finset.sum_eq_zero fun τ _ => ?_; rw [if_neg]; intro hV; apply hB
      refine ⟨fun i hNP => ?_, fun i hiOp => ?_⟩
      · unfold IsSlotActiveAt; split_ifs with hInOld
        · rcases hInOld with ⟨j, hj, rfl⟩
          exact hV.1 (midSlot j) hNP (by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkT, hj])
        · have hF : (mkT τ).isPlaced i = false := by
            unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
            · simp [mkT]; intro hO; exact hInOld ⟨⟨i.1 / 2, by have := i.2; omega⟩, hO, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rfl
          exact (hV.2 i hNP hF).1
      · have hNP : ¬ r.isPinnedSlot i := (Finset.mem_filter.mp hiOp).2
        have hiF : r.template.isPlaced i = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
        have hNotOld : ¬ (∃ j ∈ P_old, i = midSlot j) := by
          rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot, hSubOld j hj] at hiF; cases hiF
        have hNotNew : ¬ (∃ j : {j : Fin r.pathLen // j ∈ P_new}, i = midSlot j.1) := by
          rintro ⟨j, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp j.2).2.1] at hiF; cases hiF
        have hFPar : (mkT τ).isPlaced i = false := by
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · simp [mkT]; intro hO; exact hNotOld ⟨⟨i.1 / 2, by have := i.2; omega⟩, hO, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl
        have hSig := (hV.2 i hNP hFPar).2
        dsimp only [mkT] at hSig; rw [dif_neg hNotNew] at hSig; exact hSig
  cases r with
  | tier0 v z T =>
    unfold conResRawCount band3PathCountRes conResMkParent; dsimp only
    change (Base.card : ℝ) = ∑ τ : {j : Fin M // j ∈ P_new} → Band1StateSig p.R0,
      ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T), _
    rw [Finset.sum_comm]
    have hEqS : (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T),
          ∑ τ : {j : Fin M // j ∈ P_new} → Band1StateSig p.R0, _) =
        ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T),
          if (∀ i : Fin (2 * M + 1), ¬ (ConResIdx.tier0 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) v z T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
             (∀ i ∈ (ConResIdx.tier0 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) v z T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun f _ => hCore f
    have hBaseR : (Base.card : ℝ) = ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 v z T),
        if (∀ i : Fin (2 * M + 1), ¬ (ConResIdx.tier0 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) v z T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
           (∀ i ∈ (ConResIdx.tier0 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) v z T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    exact hBaseR.trans hEqS.symm
  | tier1 L₁ z T =>
    unfold conResRawCount band3PathCountRes conResMkParent; dsimp only
    change (Base.card : ℝ) = ∑ τ : {j : Fin (M - 1) // j ∈ P_new} → Band1StateSig p.R0,
      ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T), _
    rw [Finset.sum_comm]
    have hEqS : (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T),
          ∑ τ : {j : Fin (M - 1) // j ∈ P_new} → Band1StateSig p.R0, _) =
        ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T),
          if (∀ i : Fin (2 * (M - 1) + 1), ¬ (ConResIdx.tier1 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
             (∀ i ∈ (ConResIdx.tier1 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun f _ => hCore f
    have hBaseR : (Base.card : ℝ) = ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T),
        if (∀ i : Fin (2 * (M - 1) + 1), ¬ (ConResIdx.tier1 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
           (∀ i ∈ (ConResIdx.tier1 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ z T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    exact hBaseR.trans hEqS.symm
  | tier2 L₁ L₂ T =>
    unfold conResRawCount band3PathCountRes conResMkParent; dsimp only
    change (Base.card : ℝ) = ∑ τ : {j : Fin (M - 2) // j ∈ P_new} → Band1StateSig p.R0,
      ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T), _
    rw [Finset.sum_comm]
    have hEqS : (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T),
          ∑ τ : {j : Fin (M - 2) // j ∈ P_new} → Band1StateSig p.R0, _) =
        ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T),
          if (∀ i : Fin (2 * (M - 2) + 1), ¬ (ConResIdx.tier2 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
             (∀ i ∈ (ConResIdx.tier2 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun f _ => hCore f
    have hBaseR : (Base.card : ℝ) = ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T),
        if (∀ i : Fin (2 * (M - 2) + 1), ¬ (ConResIdx.tier2 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
           (∀ i ∈ (ConResIdx.tier2 (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M) L₁ L₂ T).freeOpenSlots, siteStateSig st₀ (f i) = T.sig i) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    exact hBaseR.trans hEqS.symm

private noncomputable def mkParentTemplate {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (P_old P_new : Finset (Fin m))
    (τ : {j : Fin m // j ∈ P_new} → Band1StateSig R0) :
    Band3PathTemplateRes R0 M_dir m_micro D₀ m :=
  { midPlaced := fun j => decide (j ∈ P_old)
    region := T.region
    sig := fun i => if h : ∃ j : {j : Fin m // j ∈ P_new}, i = midSlot j.1 then
      τ (Classical.choose h) else T.sig i }

private lemma mkParentTemplate_placedSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (P_old P_new : Finset (Fin m))
    (τ : {j : Fin m // j ∈ P_new} → Band1StateSig R0) :
    (mkParentTemplate T P_old P_new τ).placedSlots = P_old.image midSlot := by
  ext i
  simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
    · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, by simpa [mkParentTemplate] using hT, Fin.ext (by dsimp [midSlot]; omega)⟩
    · cases hT
  · rintro ⟨j, hj, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkParentTemplate, hj]

private lemma mkParentTemplate_freeOpenSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPin : Fin (2 * m + 1) → Prop) [DecidablePred isPin]
    (hMidNP : ∀ j : Fin m, ¬ isPin (midSlot j))
    (P_old P_new : Finset (Fin m))
    (hSubO : ∀ j ∈ P_old, T.midPlaced j = true)
    (hPart : P_new = Finset.univ.filter fun j => T.midPlaced j = true ∧ j ∉ P_old)
    (τ : {j : Fin m // j ∈ P_new} → Band1StateSig R0) :
    (mkParentTemplate T P_old P_new τ).openSlots.filter (fun i => ¬ isPin i) =
      T.openSlots.filter (fun i => ¬ isPin i) ∪ P_new.image midSlot := by
  ext i
  simp only [Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, hPart]
  constructor
  · rintro ⟨hF, hNP⟩
    by_cases hPlR : T.isPlaced i = true
    · right; unfold Band3PathTemplateRes.isPlaced at hPlR hF
      by_cases hOdd : i.1 % 2 = 1
      · rw [dif_pos hOdd] at hPlR hF
        exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, ⟨hPlR, by simpa [mkParentTemplate] using hF⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      · rw [dif_neg hOdd] at hPlR; cases hPlR
    · left; exact ⟨Bool.eq_false_iff.mpr hPlR, hNP⟩
  · rintro (⟨hFR, hNP⟩ | ⟨j, ⟨_, hjNotOld⟩, rfl⟩)
    · refine ⟨?_, hNP⟩; unfold Band3PathTemplateRes.isPlaced at hFR ⊢; split_ifs at hFR ⊢ with hOdd
      · simp [mkParentTemplate]; intro hO; rw [hSubO _ hO] at hFR; cases hFR
      · rfl
    · exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [mkParentTemplate, hjNotOld], hMidNP j⟩

set_option maxHeartbeats 1600000 in
/-- **CORE `k₀ > 0` PARENT MEAN-MATCH ENGINE FOR `ConResIdx` (ALL `M ≤ p.Mstk`)**:
    Proves BOTH the exact ideal-vs-`conResVRef` perturbation bound AND the parent error-sum bound
    uniformly across ALL 3 tiers (`tier0`, `tier1`, `tier2`), serving BOTH `con_parent_mean_match_upper`
    (`E_con^+`) AND `con_parent_mean_match` (`E_con`)! -/
theorem con_parent_mean_match_core
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n) (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hLivePl : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      (∀ j₁ : Fin 10000, (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150))
    (k : ℕ) (hk0Pos : 0 < conResK0 r) (hk0Lt : conResK0 r < k)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hQSlSmall : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 4)
    {ε_p : ℝ} (hεp0 : 0 ≤ ε_p) (hεpSmall : (2 * (r.pathLen : ℝ) + 1) * ε_p ≤ 1 / 4)
    (pFac : Fin r.pathLen → ℝ) (hpFac0 : ∀ j, 0 ≤ pFac j)
    (hpFacApprox : ∀ j : Fin r.pathLen,
      r.template.midPlaced j = true →
      paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j))) = conResK0 r →
      let c := band3RegionResCell (r.template.region (midSlot j))
      let ideal := (concreteRhoCell n k c / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n (conResK0 r) d.1 (c.band1Band d)) *
          concreteQSlCell (by omega : 0 < n) M_dir RB2 (conResK0 r) c)
      (1 - ε_p) * ideal ≤ pFac j ∧ pFac j ≤ (1 + ε_p) * ideal)
    (hSigSmall : let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_min : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
      let C_lip : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min
      2 * (D : ℝ) * C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ ε_p ∧
      C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (2 * ((D : ℝ) + 1)))
    (hQSlEps : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_p)
    (hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac))
    {C_g : ℝ} (hCg : 2 ≤ C_g) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let k₀ := conResK0 r
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
      r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
    let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
    let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
      (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
    |(∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      ((32 * (r.pathLen : ℝ) + 12) * ε_p) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ∧
    (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
         C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀)) * (∏ j ∈ P_new, pFac j) ≤
      C_par * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
  intro hn p D k₀ P_old P_new c_min_rho c_min_b1 C_par
  have hCg0 : 0 ≤ C_g := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hPlNE : r.template.placedSlots.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have : k₀ = 0 := by dsimp [k₀]; unfold conResK0; rw [hEmp]; simp
    omega
  obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup r.template.placedSlots hPlNE
    (fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i)))
  have hk0GeDiv : n / certMassDen ≤ k₀ := by
    have hEqS : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region iStar)) = k₀ := hSup.symm
    rw [← hEqS]; exact stage_entryTick_ge_div_of_pos _ (hLivePl iStar hiStar).1 (by omega)
  have hNewEqK0 : ∀ j ∈ P_new,
      paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) = k₀ := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨_, hjT, hjNotOld⟩
    have hMemPl : midSlot j ∈ r.template.placedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT⟩
    have hLe : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) ≤ k₀ :=
      Finset.le_sup (f := fun i => paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region i))) hMemPl
    have hNotLt : ¬ (paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀) :=
      fun hLt => hjNotOld (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, hLt⟩)
    omega
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hDisjPN : Disjoint P_old P_new := Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
  have hDisjOp : Disjoint r.freeOpenSlots (P_new.image (midSlot (m := r.pathLen))) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => by
      rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
      rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
  have hRhoFroz : ∀ j ∈ P_old,
      concreteRhoCell n k₀ (band3RegionResCell (r.template.region (midSlot j))) =
      concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := fun j hj => by
    have hjPl : midSlot j ∈ r.template.placedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj).2.1⟩
    have hF := concreteRhoCell_frozen_of_lt_entryTick hnDen (hLivePl (midSlot j) hjPl).1 (hLivePl iStar hiStar).1
      (hLivePl (midSlot j) hjPl).2 (hSup.symm ▸ (Finset.mem_filter.mp hj).2.2)
    unfold concreteRhoCell unifiedStepCellDensityGen; congr 1
    refine Finset.sum_subset (Finset.range_mono hk0Lt.le) fun t htK htNot0 => ?_
    have htGe : k₀ ≤ t := not_lt.mp (fun h => htNot0 (Finset.mem_range.mpr h))
    exact unifiedStageCellVel_eq_zero_of_ge_exitTick (hLivePl (midSlot j) hjPl).1 (hLivePl (midSlot j) hjPl).2
      (le_trans hF.1 (hSup ▸ htGe)) (lt_of_lt_of_le (Finset.mem_range.mp htK) hkN)
  let SigAssign := {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0
  -- Tier-uniform per-`τ` formulas for `conResVRef (rPar τ) k₀` and `conResVScale (rPar τ) k₀`!
  have hPerTauVRef : ∀ τ : SigAssign,
      conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ =
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) *
      (∏ j : {j : Fin r.pathLen // j ∈ P_new},
        band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region (midSlot j.1))) (τ j)) := by
    have hStep : ∀ (r' : ConResIdx n p.R0 M_dir m_micro D₀ M)
        (P_old' P_new' : Finset (Fin r'.pathLen))
        (hSubO : ∀ j ∈ P_old', r'.template.midPlaced j = true)
        (hPart : P_new' = Finset.univ.filter fun j => r'.template.midPlaced j = true ∧ j ∉ P_old')
        (hFroz : ∀ j ∈ P_old', concreteRhoCell n k₀ (band3RegionResCell (r'.template.region (midSlot j))) =
          concreteRhoCell n k (band3RegionResCell (r'.template.region (midSlot j))))
        (τ : {j : Fin r'.pathLen // j ∈ P_new'} → Band1StateSig p.R0),
        conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r' P_old' P_new' τ) k₀ =
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').card : ℝ) *
          (∏ j ∈ P_old', concreteRhoCell n k (band3RegionResCell (r'.template.region (midSlot j))) / (n : ℝ)) *
          (∏ i ∈ r'.freeOpenSlots,
            band1SigProbStep M_dir n k₀ (band3RegionResCell (r'.template.region i)) (r'.template.sig i) *
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region i))) *
          (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region (midSlot j))))) *
        (∏ j : {j : Fin r'.pathLen // j ∈ P_new'},
          band1SigProbStep M_dir n k₀ (band3RegionResCell (r'.template.region (midSlot j.1))) (τ j)) := by
      have hMInj : ∀ {m : ℕ}, Function.Injective (midSlot (m := m)) := fun {_} a b h =>
        Fin.ext (by have hVal := congrArg Fin.val h; change 2 * a.val + 1 = 2 * b.val + 1 at hVal; omega)
      have hCoreVRef : ∀ {m : ℕ} (geoCard : ℝ) (T : Band3PathTemplateRes p.R0 M_dir m_micro D₀ m)
          (isPin : Fin (2 * m + 1) → Prop) [DecidablePred isPin]
          (hMidNP' : ∀ j : Fin m, ¬ isPin (midSlot j))
          (P_old' P_new' : Finset (Fin m))
          (hSubO : ∀ j ∈ P_old', T.midPlaced j = true)
          (hPart : P_new' = Finset.univ.filter fun j => T.midPlaced j = true ∧ j ∉ P_old')
          (hFroz : ∀ j ∈ P_old', concreteRhoCell n k₀ (band3RegionResCell (T.region (midSlot j))) =
            concreteRhoCell n k (band3RegionResCell (T.region (midSlot j))))
          (τ : {j : Fin m // j ∈ P_new'} → Band1StateSig p.R0),
          let TP := mkParentTemplate T P_old' P_new' τ
          let op0 := T.openSlots.filter (fun i => ¬ isPin i)
          let opP := TP.openSlots.filter (fun i => ¬ isPin i)
          geoCard *
            (∏ i ∈ TP.placedSlots, concreteRhoCell n k₀ (band3RegionResCell (TP.region i)) / (n : ℝ)) *
            (∏ i ∈ opP, band1SigProbStep M_dir n k₀ (band3RegionResCell (TP.region i)) (TP.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (TP.region i))) =
          (geoCard *
            (∏ j ∈ P_old', concreteRhoCell n k (band3RegionResCell (T.region (midSlot j))) / (n : ℝ)) *
            (∏ i ∈ op0, band1SigProbStep M_dir n k₀ (band3RegionResCell (T.region i)) (T.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
            (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) *
          (∏ j : {j : Fin m // j ∈ P_new'},
            band1SigProbStep M_dir n k₀ (band3RegionResCell (T.region (midSlot j.1))) (τ j)) := by
        intro m geoCard T isPin _ hMidNP' P_old' P_new' hSubO hPart hFroz τ TP op0 opP
        have hPlPar : TP.placedSlots = P_old'.image midSlot := mkParentTemplate_placedSlots T P_old' P_new' τ
        have hOpPar : opP = op0 ∪ P_new'.image midSlot :=
          mkParentTemplate_freeOpenSlots T isPin hMidNP' P_old' P_new' hSubO hPart τ
        have hDisjO : Disjoint op0 (P_new'.image midSlot) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 => by
            rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
            have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
            rw [hPart] at hj; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
        rw [hPlPar, hOpPar, Finset.prod_union hDisjO, Finset.prod_image (fun a _ b _ h => hMInj h),
            Finset.prod_image (fun a _ b _ h => hMInj h)]
        have hOldEq : (∏ j ∈ P_old', concreteRhoCell n k₀ (band3RegionResCell (TP.region (midSlot j))) / (n : ℝ)) =
            ∏ j ∈ P_old', concreteRhoCell n k (band3RegionResCell (T.region (midSlot j))) / (n : ℝ) :=
          Finset.prod_congr rfl fun j hj => by dsimp only [TP, mkParentTemplate]; rw [hFroz j hj]
        have hOpEq : (∏ i ∈ op0, band1SigProbStep M_dir n k₀ (band3RegionResCell (TP.region i)) (TP.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (TP.region i))) =
            ∏ i ∈ op0, band1SigProbStep M_dir n k₀ (band3RegionResCell (T.region i)) (T.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i)) :=
          Finset.prod_congr rfl fun i hi => by
            have hNotNew : ¬ (∃ j : {j // j ∈ P_new'}, i = midSlot j.1) := by
              rintro ⟨j, rfl⟩; exact Finset.disjoint_left.mp hDisjO hi (Finset.mem_image_of_mem _ j.2)
            dsimp only [TP, mkParentTemplate]; rw [dif_neg hNotNew]
        have hNewEq : (∏ j ∈ P_new', band1SigProbStep M_dir n k₀ (band3RegionResCell (TP.region (midSlot j))) (TP.sig (midSlot j)) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (TP.region (midSlot j)))) =
            (∏ j : {j // j ∈ P_new'}, band1SigProbStep M_dir n k₀ (band3RegionResCell (T.region (midSlot j.1))) (τ j)) *
            (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j)))) := by
          rw [Finset.prod_mul_distrib]; congr 1
          rw [← Finset.prod_attach P_new']
          refine Finset.prod_congr rfl fun j _ => ?_
          have hEx : ∃ j' : {j // j ∈ P_new'}, midSlot j.1 = midSlot j'.1 := ⟨j, rfl⟩
          dsimp only [TP, mkParentTemplate]; rw [dif_pos hEx]
          have hCh : Classical.choose hEx = j := Subtype.ext (hMInj (Classical.choose_spec hEx).symm)
          rw [hCh]
        rw [hOldEq, hOpEq, hNewEq]; ring
      intro r'; cases r' with
      | tier0 v z T =>
        intro P_old' P_new' hSubO hPart hFroz τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier0 v z T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier0 v z T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVRef; rw [hGeoEq]
        exact hCoreVRef _ T (ConResIdx.tier0 v z T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]; omega) P_old' P_new' hSubO hPart hFroz τ
      | tier1 L₁ z T =>
        intro P_old' P_new' hSubO hPart hFroz τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier1 L₁ z T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier1 L₁ z T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVRef; rw [hGeoEq]
        exact hCoreVRef _ T (ConResIdx.tier1 L₁ z T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]; omega) P_old' P_new' hSubO hPart hFroz τ
      | tier2 L₁ L₂ T =>
        intro P_old' P_new' hSubO hPart hFroz τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier2 L₁ L₂ T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier2 L₁ L₂ T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVRef; rw [hGeoEq]
        exact hCoreVRef _ T (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]) P_old' P_new' hSubO hPart hFroz τ
    exact fun τ => hStep r P_old P_new (fun j hj => (Finset.mem_filter.mp hj).2.1) rfl hRhoFroz τ
  have hPerTauVScale : ∀ τ : SigAssign,
      conResVScale hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ =
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        (∏ j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
    have hStep : ∀ (r' : ConResIdx n p.R0 M_dir m_micro D₀ M)
        (P_old' P_new' : Finset (Fin r'.pathLen))
        (hSubO : ∀ j ∈ P_old', r'.template.midPlaced j = true)
        (hPart : P_new' = Finset.univ.filter fun j => r'.template.midPlaced j = true ∧ j ∉ P_old')
        (τ : {j : Fin r'.pathLen // j ∈ P_new'} → Band1StateSig p.R0),
        conResVScale hn M_dir RB2 R_bdy hm D₀ (conResMkParent r' P_old' P_new' τ) k₀ =
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').card : ℝ) + conResGeoFloor r') *
          (∏ j ∈ P_old', (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r'.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region i))) *
          (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region (midSlot j)))) := by
      have hMInj : ∀ {m : ℕ}, Function.Injective (midSlot (m := m)) := fun {_} a b h =>
        Fin.ext (by have hVal := congrArg Fin.val h; change 2 * a.val + 1 = 2 * b.val + 1 at hVal; omega)
      have hCoreVSc : ∀ {m : ℕ} (baseCard : ℝ) (T : Band3PathTemplateRes p.R0 M_dir m_micro D₀ m)
          (isPin : Fin (2 * m + 1) → Prop) [DecidablePred isPin]
          (hMidNP' : ∀ j : Fin m, ¬ isPin (midSlot j))
          (P_old' P_new' : Finset (Fin m))
          (hSubO : ∀ j ∈ P_old', T.midPlaced j = true)
          (hPart : P_new' = Finset.univ.filter fun j => T.midPlaced j = true ∧ j ∉ P_old')
          (τ : {j : Fin m // j ∈ P_new'} → Band1StateSig p.R0),
          let TP := mkParentTemplate T P_old' P_new' τ
          let op0 := T.openSlots.filter (fun i => ¬ isPin i)
          let opP := TP.openSlots.filter (fun i => ¬ isPin i)
          baseCard * (∏ _i ∈ TP.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ opP, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (TP.region i))) =
          baseCard * (∏ _j ∈ P_old', (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ op0, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
            (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j)))) := by
        intro m baseCard T isPin _ hMidNP' P_old' P_new' hSubO hPart τ TP op0 opP
        have hPlPar : TP.placedSlots = P_old'.image midSlot := mkParentTemplate_placedSlots T P_old' P_new' τ
        have hOpPar : opP = op0 ∪ P_new'.image midSlot :=
          mkParentTemplate_freeOpenSlots T isPin hMidNP' P_old' P_new' hSubO hPart τ
        have hDisjO : Disjoint op0 (P_new'.image midSlot) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 => by
            rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
            have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
            rw [hPart] at hj; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2.1] at hF; cases hF
        rw [hPlPar, hOpPar, Finset.prod_union hDisjO, Finset.prod_image (fun a _ b _ h => hMInj h),
            Finset.prod_image (fun a _ b _ h => hMInj h)]
        dsimp only [TP, mkParentTemplate]; ring
      intro r'; cases r' with
      | tier0 v z T =>
        intro P_old' P_new' hSubO hPart τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier0 v z T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier0 v z T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVScale; rw [hGeoEq, conResMkParent_geoFloor]
        exact hCoreVSc _ T (ConResIdx.tier0 v z T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]; omega) P_old' P_new' hSubO hPart τ
      | tier1 L₁ z T =>
        intro P_old' P_new' hSubO hPart τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier1 L₁ z T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier1 L₁ z T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVScale; rw [hGeoEq, conResMkParent_geoFloor]
        exact hCoreVSc _ T (ConResIdx.tier1 L₁ z T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]; omega) P_old' P_new' hSubO hPart τ
      | tier2 L₁ L₂ T =>
        intro P_old' P_new' hSubO hPart τ
        have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent (.tier2 L₁ L₂ T) P_old' P_new' τ) =
            conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (.tier2 L₁ L₂ T) := by unfold conResGeo band3GeoRealizationsRes conResMkParent; rfl
        unfold conResVScale; rw [hGeoEq, conResMkParent_geoFloor]
        exact hCoreVSc _ T (ConResIdx.tier2 L₁ L₂ T).isPinnedSlot (fun j => by simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen]) P_old' P_new' hSubO hPart τ
    exact fun τ => hStep r P_old P_new (fun j hj => (Finset.mem_filter.mp hj).2.1) rfl τ
  -- Exact sum of `conResVRef (rPar τ) k₀`:
  have hSumVRef : (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) =
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new,
          (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
    rw [Finset.sum_congr rfl (fun τ _ => hPerTauVRef τ), ← Finset.mul_sum]
    have hFintypeSum : (∑ τ : SigAssign, ∏ j : {j : Fin r.pathLen // j ∈ P_new},
          band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region (midSlot j.1))) (τ j)) =
        ∏ j ∈ P_new, ∏ d : PaperBand1DirIdx p.R0,
          band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) := by
      rw [← Fintype.prod_sum, ← Finset.prod_attach P_new]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold band1SigProbStep band1SigProbStepGen
      let fDir : PaperBand1DirIdx p.R0 → Bool → ℝ := fun d b =>
        if b = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j.1))).band1Band d)
        else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j.1))).band1Band d)
      have hPS : (∑ σ : PaperBand1DirIdx p.R0 → Bool, ∏ d : PaperBand1DirIdx p.R0, fDir d (σ d)) =
          ∏ d : PaperBand1DirIdx p.R0, ∑ b : Bool, fDir d b := (Fintype.prod_sum fDir).symm
      change (∑ σ : PaperBand1DirIdx p.R0 → Bool, ∏ d : PaperBand1DirIdx p.R0, fDir d (σ d)) = _
      rw [hPS]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool]; dsimp only [fDir]; simp only [↓reduceIte, Bool.false_eq_true]
      unfold band1Beta1StepGen band1Beta0StepGen band1BetaTotStep band1BetaTotStepGen
      rw [add_comm]; exact beta0_add_beta1 _
    rw [hFintypeSum, mul_assoc _ (∏ j ∈ P_new, _) (∏ j ∈ P_new, _), ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  let ideal : Fin r.pathLen → ℝ := fun j =>
    let c := band3RegionResCell (r.template.region (midSlot j))
    (concreteRhoCell n k c / (n : ℝ)) /
      ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 (c.band1Band d)) *
        concreteQSlCell hn M_dir RB2 k₀ c)
  have hPlEqU : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_union, P_old, P_new]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · refine ⟨⟨i.1 / 2, by have := i.2; omega⟩, ?_, Fin.ext (by dsimp [midSlot]; omega)⟩
        by_cases hLt : paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot ⟨i.1 / 2, by have := i.2; omega⟩))) < k₀
        · exact Or.inl ⟨hT, hLt⟩
        · exact Or.inr ⟨hT, fun h => hLt h.2⟩
      · cases hT
    · rintro ⟨j, ⟨hjT, _⟩ | ⟨hjT, _⟩, rfl⟩ <;> rw [Band3PathTemplateRes.isPlaced_midSlot] <;> exact hjT
  have hExactIdeal : (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j) =
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) := by
    rw [hSumVRef]
    have hCancel : (∏ j ∈ P_new,
          (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ j ∈ P_new, ideal j) =
        ∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [ideal]
      have hBtPos : 0 < ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) :=
        Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _
      have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := Real.exp_pos _
      field_simp [hBtPos.ne', hQPos.ne']
    have hPlSplit : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
        (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
        (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
      rw [hPlEqU, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_union hDisjPN]
    rw [hPlSplit]
    calc _ = ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
          (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots,
            band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
          ((∏ j ∈ P_new,
              (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
            (∏ j ∈ P_new, ideal j)) := by ring
      _ = _ := by rw [hCancel]; ring
  have hPowPert : ∀ (m' : ℕ) (δ : ℝ), 0 ≤ δ → (m' : ℝ) * δ ≤ 1 / 2 →
      1 - 2 * (m' : ℝ) * δ ≤ (1 - δ) ^ m' ∧ (1 + δ) ^ m' ≤ 1 + 2 * (m' : ℝ) * δ := fun m' δ hδ0 hMd => by
    by_cases hm0 : m' = 0
    · subst hm0; simp
    · have hm1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hδLe : δ ≤ 1 / 2 := by nlinarith
      constructor
      · have h1 := one_sub_pow_le_linear hδ0 (by linarith) m'; nlinarith [Nat.cast_nonneg (α := ℝ) m']
      · have h1 : (1 + δ) ^ m' ≤ Real.exp ((m' : ℝ) * δ) := by
          calc (1 + δ) ^ m' ≤ (Real.exp δ) ^ m' := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) m'
            _ = Real.exp ((m' : ℝ) * δ) := by rw [← Real.exp_nat_mul]
        have hMd0 : 0 ≤ (m' : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m') hδ0
        have h2 := exp_le_one_add_add_two_sq hMd0 hMd
        nlinarith [h1, h2, hMd, hMd0]
  have hIdealNN : ∀ j ∈ P_new, 0 ≤ ideal j := fun j _ =>
    div_nonneg (div_nonneg (concreteRhoCell_nonneg k _) hnPos.le)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
  have hVRefSumNN : 0 ≤ ∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ :=
    Finset.sum_nonneg fun τ _ => (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M (conResMkParent r P_old P_new τ) k₀).1
  have hPNewCardLe : P_new.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
  have hεpLeHalf : ε_p ≤ 1 / 4 := by
    have hR1 : (1 : ℝ) ≤ 2 * (r.pathLen : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r.pathLen]
    nlinarith
  have hProdPFacB : (1 - 2 * (P_new.card : ℝ) * ε_p) * (∏ j ∈ P_new, ideal j) ≤ (∏ j ∈ P_new, pFac j) ∧
      (∏ j ∈ P_new, pFac j) ≤ (1 + 2 * (P_new.card : ℝ) * ε_p) * (∏ j ∈ P_new, ideal j) := by
    have hLo : (1 - ε_p) ^ P_new.card * (∏ j ∈ P_new, ideal j) ≤ ∏ j ∈ P_new, pFac j := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j hj => mul_nonneg (by linarith) (hIdealNN j hj)) fun j hj =>
        (hpFacApprox j (Finset.mem_filter.mp hj).2.1 (hNewEqK0 j hj)).1
    have hHi : (∏ j ∈ P_new, pFac j) ≤ (1 + ε_p) ^ P_new.card * (∏ j ∈ P_new, ideal j) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ => hpFac0 j) fun j hj =>
        (hpFacApprox j (Finset.mem_filter.mp hj).2.1 (hNewEqK0 j hj)).2
    have hP := hPowPert P_new.card ε_p hεp0 (by have hC : (P_new.card : ℝ) ≤ (r.pathLen : ℝ) := (by exact_mod_cast hPNewCardLe); nlinarith)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hP.1 (Finset.prod_nonneg hIdealNN)) hLo,
      le_trans hHi (mul_le_mul_of_nonneg_right hP.2 (Finset.prod_nonneg hIdealNN))⟩
  have hOpRatio : ∀ i ∈ r.freeOpenSlots,
      let fK := band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))
      let f0 := band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))
      (1 - ε_p) * fK ≤ f0 ∧ f0 ≤ (1 + 4 * ε_p) * fK ∧ 0 ≤ fK := fun i _ => by
    dsimp only
    set c := band3RegionResCell (r.template.region i)
    have hSig := (band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkN c (r.template.sig i)).2.2.2 hSigSmall.2
    have hSig0Pos : 0 < band1SigProbStep M_dir n k₀ c (r.template.sig i) :=
      lt_of_lt_of_le (pow_pos (band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkN c (r.template.sig i)).1 D)
        (band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkN c (r.template.sig i)).2.2.1
    have hSigLo : (1 - ε_p) * band1SigProbStep M_dir n k₀ c (r.template.sig i) ≤ band1SigProbStep M_dir n k c (r.template.sig i) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [hSigSmall.1]) hSig0Pos.le) hSig.1
    have hSigHi : band1SigProbStep M_dir n k c (r.template.sig i) ≤ (1 + ε_p) * band1SigProbStep M_dir n k₀ c (r.template.sig i) :=
      le_trans hSig.2 (mul_le_mul_of_nonneg_right (by linarith [hSigSmall.1]) hSig0Pos.le)
    have hQLo : (1 - ε_p) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := by
      have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ (k - k₀) (by omega) c
      rw [show k₀ + (k - k₀) = k by omega] at hW
      have hExp : 1 - ε_p ≤ Real.exp (-(((k - k₀ : ℕ) : ℝ) *
          ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))))) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      exact le_trans (mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le) hW
    have hQHi : concreteQSlCell hn M_dir RB2 k c ≤ concreteQSlCell hn M_dir RB2 k₀ c :=
      (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ (k - k₀) (by omega) c (by linarith) k hk0Lt.le (by omega)).2
    have hSigKNN : 0 ≤ band1SigProbStep M_dir n k c (r.template.sig i) := le_trans (mul_nonneg (by linarith) hSig0Pos.le) hSigLo
    refine ⟨?_, ?_, mul_nonneg hSigKNN (Real.exp_pos _).le⟩
    · have h1 : (1 - ε_p) * band1SigProbStep M_dir n k c (r.template.sig i) ≤ band1SigProbStep M_dir n k₀ c (r.template.sig i) := by nlinarith
      have hM := mul_le_mul h1 hQHi (Real.exp_pos _).le hSig0Pos.le
      linarith only [hM]
    · have h1 : (1 - ε_p) * (1 - ε_p) * (band1SigProbStep M_dir n k₀ c (r.template.sig i) * concreteQSlCell hn M_dir RB2 k₀ c) ≤
          band1SigProbStep M_dir n k c (r.template.sig i) * concreteQSlCell hn M_dir RB2 k c := by
        have hM := mul_le_mul hSigLo hQLo (mul_nonneg (by linarith) (Real.exp_pos _).le) hSigKNN
        linarith only [hM]
      have hInv : 1 ≤ (1 + 4 * ε_p) * ((1 - ε_p) * (1 - ε_p)) := by
        have hPoly : (1 + 4 * ε_p) * ((1 - ε_p) * (1 - ε_p)) - 1 = ε_p * (2 - 7 * ε_p + 4 * ε_p ^ 2) := by ring
        have hNN : 0 ≤ ε_p * (2 - 7 * ε_p + 4 * ε_p ^ 2) := mul_nonneg hεp0 (by nlinarith [sq_nonneg ε_p])
        linarith
      have hF0NN : 0 ≤ band1SigProbStep M_dir n k₀ c (r.template.sig i) * concreteQSlCell hn M_dir RB2 k₀ c :=
        mul_nonneg hSig0Pos.le (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 4 * ε_p by linarith)
      nlinarith
  have hOpCardLe : r.freeOpenSlots.card ≤ 2 * r.pathLen + 1 :=
    le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
  have hIdealVsVRef : |(∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      (12 * (2 * (r.pathLen : ℝ) + 1) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k := by
    rw [hExactIdeal]
    have hVRefNN : 0 ≤ conResVRef hn M_dir RB2 R_bdy hm D₀ r k :=
      (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1
    have hPreNN : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) hnPos.le)
    have hProdLo : (1 - ε_p) ^ r.freeOpenSlots.card *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        ∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by linarith) (hOpRatio i hi).2.2) fun i hi => (hOpRatio i hi).1
    have hProdHi : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
        (1 + 4 * ε_p) ^ r.freeOpenSlots.card *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i hi => le_trans (mul_nonneg (by linarith) (hOpRatio i hi).2.2) (hOpRatio i hi).1) fun i hi => (hOpRatio i hi).2.1
    have hP1 := (hPowPert r.freeOpenSlots.card ε_p hεp0 (by
      have hC : (r.freeOpenSlots.card : ℝ) ≤ 2 * (r.pathLen : ℝ) + 1 := by exact_mod_cast hOpCardLe
      nlinarith)).1
    have hP2 : (1 + 4 * ε_p) ^ r.freeOpenSlots.card ≤ 1 + 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p := by
      have hC : (r.freeOpenSlots.card : ℝ) ≤ 2 * (r.pathLen : ℝ) + 1 := by exact_mod_cast hOpCardLe
      set u : ℝ := 2 * (r.freeOpenSlots.card : ℝ) * ε_p
      have hu0 : 0 ≤ u := by positivity
      have huHalf : u ≤ 1 / 2 := by dsimp only [u]; nlinarith
      have hExp : (1 + 4 * ε_p) ^ r.freeOpenSlots.card ≤ (Real.exp u) ^ 2 := by
        calc (1 + 4 * ε_p) ^ r.freeOpenSlots.card
            ≤ (Real.exp (4 * ε_p)) ^ r.freeOpenSlots.card :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * ε_p)]) _
          _ = Real.exp ((r.freeOpenSlots.card : ℝ) * (4 * ε_p)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp ((2 : ℕ) * u) := by congr 1; dsimp only [u]; push_cast; ring
          _ = (Real.exp u) ^ 2 := by rw [Real.exp_nat_mul]
      have hHalfPos : 0 < 1 - u := by linarith
      have hExpHalf : Real.exp u ≤ 1 / (1 - u) := by
        rw [le_div_iff₀ hHalfPos]
        have h1 := Real.add_one_le_exp (-u)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith
      have hSqLe : (Real.exp u) ^ 2 ≤ (1 / (1 - u)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos u).le hExpHalf 2
      have hFracLe : (1 / (1 - u)) ^ 2 ≤ 1 + 6 * u := by
        rw [div_pow, one_pow, div_le_iff₀ (sq_pos_of_pos hHalfPos)]
        have hPoly : (1 + 6 * u) * (1 - u) ^ 2 - 1 = u * (1 - 2 * u) * (4 - 3 * u) := by ring
        have hNN : 0 ≤ u * (1 - 2 * u) * (4 - 3 * u) := mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
        linarith
      have h6uLe : 6 * u ≤ 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p := by dsimp only [u]; nlinarith
      linarith
    have hV1 := mul_le_mul_of_nonneg_left hProdLo hPreNN
    have hV2 := mul_le_mul_of_nonneg_left hProdHi hPreNN
    have hC : (r.freeOpenSlots.card : ℝ) ≤ 2 * (r.pathLen : ℝ) + 1 := by exact_mod_cast hOpCardLe
    have hVRefEq : conResVRef hn M_dir RB2 R_bdy hm D₀ r k =
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
      unfold conResVRef; ring
    have hV1' : (1 - 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) := by
      have hP1' : 1 - 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p ≤ (1 - ε_p) ^ r.freeOpenSlots.card := by nlinarith
      have hM := mul_le_mul_of_nonneg_right hP1' hVRefNN
      rw [hVRefEq] at hM ⊢
      have hV1a : (1 - ε_p) ^ r.freeOpenSlots.card * (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) ≤
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) := by
        have hR : (1 - ε_p) ^ r.freeOpenSlots.card * (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) =
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
          ((1 - ε_p) ^ r.freeOpenSlots.card *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by ring
        rw [hR]; exact hV1
      exact le_trans hM hV1a
    have hV2' : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
        (1 + 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k := by
      have hM := mul_le_mul_of_nonneg_right hP2 hVRefNN
      rw [hVRefEq] at hM ⊢
      have hV2a : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k₀ (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
          (1 + 4 * ε_p) ^ r.freeOpenSlots.card * (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
        have hR : (1 + 4 * ε_p) ^ r.freeOpenSlots.card * (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) =
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
          ((1 + 4 * ε_p) ^ r.freeOpenSlots.card *
            (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by ring
        rw [hR]; exact hV2
      exact le_trans hV2a hM
    rw [abs_le]; constructor <;> linarith only [hV1', hV2']
  have hMain1 : |(∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      ((32 * (r.pathLen : ℝ) + 12) * ε_p) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    have hVRefLe := (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).2
    have hVRefNN := (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1
    have hIdLe : (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j) ≤
        4 * conResVRef hn M_dir RB2 R_bdy hm D₀ r k := by
      have h1 := (abs_le.mp hIdealVsVRef).2
      have hC : 12 * (2 * (r.pathLen : ℝ) + 1) * ε_p ≤ 3 := by nlinarith only [hεp0, hεpSmall]
      have hM := mul_le_mul_of_nonneg_right hC hVRefNN
      linarith only [h1, hM]
    have hDiff1 : |(∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) -
          (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j)| ≤
        (8 * (r.pathLen : ℝ) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k := by
      have h1 := mul_le_mul_of_nonneg_left hProdPFacB.1 hVRefSumNN
      have h2 := mul_le_mul_of_nonneg_left hProdPFacB.2 hVRefSumNN
      have hPNC : (P_new.card : ℝ) ≤ (r.pathLen : ℝ) := by exact_mod_cast hPNewCardLe
      rw [abs_le]
      constructor
      · have hSI0 : 0 ≤ (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j) :=
          mul_nonneg hVRefSumNN (Finset.prod_nonneg hIdealNN)
        have h1' : (1 - 2 * (P_new.card : ℝ) * ε_p) * ((∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j)) ≤
            (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) := by linarith only [h1]
        have hSt := mul_le_mul_of_nonneg_right (show 1 - 2 * (r.pathLen : ℝ) * ε_p ≤ 1 - 2 * (P_new.card : ℝ) * ε_p by nlinarith) hSI0
        have hId := mul_le_mul_of_nonneg_left hIdLe (show 0 ≤ 2 * (r.pathLen : ℝ) * ε_p by positivity)
        linarith only [h1', hSt, hId]
      · have hSI0 : 0 ≤ (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j) :=
          mul_nonneg hVRefSumNN (Finset.prod_nonneg hIdealNN)
        have h2' : (∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) ≤
            (1 + 2 * (P_new.card : ℝ) * ε_p) * ((∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j)) := by linarith only [h2]
        have hSt := mul_le_mul_of_nonneg_right (show 1 + 2 * (P_new.card : ℝ) * ε_p ≤ 1 + 2 * (r.pathLen : ℝ) * ε_p by nlinarith) hSI0
        have hId := mul_le_mul_of_nonneg_left hIdLe (show 0 ≤ 2 * (r.pathLen : ℝ) * ε_p by positivity)
        linarith only [h2', hSt, hId]
    have hTri := abs_sub_le
      ((∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j))
      ((∑ τ : SigAssign, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, ideal j))
      (conResVRef hn M_dir RB2 R_bdy hm D₀ r k)
    have hSumR : (8 * (r.pathLen : ℝ) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k +
        (12 * (2 * (r.pathLen : ℝ) + 1) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k =
        ((32 * (r.pathLen : ℝ) + 12) * ε_p) * conResVRef hn M_dir RB2 R_bdy hm D₀ r k := by ring
    exact le_trans hTri (le_trans (by linarith) (mul_le_mul_of_nonneg_left hVRefLe (by positivity)))
  -- Part 2: parent error sum `≤ C_par * conResFV n k₀ * conResVScaleFull r k`!
  have hEClockLeFV : egloEClock p n k₀ ≤ conResFV n k₀ := by
    have hECLe1 : egloEClock p n k₀ ≤ 1 :=
      (egloEClock_bounds p (k := k₀) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact le_trans hk0Lt.le hkN)).2.2
    unfold conResFV
    conv_lhs => rw [← Real.rpow_one (egloEClock p n k₀)]
    exact Real.rpow_le_rpow_of_exponent_ge (egloEClock_pos _ _ _) hECLe1 (by norm_num)
  have hCg0 : 0 ≤ C_g := by linarith
  have hParErr : (∑ τ : SigAssign,
        (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
         C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀)) * (∏ j ∈ P_new, pFac j) ≤
      C_par * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    have hVS0 : ∀ τ : SigAssign, 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ := fun τ => by
      have hFl0 : 0 ≤ conResGeoFloor (conResMkParent r P_old P_new τ) := by
        rw [conResMkParent_geoFloor]; cases r <;> unfold conResGeoFloor <;> positivity
      unfold conResVScale
      exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ)).card])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hFV0 : 0 ≤ conResFV n k₀ := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
    have hCardSig : (Fintype.card SigAssign : ℝ) ≤ (2 : ℝ) ^ (D * p.Mstk) := by
      have hEq : Fintype.card SigAssign = 2 ^ (D * P_new.card) := by
        dsimp only [SigAssign]; rw [Fintype.card_fun, Fintype.card_coe P_new]; unfold Band1StateSig
        rw [Fintype.card_fun, Fintype.card_bool, ← pow_mul]
      rw [hEq]; exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D (le_trans hPNewCardLe hPathLe))
    -- Lower bounds on `P_old` densities and `freeOpenSlots` state-1 occupancies at `k`:
    set c_m := min (1 : ℝ) (min c_min_rho c_min_b1)
    have hcmPos : 0 < c_m := by
      dsimp only [c_m, c_min_rho, c_min_b1]; have := certBeta1LoConst_pos; unfold certMassDen; positivity
    have hcmLe1 : c_m ≤ 1 := min_le_left _ _
    have hOldRhoGe : c_m ^ P_old.card ≤ ∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hcmPos.le) fun j hj => ?_
      have hjPl : midSlot j ∈ r.template.placedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj).2.1⟩
      have hF := concreteRhoCell_frozen_of_lt_entryTick hnDen (hLivePl (midSlot j) hjPl).1 (hLivePl iStar hiStar).1
        (hLivePl (midSlot j) hjPl).2 (hSup.symm ▸ (Finset.mem_filter.mp hj).2.2)
      have hGe := hF.2 k (hSup ▸ hk0Lt.le) hkN
      have h1 : c_m ≤ c_min_rho := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [c_min_rho] at h1; linarith
    have hS1Ge : c_m ^ r.freeState1Count ≤
        ∏ i ∈ r.freeOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d := by
      unfold ConResIdx.freeState1Count
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hcmPos.le _) fun i _ => ?_
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hcmPos.le) fun d _ => ?_
      have h1 : c_m ≤ c_min_b1 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact le_trans h1 ((band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkN _ (fun _ => false)).2.1 d).2.2.1
    have hCardOldS1 : P_old.card + r.freeState1Count ≤ q.Mfac := by
      have hSubPl : P_old.image (midSlot (m := r.pathLen)) ⊆ r.template.placedSlots := fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj).2.1⟩
      have hOldLePl : P_old.card ≤ r.template.placedSlots.card := by
        rw [← Finset.card_image_of_injective P_old hMidInj]; exact Finset.card_le_card hSubPl
      exact le_trans (Nat.add_le_add_right hOldLePl _) (conRes_fac_le_Mfac q hQD hMLe r)
    have hOldS1Prod : c_m ^ q.Mfac ≤
        (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ i ∈ r.freeOpenSlots,
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) :=
      le_trans (pow_le_pow_of_le_one hcmPos.le hcmLe1 hCardOldS1) (by
        rw [pow_add]
        exact mul_le_mul hOldRhoGe hS1Ge (pow_nonneg hcmPos.le _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg k _))
    have hFreeOpCardLe : r.freeOpenSlots.card ≤ 2 * p.Mstk := by
      dsimp only [p] at *
      cases r with
      | tier0 v z T =>
        have hSub : ConResIdx.freeOpenSlots (ConResIdx.tier0 v z T) ⊆ Finset.univ.erase (0 : Fin (2 * M + 1)) := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_filter.mp hi).2 (by rw [h0]; simp [ConResIdx.isPinnedSlot]), Finset.mem_univ i⟩
        have hC := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hC; omega
      | tier1 L₁ z T =>
        have hSub : ConResIdx.freeOpenSlots (ConResIdx.tier1 L₁ z T) ⊆ Finset.univ.erase ⟨2 * (M - 1), by dsimp [ConResIdx.pathLen]; omega⟩ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_filter.mp hi).2 (by rw [h0]; simp [ConResIdx.isPinnedSlot, ConResIdx.pathLen]), Finset.mem_univ i⟩
        have hC := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hC
        dsimp only [ConResIdx.pathLen] at hC; omega
      | tier2 L₁ L₂ T =>
        have hMstk6 : 6 ≤ certScheduleBaseActual.Mstk := by change 6 ≤ 3 * certScheduleBaseActual.Maux + 6; omega
        have hC := Finset.card_le_univ (ConResIdx.freeOpenSlots (ConResIdx.tier2 L₁ L₂ T))
        rw [Fintype.card_fin] at hC; dsimp only [ConResIdx.pathLen] at hC; omega
    have hQOpLe : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
        (2 : ℝ) ^ (2 * p.Mstk) *
        ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
      have h1 : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
          (2 : ℝ) ^ r.freeOpenSlots.card *
          ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          have hW := (concreteQSlCell_window_ratio hn3 M_dir RB2 k₀ (k - k₀) (by omega)
            (band3RegionResCell (r.template.region i)) (by linarith) k hk0Lt.le (by omega)).1
          have hW' := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 2)
          rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW'; exact hW'
      exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hFreeOpCardLe)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    have hCancelIdeal : (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
          (∏ j ∈ P_new, ideal j) ≤
        (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
          (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
      have h1 : (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
            (∏ j ∈ P_new, ideal j) ≤
          (1 / ((0.225 * certEpsDir) ^ (D * P_new.card))) *
            (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
        rw [← Finset.prod_mul_distrib, show (1 : ℝ) / ((0.225 * certEpsDir) ^ (D * P_new.card)) =
          ∏ _j ∈ P_new, (1 : ℝ) / ((0.225 * certEpsDir) ^ D) by
            rw [Finset.prod_const, one_div_pow, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j hj => mul_nonneg (Real.exp_pos _).le (hIdealNN j hj)) fun j _ => ?_
        dsimp only [ideal]
        have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := Real.exp_pos _
        have hBtGe : (0.225 * certEpsDir) ^ D ≤
            ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) := by
          rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
          exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ =>
            (band1SigProbStep_window_ratio hn hM hDiv80k hMSize hnSize hnDen hk0GeDiv hk0Lt.le hkN _ (fun _ => false)).2.1 d |>.2.2.2.1
        have hBtPos : 0 < ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d) :=
          lt_of_lt_of_le (by unfold certEpsDir; positivity) hBtGe
        rw [show concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) *
            ((concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d)) *
                concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) =
            (1 / (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d.1 ((band3RegionResCell (r.template.region (midSlot j))).band1Band d))) *
              (concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) by field_simp [hQPos.ne', hBtPos.ne']]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by unfold certEpsDir; positivity) hBtGe)
          (div_nonneg (concreteRhoCell_nonneg k _) hnPos.le)
      have hBtPow : (1 : ℝ) / ((0.225 * certEpsDir) ^ (D * P_new.card)) ≤ 1 / ((0.225 * certEpsDir) ^ (D * p.Mstk)) :=
        one_div_le_one_div_of_le (by unfold certEpsDir; positivity)
          (pow_le_pow_of_le_one (by unfold certEpsDir; positivity) (by unfold certEpsDir; norm_num)
            (Nat.mul_le_mul_left D (le_trans hPNewCardLe hPathLe)))
      exact le_trans h1 (mul_le_mul_of_nonneg_right hBtPow (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) hnPos.le))
    have hPFacLe2 : (∏ j ∈ P_new, pFac j) ≤ 2 * (∏ j ∈ P_new, ideal j) := by
      have hC : (P_new.card : ℝ) ≤ (r.pathLen : ℝ) := by exact_mod_cast hPNewCardLe
      have hB2 : 1 + 2 * (P_new.card : ℝ) * ε_p ≤ 2 := by nlinarith only [hC, hεp0, hεpSmall]
      exact le_trans hProdPFacB.2 (mul_le_mul_of_nonneg_right hB2 (Finset.prod_nonneg hIdealNN))
    have hPlSplit : (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) =
        (∏ j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
        (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
      rw [hPlEqU, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_image (fun a _ b _ h => hMidInj h),
          Finset.prod_union hDisjPN, Finset.prod_union hDisjPN]
      have hNewComb : (∏ _j ∈ P_new, (1 : ℝ) / (n : ℝ)) *
            (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) =
          ∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
      calc _ = (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
            (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
            ((∏ _j ∈ P_new, (1 : ℝ) / (n : ℝ)) *
              (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))))) := by ring
        _ = _ := by rw [hNewComb]
    have hFlNN : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
      have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
      linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]
    have hVScaleCmp : ∀ τ : SigAssign,
        conResVScale hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ * (∏ j ∈ P_new, ideal j) ≤
        ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / c_m ^ q.Mfac)) *
          conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := fun τ => by
      rw [hPerTauVScale τ]
      calc _ = (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
            ((∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) * (∏ j ∈ P_new, ideal j)) := by ring
        _ ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
            ((2 : ℝ) ^ (2 * p.Mstk) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
            ((1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
              ∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) := by
            have hM := mul_le_mul hQOpLe hCancelIdeal
              (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.prod_nonneg hIdealNN))
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            have hPre0 : 0 ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) := mul_nonneg hFlNN (Finset.prod_nonneg fun _ _ => by positivity)
            have hM2 := mul_le_mul_of_nonneg_left hM hPre0; linarith only [hM2]
        _ = ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / c_m ^ q.Mfac)) *
            ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
              (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
              (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
              (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
              c_m ^ q.Mfac) := by
            have hCmC : (1 / c_m ^ q.Mfac) * c_m ^ q.Mfac = 1 := one_div_mul_cancel (pow_pos hcmPos q.Mfac).ne'
            calc _ = ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk)))) *
                  ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                    (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
                    (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
                    (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) * 1 := by ring
              _ = ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk)))) *
                  ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                    (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
                    (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
                    (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) *
                  ((1 / c_m ^ q.Mfac) * c_m ^ q.Mfac) := by rw [hCmC]
              _ = _ := by ring
        _ ≤ ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / c_m ^ q.Mfac)) *
            ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
              (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
              (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
              (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
              ((∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
               (∏ i ∈ r.freeOpenSlots,
                 ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                   concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d))) := by
            have hBase0 : 0 ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
                (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
              mul_nonneg (mul_nonneg (mul_nonneg hFlNN (Finset.prod_nonneg fun _ _ => by positivity))
                (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) hnPos.le))
                (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOldS1Prod hBase0) (by unfold certEpsDir; positivity)
        _ = ((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / c_m ^ q.Mfac)) *
            conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
            congr 1; unfold conResVScaleFull conResVScale
            have hL : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
                (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
                ((∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
                 (∏ i ∈ r.freeOpenSlots,
                   ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                     concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) =
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                ((∏ _j ∈ P_old, (1 : ℝ) / (n : ℝ)) *
                 (∏ j ∈ P_old, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j)))) *
                 (∏ j ∈ P_new, concreteRhoCell n k (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
                (∏ i ∈ r.freeOpenSlots,
                  ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                    concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := by ring
            rw [hL, ← hPlSplit]; ring
    have hEachPar : ∀ τ : SigAssign,
        (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
          C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) ≤
        (((330000 : ℝ) ^ q.Mfac + C_g) * (2 ^ (2 * p.Mstk + 1)) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
          (1 / c_m ^ q.Mfac)) * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := fun τ => by
      set rPar := conResMkParent r P_old P_new τ
      have hParFacLe : rPar.template.placedSlots.card + rPar.freeState1Count ≤ q.Mfac :=
        conRes_fac_le_Mfac q hQD hMLe rPar
      have hFullLe : conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ ≤
          (330000 : ℝ) ^ q.Mfac * conResVScale hn M_dir RB2 R_bdy hm D₀ rPar k₀ :=
        le_trans ((vScaleFull_le_const_mul_baseScale hn3 M_dir RB2 R_bdy hm D₀ p.Mstk M hM hDiv80k hMSize hnSize (le_trans hk0Lt.le hkN)).2 rPar)
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_trans (Nat.le_add_right _ _) hParFacLe)) (hVS0 τ))
      have hGVLe : conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀ ≤
          conResFV n k₀ * conResVScale hn M_dir RB2 R_bdy hm D₀ rPar k₀ :=
        le_trans (conResGVVScaleFull_le_eClock_baseScale q hn3 M_dir RB2 R_bdy hm D₀ M hM hDiv80k hMSize hnSize (le_trans hk0Lt.le hkN) rPar hParFacLe hLBig)
          (mul_le_mul_of_nonneg_right hEClockLeFV (hVS0 τ))
      have hCombLe : conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ rPar k₀ +
            C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ rPar k₀ ≤
          ((330000 : ℝ) ^ q.Mfac + C_g) * (conResFV n k₀ * conResVScale hn M_dir RB2 R_bdy hm D₀ rPar k₀) := by
        have h1 := mul_le_mul_of_nonneg_left hFullLe hFV0
        have h2 := mul_le_mul_of_nonneg_left hGVLe (show (0 : ℝ) ≤ C_g by linarith)
        linarith only [h1, h2]
      calc _ ≤ (((330000 : ℝ) ^ q.Mfac + C_g) * (conResFV n k₀ * conResVScale hn M_dir RB2 R_bdy hm D₀ rPar k₀)) *
            (2 * ∏ j ∈ P_new, ideal j) :=
          mul_le_mul hCombLe hPFacLe2 (Finset.prod_nonneg fun j _ => hpFac0 j) (mul_nonneg (by positivity) (mul_nonneg hFV0 (hVS0 τ)))
        _ = 2 * ((330000 : ℝ) ^ q.Mfac + C_g) * conResFV n k₀ *
            (conResVScale hn M_dir RB2 R_bdy hm D₀ rPar k₀ * ∏ j ∈ P_new, ideal j) := by ring
        _ ≤ 2 * ((330000 : ℝ) ^ q.Mfac + C_g) * conResFV n k₀ *
            (((2 : ℝ) ^ (2 * p.Mstk) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / c_m ^ q.Mfac)) *
              conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k) :=
          mul_le_mul_of_nonneg_left (hVScaleCmp τ) (by positivity)
        _ = (((330000 : ℝ) ^ q.Mfac + C_g) * (2 ^ (2 * p.Mstk + 1)) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
            (1 / c_m ^ q.Mfac)) * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
          rw [pow_succ]; ring
    rw [Finset.sum_mul]
    calc (∑ τ : SigAssign,
            (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
              C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j))
        ≤ ∑ _τ : SigAssign,
            (((330000 : ℝ) ^ q.Mfac + C_g) * (2 ^ (2 * p.Mstk + 1)) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
              (1 / c_m ^ q.Mfac)) * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
          Finset.sum_le_sum fun τ _ => hEachPar τ
      _ = (Fintype.card SigAssign : ℝ) *
            ((((330000 : ℝ) ^ q.Mfac + C_g) * (2 ^ (2 * p.Mstk + 1)) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
              (1 / c_m ^ q.Mfac)) * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * p.Mstk) *
            ((((330000 : ℝ) ^ q.Mfac + C_g) * (2 ^ (2 * p.Mstk + 1)) * (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) *
              (1 / c_m ^ q.Mfac)) * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k) :=
          mul_le_mul_of_nonneg_right hCardSig
            (mul_nonneg (mul_nonneg (by unfold certEpsDir; positivity) hFV0)
              (le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1 (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).2))
      _ = C_par * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by dsimp only [C_par, c_m]; ring
  exact ⟨hMain1, hParErr⟩

/-- **ONE-SIDED UPPER PARENT MEAN MATCH (`con_parent_mean_match_upper`, for `E_con^+` at ALL `M ≤ p.Mstk`)**:
    Uses ONLY the one-sided UPPER bound on every parent `conResMkParent r P_old P_new τ` at `k₀`! -/
theorem con_parent_mean_match_upper
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n) (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hLivePl : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      (∀ j₁ : Fin 10000, (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150))
    (k : ℕ) (hk0Pos : 0 < conResK0 r) (hk0Lt : conResK0 r < k)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hQSlSmall : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 4)
    {ε_p : ℝ} (hεp0 : 0 ≤ ε_p) (hεpSmall : (2 * (r.pathLen : ℝ) + 1) * ε_p ≤ 1 / 4)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (pFac : Fin r.pathLen → ℝ) (hpFac0 : ∀ j, 0 ≤ pFac j)
    (hpFacApprox : ∀ j : Fin r.pathLen,
      r.template.midPlaced j = true →
      paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j))) = conResK0 r →
      let c := band3RegionResCell (r.template.region (midSlot j))
      let ideal := (concreteRhoCell n k c / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n (conResK0 r) d.1 (c.band1Band d)) *
          concreteQSlCell (by omega : 0 < n) M_dir RB2 (conResK0 r) c)
      (1 - ε_p) * ideal ≤ pFac j ∧ pFac j ≤ (1 + ε_p) * ideal)
    (hSigSmall : let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_min : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
      let C_lip : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min
      2 * (D : ℝ) * C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ ε_p ∧
      C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (2 * ((D : ℝ) + 1)))
    (hQSlEps : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_p)
    (hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac))
    {C_g : ℝ} (hCg : 2 ≤ C_g)
    (hParUp :
      let p := certScheduleBaseActual
      let k₀ := conResK0 r
      let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
        r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
      let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
      ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        let rPar := conResMkParent r P_old P_new τ
        conResRawCount (by omega) p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ ≤
          conResVRef (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀ +
          conResFV n k₀ * conResVScaleFull (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀ +
          C_g * conResGVVScaleFull q (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let k₀ := conResK0 r
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
      r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    let Base := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
      (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i)
    let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
    let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
    let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
      (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
    (Base.card : ℝ) * (∏ j ∈ P_new, pFac j) - conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤
      ((32 * (r.pathLen : ℝ) + 12) * ε_p + C_par * conResFV n k₀) *
        conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
  intro hn p D k₀ P_old P_new Base c_min_rho c_min_b1 C_par
  have hCore := con_parent_mean_match_core (R_bdy := R_bdy) hn3 hM hDiv80k hMSize hnSize hnDen hm hMLe q hQD r hLivePl k hk0Pos hk0Lt hkN
    hQSlSmall hεp0 hεpSmall pFac hpFac0 hpFacApprox hSigSmall hQSlEps hLBig hCg
  have hBaseEq : (Base.card : ℝ) = ∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) st₀ :=
    sum_conResRawCount_mkParent_eq (RB2 := RB2) (R_bdy := R_bdy) hn hm r P_old
      (fun j hj => (Finset.mem_filter.mp hj).2.1) st₀
  have hProd0 : 0 ≤ ∏ j ∈ P_new, pFac j := Finset.prod_nonneg fun j _ => hpFac0 j
  have hSumLe : (Base.card : ℝ) ≤
      (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) +
      (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
         C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀)) := by
    rw [hBaseEq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun τ _ => by linarith [hParUp τ]
  have hMulLe := mul_le_mul_of_nonneg_right hSumLe hProd0
  rw [add_mul] at hMulLe
  have hMain : (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k ≤
      ((32 * (r.pathLen : ℝ) + 12) * ε_p) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := (abs_le.mp hCore.1).2
  have hPar : (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        (conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀ +
         C_g * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀)) * (∏ j ∈ P_new, pFac j) ≤
      C_par * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := hCore.2
  rw [add_mul]
  linarith only [hMulLe, hMain, hPar]

/-- **TWO-SIDED PARENT MEAN MATCH (`con_parent_mean_match`, for `E_con` at `M = p.Mstk`)**! -/
theorem con_parent_mean_match
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDen : 2 * certMassDen ≤ n) (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hLivePl : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      (∀ j₁ : Fin 10000, (band3RegionResCell (r.template.region i)).phase1Slice = some j₁ →
        (band3RegionResCell (r.template.region i)).coarseCell.2.1 < 150))
    (k : ℕ) (hk0Pos : 0 < conResK0 r) (hk0Lt : conResK0 r < k)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    (hQSlSmall : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 4)
    {ε_p : ℝ} (hεp0 : 0 ≤ ε_p) (hεpSmall : (2 * (r.pathLen : ℝ) + 1) * ε_p ≤ 1 / 4)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (pFac : Fin r.pathLen → ℝ) (hpFac0 : ∀ j, 0 ≤ pFac j)
    (hpFacApprox : ∀ j : Fin r.pathLen,
      r.template.midPlaced j = true →
      paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j))) = conResK0 r →
      let c := band3RegionResCell (r.template.region (midSlot j))
      let ideal := (concreteRhoCell n k c / (n : ℝ)) /
        ((∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n (conResK0 r) d.1 (c.band1Band d)) *
          concreteQSlCell (by omega : 0 < n) M_dir RB2 (conResK0 r) c)
      (1 - ε_p) * ideal ≤ pFac j ∧ pFac j ≤ (1 + ε_p) * ideal)
    (hSigSmall : let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_min : ℝ := min (0.225 * certEpsDir / (1 + 10 / (0.45 * certEpsDir))) (certBeta1LoConst / (2 * (certMassDen : ℝ)))
      let C_lip : ℝ := (5 / certEpsDir) * certMaxStageRate / c_min
      2 * (D : ℝ) * C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ ε_p ∧
      C_lip * (((k - conResK0 r : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (2 * ((D : ℝ) + 1)))
    (hQSlEps : ((k - conResK0 r : ℕ) : ℝ) *
      ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ ε_p)
    (hLBig : Real.exp (2 * q.K2) * ((330001 : ℝ) * Real.exp q.K1) ^ q.Mfac ≤ (egloL n) ^ (3 * q.Mfac))
    {C_g : ℝ} (hCg : 2 ≤ C_g)
    (hParTrack :
      let p := certScheduleBaseActual
      let k₀ := conResK0 r
      let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
        r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
      let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
      ∀ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
        let rPar := conResMkParent r P_old P_new τ
        |conResRawCount (by omega) p.R0 M_dir RB2 R_bdy hm D₀ rPar st₀ -
          conResVRef (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀| ≤
          conResFV n k₀ * conResVScaleFull (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀ +
          C_g * conResGVVScaleFull q (by omega) M_dir RB2 R_bdy hm D₀ rPar k₀) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let k₀ := conResK0 r
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun j =>
      r.template.midPlaced j = true ∧ paperRefinedCellEntryTick n p.R0 (band3RegionResCell (r.template.region (midSlot j))) < k₀
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true ∧ j ∉ P_old
    let Base := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i)) ∧
      (∀ i ∈ r.freeOpenSlots, siteStateSig st₀ (f i) = r.template.sig i)
    let c_min_rho : ℝ := 1 / (20000 * (certMassDen : ℝ))
    let c_min_b1 : ℝ := certBeta1LoConst / (2 * (certMassDen : ℝ))
    let C_par : ℝ := ((330000 : ℝ) ^ q.Mfac + C_g) * ((2 : ℝ) ^ (D * p.Mstk)) * (2 ^ (2 * p.Mstk + 1)) *
      (1 / ((0.225 * certEpsDir) ^ (D * p.Mstk))) * (1 / (min 1 (min c_min_rho c_min_b1)) ^ q.Mfac)
    |(Base.card : ℝ) * (∏ j ∈ P_new, pFac j) - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      ((32 * (r.pathLen : ℝ) + 12) * ε_p + C_par * conResFV n k₀) *
        conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
  intro hn p D k₀ P_old P_new Base c_min_rho c_min_b1 C_par
  have hCore := con_parent_mean_match_core (R_bdy := R_bdy) hn3 hM hDiv80k hMSize hnSize hnDen hm hMLe q hQD r hLivePl k hk0Pos hk0Lt hkN
    hQSlSmall hεp0 hεpSmall pFac hpFac0 hpFacApprox hSigSmall hQSlEps hLBig hCg
  have hBaseEq : (Base.card : ℝ) = ∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) st₀ :=
    sum_conResRawCount_mkParent_eq (RB2 := RB2) (R_bdy := R_bdy) hn hm r P_old
      (fun j hj => (Finset.mem_filter.mp hj).2.1) st₀
  have hProd0 : 0 ≤ ∏ j ∈ P_new, pFac j := Finset.prod_nonneg fun j _ => hpFac0 j
  have hDiff2 : |(Base.card : ℝ) * (∏ j ∈ P_new, pFac j) -
        (∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
          conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j)| ≤
      C_par * conResFV n k₀ * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    rw [hBaseEq, ← sub_mul, abs_mul, abs_of_nonneg hProd0, ← Finset.sum_sub_distrib]
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ _ => hParTrack τ)) hProd0) hCore.2
  have hTri := abs_sub_le ((Base.card : ℝ) * (∏ j ∈ P_new, pFac j))
    ((∑ τ : {j : Fin r.pathLen // j ∈ P_new} → Band1StateSig p.R0,
      conResVRef hn M_dir RB2 R_bdy hm D₀ (conResMkParent r P_old P_new τ) k₀) * (∏ j ∈ P_new, pFac j))
    (conResVRef hn M_dir RB2 R_bdy hm D₀ r k)
  linarith [hCore.1]

/-! ### 3b. `ConResIdx` Polymorphic `k₀ = 0` Mean Matching & `partialExpect` Bounds (`M_aux ≤ M ≤ M_stk`) -/

/-- At `k = 0`, `initFullState` satisfies `ConTierBoundAt ... M hm 1 0 (initFullState n _)` deterministically! -/
lemma conTierBoundAt_initFullState {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro) :
    ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm 1 0
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) := by
  intro r _ _
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r 0 := by
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  by_cases hPl : r.template.placedSlots.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hPl
    have hZ : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) = 0 := by
      unfold conResRawCount band3PathCountRes
      change ∑ f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0
      refine Finset.sum_eq_zero fun f _ => if_neg fun hV => ?_
      have hiPl := (Finset.mem_filter.mp hi₀).2
      have hNotPin : ¬ r.isPinnedSlot i₀ := by
        cases r with
        | tier0 _ _ T =>
          rintro (h0 | hL)
          · exact T.placedSlots_val_ne_zero hi₀ h0
          · exact T.placedSlots_val_ne_last hi₀ hL
        | tier1 _ _ T =>
          intro hL; exact T.placedSlots_val_ne_last hi₀ hL
        | tier2 _ _ _ => exact False.elim
      have hInPl : f i₀ ∈ (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)).placed := by
        cases r with
        | tier0 _ _ _ => exact hV.1 i₀ hNotPin hiPl
        | tier1 _ _ _ => exact hV.1 i₀ hNotPin hiPl
        | tier2 _ _ _ => exact hV.1 i₀ hNotPin hiPl
      simp [initFullState] at hInPl
    rw [hZ]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hPl
    have hRawLe : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) ≤
        ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) := by
      unfold conResRawCount band3PathCountRes
      change ∑ f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r, _ ≤ _
      calc _ ≤ ∑ _f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hVSEq : conResVScale hn M_dir RB2 R_bdy hm D₀ r 0 =
        ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
      unfold conResVScale
      rw [hPl, Finset.prod_empty, mul_one]
      have hQ1 : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 0 (band3RegionResCell (r.template.region i))) = 1 :=
        Finset.prod_eq_one fun i _ => concreteQSlCell_zero_eq_one hn M_dir RB2 _
      rw [hQ1, mul_one]
    rw [hVSEq, one_mul]; linarith

/-- Distinct Band-1 `(slot, dir)` pairs on `r : ConResIdx` (with `i₁` non-pinned) produce DISTINCT Band-1 lines! -/
lemma conGeo_band1Line_ne_of_pair_ne {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    {f : Fin (2 * r.pathLen + 1) → Fin n × Fin n}
    (hfG : f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r)
    {i₁ i₂ : Fin (2 * r.pathLen + 1)} {d₁ d₂ : PaperBand1DirIdx certScheduleBaseActual.R0}
    (hNP1 : ¬ r.isPinnedSlot i₁)
    (hne : (i₁, d₁) ≠ (i₂, d₂)) :
    band1LineOfPtDir d₁ (f i₁) ≠ band1LineOfPtDir d₂ (f i₂) := by
  intro hEq
  by_cases hi : i₁ = i₂
  · subst hi
    have hdNe : d₁ ≠ d₂ := fun hd => hne (by rw [hd])
    have hdEq : d₁ = d₂ := by
      have := congrArg PaperBand1LineIdx.dirIdx hEq
      simpa [band1LineOfPtDir_dirIdx] using this
    exact hdNe hdEq
  · have hMem : f i₂ ∈ latticeLinePts (band1LineOfPtDir d₁ (f i₁)).dir (band1LineOfPtDir d₁ (f i₁)).toLatticeIntercept := by
      rw [hEq]; exact mem_latticeLinePts_band1LineOfPtDir d₂ (f i₂)
    exact conGeo_band1Line_ne_of_ne hn hm r hfG (Ne.symm hi) (fun ⟨_, h1⟩ => hNP1 h1) d₁ hMem

/-- Helper: replace Band-1 signatures on `r.freeOpenSlots` uniformly across all 3 tiers (`tier0`/`tier1`/`tier2`). -/
noncomputable def conResWithSig {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (σ : {i : Fin (2 * r.pathLen + 1) // i ∈ r.freeOpenSlots} → Band1StateSig certScheduleBaseActual.R0) :
    ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M :=
  match r with
  | .tier0 v z T => .tier0 v z
      { midPlaced := T.midPlaced, region := T.region,
        sig := fun i => if h : i ∈ (ConResIdx.tier0 v z T).freeOpenSlots then σ ⟨i, h⟩ else T.sig i }
  | .tier1 L₁ z T => .tier1 L₁ z
      { midPlaced := T.midPlaced, region := T.region,
        sig := fun i => if h : i ∈ (ConResIdx.tier1 L₁ z T).freeOpenSlots then σ ⟨i, h⟩ else T.sig i }
  | .tier2 L₁ L₂ T => .tier2 L₁ L₂
      { midPlaced := T.midPlaced, region := T.region,
        sig := fun i => if h : i ∈ (ConResIdx.tier2 L₁ L₂ T).freeOpenSlots then σ ⟨i, h⟩ else T.sig i }

set_option maxHeartbeats 1600000 in
/-- **`k₀ = 0` LATE-WINDOW MEAN MATCHING FOR `ConResIdx` (`con_k0_zero_mean_match`, ALL `M ≤ p.Mstk`)**:
    Matches `E_val` against `conResVRef r k` when `k₀ = 0` (`st₀ = initFullState`)! -/
theorem con_k0_zero_mean_match
    {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBase : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : hBase ⊆ conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r)
    {ε_m : ℝ} (hε0 : 0 ≤ ε_m) (hεSmall : (q.Mfac : ℝ) * ε_m ≤ 1 / 4)
    {δ_b0 : ℝ} (hδ0 : 0 ≤ δ_b0) (hδSmall : ((2 * certScheduleBaseActual.Mstk + 1) * q.D + 2 * certScheduleBaseActual.Mstk + 1 : ℝ) * δ_b0 ≤ 1 / 4)
    (hB0Close : ∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = false →
      1 - δ_b0 ≤ band1Beta0Step M_dir n k d.1 ((band3RegionResCell (r.template.region i)).band1Band d))
    (hQSlClose : ∀ i ∈ r.freeOpenSlots,
      1 - δ_b0 ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (r.template.region i)))
    (E_val E_diag E_bad : ℝ) (hEdiag0 : 0 ≤ E_diag) (hEbad0 : 0 ≤ E_bad)
    (hValSplit : ∃ (pF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin (2 * r.pathLen + 1) → ℝ)
        (wF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) →
          (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0) → ℝ),
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      E_val + E_diag = ∑ f ∈ hBase,
        (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) ∧
      (∀ f ∈ hBase, ∀ i ∈ r.template.placedSlots,
        (1 - ε_m) * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) ≤ pF f i ∧
        pF f i ≤ (1 + ε_m) * (concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) ∧
      (∀ f ∈ hBase, ∀ e ∈ S1,
        (1 - ε_m) * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2 ≤ wF f e ∧
        wF f e ≤ (1 + ε_m) * concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2))
    (hBadCard : (((conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r \ hBase).card : ℝ) *
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
      (∏ e ∈ r.freeOpenSlots.sigma (fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) ≤ E_bad) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    |E_val - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      (8 * (q.Mfac : ℝ) * ε_m +
        4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * δ_b0)) *
        conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k + E_diag + E_bad := by
  intro hn p
  set S1 := r.freeOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
  set S0 := r.freeOpenSlots.sigma fun i =>
    Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMLe r
  have hS0Card : S0.card + r.freeOpenSlots.card ≤ (2 * p.Mstk + 1) * q.D + (2 * p.Mstk + 1) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    have hS0B : S0.card ≤ r.freeOpenSlots.card * q.D := by
      dsimp only [S0]; rw [Finset.card_sigma]
      calc _ ≤ ∑ _i ∈ r.freeOpenSlots, q.D := Finset.sum_le_sum fun _ _ => le_trans (Finset.card_le_univ _) hQD
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have := Nat.mul_le_mul_right q.D hOpLe; omega
  rcases hValSplit with ⟨pF, wF, hEqSum, hpFB, hwFB⟩
  set idealProd : ℝ :=
    (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
    (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)
  have hBeta1NN : ∀ e ∈ S1, 0 ≤ concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2 := fun e _ => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hIdealNN : 0 ≤ idealProd := mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
    (Finset.prod_nonneg hBeta1NN)
  have hPowPert : ∀ (M' : ℕ) (δ : ℝ), 0 ≤ δ → (M' : ℝ) * δ ≤ 1 / 4 →
      1 - 2 * (M' : ℝ) * δ ≤ (1 - δ) ^ M' ∧ (1 + δ) ^ M' ≤ 1 + 2 * (M' : ℝ) * δ := fun M' δ hδ0 hMd => by
    by_cases hM0 : M' = 0
    · subst hM0; simp
    · have hM1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
      have hδLe : δ ≤ 1 / 4 := by nlinarith
      constructor
      · have h1 := one_sub_pow_le_linear hδ0 (by linarith) M'; nlinarith [Nat.cast_nonneg (α := ℝ) M']
      · have h1 : (1 + δ) ^ M' ≤ Real.exp ((M' : ℝ) * δ) := by
          calc (1 + δ) ^ M' ≤ (Real.exp δ) ^ M' := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) M'
            _ = Real.exp ((M' : ℝ) * δ) := by rw [← Real.exp_nat_mul]
        have hMd0 : 0 ≤ (M' : ℝ) * δ := mul_nonneg (Nat.cast_nonneg M') hδ0
        have h2 := exp_le_one_add_add_two_sq hMd0 (by linarith)
        nlinarith [h1, h2, hMd, hMd0]
  have hεLe : ε_m ≤ 1 / 4 := by
    have hM1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast (by have := q.Mfac_ge_66; omega : 1 ≤ q.Mfac)
    nlinarith
  have hδLe : δ_b0 ≤ 1 / 4 := by
    have hD1 : (1 : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := by
      have : 1 ≤ (2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 := by omega
      exact_mod_cast this
    nlinarith
  have hPerFB : ∀ f ∈ hBase,
      (1 - 2 * (q.Mfac : ℝ) * ε_m) * idealProd ≤ (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) ∧
      (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) ≤ (1 + 2 * (q.Mfac : ℝ) * ε_m) * idealProd := fun f hf => by
    have hLo1 : (1 - ε_m) ^ r.template.placedSlots.card * (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) ≤
        ∏ i ∈ r.template.placedSlots, pF f i := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) fun i hi => (hpFB f hf i hi).1
    have hLo2 : (1 - ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) ≤
        ∏ e ∈ S1, wF f e := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun e he => mul_nonneg (by linarith) (hBeta1NN e he)) fun e he => (hwFB f hf e he).1
    have hHi1 : (∏ i ∈ r.template.placedSlots, pF f i) ≤
        (1 + ε_m) ^ r.template.placedSlots.card * (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i hi => le_trans (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (hpFB f hf i hi).1) fun i hi => (hpFB f hf i hi).2
    have hHi2 : (∏ e ∈ S1, wF f e) ≤
        (1 + ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun e he => le_trans (mul_nonneg (by linarith) (hBeta1NN e he)) (hwFB f hf e he).1) fun e he => (hwFB f hf e he).2
    have hC : ((r.template.placedSlots.card + S1.card : ℕ) : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hCardPlS1
    have hCardR : ((r.template.placedSlots.card + S1.card : ℕ) : ℝ) ≤ (q.Mfac : ℝ) := by exact_mod_cast hCardPlS1
    have hP := hPowPert (r.template.placedSlots.card + S1.card) ε_m hε0 (by nlinarith)
    constructor
    · have hM := mul_le_mul hLo1 hLo2
        (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg hBeta1NN))
        (le_trans (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) hLo1)
      have hEqP : ((1 - ε_m) ^ r.template.placedSlots.card *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
          ((1 - ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) =
          (1 - ε_m) ^ (r.template.placedSlots.card + S1.card) * idealProd := by rw [pow_add]; dsimp only [idealProd]; ring
      rw [hEqP] at hM
      have hStep : 1 - 2 * (q.Mfac : ℝ) * ε_m ≤ (1 - ε_m) ^ (r.template.placedSlots.card + S1.card) := by nlinarith [hP.1, hCardR, hε0]
      exact le_trans (mul_le_mul_of_nonneg_right hStep hIdealNN) hM
    · have hM := mul_le_mul hHi1 hHi2
        (Finset.prod_nonneg fun e he => le_trans (mul_nonneg (by linarith) (hBeta1NN e he)) (hwFB f hf e he).1)
        (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le))
      have hEqP : ((1 + ε_m) ^ r.template.placedSlots.card *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ))) *
          ((1 + ε_m) ^ S1.card * (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2)) =
          (1 + ε_m) ^ (r.template.placedSlots.card + S1.card) * idealProd := by rw [pow_add]; dsimp only [idealProd]; ring
      rw [hEqP] at hM
      have hStep : (1 + ε_m) ^ (r.template.placedSlots.card + S1.card) ≤ 1 + 2 * (q.Mfac : ℝ) * ε_m := by nlinarith [hP.2, hCardR, hε0]
      exact le_trans hM (mul_le_mul_of_nonneg_right hStep hIdealNN)
  have hDiff1 : |(E_val + E_diag) - (hBase.card : ℝ) * idealProd| ≤
      (2 * (q.Mfac : ℝ) * ε_m) * ((hBase.card : ℝ) * idealProd) := by
    rw [hEqSum, abs_le]
    have hLo : (1 - 2 * (q.Mfac : ℝ) * ε_m) * ((hBase.card : ℝ) * idealProd) ≤ ∑ f ∈ hBase, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e) := by
      calc _ = ∑ _f ∈ hBase, ((1 - 2 * (q.Mfac : ℝ) * ε_m) * idealProd) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun f hf => (hPerFB f hf).1
    have hHi : (∑ f ∈ hBase, (∏ i ∈ r.template.placedSlots, pF f i) * (∏ e ∈ S1, wF f e)) ≤ (1 + 2 * (q.Mfac : ℝ) * ε_m) * ((hBase.card : ℝ) * idealProd) := by
      calc _ ≤ ∑ _f ∈ hBase, ((1 + 2 * (q.Mfac : ℝ) * ε_m) * idealProd) := Finset.sum_le_sum fun f hf => (hPerFB f hf).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    constructor <;> linarith
  set openFac : ℝ :=
    (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) *
    (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))
  have hVRefEq : conResVRef hn M_dir RB2 R_bdy hm D₀ r k =
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd * openFac := by
    unfold conResVRef; dsimp only [idealProd, openFac]
    have hOpSplit : (∏ i ∈ r.freeOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) =
        (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
        ((∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) *
         (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))) := by
      rw [Finset.prod_mul_distrib]
      have hSigP : (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i)) =
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region e.1)) e.2) *
          (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) := by
        dsimp only [S1, S0]; rw [Finset.prod_sigma, Finset.prod_sigma, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold band1SigProbStep band1SigProbStepGen
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true)]
        congr 1
        · refine Finset.prod_congr rfl fun d hd => by rw [if_pos (Finset.mem_filter.mp hd).2]; rfl
        · have hFlt : Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => ¬ r.template.sig i d = true) =
              Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases r.template.sig i d <;> decide
          rw [hFlt]; refine Finset.prod_congr rfl fun d hd => by
            have hF := (Finset.mem_filter.mp hd).2; rw [if_neg (by rw [hF]; decide)]; rfl
      rw [hSigP]; ring
    rw [hOpSplit]; ring
  have hOpenFacB : 1 - 2 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * δ_b0) ≤ openFac ∧ openFac ≤ 1 := by
    have hLo1 : (1 - δ_b0) ^ S0.card ≤ ∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun e he => hB0Close e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2
    have hLo2 : (1 - δ_b0) ^ r.freeOpenSlots.card ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i hi => hQSlClose i hi
    have hHi1 : (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => by
        unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
    have hHi2 : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
        unfold concreteQSlCell concreteQSlHatGen
        exact Real.exp_le_one_iff.mpr (by
          have h0 := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0_pos.le (lt_of_lt_of_le zero_lt_one p.huMax_ge1).le p.eta1_pos.le k (band3RegionResCell (r.template.region i))
          have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          linarith [mul_nonneg h0 hL0])
    have hC : ((S0.card + r.freeOpenSlots.card : ℕ) : ℝ) ≤ ((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) := by exact_mod_cast hS0Card
    have hP := (hPowPert (S0.card + r.freeOpenSlots.card) δ_b0 hδ0 (by nlinarith)).1
    constructor
    · have hM := mul_le_mul hLo1 hLo2 (pow_nonneg (by linarith) _) (le_trans (pow_nonneg (by linarith) _) hLo1)
      rw [← pow_add] at hM; nlinarith
    · exact mul_le_one₀ hHi1 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hHi2
  have hQSlProdGe : (1 / 2 : ℝ) ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) := by
    have hHi1 : (∏ e ∈ S0, band1Beta0Step M_dir n k e.2.1 ((band3RegionResCell (r.template.region e.1)).band1Band e.2)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => by
        unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
    have hOpenGe : (1 / 2 : ℝ) ≤ openFac := by nlinarith [hOpenFacB.1, hδSmall]
    have hProdNN : 0 ≤ ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have h1 : openFac ≤ 1 * (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) :=
      mul_le_mul_of_nonneg_right hHi1 hProdNN
    linarith
  have hGeoIdealLe : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd ≤
      2 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    have h1 : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
        conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
      unfold conResVScaleFull conResVScale; dsimp only [idealProd, S1]
      rw [Finset.prod_sigma]
      have hPlSpl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
          (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
      rw [hPlSpl]
      have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
      have hTail0 : 0 ≤ ((∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)))) *
            (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)) ?_) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => ?_
        unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      have hM := mul_le_mul_of_nonneg_right (show ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) ≤
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r by linarith) hTail0
      linarith only [hM]
    have hM := mul_le_mul_of_nonneg_left hQSlProdGe (mul_nonneg (Nat.cast_nonneg (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card) hIdealNN)
    linarith
  have hBaseLeGeo : (hBase.card : ℝ) ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hBaseSub
  have hCardDiff : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) - (hBase.card : ℝ) =
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r \ hBase).card : ℝ) := by
    have hC : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r \ hBase).card =
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card - hBase.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBaseSub]
    have hLe := Finset.card_le_card hBaseSub
    have hNat : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card =
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r \ hBase).card + hBase.card := by rw [hC, Nat.sub_add_cancel hLe]
    have hCast : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) =
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r \ hBase).card : ℝ) + (hBase.card : ℝ) := by exact_mod_cast hNat
    linarith
  have hD1 : |(E_val + E_diag) - (hBase.card : ℝ) * idealProd| ≤
      (4 * (q.Mfac : ℝ) * ε_m) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    have hLe1 : (hBase.card : ℝ) * idealProd ≤ 2 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
      le_trans (mul_le_mul_of_nonneg_right hBaseLeGeo hIdealNN) hGeoIdealLe
    have hM := mul_le_mul_of_nonneg_left hLe1 (show 0 ≤ 2 * (q.Mfac : ℝ) * ε_m by positivity)
    linarith
  have hD2 : |(hBase.card : ℝ) * idealProd - ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd| ≤ E_bad := by
    rw [abs_sub_comm, ← sub_mul, hCardDiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hIdealNN)]
    simpa only [idealProd, mul_assoc] using hBadCard
  have hD3 : |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      (4 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * δ_b0)) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k := by
    rw [hVRefEq, show ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd * openFac =
        (1 - openFac) * (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd) by ring,
        abs_of_nonneg (mul_nonneg (by linarith [hOpenFacB.2]) (mul_nonneg (Nat.cast_nonneg _) hIdealNN))]
    have hM := mul_le_mul (show 1 - openFac ≤ 2 * (((2 * p.Mstk + 1) * q.D + 2 * p.Mstk + 1 : ℝ) * δ_b0) by linarith [hOpenFacB.1])
      hGeoIdealLe (mul_nonneg (Nat.cast_nonneg _) hIdealNN) (by positivity)
    linarith
  have hTri : |E_val - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
      E_diag + |(E_val + E_diag) - (hBase.card : ℝ) * idealProd| +
      |(hBase.card : ℝ) * idealProd - ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd| +
      |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| := by
    have h0 : |E_val - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| ≤
        |E_val - (E_val + E_diag)| + |(E_val + E_diag) - conResVRef hn M_dir RB2 R_bdy hm D₀ r k| := abs_sub_le _ _ _
    have h0' : |E_val - (E_val + E_diag)| = E_diag := by rw [show E_val - (E_val + E_diag) = -E_diag by ring, abs_neg, abs_of_nonneg hEdiag0]
    have h1 := abs_sub_le (E_val + E_diag) ((hBase.card : ℝ) * idealProd) (conResVRef hn M_dir RB2 R_bdy hm D₀ r k)
    have h2 := abs_sub_le ((hBase.card : ℝ) * idealProd)
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * idealProd)
      (conResVRef hn M_dir RB2 R_bdy hm D₀ r k)
    linarith
  have hVSNN : 0 ≤ conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
    le_trans (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).1 (conResVRef_le_vScaleFull hn3 M_dir RB2 R_bdy hm D₀ M r k).2
  have h48 : (4 * (q.Mfac : ℝ) * ε_m) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k ≤
      (8 * (q.Mfac : ℝ) * ε_m) * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k :=
    mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) q.Mfac, hε0]) hVSNN
  linarith only [hTri, hD1, hD2, hD3, h48]

/-- **UNPINNED `Base` EXPECTATION BOUND FOR `ConResIdx` (`con_base_unpinned_expect_le`, ALL `M ≤ p.Mstk`)**:
    Bounds `(Base.card : ℝ) * ∏_{P_new} K_fac * (ρ_j / n) / qSl(k₀)` via `con_parent_bound_at_k0`! -/
lemma con_base_unpinned_expect_le
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k_eval : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (hMLe : M ≤ certScheduleBaseActual.Mstk)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀)
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k_eval c)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      fun f => ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i))
    {K_fac : ℝ} (hKfac1 : 1 ≤ K_fac)
    {c_old : ℝ} (hcOldPos : 0 < c_old) (hcOld1 : c_old ≤ 1)
    (hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))))
    (hS1Ge : ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
      ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = true →
        c_old ≤ concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region i)) d) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (Base.card : ℝ) *
      (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
        concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) ≤
      (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
  intro hn p D S1 P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hPlEq : r.template.placedSlots = (P_old ∪ P_new).image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPartP]
    constructor
    · intro hT; unfold Band3PathTemplateRes.isPlaced at hT; split at hT
      · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hT, Fin.ext (by dsimp [midSlot]; omega)⟩
      · cases hT
    · rintro ⟨j, hjT, rfl⟩; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hjT
  have hPNewEq : Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true ∧ j ∉ P_old) = P_new := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hU := Finset.ext_iff.mp hPartP j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    constructor
    · rintro ⟨hT, hNO⟩; exact (hU.mpr hT).resolve_left hNO
    · intro hj; exact ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisjP hO hj⟩
  -- Tier-uniform parent cardinality bound summing over all `2^{D * |freeOpenSlots|}` signatures on `r.freeOpenSlots`!
  have hBaseCard : (Base.card : ℝ) ≤
      (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) *
        ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) := by
    have hStep : ∀ (r' : ConResIdx n p.R0 M_dir m_micro D₀ M)
        (hBdy' : match r' with
          | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
          | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
          | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2)
        (P_old' P_new' : Finset (Fin r'.pathLen))
        (hPart' : P_old' ∪ P_new' = Finset.univ.filter (fun j : Fin r'.pathLen => r'.template.midPlaced j = true))
        (hDisj' : Disjoint P_old' P_new')
        (hLive' : ∀ i : Fin (2 * r'.pathLen + 1), ¬ r'.isPinnedSlot i → ¬ (∃ j ∈ P_old', i = midSlot j) →
          paperRefinedCellIsLive p.R0 (band3RegionResCell (r'.template.region i)) ∧
          k₀ ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r'.template.region i)))
        (Base' : Finset (Fin (2 * r'.pathLen + 1) → Fin n × Fin n))
        (hBaseSub' : Base' ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter
          fun f => ∀ i : Fin (2 * r'.pathLen + 1), ¬ r'.isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)),
        (Base'.card : ℝ) ≤
          (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) *
            ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').card : ℝ) + conResGeoFloor r') *
            ((1 / (n : ℝ)) ^ P_old'.card) *
            (∏ i ∈ r'.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region i))) *
            (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r'.template.region (midSlot j))))) := by
      intro r'; cases r' with
      | tier0 v z T =>
        intro hBdy' P_old' P_new' hPart' hDisj' hLive' Base' hBaseSub'
        let r0 : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
        let SigOp := {i // i ∈ r0.freeOpenSlots} → Band1StateSig p.R0
        have hPN' : Finset.univ.filter (fun j => T.midPlaced j = true ∧ j ∉ P_old') = P_new' := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hU := Finset.ext_iff.mp hPart' j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
        have hSubU : Base' ⊆ (Finset.univ : Finset SigOp).biUnion fun σ =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
              (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
              (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i) := by
          intro f hf; rcases Finset.mem_filter.mp (hBaseSub' hf) with ⟨hfG, hfAct⟩
          let σ₀ : SigOp := fun i => siteStateSig st₀ (f i.1)
          refine Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, hfAct, fun i hi => ?_⟩⟩
          have hi' : i ∈ r0.freeOpenSlots := hi
          dsimp only [r0, conResWithSig, ConResIdx.template] at hi' ⊢; rw [dif_pos hi']
        have hPerSig : ∀ σ : SigOp,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) ≤
              (((2 : ℝ) ^ (D * P_new'.card)) * C_con) *
                ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) := fun σ => by
          have hSubO : ∀ j ∈ P_old', (conResWithSig r0 σ).template.midPlaced j = true := fun j hj => by
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact hU.mp (Or.inl hj)
          have hB := con_parent_bound_at_k0 hn hm hCcon hCon (conResWithSig r0 σ) hBdy' P_old' hSubO hLive'
          have hPN_any : ∀ (p1 : Fin r0.pathLen → Prop) {inst : DecidablePred p1},
              (∀ j, p1 j ↔ T.midPlaced j = true ∧ j ∉ P_old') →
              @Finset.filter (Fin r0.pathLen) p1 inst Finset.univ = P_new' := by
            intro p1 inst hp
            rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin r0.pathLen)) p1 inst]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hp j]
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
          have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ) =
              conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0 := by unfold conResGeo band3GeoRealizationsRes; rfl
          refine le_trans hB (le_of_eq ?_)
          exact congrArg₂ (· * ·)
            (congrArg (fun k : ℕ => ((2 : ℝ) ^ (D * k)) * C_con) (congrArg Finset.card (hPN_any _ (fun _ => Iff.rfl))))
            (congrArg₂ (· * ·)
              (congrArg (fun s : Finset (Fin (2 * r0.pathLen + 1) → Fin n × Fin n) =>
                (((s.card : ℝ) + conResGeoFloor r0) * ((1 / (n : ℝ)) ^ P_old'.card) *
                  (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))))) hGeoEq)
              (Finset.prod_congr (hPN_any _ (fun _ => Iff.rfl)) (fun _ _ => rfl)))
        have hCardSig : (Fintype.card SigOp : ℝ) = (2 : ℝ) ^ (D * r0.freeOpenSlots.card) := by
          dsimp only [SigOp, Band1StateSig]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe r0.freeOpenSlots, ← pow_mul]; push_cast; rfl
        have hMInj' : Function.Injective (midSlot (m := M)) := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
        have hSumOpNew : r0.freeOpenSlots.card + P_new'.card ≤ 2 * p.Mstk + 1 := by
          have hDisjO : Disjoint r0.freeOpenSlots (P_new'.image midSlot) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
              have : j ∈ P_old' ∪ P_new' := Finset.mem_union_right _ hj; rw [hPart'] at this
              rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          have hU := Finset.card_union_of_disjoint hDisjO
          rw [Finset.card_image_of_injective _ hMInj'] at hU
          have hLe := Finset.card_le_univ (r0.freeOpenSlots ∪ P_new'.image midSlot)
          rw [Fintype.card_fin] at hLe; dsimp only [r0, ConResIdx.pathLen, p] at hLe hU ⊢; omega
        have h2Pow : (2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [← pow_add, ← Nat.mul_add]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D hSumOpNew)
        have hFl0 : 0 ≤ conResGeoFloor r0 := by dsimp only [r0]; unfold conResGeoFloor; positivity
        have hTailNN : 0 ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
              ((1 / (n : ℝ)) ^ P_old'.card) *
              (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
              (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) :=
          mul_nonneg hCcon (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
            (by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        calc (Base'.card : ℝ)
            ≤ ∑ σ : SigOp, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
          _ ≤ ∑ _σ : SigOp, _ := Finset.sum_le_sum fun σ _ => hPerSig σ
          _ = (Fintype.card SigOp : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card)) *
              (C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j)))))) := by
              rw [hCardSig]; ring
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ := mul_le_mul_of_nonneg_right h2Pow hTailNN
          _ = _ := by dsimp only [r0, ConResIdx.template]; ring
      | tier1 L₁ z T =>
        intro hBdy' P_old' P_new' hPart' hDisj' hLive' Base' hBaseSub'
        let r0 : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
        let SigOp := {i // i ∈ r0.freeOpenSlots} → Band1StateSig p.R0
        have hPN' : Finset.univ.filter (fun j => T.midPlaced j = true ∧ j ∉ P_old') = P_new' := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hU := Finset.ext_iff.mp hPart' j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
        have hSubU : Base' ⊆ (Finset.univ : Finset SigOp).biUnion fun σ =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
              (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
              (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i) := by
          intro f hf; rcases Finset.mem_filter.mp (hBaseSub' hf) with ⟨hfG, hfAct⟩
          let σ₀ : SigOp := fun i => siteStateSig st₀ (f i.1)
          refine Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, hfAct, fun i hi => ?_⟩⟩
          have hi' : i ∈ r0.freeOpenSlots := hi
          dsimp only [r0, conResWithSig, ConResIdx.template] at hi' ⊢; rw [dif_pos hi']
        have hPerSig : ∀ σ : SigOp,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) ≤
              (((2 : ℝ) ^ (D * P_new'.card)) * C_con) *
                ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) := fun σ => by
          have hSubO : ∀ j ∈ P_old', (conResWithSig r0 σ).template.midPlaced j = true := fun j hj => by
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact hU.mp (Or.inl hj)
          have hB := con_parent_bound_at_k0 hn hm hCcon hCon (conResWithSig r0 σ) hBdy' P_old' hSubO hLive'
          have hPN_any : ∀ (p1 : Fin r0.pathLen → Prop) {inst : DecidablePred p1},
              (∀ j, p1 j ↔ T.midPlaced j = true ∧ j ∉ P_old') →
              @Finset.filter (Fin r0.pathLen) p1 inst Finset.univ = P_new' := by
            intro p1 inst hp
            rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin r0.pathLen)) p1 inst]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hp j]
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
          have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ) =
              conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0 := by unfold conResGeo band3GeoRealizationsRes; rfl
          refine le_trans hB (le_of_eq ?_)
          exact congrArg₂ (· * ·)
            (congrArg (fun k : ℕ => ((2 : ℝ) ^ (D * k)) * C_con) (congrArg Finset.card (hPN_any _ (fun _ => Iff.rfl))))
            (congrArg₂ (· * ·)
              (congrArg (fun s : Finset (Fin (2 * r0.pathLen + 1) → Fin n × Fin n) =>
                (((s.card : ℝ) + conResGeoFloor r0) * ((1 / (n : ℝ)) ^ P_old'.card) *
                  (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))))) hGeoEq)
              (Finset.prod_congr (hPN_any _ (fun _ => Iff.rfl)) (fun _ _ => rfl)))
        have hCardSig : (Fintype.card SigOp : ℝ) = (2 : ℝ) ^ (D * r0.freeOpenSlots.card) := by
          dsimp only [SigOp, Band1StateSig]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe r0.freeOpenSlots, ← pow_mul]; push_cast; rfl
        have hMInj' : Function.Injective (midSlot (m := M - 1)) := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
        have hSumOpNew : r0.freeOpenSlots.card + P_new'.card ≤ 2 * p.Mstk + 1 := by
          have hDisjO : Disjoint r0.freeOpenSlots (P_new'.image midSlot) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
              have : j ∈ P_old' ∪ P_new' := Finset.mem_union_right _ hj; rw [hPart'] at this
              rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          have hU := Finset.card_union_of_disjoint hDisjO
          rw [Finset.card_image_of_injective _ hMInj'] at hU
          have hLe := Finset.card_le_univ (r0.freeOpenSlots ∪ P_new'.image midSlot)
          rw [Fintype.card_fin] at hLe; dsimp only [r0, ConResIdx.pathLen, p] at hLe hU ⊢; omega
        have h2Pow : (2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [← pow_add, ← Nat.mul_add]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D hSumOpNew)
        have hFl0 : 0 ≤ conResGeoFloor r0 := by dsimp only [r0]; unfold conResGeoFloor; positivity
        have hTailNN : 0 ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
              ((1 / (n : ℝ)) ^ P_old'.card) *
              (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
              (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) :=
          mul_nonneg hCcon (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
            (by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        calc (Base'.card : ℝ)
            ≤ ∑ σ : SigOp, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
          _ ≤ ∑ _σ : SigOp, _ := Finset.sum_le_sum fun σ _ => hPerSig σ
          _ = (Fintype.card SigOp : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card)) *
              (C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j)))))) := by
              rw [hCardSig]; ring
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ := mul_le_mul_of_nonneg_right h2Pow hTailNN
          _ = _ := by dsimp only [r0, ConResIdx.template]; ring
      | tier2 L₁ L₂ T =>
        intro hBdy' P_old' P_new' hPart' hDisj' hLive' Base' hBaseSub'
        let r0 : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
        let SigOp := {i // i ∈ r0.freeOpenSlots} → Band1StateSig p.R0
        have hPN' : Finset.univ.filter (fun j => T.midPlaced j = true ∧ j ∉ P_old') = P_new' := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hU := Finset.ext_iff.mp hPart' j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
        have hSubU : Base' ⊆ (Finset.univ : Finset SigOp).biUnion fun σ =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
              (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
              (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i) := by
          intro f hf; rcases Finset.mem_filter.mp (hBaseSub' hf) with ⟨hfG, hfAct⟩
          let σ₀ : SigOp := fun i => siteStateSig st₀ (f i.1)
          refine Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, hfAct, fun i hi => ?_⟩⟩
          have hi' : i ∈ r0.freeOpenSlots := hi
          dsimp only [r0, conResWithSig, ConResIdx.template] at hi' ⊢; rw [dif_pos hi']
        have hPerSig : ∀ σ : SigOp,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) ≤
              (((2 : ℝ) ^ (D * P_new'.card)) * C_con) *
                ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) := fun σ => by
          have hSubO : ∀ j ∈ P_old', (conResWithSig r0 σ).template.midPlaced j = true := fun j hj => by
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact hU.mp (Or.inl hj)
          have hB := con_parent_bound_at_k0 hn hm hCcon hCon (conResWithSig r0 σ) hBdy' P_old' hSubO hLive'
          have hPN_any : ∀ (p1 : Fin r0.pathLen → Prop) {inst : DecidablePred p1},
              (∀ j, p1 j ↔ T.midPlaced j = true ∧ j ∉ P_old') →
              @Finset.filter (Fin r0.pathLen) p1 inst Finset.univ = P_new' := by
            intro p1 inst hp
            rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin r0.pathLen)) p1 inst]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hp j]
            have hU := Finset.ext_iff.mp hPart' j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hU
            exact ⟨fun ⟨hT, hNO⟩ => (hU.mpr hT).resolve_left hNO, fun hj => ⟨hU.mp (Or.inr hj), fun hO => Finset.disjoint_left.mp hDisj' hO hj⟩⟩
          have hGeoEq : conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ) =
              conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0 := by unfold conResGeo band3GeoRealizationsRes; rfl
          refine le_trans hB (le_of_eq ?_)
          exact congrArg₂ (· * ·)
            (congrArg (fun k : ℕ => ((2 : ℝ) ^ (D * k)) * C_con) (congrArg Finset.card (hPN_any _ (fun _ => Iff.rfl))))
            (congrArg₂ (· * ·)
              (congrArg (fun s : Finset (Fin (2 * r0.pathLen + 1) → Fin n × Fin n) =>
                (((s.card : ℝ) + conResGeoFloor r0) * ((1 / (n : ℝ)) ^ P_old'.card) *
                  (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))))) hGeoEq)
              (Finset.prod_congr (hPN_any _ (fun _ => Iff.rfl)) (fun _ _ => rfl)))
        have hCardSig : (Fintype.card SigOp : ℝ) = (2 : ℝ) ^ (D * r0.freeOpenSlots.card) := by
          dsimp only [SigOp, Band1StateSig]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe r0.freeOpenSlots, ← pow_mul]; push_cast; rfl
        have hMInj' : Function.Injective (midSlot (m := M - 2)) := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
        have hSumOpNew : r0.freeOpenSlots.card + P_new'.card ≤ 2 * p.Mstk + 1 := by
          have hDisjO : Disjoint r0.freeOpenSlots (P_new'.image midSlot) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
              have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
              have : j ∈ P_old' ∪ P_new' := Finset.mem_union_right _ hj; rw [hPart'] at this
              rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          have hU := Finset.card_union_of_disjoint hDisjO
          rw [Finset.card_image_of_injective _ hMInj'] at hU
          have hLe := Finset.card_le_univ (r0.freeOpenSlots ∪ P_new'.image midSlot)
          rw [Fintype.card_fin] at hLe; dsimp only [r0, ConResIdx.pathLen, p] at hLe hU ⊢; omega
        have h2Pow : (2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
          rw [← pow_add, ← Nat.mul_add]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D hSumOpNew)
        have hFl0 : 0 ≤ conResGeoFloor r0 := by dsimp only [r0]; unfold conResGeoFloor; positivity
        have hTailNN : 0 ≤ C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
              ((1 / (n : ℝ)) ^ P_old'.card) *
              (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
              (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j))))) :=
          mul_nonneg hCcon (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
            (by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        calc (Base'.card : ℝ)
            ≤ ∑ σ : SigOp, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (conResWithSig r0 σ)).filter fun f =>
                (∀ i, ¬ (conResWithSig r0 σ).isPinnedSlot i → IsSlotActiveAt st₀ P_old' i (f i)) ∧
                (∀ i ∈ (conResWithSig r0 σ).freeOpenSlots, siteStateSig st₀ (f i) = (conResWithSig r0 σ).template.sig i)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSubU) Finset.card_biUnion_le
          _ ≤ ∑ _σ : SigOp, _ := Finset.sum_le_sum fun σ _ => hPerSig σ
          _ = (Fintype.card SigOp : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((2 : ℝ) ^ (D * r0.freeOpenSlots.card) * (2 : ℝ) ^ (D * P_new'.card)) *
              (C_con * ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r0).card : ℝ) + conResGeoFloor r0) *
                ((1 / (n : ℝ)) ^ P_old'.card) *
                (∏ i ∈ r0.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region i))) *
                (∏ j ∈ P_new', concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (T.region (midSlot j)))))) := by
              rw [hCardSig]; ring
          _ ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * _ := mul_le_mul_of_nonneg_right h2Pow hTailNN
          _ = _ := by dsimp only [r0, ConResIdx.template]; ring
    exact hStep r (by cases r <;> exact hBdyLive) P_old P_new hPartP hDisjP hLive Base hBaseSub
  have hProdNew : (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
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
      field_simp [hQp.ne', hnPos.ne']
    rw [Finset.prod_congr rfl hC, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hCardOldS1 : P_old.card + S1.card ≤ q.Mfac := by
    have hOldLe : P_old.card ≤ r.template.placedSlots.card := by
      rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
    have hS1Eq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hS1Eq]; exact le_trans (Nat.add_le_add_right hOldLe _) (conRes_fac_le_Mfac q hQD hMLe r)
  have hOldS1 : c_old ^ q.Mfac ≤
      (∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) := by
    refine le_trans (pow_le_pow_of_le_one hcOldPos.le hcOld1 hCardOldS1) ?_
    rw [pow_add]
    refine mul_le_mul ?_ ?_ (pow_nonneg hcOldPos.le _) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
    · rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hcOldPos.le) hOldGe
    · rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hcOldPos.le) fun e he =>
        hS1Ge e.1 (Finset.mem_sigma.mp he).1 e.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).2
  have hQOp : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
      (2 : ℝ) ^ (2 * p.Mstk + 1) *
        ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    calc _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
            have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
      _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hKPow : K_fac ^ P_new.card ≤ K_fac ^ q.Mfac := pow_le_pow_right₀ hKfac1 (by
    have hLe : P_new.card ≤ p.Mstk := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    unfold ScheduleBase.DEMParams.Mfac
    exact le_trans (le_trans hLe (Nat.le_add_right p.Mstk 2)) (Nat.le_mul_of_pos_left _ (by omega)))
  have hPlPowN : ((1 / (n : ℝ)) ^ P_old.card) * ((1 / (n : ℝ)) ^ P_new.card) =
      ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := by
    rw [← pow_add, Finset.prod_const, hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]
  have hPlRho : (∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) =
      ∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i)) := by
    rw [hPlEq, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_union hDisjP]
  have hProdNewNN : 0 ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
      concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
    Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  refine le_trans (mul_le_mul_of_nonneg_right hBaseCard hProdNewNN) ?_
  calc (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) *
        ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          ((1 / (n : ℝ)) ^ P_old.card) *
          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
          (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) *
        (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
      = (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) * (K_fac ^ P_new.card) *
        ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) *
        (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) := by
        calc _ = (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) *
              ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                ((1 / (n : ℝ)) ^ P_old.card) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) *
              ((∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
               (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                 concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) := by ring
          _ = _ := by rw [hProdNew, ← hPlPowN]; ring
    _ ≤ (((2 : ℝ) ^ (D * (2 * p.Mstk + 1))) * C_con) * (K_fac ^ q.Mfac) *
        ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
          (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          ((2 : ℝ) ^ (2 * p.Mstk + 1) *
            ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)))) *
        (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) := by
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hKfac0 : 0 ≤ K_fac := by linarith
        have hInvN0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
        have hGeoFl0 : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r :=
          add_nonneg (Nat.cast_nonneg _) hFl0
        have hM1 := mul_le_mul hKPow (mul_le_mul_of_nonneg_left hQOp (mul_nonneg hGeoFl0 hInvN0))
          (mul_nonneg (mul_nonneg hGeoFl0 hInvN0) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
          (pow_nonneg hKfac0 _)
        have hRhoNew0 : 0 ≤ ∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) :=
          Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k_eval _
        have hM2 := mul_le_mul_of_nonneg_left hM1 (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (D * (2 * p.Mstk + 1))) hCcon)
        have hM3 := mul_le_mul_of_nonneg_right hM2 hRhoNew0
        refine le_trans (le_of_eq (by ring)) (le_trans hM3 (le_of_eq (by ring)))
    _ = (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) *
        (c_old ^ q.Mfac * (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
        unfold conResVScale
        rw [show D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1 = D * (2 * p.Mstk + 1) + (2 * p.Mstk + 1) by omega, pow_add]
        field_simp [(pow_pos hcOldPos q.Mfac).ne'] <;> ring
    _ ≤ (((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hVSNN : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
          unfold conResVScale
          exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0)
            (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hRhoNew0 : 0 ≤ ∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) :=
          Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k_eval _
        have hM1 := mul_le_mul_of_nonneg_right hOldS1 hRhoNew0
        have hEqP : ((∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)) *
            (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) = P_fac := by
          dsimp only [P_fac]; rw [← hPlRho]; ring
        rw [hEqP] at hM1
        have hKfac0 : 0 ≤ K_fac := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM1 hVSNN) (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hCcon) (pow_nonneg hKfac0 _)) (pow_nonneg hcOldPos.le _))

set_option maxHeartbeats 800000 in
/-- **MASTER `ConResIdx` BASE `partialExpect` BOUND FOR ALL NONEMPTY `A` (`con_base_partialExpect_nonempty_le`, ALL `M_aux ≤ M ≤ M_stk`)**:
    Works UNIFORMLY for `E_con^+` (`H_hi 0`, `M ∈ [M_aux, M_stk - 1]`) AND `E_con` (`H_hi 0` & `H_lo 0`, `M = M_stk`),
    BOTH `k₀ = 0` (`m_l1 = |S₁|`) AND `k₀ > 0` (`m_l1 = 0`), AND BOTH early (`k_eval = k₁`) AND late (`k_eval = k`)!
    Uses `card_conBase_pin_le` and `card_conBase_band1_pin_le` to achieve a CLEAN `1 / RB2` saving with ZERO `m_micro²` loss! -/
theorem con_base_partialExpect_nonempty_le
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k_eval m₁ : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k₀ st₀.toProcessState)
    (hDisj0 : Disjoint st₀.openSet st₀.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k₀ st₀)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k₀ st₀)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k_eval c)
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    {α : Type*} [DecidableEq α]
    (coordOf : (w : SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁) →
      seqGridWitActive (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win w → α)
    (hCoordInj : ∀ {w₁ w₂} (h₁ : _) (h₂ : _), coordOf w₁ h₁ = coordOf w₂ h₂ → w₁ = w₂)
    {m_l1 : ℕ}
    (s1Slot : Fin m_l1 → Fin (2 * r.pathLen + 1))
    (s1Dir : Fin m_l1 → PaperBand1DirIdx certScheduleBaseActual.R0)
    (hS1Mem : ∀ e : Fin m_l1, s1Slot e ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot e) (s1Dir e) = true)
    (hS1Inj : Function.Injective (fun e => (s1Slot e, s1Dir e)))
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i))
    (pCoord : α → ℝ) (hp0 : ∀ a, 0 ≤ pCoord a)
    {K_fac : ℝ} (hKfac1 : 1 ≤ K_fac)
    (hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win),
      x ∈ paperRefinedCellPts (by omega) certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pCoord (coordOf (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
    (hWitSum : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n), f ∈ Base →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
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
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv))
    (A : Finset α) (hANE : A.Nonempty) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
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
      (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
        (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
            coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h else hANE.choose) ∪
      ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
        (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then
            coordOf (fw.2 e) h else hANE.choose)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
      (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
        C_pin * (1 / (RB2 : ℝ)) * B_inv) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
  intro hn p D spec candWit pairAct I_base edgeOf C_pin S1 P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hKfac0 : 0 ≤ K_fac := by linarith
  have hBinv0 : 0 ≤ B_inv := by linarith
  have hCpin0 : 0 ≤ C_pin := le_trans (by have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
  have hPfacPos : 0 < P_fac :=
    mul_pos (Finset.prod_pos fun i hi => hInvProd.1 i hi) (Finset.prod_pos fun e he => hInvProd.2.1 e he)
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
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
  have hInjS1 : Function.Injective (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) := fun a b h =>
    hS1Inj (Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0 => z.2) h))
  have hS1ImgSub : (Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0)) ⊆ S1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    exact Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩
  have hCardS1Img : m_l1 ≤ S1.card := by
    calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
            rw [Finset.card_image_of_injective _ hInjS1, Finset.card_univ, Fintype.card_fin]
      _ ≤ S1.card := Finset.card_le_card hS1ImgSub
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMHi r
  have hPNewLePl : P_new.card ≤ r.template.placedSlots.card := by
    rw [hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]; omega
  have hPNewPlusMl1 : P_new.card + m_l1 ≤ q.Mfac := by omega
  have hFlNN : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hVS0 : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  by_cases hABig : q.Mfac < A.card
  · have hEmp : I_base.filter (fun fw => A ⊆ edgeOf fw) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro fw hfw
      have hSub := (Finset.mem_filter.mp hfw).2
      have hCardE : (edgeOf fw).card ≤ P_new.card + m_l1 := by
        dsimp only [edgeOf]
        calc _ ≤ ((P_new.attach.filter _).image _).card + ((Finset.univ.filter _).image _).card := Finset.card_union_le _ _
          _ ≤ (P_new.attach.filter _).card + (Finset.univ.filter _).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ P_new.attach.card + (Finset.univ : Finset (Fin m_l1)).card := Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
          _ = P_new.card + m_l1 := by simp
      have := Finset.card_le_card hSub; omega
    rw [hEmp, Finset.sum_empty]; positivity
  have hPtNeWit : ∀ fw ∈ I_base, ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun fw hfw j hj e hEq => by
    have hfB : fw.1 ∈ Base := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    have hfG := (Finset.mem_filter.mp (hBaseSub hfB)).1
    have hwMem : fw.2 e ∈ candWit fw.1 e :=
      (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1) e
    rw [← hEq] at hwMem
    rcases Finset.mem_union.mp hwMem with hR | hV
    · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
      have hxEq' := Sum.inl.inj hxEq; subst hxEq'
      have hxOnL : fw.1 (midSlot j) ∈ latticeLinePts (band1LineOfPtDir (s1Dir e) (fw.1 (s1Slot e))).dir
          (band1LineOfPtDir (s1Dir e) (fw.1 (s1Slot e))).toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
      have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
        rw [← h, Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at this
        rw [(Finset.mem_filter.mp this).2] at hF; cases hF
      exact conGeo_band1Line_ne_of_ne hn hm r hfG hSlotNe (fun ⟨h1, _⟩ => hMidNP j h1) (s1Dir e) hxOnL
    · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
  let PinData := {S : Finset (Fin r.pathLen) // S ⊆ P_new} × {E : Finset (Fin m_l1) // E ⊆ Finset.univ}
  have hPinDataCard : (Fintype.card PinData : ℝ) ≤ (2 : ℝ) ^ q.Mfac := by
    dsimp only [PinData]; rw [Fintype.card_prod]
    have h1 : Fintype.card {S : Finset (Fin r.pathLen) // S ⊆ P_new} = 2 ^ P_new.card := by
      have hEq : Fintype.card {S : Finset (Fin r.pathLen) // S ⊆ P_new} = P_new.powerset.card := by
        rw [← Finset.card_attach]
        exact Fintype.card_congr { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powerset.mpr hS⟩
                                   invFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powerset.mp hS⟩
                                   left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [hEq, Finset.card_powerset]
    have h2 : Fintype.card {E : Finset (Fin m_l1) // E ⊆ Finset.univ} = 2 ^ m_l1 := by
      have hEq : Fintype.card {E : Finset (Fin m_l1) // E ⊆ Finset.univ} = (Finset.univ : Finset (Fin m_l1)).powerset.card := by
        rw [← Finset.card_attach]
        exact Fintype.card_congr { toFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mpr hE⟩
                                   invFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mp hE⟩
                                   left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [hEq, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, ← Nat.pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hPNewPlusMl1
  have hFixedPin : ∀ (S_pin : Finset (Fin r.pathLen)) (hSSub : S_pin ⊆ P_new)
      (E_pin : Finset (Fin m_l1)) (hNE : S_pin.Nonempty ∨ E_pin.Nonempty)
      (φ_P : {j : Fin r.pathLen // j ∈ S_pin} → {a : α // a ∈ A})
      (φ_E : {e : Fin m_l1 // e ∈ E_pin} → {a : α // a ∈ A}),
      (∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeOf fw ∧
          (∀ j : {j // j ∈ S_pin}, ∀ h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win,
            coordOf (Sum.inl (fw.1 (midSlot j.1))) h = (φ_P j).1) ∧
          (∀ e : {e // e ∈ E_pin}, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e.1),
            coordOf (fw.2 e.1) h = (φ_E e).1) ∧
          (∀ j ∈ P_new \ S_pin, ∀ h : fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win,
            coordOf (Sum.inl (fw.1 (midSlot j))) h ∉ A) ∧
          (∀ e ∈ Finset.univ \ E_pin, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e),
            coordOf (fw.2 e) h ∉ A)),
        ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
      ((2 : ℝ) ^ (2 * p.Mstk + 2) * (K_fac ^ q.Mfac) * C_pin * (1 / (RB2 : ℝ)) * B_inv) *
        (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
    intro S_pin hSSub E_pin hNE φ_P φ_E
    set F_fw := I_base.filter (fun fw => A ⊆ edgeOf fw ∧
      (∀ j : {j // j ∈ S_pin}, ∀ h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win,
        coordOf (Sum.inl (fw.1 (midSlot j.1))) h = (φ_P j).1) ∧
      (∀ e : {e // e ∈ E_pin}, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e.1),
        coordOf (fw.2 e.1) h = (φ_E e).1) ∧
      (∀ j ∈ P_new \ S_pin, ∀ h : fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win,
        coordOf (Sum.inl (fw.1 (midSlot j))) h ∉ A) ∧
      (∀ e ∈ Finset.univ \ E_pin, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e),
        coordOf (fw.2 e) h ∉ A))
    by_cases hEmp : F_fw = ∅
    · rw [hEmp, Finset.sum_empty]; positivity
    obtain ⟨fw₀, hfw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
    rcases Finset.mem_filter.mp hfw₀ with ⟨hfw₀I, _, h0P, h0E, _, _⟩
    rcases (Finset.mem_filter.mp hfw₀I).2 with ⟨h0PAct, h0WAct⟩
    let ψ_P : Fin r.pathLen → Fin n × Fin n := fun j => fw₀.1 (midSlot j)
    let ψ_E : Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁ := fun e => fw₀.2 e
    have hEqP : ∀ fw ∈ F_fw, ∀ j ∈ S_pin, fw.1 (midSlot j) = ψ_P j := fun fw hfw j hj => by
      rcases Finset.mem_filter.mp hfw with ⟨hfwI, _, hP', _, _, _⟩
      have hA1 := (Finset.mem_filter.mp hfwI).2.1 j (hSSub hj)
      have hA0 := h0PAct j (hSSub hj)
      exact Sum.inl.inj (hCoordInj hA1 hA0 ((hP' ⟨j, hj⟩ hA1).trans (h0P ⟨j, hj⟩ hA0).symm))
    have hEqE : ∀ fw ∈ F_fw, ∀ e ∈ E_pin, fw.2 e = ψ_E e := fun fw hfw e he => by
      rcases Finset.mem_filter.mp hfw with ⟨hfwI, _, _, hE', _, _⟩
      have hA1 := (Finset.mem_filter.mp hfwI).2.2 e
      have hA0 := h0WAct e
      exact hCoordInj hA1 hA0 ((hE' ⟨e, he⟩ hA1).trans (h0E ⟨e, he⟩ hA0).symm)
    have hProdSplit : ∀ (fw) (hfw : fw ∈ F_fw),
        (∏ a ∈ edgeOf fw \ A, pCoord a) =
        (∏ j ∈ (P_new \ S_pin).attach,
          pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1)))
            ((Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).2.1 j.1 (Finset.mem_sdiff.mp j.2).1))) *
        (∏ e ∈ (Finset.univ \ E_pin).attach,
          pCoord (coordOf (fw.2 e.1) ((Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).2.2 e.1))) := fun fw hfw => by
      rcases Finset.mem_filter.mp hfw with ⟨hfwI, _, hP', hE', hPOut, hEOut⟩
      rcases (Finset.mem_filter.mp hfwI).2 with ⟨hPAct, hWAct⟩
      have hfB : fw.1 ∈ Base := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfwI).1).1
      have hInjF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hBaseSub hfB)).1).2.1
      have hInjW := (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hfwI).1).2).2
      let imgP := (P_new \ S_pin).attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new \ S_pin}) =>
        coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct j.1 (Finset.mem_sdiff.mp j.2).1)
      let imgE := (Finset.univ \ E_pin).attach.image fun (e : {e : Fin m_l1 // e ∈ Finset.univ \ E_pin}) =>
        coordOf (fw.2 e.1) (hWAct e.1)
      have hEdgeSdiff : edgeOf fw \ A = imgP ∪ imgE := by
        ext a; rw [Finset.mem_sdiff]
        simp only [Finset.mem_union, imgP, imgE, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨haEd, haNotA⟩
          dsimp only [edgeOf] at haEd
          rcases Finset.mem_union.mp haEd with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
            have hjA := hPAct j.1 j.2; rw [dif_pos hjA] at haNotA ⊢
            left; refine ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, fun hjS => haNotA (hP' ⟨j.1, hjS⟩ hjA ▸ (φ_P ⟨j.1, hjS⟩).2)⟩, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨e, _, rfl⟩
            have heA := hWAct e; rw [dif_pos heA] at haNotA ⊢
            right; refine ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun heE => haNotA (hE' ⟨e, heE⟩ heA ▸ (φ_E ⟨e, heE⟩).2)⟩, rfl⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩)
          · refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, (Finset.mem_sdiff.mp hj).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPAct j (Finset.mem_sdiff.mp hj).1⟩,
              by rw [dif_pos (hPAct j (Finset.mem_sdiff.mp hj).1)]⟩), hPOut j hj (hPAct j (Finset.mem_sdiff.mp hj).1)⟩
          · refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hWAct e⟩,
              by rw [dif_pos (hWAct e)]⟩), hEOut e he (hWAct e)⟩
      have hDisjPE : Disjoint imgP imgE := Finset.disjoint_left.mpr fun a h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
        exact hPtNeWit fw hfwI j.1 (Finset.mem_sdiff.mp j.2).1 e.1 (hCoordInj _ _ hEq).symm
      rw [hEdgeSdiff, Finset.prod_union hDisjPE]
      congr 1
      · rw [Finset.prod_image]; intro j₁ _ j₂ _ hEq; exact Subtype.ext (hMidInj (hInjF (Sum.inl.inj (hCoordInj _ _ hEq))))
      · rw [Finset.prod_image]; intro e₁ _ e₂ _ hEq; exact Subtype.ext (hInjW (hCoordInj _ _ hEq))
    let Base_pin := Base.filter fun f =>
      (∀ j ∈ S_pin, f (midSlot j) = ψ_P j) ∧ (∀ e ∈ E_pin, ψ_E e ∈ candWit f e)
    have hPerF : ∀ f ∈ Base_pin,
        (∑ fw ∈ F_fw.filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
        (∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ e ∈ Finset.univ \ E_pin, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := fun f hf => by
      have hfB : f ∈ Base := (Finset.mem_filter.mp hf).1
      have hfReg := (Finset.mem_filter.mp (Finset.mem_filter.mp (hBaseSub hfB)).1).2.2.2.1
      set cPt : ℝ := ∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
        concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))
      have hcPt0 : 0 ≤ cPt := Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
      let E_free : Finset (Fin m_l1) := Finset.univ \ E_pin
      let actCand : Fin m_l1 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun e =>
        (candWit f e).filter (seqGridWitActive spec st₀ A_win)
      let W_free : Finset ((e : E_free) → actCand e.1) := Finset.univ
      by_cases hFibEmp : F_fw.filter (fun fw => fw.1 = f) = ∅
      · rw [hFibEmp, Finset.sum_empty]
        exact mul_nonneg hcPt0 (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
      · obtain ⟨fw₁, hfw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFibEmp
        have hCandNE : ∀ e : Fin m_l1, fw₁.2 e ∈ actCand e := fun e => by
          rcases Finset.mem_filter.mp hfw₁ with ⟨hfw₁F, hfw₁Eq⟩
          have hI := (Finset.mem_filter.mp hfw₁F).1
          exact Finset.mem_filter.mpr ⟨by
            have hwM := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e
            rwa [hfw₁Eq] at hwM, (Finset.mem_filter.mp hI).2.2 e⟩
        let proj : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
            ((e : E_free) → actCand e.1) := fun fw e =>
          if h : fw ∈ F_fw.filter (fun fw => fw.1 = f) then
            ⟨fw.2 e.1, by
              rcases Finset.mem_filter.mp h with ⟨hF, hEq⟩
              have hI := (Finset.mem_filter.mp hF).1
              exact Finset.mem_filter.mpr ⟨by
                have hwM := (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp hI).1).2).1) e.1
                rwa [hEq] at hwM, (Finset.mem_filter.mp hI).2.2 e.1⟩⟩
          else ⟨fw₁.2 e.1, hCandNE e.1⟩
        have hProjInj : Set.InjOn proj (F_fw.filter (fun fw => fw.1 = f)) := by
          intro a ha b hb hPEq
          have ha' : a ∈ F_fw.filter (fun fw => fw.1 = f) := ha
          have hb' : b ∈ F_fw.filter (fun fw => fw.1 = f) := hb
          have haF := (Finset.mem_filter.mp ha').1; have haEq := (Finset.mem_filter.mp ha').2
          have hbF := (Finset.mem_filter.mp hb').1; have hbEq := (Finset.mem_filter.mp hb').2
          refine Sigma.ext (haEq.trans hbEq.symm) (heq_of_eq ?_)
          funext e
          by_cases he : e ∈ E_pin
          · exact (hEqE a haF e he).trans (hEqE b hbF e he).symm
          · have heS : e ∈ E_free := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
            have hE := congrArg (fun g => (g ⟨e, heS⟩).1) hPEq
            dsimp only [proj] at hE; rwa [dif_pos ha', dif_pos hb'] at hE
        have hTermLe : ∀ fw ∈ F_fw.filter (fun fw => fw.1 = f),
            (∏ a ∈ edgeOf fw \ A, pCoord a) ≤
              cPt * ∏ e : E_free,
                pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := fun fw hfw => by
          have hF := (Finset.mem_filter.mp hfw).1; have hEq := (Finset.mem_filter.mp hfw).2
          rw [hProdSplit fw hF]
          have hP1 : (∏ j ∈ (P_new \ S_pin).attach,
                pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1)))
                  ((Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2.1 j.1 (Finset.mem_sdiff.mp j.2).1))) ≤ cPt := by
            dsimp only [cPt]; rw [← Finset.prod_attach (P_new \ S_pin)]
            refine Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ => ?_
            have hMemC : fw.1 (midSlot j.1) ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j.1))) := by
              rw [hEq]; exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1))
            exact hPtFac j.1 (Finset.mem_sdiff.mp j.2).1 (fw.1 (midSlot j.1)) _ hMemC
          have hE2 : (∏ e ∈ (Finset.univ \ E_pin).attach,
                pCoord (coordOf (fw.2 e.1) ((Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2.2 e.1))) =
              ∏ e : E_free,
                pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by
            refine Finset.prod_congr (by ext ⟨e, he⟩; simp [E_free]) fun e _ => ?_
            dsimp only [proj]; simp only [dif_pos hfw]
          rw [hE2]
          exact mul_le_mul_of_nonneg_right hP1 (Finset.prod_nonneg fun _ _ => hp0 _)
        calc ∑ fw ∈ F_fw.filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw \ A, pCoord a
            ≤ ∑ fw ∈ F_fw.filter (fun fw => fw.1 = f),
                cPt * ∏ e : E_free,
                  pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) :=
              Finset.sum_le_sum hTermLe
          _ = cPt * ∑ fw ∈ F_fw.filter (fun fw => fw.1 = f),
                ∏ e : E_free,
                  pCoord (coordOf (proj fw e).1 (Finset.mem_filter.mp (proj fw e).2).2) := by rw [← Finset.mul_sum]
          _ = cPt * ∑ g ∈ (F_fw.filter (fun fw => fw.1 = f)).image proj,
                ∏ e : E_free,
                  pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) := by
                rw [Finset.sum_image (fun a ha b hb h => hProjInj ha hb h)]
          _ ≤ cPt * ∑ g ∈ W_free,
                ∏ e : E_free,
                  pCoord (coordOf (g e).1 (Finset.mem_filter.mp (g e).2).2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)) hcPt0
          _ = cPt * ∏ e : E_free,
                ∑ w : actCand e.1, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by
                congr 1; dsimp only [W_free]
                exact (Fintype.prod_sum (fun (e : E_free) (w : actCand e.1) => pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2))).symm
          _ = cPt * ∏ e : E_free,
                ∑ w ∈ (actCand e.1).attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by congr 1
          _ ≤ cPt * ∏ e : E_free,
                K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e.1))) (s1Dir e.1) :=
                mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hp0 _) fun e _ => hWitSum e.1 f hfB) hcPt0
          _ = cPt * ∏ e ∈ Finset.univ \ E_pin,
                K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := by
                congr 1; exact Finset.prod_coe_sort E_free (fun e => K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))
    -- Bound `Base_pin.card` via `card_conBase_pin_le` (if `S_pin.Nonempty`) OR `card_conBase_band1_pin_le` (if `S_pin = ∅` and `E_pin.Nonempty`)!
    have hBasePinCard : (Base_pin.card : ℝ) ≤
        C_pin * (1 / (RB2 : ℝ)) * (conResGeoFloor r / ((n : ℝ) ^ S_pin.card)) *
          ∏ i ∈ conFreeSlots r S_pin, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i := by
      by_cases hSNE : S_pin.Nonempty
      · have hSub : Base_pin ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r S_pin, IsSlotActiveAt st₀ P_old i (f i)) ∧ (∀ j ∈ S_pin, f (midSlot j) = ψ_P j) := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfB, hfP, _⟩
          rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfAct⟩
          exact Finset.mem_filter.mpr ⟨hfG, fun i hi => hfAct i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
            fun _ h => (Finset.notMem_empty _ h).elim⟩), hfP⟩
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) ?_
        exact card_conBase_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
          hCstk1 hCcon hInv hDisj0 hHS hStk1 hPreExt hCon hQSlLo hMomMicro hMomBdy hMLo hMHi
          r hBdyLive P_old S_pin hSNE (fun i hi hNP => hLive i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
            fun _ h => (Finset.notMem_empty _ h).elim⟩) hNP) ψ_P
      · have hENE : E_pin.Nonempty := hNE.resolve_left hSNE
        rw [Finset.not_nonempty_iff_eq_empty] at hSNE; subst hSNE
        obtain ⟨e₀, he₀⟩ := hENE
        let l₀ : PaperBand1LineIdx n p.R0 := match ψ_E e₀ with
          | Sum.inl x => band1LineOfPtDir (s1Dir e₀) x
          | Sum.inr (_, l) => l
        have hSub : Base_pin ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i)) ∧
            f (s1Slot e₀) ∈ latticeLinePts l₀.dir l₀.toLatticeIntercept := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfB, _, hfE⟩
          rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfAct⟩
          refine Finset.mem_filter.mpr ⟨hfG, hfAct, ?_⟩
          have hM := hfE e₀ he₀
          cases hW : ψ_E e₀ with
          | inl x =>
            rw [hW] at hM; dsimp only [l₀]; rw [hW]; dsimp only
            rcases Finset.mem_union.mp hM with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨x', hx', hxEq⟩
              rw [Sum.inl.inj hxEq] at hx'
              have hxOnL : x ∈ latticeLinePts (band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀))).dir
                  (band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀))).toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx').1).1
              have hLineEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir (band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀))) x).mp hxOnL
              have hLineEq' : band1LineOfPtDir (s1Dir e₀) x = band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀)) := by
                simpa [band1LineOfPtDir_dirIdx] using hLineEq.symm
              rw [hLineEq']; exact mem_latticeLinePts_band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀))
            · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
          | inr tl =>
            rw [hW] at hM; dsimp only [l₀]; rw [hW]; dsimp only
            rcases Finset.mem_union.mp hM with hR | hV
            · rcases Finset.mem_image.mp hR with ⟨_, _, hC⟩; cases hC
            · rcases Finset.mem_image.mp hV with ⟨_, _, hEq⟩
              have hLEq : tl.2 = band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀)) := (congrArg Prod.snd (Sum.inr.inj hEq)).symm
              rw [hLEq]; exact mem_latticeLinePts_band1LineOfPtDir (s1Dir e₀) (f (s1Slot e₀))
        have hiFree : s1Slot e₀ ∈ conFreeSlots r ∅ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hS1Mem e₀).1).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hiOpen : ¬ (∃ j ∈ P_old, s1Slot e₀ = midSlot j) := by
          rintro ⟨j, hj, hEq⟩
          have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e₀).1).1).2
          rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
          have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hj; rw [hPartP] at this
          rw [(Finset.mem_filter.mp this).2] at hF; cases hF
        have hB1 := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
          hCstk1 hInv hDisj0 hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi
          r hBdyLive P_old (s1Slot e₀) hiFree hiOpen hLive l₀
        simp only [Finset.card_empty, pow_zero, div_one]
        refine le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hB1) ?_
        have hCLe : 40000 * (max 64 C_stk1) ^ M ≤ C_pin := le_max_right _ _
        have hRestNN : 0 ≤ (1 / (RB2 : ℝ)) * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i :=
          mul_nonneg (mul_nonneg (by positivity) hFlNN) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
        have hM := mul_le_mul_of_nonneg_right hCLe hRestNN
        linarith only [hM]
    have hProjBase : F_fw ⊆ Base_pin.biUnion fun f => F_fw.filter (fun fw => fw.1 = f) := by
      intro fw hfw
      have hfB : fw.1 ∈ Base := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1
      refine Finset.mem_biUnion.mpr ⟨fw.1, Finset.mem_filter.mpr ⟨hfB, fun j hj => hEqP fw hfw j hj, fun e he => ?_⟩,
        Finset.mem_filter.mpr ⟨hfw, rfl⟩⟩
      rw [← hEqE fw hfw e he]
      exact (Fintype.mem_piFinset.mp (mem_distinctWitTuples_parts (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).2).1) e
    have hSumF : (∑ fw ∈ F_fw, ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
        (Base_pin.card : ℝ) *
          ((∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
           (∏ e ∈ Finset.univ \ E_pin, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
      calc ∑ fw ∈ F_fw, ∏ a ∈ edgeOf fw \ A, pCoord a
          ≤ ∑ fw ∈ Base_pin.biUnion (fun f => F_fw.filter (fun fw => fw.1 = f)), ∏ a ∈ edgeOf fw \ A, pCoord a :=
            Finset.sum_le_sum_of_subset_of_nonneg hProjBase fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _
        _ ≤ ∑ f ∈ Base_pin, ∑ fw ∈ F_fw.filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw \ A, pCoord a :=
            Finset.sum_biUnion_le (fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
        _ ≤ ∑ _f ∈ Base_pin, _ := Finset.sum_le_sum hPerF
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hWalkSplit : (∏ i ∈ conFreeSlots r S_pin, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
        ((1 / (n : ℝ)) ^ P_old.card) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
        (∏ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
      have hPartW : conFreeSlots r S_pin = (P_old.image (midSlot (m := r.pathLen))) ∪
          (r.freeOpenSlots ∪ (P_new \ S_pin).image (midSlot (m := r.pathLen))) := by
        ext i; simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.openSlots,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨hNP, hiNotS⟩
          by_cases hPl : r.template.isPlaced i = true
          · unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
            · let j : Fin r.pathLen := ⟨i.1 / 2, by have := i.2; omega⟩
              have hiEq : i = midSlot j := Fin.ext (by dsimp [midSlot, j]; omega)
              have hjU : j ∈ P_old ∪ P_new := by rw [hPartP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
              rcases Finset.mem_union.mp hjU with hjO | hjN
              · exact Or.inl ⟨j, hjO, hiEq.symm⟩
              · exact Or.inr (Or.inr ⟨j, ⟨hjN, fun hjS => hiNotS j hjS hiEq⟩, hiEq.symm⟩)
            · cases hPl
          · exact Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hPl, hNP⟩)
        · rintro (⟨j, hjO, rfl⟩ | ⟨hF, hNP⟩ | ⟨j, ⟨_, hjNotS⟩, rfl⟩)
          · exact ⟨hMidNP j, fun j' hj' hEq => Finset.disjoint_left.mp hDisjP hjO (hSSub (hMidInj hEq ▸ hj'))⟩
          · refine ⟨hNP, fun j hjS hEq => ?_⟩
            rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
            have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ (hSSub hjS); rw [hPartP] at this
            rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          · exact ⟨hMidNP j, fun j' hj' hEq => hjNotS (hMidInj hEq ▸ hj')⟩
      have hD1 : Disjoint (P_old.image (midSlot (m := r.pathLen)))
          (r.freeOpenSlots ∪ (P_new \ S_pin).image (midSlot (m := r.pathLen))) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, hjO, rfl⟩
          rcases Finset.mem_union.mp h2 with hOp | hN
          · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hOp).1).2
            rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
            have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this
            rw [(Finset.mem_filter.mp this).2] at hF; cases hF
          · rcases Finset.mem_image.mp hN with ⟨j', hj', hEq⟩
            exact Finset.disjoint_left.mp hDisjP hjO ((Finset.mem_sdiff.mp hj').1 |> fun h => hMidInj hEq ▸ h)
      have hD2 : Disjoint r.freeOpenSlots ((P_new \ S_pin).image (midSlot (m := r.pathLen))) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
          have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1; rw [hPartP] at this
          rw [(Finset.mem_filter.mp this).2] at hF; cases hF
      rw [hPartW, Finset.prod_union hD1, Finset.prod_union hD2, Finset.prod_image (fun a _ b _ h => hMidInj h),
          Finset.prod_image (fun a _ b _ h => hMidInj h)]
      have h1 : (∏ j ∈ P_old, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) = (1 / (n : ℝ)) ^ P_old.card := by
        rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun j hj => ?_
        unfold slotWtAt; rw [if_pos ⟨j, hj, rfl⟩]
      have h2 : (∏ i ∈ r.freeOpenSlots, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
          ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        unfold slotWtAt; rw [if_neg]; rintro ⟨j, hj, rfl⟩
        exact Finset.disjoint_left.mp hD1 (Finset.mem_image_of_mem _ hj) (Finset.mem_union_left _ hi)
      have h3 : (∏ j ∈ P_new \ S_pin, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) =
          ∏ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        unfold slotWtAt; rw [if_neg]; rintro ⟨j', hj', hEq⟩
        exact Finset.disjoint_left.mp hDisjP hj' (hMidInj hEq ▸ (Finset.mem_sdiff.mp hj).1)
      rw [h1, h2, h3]; ring
    have hCancelNew : (∏ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
          (∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) =
        (K_fac ^ (P_new \ S_pin).card) * ((1 / (n : ℝ)) ^ (P_new \ S_pin).card) *
          ∏ j ∈ P_new \ S_pin, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := by
      rw [← Finset.prod_mul_distrib]
      have hC : ∀ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) *
            (K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) =
          K_fac * (1 / (n : ℝ)) * concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) := fun j _ => by
        have hQp : 0 < concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := Real.exp_pos _
        field_simp [hQp.ne', hnPos.ne']
      rw [Finset.prod_congr rfl hC, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    let P_keep := (P_new \ S_pin).image (midSlot (m := r.pathLen))
    let S1_keep := (Finset.univ \ E_pin).image (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))
    have hPKeepSub : P_keep ⊆ r.template.placedSlots := by
      rw [hPlEq]; exact Finset.image_subset_image (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_right)
    have hS1KeepSub : S1_keep ⊆ S1 := Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ _)) hS1ImgSub
    let P_miss := r.template.placedSlots \ P_keep
    let S1_miss := S1 \ S1_keep
    have hInvUse : (∏ i ∈ P_miss, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_miss, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv :=
      hInvProd.2.2 P_miss S1_miss Finset.sdiff_subset Finset.sdiff_subset
    have hKeepEq : (∏ j ∈ P_new \ S_pin, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
          (∏ e ∈ Finset.univ \ E_pin, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
        P_fac * ((∏ i ∈ P_miss, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
          (∏ e ∈ S1_miss, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)) := by
      have h1 : (∏ j ∈ P_new \ S_pin, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) =
          ∏ i ∈ P_keep, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i)) := by
        dsimp only [P_keep]; rw [Finset.prod_image (fun a _ b _ h => hMidInj h)]
      have h2 : (∏ e ∈ Finset.univ \ E_pin, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
          ∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 := by
        dsimp only [S1_keep]; rw [Finset.prod_image (fun a _ b _ h => hInjS1 h)]
      have hSplP : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) =
          (∏ i ∈ P_keep, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
          (∏ i ∈ P_miss, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPKeepSub]
      have hSplS : (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
          (∏ e ∈ S1_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) *
          (∏ e ∈ S1_miss, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS1KeepSub]
      have hPMPos : 0 < ∏ i ∈ P_miss, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i)) :=
        Finset.prod_pos fun i hi => hInvProd.1 i (Finset.sdiff_subset hi)
      have hSMPos : 0 < ∏ e ∈ S1_miss, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 :=
        Finset.prod_pos fun e he => hInvProd.2.1 e (Finset.sdiff_subset he)
      rw [h1, h2]; dsimp only [P_fac]; rw [hSplP, hSplS, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_const_one]
      field_simp [hPMPos.ne', hSMPos.ne']
    have hPowN : ((1 / (n : ℝ)) ^ S_pin.card) * ((1 / (n : ℝ)) ^ P_old.card) * ((1 / (n : ℝ)) ^ (P_new \ S_pin).card) =
        ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := by
      rw [← pow_add, ← pow_add, Finset.prod_const, hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]
      have hC : (P_new \ S_pin).card = P_new.card - S_pin.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSSub]
      have hLe := Finset.card_le_card hSSub
      congr 1; omega
    have hQOp : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
        (2 : ℝ) ^ (2 * p.Mstk + 1) *
          ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
      have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
        le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
      calc _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
            Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
              have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
              rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
        _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
            by rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hKPow : (K_fac ^ (P_new \ S_pin).card) * (K_fac ^ (Finset.univ \ E_pin).card) ≤ K_fac ^ q.Mfac := by
      rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 (by
        have h1 : (P_new \ S_pin).card ≤ P_new.card := Finset.card_le_card Finset.sdiff_subset
        have h2 : (Finset.univ \ E_pin).card ≤ m_l1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
        omega)
    have hFlLeScale : conResGeoFloor r ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
      linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]
    have hProdFacNN : 0 ≤ (∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
        (∏ e ∈ Finset.univ \ E_pin, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
    refine le_trans hSumF (le_trans (mul_le_mul_of_nonneg_right hBasePinCard hProdFacNN) ?_)
    rw [hWalkSplit]
    have hDivPow : conResGeoFloor r / ((n : ℝ) ^ S_pin.card) = conResGeoFloor r * ((1 / (n : ℝ)) ^ S_pin.card) := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
    rw [hDivPow, Finset.prod_mul_distrib, Finset.prod_const]
    calc C_pin * (1 / (RB2 : ℝ)) * (conResGeoFloor r * (1 / (n : ℝ)) ^ S_pin.card) *
          ((1 / (n : ℝ)) ^ P_old.card *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
            (∏ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) *
          ((∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
           (K_fac ^ (Finset.univ \ E_pin).card *
              ∏ e ∈ Finset.univ \ E_pin, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)))
        = C_pin * (1 / (RB2 : ℝ)) *
          (((K_fac ^ (P_new \ S_pin).card) * (K_fac ^ (Finset.univ \ E_pin).card)) *
            ((∏ j ∈ P_new \ S_pin, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
             (∏ e ∈ Finset.univ \ E_pin, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)))) *
          (conResGeoFloor r *
            (((1 / (n : ℝ)) ^ S_pin.card) * ((1 / (n : ℝ)) ^ P_old.card) * ((1 / (n : ℝ)) ^ (P_new \ S_pin).card)) *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) := by
          calc _ = C_pin * (1 / (RB2 : ℝ)) *
                (conResGeoFloor r * ((1 / (n : ℝ)) ^ S_pin.card) * ((1 / (n : ℝ)) ^ P_old.card) *
                  (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) *
                ((∏ j ∈ P_new \ S_pin, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
                 (∏ j ∈ P_new \ S_pin, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                    concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) *
                (K_fac ^ (Finset.univ \ E_pin).card *
                  ∏ e ∈ Finset.univ \ E_pin, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := by ring
            _ = _ := by rw [hCancelNew]; ring
      _ = C_pin * (1 / (RB2 : ℝ)) *
          (((K_fac ^ (P_new \ S_pin).card) * (K_fac ^ (Finset.univ \ E_pin).card)) *
            (P_fac * ((∏ i ∈ P_miss, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
              (∏ e ∈ S1_miss, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)))) *
          (conResGeoFloor r *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) := by
          rw [hKeepEq, hPowN]
      _ ≤ C_pin * (1 / (RB2 : ℝ)) * ((K_fac ^ q.Mfac) * (P_fac * B_inv)) *
          ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
            (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
            ((2 : ℝ) ^ (2 * p.Mstk + 1) *
              ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)))) := by
          have hA : ((K_fac ^ (P_new \ S_pin).card) * (K_fac ^ (Finset.univ \ E_pin).card)) *
              (P_fac * ((∏ i ∈ P_miss, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
                (∏ e ∈ S1_miss, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2))) ≤
              (K_fac ^ q.Mfac) * (P_fac * B_inv) :=
            mul_le_mul hKPow (mul_le_mul_of_nonneg_left hInvUse hPfacPos.le)
              (mul_nonneg hPfacPos.le (mul_nonneg (Finset.prod_nonneg fun i hi => by have := hInvProd.1 i (Finset.sdiff_subset hi); positivity)
                (Finset.prod_nonneg fun e he => by have := hInvProd.2.1 e (Finset.sdiff_subset he); positivity))) (by positivity)
          have hB : conResGeoFloor r * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) *
                  ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hFlLeScale (Finset.prod_nonneg fun _ _ => by positivity)) hQOp
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFlNN) (Finset.prod_nonneg fun _ _ => by positivity))
          have hM := mul_le_mul hA hB
            (mul_nonneg (mul_nonneg hFlNN (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            (by positivity)
          have hM2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ C_pin * (1 / (RB2 : ℝ)) by positivity)
          linarith only [hM2]
      _ ≤ ((2 : ℝ) ^ (2 * p.Mstk + 2) * (K_fac ^ q.Mfac) * C_pin * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
          unfold conResVScale
          have h2Pow : (2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (2 : ℝ) ^ (2 * p.Mstk + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hRest : 0 ≤ C_pin * (1 / (RB2 : ℝ)) * ((K_fac ^ q.Mfac) * (P_fac * B_inv)) *
              ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)))) :=
            mul_nonneg (mul_nonneg (mul_nonneg hCpin0 (by positivity)) (mul_nonneg (by positivity) (mul_nonneg hPfacPos.le (by linarith)))) hVS0
          have hM := mul_le_mul_of_nonneg_right h2Pow hRest
          linarith only [hM]
  let NonEmptyPin := (Finset.univ : Finset PinData).filter fun pd => pd.1.1.Nonempty ∨ pd.2.1.Nonempty
  have hCovAll : I_base.filter (fun fw => A ⊆ edgeOf fw) ⊆
      NonEmptyPin.biUnion fun pd =>
        (Finset.univ : Finset (({j : Fin r.pathLen // j ∈ pd.1.1} → {a : α // a ∈ A}) ×
            ({e : Fin m_l1 // e ∈ pd.2.1} → {a : α // a ∈ A}))).biUnion fun φ =>
          I_base.filter (fun fw => A ⊆ edgeOf fw ∧
            (∀ j : {j // j ∈ pd.1.1}, ∀ h : fw.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win,
              coordOf (Sum.inl (fw.1 (midSlot j.1))) h = (φ.1 j).1) ∧
            (∀ e : {e // e ∈ pd.2.1}, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e.1),
              coordOf (fw.2 e.1) h = (φ.2 e).1) ∧
            (∀ j ∈ P_new \ pd.1.1, ∀ h : fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win,
              coordOf (Sum.inl (fw.1 (midSlot j))) h ∉ A) ∧
            (∀ e ∈ Finset.univ \ pd.2.1, ∀ h : seqGridWitActive spec st₀ A_win (fw.2 e),
              coordOf (fw.2 e) h ∉ A)) := by
    intro fw hfw
    rcases Finset.mem_filter.mp hfw with ⟨hfwI, hASub⟩
    rcases (Finset.mem_filter.mp hfwI).2 with ⟨hPAct, hWAct⟩
    let S_pin := P_new.filter fun j => ∃ h : fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win, coordOf (Sum.inl (fw.1 (midSlot j))) h ∈ A
    let E_pin := (Finset.univ : Finset (Fin m_l1)).filter fun e => ∃ h : seqGridWitActive spec st₀ A_win (fw.2 e), coordOf (fw.2 e) h ∈ A
    have hNE : S_pin.Nonempty ∨ E_pin.Nonempty := by
      obtain ⟨a, ha⟩ := hANE
      have haE := hASub ha; dsimp only [edgeOf] at haE
      rcases Finset.mem_union.mp haE with h1 | h2
      · left; rcases Finset.mem_image.mp h1 with ⟨j, _, hja⟩
        have hjA := hPAct j.1 j.2; rw [← hja, dif_pos hjA] at ha
        exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, hjA, ha⟩⟩
      · right; rcases Finset.mem_image.mp h2 with ⟨e, _, hea⟩
        have heA := hWAct e; rw [← hea, dif_pos heA] at ha
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heA, ha⟩⟩
    let pd : PinData := (⟨S_pin, Finset.filter_subset _ _⟩, ⟨E_pin, Finset.subset_univ _⟩)
    let φ1 : {j : Fin r.pathLen // j ∈ S_pin} → {a : α // a ∈ A} := fun j =>
      ⟨coordOf (Sum.inl (fw.1 (midSlot j.1))) (hPAct j.1 (Finset.mem_filter.mp j.2).1),
        by rcases (Finset.mem_filter.mp j.2).2 with ⟨_, hM⟩; exact hM⟩
    let φ2 : {e : Fin m_l1 // e ∈ E_pin} → {a : α // a ∈ A} := fun e =>
      ⟨coordOf (fw.2 e.1) (hWAct e.1), by rcases (Finset.mem_filter.mp e.2).2 with ⟨_, hM⟩; exact hM⟩
    refine Finset.mem_biUnion.mpr ⟨pd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNE⟩,
      Finset.mem_biUnion.mpr ⟨(φ1, φ2), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfwI, hASub,
        fun _ _ => rfl, fun _ _ => rfl,
        fun j hj hA hInA => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hA, hInA⟩),
        fun e he hA hInA => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hA, hInA⟩)⟩⟩⟩
  have hBoundNN : 0 ≤ ((2 : ℝ) ^ (2 * p.Mstk + 2) * (K_fac ^ q.Mfac) * C_pin * (1 / (RB2 : ℝ)) * B_inv) *
      (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hCpin0) (by positivity)) (by linarith))
      (mul_nonneg hPfacPos.le hVS0)
  calc ∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a
      ≤ ∑ pd ∈ NonEmptyPin, ∑ φ : ({j : Fin r.pathLen // j ∈ pd.1.1} → {a : α // a ∈ A}) ×
            ({e : Fin m_l1 // e ∈ pd.2.1} → {a : α // a ∈ A}),
          (((2 : ℝ) ^ (2 * p.Mstk + 2) * (K_fac ^ q.Mfac) * C_pin * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovAll fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        refine le_trans (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        refine Finset.sum_le_sum fun pd hpd => ?_
        refine le_trans (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
        exact Finset.sum_le_sum fun φ _ => hFixedPin pd.1.1 pd.1.2 pd.2.1 (Finset.mem_filter.mp hpd).2 φ.1 φ.2
    _ ≤ ∑ _pd ∈ NonEmptyPin, ((A.card : ℝ) ^ q.Mfac) *
          (((2 : ℝ) ^ (2 * p.Mstk + 2) * (K_fac ^ q.Mfac) * C_pin * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) := by
        refine Finset.sum_le_sum fun pd _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hBoundNN
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, ← Nat.pow_add]
        have hSumLe : pd.1.1.card + pd.2.1.card ≤ q.Mfac := by
          have h1 := Finset.card_le_card pd.1.2
          have h2 : pd.2.1.card ≤ m_l1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
          omega
        exact_mod_cast Nat.pow_le_pow_right (Finset.card_pos.mpr hANE) hSumLe
    _ = (NonEmptyPin.card : ℝ) * (((A.card : ℝ) ^ q.Mfac) * _) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ q.Mfac) * (((A.card : ℝ) ^ q.Mfac) * _) := by
        have hNE_le : (NonEmptyPin.card : ℝ) ≤ (2 : ℝ) ^ q.Mfac :=
          le_trans (by exact_mod_cast Finset.card_filter_le _ _) hPinDataCard
        exact mul_le_mul_of_nonneg_right hNE_le (mul_nonneg (by positivity) hBoundNN)
    _ = _ := by rw [show q.Mfac + 2 * p.Mstk + 2 = q.Mfac + (2 * p.Mstk + 2) by omega, pow_add]; ring

set_option maxHeartbeats 800000 in
/-- **DIAGONAL POLYNOMIAL `H_hi 1` (`I_diag`, `k₀ = 0`) `partialExpect` BOUND FOR `ConResIdx` (`con_diag_partialExpect_le`)**:
    Polymorphic across ALL `M_aux ≤ M ≤ M_stk`! At `A = ∅`, saves `1 / n` against `B_inv`; at `A.Nonempty`,
    reduces cleanly to `con_base_partialExpect_nonempty_le` with `conTierBoundAt_initFullState`! -/
theorem con_diag_partialExpect_le
    {n M_dir RB2 R_bdy m_micro D₀ M k_eval m₁ : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      0 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 0 c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 0 c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k_eval c)
    (hHS0 : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm 0 (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)))
    (hStk1_0 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 0 (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)))
    (hPreExt0 : PreExtBoundAt (by omega : 0 < n) M_dir RB2 0 (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hLive : ∀ i ∈ conFreeSlots r ∅,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      0 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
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
    (pCoord : α → ℝ) (hp0 : ∀ a, 0 ≤ pCoord a)
    {K_fac B_pt : ℝ} (hKfac1 : 1 ≤ K_fac) (hBpt1 : 1 ≤ B_pt)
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
    (hWitSum : ∀ (e : Fin m_l1) (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n),
      f ∈ conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r →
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
    (A : Finset α) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st₀ := initFullState n (PaperBand1LineIdx n p.R0)
    let P_new : Finset (Fin r.pathLen) := Finset.univ.filter fun j => r.template.midPlaced j = true
    let candWit : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Fin m_l1 →
        Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (band1LineOfPtDir (s1Dir e) (f (s1Slot e))) {f (s1Slot e)}
    let pairAct : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
        Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Prop := fun fw =>
      (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_diag := ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).sigma fun f =>
        (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w)).filter pairAct
    let edgeOf : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n,
        Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset α := fun fw =>
      if h : (Finset.univ : Finset α).Nonempty then
        (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h' : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h' else h.choose) ∪
        ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
          (fun e => if h' : seqGridWitActive spec st₀ A_win (fw.2 e) then
              coordOf (fw.2 e) h' else h.choose)
      else ∅
    let C_pin0 : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * 1 * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (A = ∅ →
      (∑ fw ∈ I_diag, ∏ a ∈ edgeOf fw, pCoord a) ≤
        (((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt * (1 / (n : ℝ)) * B_inv) *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) ∧
    (A.Nonempty →
      (∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
        (((q.Mfac : ℝ) ^ q.Mfac) * ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
          C_pin0 * (1 / (RB2 : ℝ)) * B_inv) *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) := by
  intro hn p D spec st₀ P_new candWit pairAct I_diag edgeOf C_pin0 S1 P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hKfac0 : 0 ≤ K_fac := by linarith
  have hBpt0 : 0 ≤ B_pt := by linarith
  have hBinv0 : 0 ≤ B_inv := by linarith
  have hCpin0 : 0 ≤ C_pin0 := le_trans (by have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
  have hPfacPos : 0 < P_fac :=
    mul_pos (Finset.prod_pos fun i hi => hInvProd.1 i hi) (Finset.prod_pos fun e he => hInvProd.2.1 e he)
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
  have hMidInj : Function.Injective (midSlot (m := r.pathLen)) := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
  have hMidNP : ∀ j : Fin r.pathLen, ¬ r.isPinnedSlot (midSlot j) := fun j => by
    cases r <;> simp [ConResIdx.isPinnedSlot, midSlot, ConResIdx.pathLen] <;> omega
  have hPlEq : r.template.placedSlots = P_new.image (midSlot (m := r.pathLen)) := by
    ext i; simp only [Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P_new]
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
  have hCardS1Img : m_l1 ≤ S1.card := by
    calc m_l1 = ((Finset.univ : Finset (Fin m_l1)).image (fun e => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))).card := by
            rw [Finset.card_image_of_injective _ hInjS1, Finset.card_univ, Fintype.card_fin]
      _ ≤ S1.card := Finset.card_le_card hS1ImgSub
  have hCardPlS1 : r.template.placedSlots.card + S1.card ≤ q.Mfac := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact conRes_fac_le_Mfac q hQD hMHi r
  have hPNewPlusMl1 : P_new.card + m_l1 ≤ q.Mfac := by
    have : P_new.card = r.template.placedSlots.card := by rw [hPlEq, Finset.card_image_of_injective _ hMidInj]
    omega
  have hMl1Le : m_l1 ≤ q.Mfac := by omega
  have hMfac1 : 1 ≤ q.Mfac := by have := q.Mfac_ge_66; omega
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hVSNN : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  by_cases hM2 : m_l1 < 2
  · have hEmp : I_diag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro fw hfw
      have hNotInj := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).2
      apply hNotInj; intro a b _; exact Fin.ext (by have := a.2; have := b.2; omega)
    rw [hEmp]; simp only [Finset.filter_empty, Finset.sum_empty]
    exact ⟨fun _ => by positivity, fun _ => by positivity⟩
  push Not at hM2
  have hRepCard : (Fintype.card (Fin m_l1 → Fin m_l1) : ℝ) ≤ (q.Mfac : ℝ) ^ q.Mfac := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast le_trans (Nat.pow_le_pow_left hMl1Le m_l1) (Nat.pow_le_pow_right hMfac1 hMl1Le)
  have hCollUnique : ∀ (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n),
      f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r →
      ∀ (e₁ e₂ : Fin m_l1), e₁ ≠ e₂ →
        ((candWit f e₁ ∩ candWit f e₂).card ≤ 1) ∧
        (∀ w ∈ candWit f e₁ ∩ candWit f e₂, ∃ x : Fin n × Fin n, w = Sum.inl x) := fun f hfG e₁ e₂ hne => by
    set l₁ := band1LineOfPtDir (s1Dir e₁) (f (s1Slot e₁))
    set l₂ := band1LineOfPtDir (s1Dir e₂) (f (s1Slot e₂))
    have hlNe : l₁ ≠ l₂ := conGeo_band1Line_ne_of_pair_ne hn hm r hfG (Finset.mem_filter.mp (hS1Mem e₁).1).2 (fun h => hne (hS1Inj h))
    have hSub : candWit f e₁ ∩ candWit f e₂ ⊆
        (latticeLinePts l₁.dir l₁.toLatticeIntercept ∩ latticeLinePts l₂.dir l₂.toLatticeIntercept).image Sum.inl := by
      intro w hw; rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
      cases w with
      | inl x =>
        have hx1 : x ∈ latticeLinePts l₁.dir l₁.toLatticeIntercept := by
          rcases Finset.mem_union.mp h1 with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨x', hx', hxEq⟩; rw [← Sum.inl.inj hxEq]
            exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx').1).1
          · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
        have hx2 : x ∈ latticeLinePts l₂.dir l₂.toLatticeIntercept := by
          rcases Finset.mem_union.mp h2 with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨x', hx', hxEq⟩; rw [← Sum.inl.inj hxEq]
            exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx').1).1
          · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
        exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
      | inr tl =>
        exfalso
        have hL1 : tl.2 = l₁ := by
          rcases Finset.mem_union.mp h1 with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨_, _, hC⟩; cases hC
          · rcases Finset.mem_image.mp hV with ⟨_, _, hEq⟩; exact (congrArg Prod.snd (Sum.inr.inj hEq)).symm
        have hL2 : tl.2 = l₂ := by
          rcases Finset.mem_union.mp h2 with hR | hV
          · rcases Finset.mem_image.mp hR with ⟨_, _, hC⟩; cases hC
          · rcases Finset.mem_image.mp hV with ⟨_, _, hEq⟩; exact (congrArg Prod.snd (Sum.inr.inj hEq)).symm
        exact hlNe (hL1.symm.trans hL2)
    refine ⟨le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (card_band1LinePts_inter_ne_le_one hlNe)),
      fun w hw => by rcases Finset.mem_image.mp (hSub hw) with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩
  have hPtNeWit : ∀ fw ∈ I_diag, ∀ j ∈ P_new, ∀ e : Fin m_l1, Sum.inl (fw.1 (midSlot j)) ≠ fw.2 e := fun fw hfw j hj e hEq => by
    have hfG := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    have hwMem : fw.2 e ∈ candWit fw.1 e :=
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).1) e
    rw [← hEq] at hwMem
    rcases Finset.mem_union.mp hwMem with hR | hV
    · rcases Finset.mem_image.mp hR with ⟨x, hx, hxEq⟩
      have hxEq' := Sum.inl.inj hxEq; subst hxEq'
      have hxOnL : fw.1 (midSlot j) ∈ latticeLinePts (band1LineOfPtDir (s1Dir e) (fw.1 (s1Slot e))).dir
          (band1LineOfPtDir (s1Dir e) (fw.1 (s1Slot e))).toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
      have hSlotNe : midSlot j ≠ s1Slot e := fun h => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS1Mem e).1).1).2
        rw [← h, Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hj).2] at hF; cases hF
      exact conGeo_band1Line_ne_of_ne hn hm r hfG hSlotNe (fun ⟨h1, _⟩ => hMidNP j h1) (s1Dir e) hxOnL
    · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
  let IsProperRep (rep : Fin m_l1 → Fin m_l1) : Prop :=
    (∀ e, rep (rep e) = rep e) ∧ (∃ e₂ : Fin m_l1, rep e₂ ≠ e₂)
  let I_rep (rep : Fin m_l1 → Fin m_l1) := I_diag.filter fun fw =>
    (∀ e : Fin m_l1, fw.2 e = fw.2 (rep e)) ∧
    Set.InjOn fw.2 ((Finset.univ : Finset (Fin m_l1)).image rep)
  have hCovRep : I_diag ⊆ ((Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep).biUnion I_rep := by
    intro fw hfw
    have hNotInj := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).2).2
    let rep : Fin m_l1 → Fin m_l1 := fun e =>
      ((Finset.univ : Finset (Fin m_l1)).filter fun e' => fw.2 e' = fw.2 e).min'
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hRepEq : ∀ e, fw.2 (rep e) = fw.2 e := fun e =>
      (Finset.mem_filter.mp (Finset.min'_mem ((Finset.univ : Finset (Fin m_l1)).filter fun e' => fw.2 e' = fw.2 e)
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩)).2
    have hRepLe : ∀ e e', fw.2 e' = fw.2 e → rep e ≤ e' := fun e e' h =>
      Finset.min'_le _ e' (Finset.mem_filter.mpr ⟨Finset.mem_univ e', h⟩)
    have hRepIdem : ∀ e, rep (rep e) = rep e := fun e =>
      le_antisymm (hRepLe (rep e) (rep e) rfl) (hRepLe e (rep (rep e)) ((hRepEq (rep e)).trans (hRepEq e)))
    have hRepProp : ∃ e₂ : Fin m_l1, rep e₂ ≠ e₂ := by
      by_contra hAll; push Not at hAll
      apply hNotInj; intro a b hab
      have h1 : rep a ≤ b := hRepLe a b hab.symm
      have h2 : rep b ≤ a := hRepLe b a hab
      rw [hAll a] at h1; rw [hAll b] at h2; exact le_antisymm h1 h2
    have hRepInj : Set.InjOn fw.2 ((Finset.univ : Finset (Fin m_l1)).image rep) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact le_antisymm (hRepLe a (rep b) (hxy.symm.trans (hRepEq a))) (hRepLe b (rep a) (hxy.trans (hRepEq b)))
    exact Finset.mem_biUnion.mpr ⟨rep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRepIdem, hRepProp⟩,
      Finset.mem_filter.mpr ⟨hfw, fun e => (hRepEq e).symm, hRepInj⟩⟩
  have hQOp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) *
      ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
    have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
    calc (1 : ℝ) = ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 0 (band3RegionResCell (r.template.region i)) :=
          (Finset.prod_eq_one fun i _ => concreteQSlCell_zero_eq_one hn M_dir RB2 _).symm
      _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
            have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
      _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hBdyLive0 : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2 := by
    cases r <;> simp [st₀, initFullState]
  constructor
  · intro _
    have hPerRep : ∀ rep : Fin m_l1 → Fin m_l1, IsProperRep rep →
        (∑ fw ∈ I_rep rep, ∏ a ∈ edgeOf fw, pCoord a) ≤
          (((2 : ℝ) ^ (2 * p.Mstk + 1)) * (K_fac ^ q.Mfac) * B_pt * (1 / (n : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := fun rep hRep => by
      set E_rep := (Finset.univ : Finset (Fin m_l1)).image rep
      rcases hRep.2 with ⟨e₂, he₂Ne⟩
      set e₁ := rep e₂
      have he₁Mem : e₁ ∈ E_rep := Finset.mem_image_of_mem rep (Finset.mem_univ e₂)
      have hProdEq : ∀ (fw) (hfw : fw ∈ I_rep rep),
          (∏ a ∈ edgeOf fw, pCoord a) =
            (∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1))) ((Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).2.1 j.1 j.2))) *
            (∏ e ∈ E_rep.attach, pCoord (coordOf (fw.2 e.1) ((Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).2.2 e.1))) := fun fw hfw => by
        rcases Finset.mem_filter.mp hfw with ⟨hfwD, hFEq, hFInj⟩
        rcases (Finset.mem_filter.mp hfwD).2 with ⟨hPAct, hWAct⟩
        have hfG := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfwD).1).1
        have hInjF := (Finset.mem_filter.mp hfG).2.1
        have hU : (Finset.univ : Finset α).Nonempty := ⟨coordOf (fw.2 e₁) (hWAct e₁), Finset.mem_univ _⟩
        let imgP := P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) =>
          coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) (hPAct j.1 j.2)
        let imgE := E_rep.attach.image fun e => coordOf (fw.2 e.1) (hWAct e.1)
        have hEqEd : edgeOf fw = imgP ∪ imgE := by
          ext a; dsimp only [edgeOf]; rw [dif_pos hU]
          simp only [Finset.mem_union, imgP, imgE, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨j, hjA, rfl⟩ | ⟨e, heA, rfl⟩)
            · left; rw [dif_pos hjA]; exact ⟨j, rfl⟩
            · right; rw [dif_pos heA]
              refine ⟨⟨rep e, Finset.mem_image_of_mem rep (Finset.mem_univ e)⟩, ?_⟩
              exact coordOf_congr coordOf _ _ (hFEq e).symm
          · rintro (⟨j, rfl⟩ | ⟨e, rfl⟩)
            · left; exact ⟨j, hPAct j.1 j.2, by rw [dif_pos (hPAct j.1 j.2)]⟩
            · right; exact ⟨e.1, hWAct e.1, by rw [dif_pos (hWAct e.1)]⟩
        have hDisjPE : Disjoint imgP imgE := Finset.disjoint_left.mpr fun a h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
          exact hPtNeWit fw hfwD j.1 j.2 e.1 (hCoordInj _ _ hEq).symm
        rw [hEqEd, Finset.prod_union hDisjPE]
        congr 1
        · rw [Finset.prod_image]; intro a _ b _ h; exact Subtype.ext (hMidInj (hInjF (Sum.inl.inj (hCoordInj _ _ h))))
        · rw [Finset.prod_image]; intro a _ b _ h; exact Subtype.ext (hFInj a.2 b.2 (hCoordInj _ _ h))
      have hPerF : ∀ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
          (∑ fw ∈ (I_rep rep).filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a) ≤
            (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
            (B_pt / (n : ℝ)) *
            (∏ e ∈ E_rep.erase e₁, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) := fun f hfG => by
        by_cases hFEmp : (I_rep rep).filter (fun fw => fw.1 = f) = ∅
        · rw [hFEmp, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (by positivity))
            (Finset.prod_nonneg fun e _ => mul_nonneg (by linarith) (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le)
        · obtain ⟨fw₁, hfw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
          have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
          set cPt : ℝ := ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))
          have hcPt0 : 0 ≤ cPt := Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
          let actCand : Fin m_l1 → Finset (SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) := fun e =>
            (candWit f e).filter (seqGridWitActive spec st₀ A_win)
          let collSet := (candWit f e₁ ∩ candWit f e₂).filter (seqGridWitActive spec st₀ A_win)
          have hCollSum : (∑ w ∈ collSet.attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) ≤ B_pt / (n : ℝ) := by
            have hC1 : collSet.card ≤ 1 := le_trans (Finset.card_filter_le _ _) (hCollUnique f hfG e₁ e₂ he₂Ne).1
            calc ∑ w ∈ collSet.attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)
                ≤ ∑ _w ∈ collSet.attach, (B_pt / (n : ℝ)) := Finset.sum_le_sum fun w _ => by
                  rcases (hCollUnique f hfG e₁ e₂ he₂Ne).2 w.1 (Finset.mem_filter.mp w.2).1 with ⟨x, hxEq⟩
                  have hAct := (Finset.mem_filter.mp w.2).2
                  have hEqC : coordOf w.1 hAct = coordOf (Sum.inl x) (hxEq ▸ hAct) := coordOf_congr coordOf _ _ hxEq
                  rw [hEqC]; exact hPtMax x _
              _ = (collSet.card : ℝ) * (B_pt / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              _ ≤ 1 * (B_pt / (n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC1) (by positivity)
              _ = B_pt / (n : ℝ) := one_mul _
          have h1Mem : fw₁.2 e₁ ∈ collSet := by
            rcases Finset.mem_filter.mp hfw₁ with ⟨hfw₁R, hfw₁Eq⟩
            rcases Finset.mem_filter.mp hfw₁R with ⟨hfw₁D, hFEq1, _⟩
            have hW1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw₁D).1).2).1)
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨by have := hW1 e₁; rwa [hfw₁Eq] at this,
              by have := hW1 e₂; rw [hfw₁Eq, hFEq1 e₂] at this; exact this⟩, (Finset.mem_filter.mp hfw₁D).2.2 e₁⟩
          have hRestMem : ∀ e : Fin m_l1, fw₁.2 e ∈ actCand e := fun e => by
            rcases Finset.mem_filter.mp hfw₁ with ⟨hfw₁R, hfw₁Eq⟩
            have hfw₁D := (Finset.mem_filter.mp hfw₁R).1
            exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw₁D).1).2).1) e; rwa [hfw₁Eq] at this,
              (Finset.mem_filter.mp hfw₁D).2.2 e⟩
          let W_dom : Finset ({w // w ∈ collSet} × ((e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}) → {w // w ∈ actCand e.1})) :=
            collSet.attach ×ˢ Finset.univ
          let proj : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
              {w // w ∈ collSet} × ((e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}) → {w // w ∈ actCand e.1}) := fun fw =>
            if h : fw ∈ (I_rep rep).filter (fun fw => fw.1 = f) then
              (⟨fw.2 e₁, by
                  rcases Finset.mem_filter.mp h with ⟨hR, hEq⟩
                  rcases Finset.mem_filter.mp hR with ⟨hD, hFEq, _⟩
                  have hW := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hD).1).2).1)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨by have := hW e₁; rwa [hEq] at this,
                    by have := hW e₂; rw [hEq, hFEq e₂] at this; exact this⟩, (Finset.mem_filter.mp hD).2.2 e₁⟩⟩,
               fun e => ⟨fw.2 e.1, by
                  rcases Finset.mem_filter.mp h with ⟨hR, hEq⟩
                  have hD := (Finset.mem_filter.mp hR).1
                  exact Finset.mem_filter.mpr ⟨by have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hD).1).2).1) e.1; rwa [hEq] at this,
                    (Finset.mem_filter.mp hD).2.2 e.1⟩⟩)
            else (⟨fw₁.2 e₁, h1Mem⟩, fun e => ⟨fw₁.2 e.1, hRestMem e.1⟩)
          have hProjInj : Set.InjOn proj ((I_rep rep).filter (fun fw => fw.1 = f)) := by
            intro a ha b hb hPEq
            have ha' : a ∈ (I_rep rep).filter (fun fw => fw.1 = f) := ha
            have hb' : b ∈ (I_rep rep).filter (fun fw => fw.1 = f) := hb
            rcases Finset.mem_filter.mp ha' with ⟨haR, haEq⟩
            rcases Finset.mem_filter.mp hb' with ⟨hbR, hbEq⟩
            have haF := (Finset.mem_filter.mp haR).2.1; have hbF := (Finset.mem_filter.mp hbR).2.1
            refine Sigma.ext (haEq.trans hbEq.symm) (heq_of_eq ?_)
            funext e; rw [haF e, hbF e]
            by_cases hE1 : rep e = e₁
            · rw [hE1]
              have h1 := congrArg (fun x => x.1.1) hPEq
              dsimp only [proj] at h1; rwa [dif_pos ha', dif_pos hb'] at h1
            · have hMem : rep e ∈ E_rep.erase e₁ := Finset.mem_erase.mpr ⟨hE1, Finset.mem_image_of_mem rep (Finset.mem_univ e)⟩
              have h2 := congrArg (fun x => (x.2 ⟨rep e, hMem⟩).1) hPEq
              dsimp only [proj] at h2; rwa [dif_pos ha', dif_pos hb'] at h2
          have hTermLe : ∀ fw ∈ (I_rep rep).filter (fun fw => fw.1 = f),
              (∏ a ∈ edgeOf fw, pCoord a) ≤
                cPt * (pCoord (coordOf (proj fw).1.1 (Finset.mem_filter.mp (proj fw).1.2).2) *
                  ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, pCoord (coordOf ((proj fw).2 e).1 (Finset.mem_filter.mp ((proj fw).2 e).2).2)) := fun fw hfw => by
            rcases Finset.mem_filter.mp hfw with ⟨hR, hEq⟩
            rw [hProdEq fw hR]
            have hP1 : (∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (fw.1 (midSlot j.1)))
                ((Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.1 j.1 j.2))) ≤ cPt := by
              dsimp only [cPt]; rw [← Finset.prod_attach P_new]
              refine Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ => ?_
              have hMC : fw.1 (midSlot j.1) ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (midSlot j.1))) := by
                rw [hEq]; exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1))
              exact hPtFac j.1 (Finset.mem_filter.mp j.2).2 (fw.1 (midSlot j.1)) _ hMC
            have hE2 : (∏ e ∈ E_rep.attach, pCoord (coordOf (fw.2 e.1) ((Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.2 e.1))) =
                pCoord (coordOf (proj fw).1.1 (Finset.mem_filter.mp (proj fw).1.2).2) *
                  ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, pCoord (coordOf ((proj fw).2 e).1 (Finset.mem_filter.mp ((proj fw).2 e).2).2) := by
              rw [← Finset.univ_eq_attach]
              have hSpl := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (s := (Finset.univ : Finset {e // e ∈ E_rep})) (Finset.mem_univ (⟨e₁, he₁Mem⟩ : {e // e ∈ E_rep}))
                (fun e : {e // e ∈ E_rep} => pCoord (coordOf (fw.2 e.1) ((Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.2 e.1)))
              rw [hSpl]; congr 1
              · have h1Eq : (proj fw).1.1 = fw.2 e₁ := by simp only [proj, hfw, ↓reduceDIte]
                congr 1; exact coordOf_congr coordOf _ _ h1Eq.symm
              · refine Finset.prod_bij (fun e he => ⟨e.1, Finset.mem_erase.mpr ⟨fun h =>
                    (Finset.mem_sdiff.mp he).2 (Finset.mem_singleton.mpr (Subtype.ext h)), e.2⟩⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a _ b _ h; have he := congrArg Subtype.val h; exact Subtype.ext he
                · intro b _; refine ⟨⟨b.1, (Finset.mem_erase.mp b.2).2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                    Finset.notMem_singleton.mpr fun h => (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h)⟩, rfl⟩
                · intro e he
                  have heNe : e.1 ≠ e₁ := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_singleton.mpr (Subtype.ext h))
                  have h2Eq : ((proj fw).2 ⟨e.1, Finset.mem_erase.mpr ⟨heNe, e.2⟩⟩).1 = fw.2 e.1 := by simp only [proj, hfw, ↓reduceDIte]
                  congr 1; exact coordOf_congr coordOf _ _ h2Eq.symm
            rw [hE2]
            exact mul_le_mul_of_nonneg_right hP1 (mul_nonneg (hp0 _) (Finset.prod_nonneg fun _ _ => hp0 _))
          calc ∑ fw ∈ (I_rep rep).filter (fun fw => fw.1 = f), ∏ a ∈ edgeOf fw, pCoord a
              ≤ cPt * ∑ fw ∈ (I_rep rep).filter (fun fw => fw.1 = f),
                  (pCoord (coordOf (proj fw).1.1 (Finset.mem_filter.mp (proj fw).1.2).2) *
                    ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, pCoord (coordOf ((proj fw).2 e).1 (Finset.mem_filter.mp ((proj fw).2 e).2).2)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hTermLe
            _ = cPt * ∑ g ∈ ((I_rep rep).filter (fun fw => fw.1 = f)).image proj,
                  (pCoord (coordOf g.1.1 (Finset.mem_filter.mp g.1.2).2) *
                    ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, pCoord (coordOf (g.2 e).1 (Finset.mem_filter.mp (g.2 e).2).2)) := by
                rw [Finset.sum_image (fun a ha b hb h => hProjInj ha hb h)]
            _ ≤ cPt * ∑ g ∈ W_dom,
                  (pCoord (coordOf g.1.1 (Finset.mem_filter.mp g.1.2).2) *
                    ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, pCoord (coordOf (g.2 e).1 (Finset.mem_filter.mp (g.2 e).2).2)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hp0 _) (Finset.prod_nonneg fun _ _ => hp0 _))) hcPt0
                intro g hg; rcases Finset.mem_image.mp hg with ⟨fw, _, rfl⟩
                exact Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩
            _ = cPt * ((∑ w ∈ collSet.attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) *
                  ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, ∑ w ∈ (actCand e.1).attach, pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) := by
                congr 1; dsimp only [W_dom]
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun w _ => ?_
                dsimp only
                let g := fun y : ((e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}) → {w // w ∈ actCand e.1}) =>
                  ∏ e, pCoord (coordOf (y e).1 (Finset.mem_filter.mp (y e).2).2)
                refine (Finset.mul_sum Finset.univ g (pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2))).symm.trans ?_
                apply congrArg (fun v : ℝ => pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) * v)
                exact (Fintype.prod_sum (fun (e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}) (w : {w // w ∈ actCand e.1}) =>
                  pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2))).symm
            _ ≤ cPt * ((B_pt / (n : ℝ)) *
                  ∏ e : {e : Fin m_l1 // e ∈ E_rep.erase e₁}, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e.1))) (s1Dir e.1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hCollSum
                  (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hp0 _) fun e _ => hWitSum e.1 f hfG)
                  (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp0 _) (by positivity)) hcPt0
            _ = _ := by
                rw [Finset.prod_coe_sort (E_rep.erase e₁) (fun e => K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))]
                ring
      let S_keep := (E_rep.erase e₁).image (fun e : Fin m_l1 => (⟨s1Slot e, s1Dir e⟩ : Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0))
      have hSKeepSub : S_keep ⊆ S1 := Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ _)) hS1ImgSub
      have hInvE := hInvProd.2.2 ∅ (S1 \ S_keep) (Finset.empty_subset _) Finset.sdiff_subset
      rw [Finset.prod_empty, one_mul] at hInvE
      have hKeepBeta : (∏ e ∈ E_rep.erase e₁, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) ≤
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) * B_inv := by
        have hEq1 : (∏ e ∈ E_rep.erase e₁, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
            ∏ e ∈ S_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 := by
          dsimp only [S_keep]; rw [Finset.prod_image (fun a _ b _ h => hInjS1 h)]
        have hSpl : (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
            (∏ e ∈ S_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) *
            (∏ e ∈ S1 \ S_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSKeepSub]
        have hMPos : 0 < ∏ e ∈ S1 \ S_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 :=
          Finset.prod_pos fun e he => hInvProd.2.1 e (Finset.sdiff_subset he)
        rw [hEq1, show (∏ e ∈ S_keep, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) =
            (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) *
            (∏ e ∈ S1 \ S_keep, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) by
              rw [hSpl, Finset.prod_div_distrib, Finset.prod_const_one]; field_simp [hMPos.ne']]
        exact mul_le_mul_of_nonneg_left hInvE (Finset.prod_nonneg fun e he => (hInvProd.2.1 e he).le)
      have hKPow : (K_fac ^ P_new.card) * (K_fac ^ (E_rep.erase e₁).card) ≤ K_fac ^ q.Mfac := by
        rw [← pow_add]; exact pow_le_pow_right₀ hKfac1 (by
          have : (E_rep.erase e₁).card ≤ m_l1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]); omega)
      have hCovF : I_rep rep ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).biUnion fun f => (I_rep rep).filter (fun fw => fw.1 = f) :=
        fun fw hfw => Finset.mem_biUnion.mpr ⟨fw.1, (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1, Finset.mem_filter.mpr ⟨hfw, rfl⟩⟩
      have hPlDiv : (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) =
          (K_fac ^ P_new.card) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) := by
        rw [hPlEq, Finset.prod_const, Finset.card_image_of_injective _ hMidInj,
            Finset.prod_image (f := fun i => concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) hMidInj.injOn]
        have hEach : ∀ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) =
            (K_fac * ((1 : ℝ) / (n : ℝ))) * concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) :=
          fun _ _ => by ring
        rw [Finset.prod_congr rfl hEach, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
      calc ∑ fw ∈ I_rep rep, ∏ a ∈ edgeOf fw, pCoord a
          ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
              ((∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ))) *
              (B_pt / (n : ℝ)) *
              (∏ e ∈ E_rep.erase e₁, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovF fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
            refine le_trans (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _) ?_
            calc _ ≤ ∑ _f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _ := Finset.sum_le_sum hPerF
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K_fac ^ P_new.card) * (K_fac ^ (E_rep.erase e₁).card)) * (B_pt * (1 / (n : ℝ))) *
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))) *
              ((∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
                (∏ e ∈ E_rep.erase e₁, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e))) := by
            have hEB : (∏ e ∈ E_rep.erase e₁, K_fac * concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) =
                K_fac ^ (E_rep.erase e₁).card * ∏ e ∈ E_rep.erase e₁, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
            rw [hPlDiv, hEB, show B_pt / (n : ℝ) = B_pt * (1 / (n : ℝ)) by ring]; ring
        _ ≤ (K_fac ^ q.Mfac) * (B_pt * (1 / (n : ℝ))) *
              ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) *
                  ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)))) *
              (P_fac * B_inv) := by
            have h1 : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) ≤
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                  (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                  ((2 : ℝ) ^ (2 * p.Mstk + 1) *
                    ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) := by
              have hA := mul_le_mul_of_nonneg_right (show ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) ≤
                ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r by linarith)
                (Finset.prod_nonneg fun _ _ => by positivity : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ))
              have hInvN0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
              have hB := mul_le_mul_of_nonneg_left hQOp (mul_nonneg (add_nonneg (Nat.cast_nonneg (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card) hFl0) hInvN0)
              linarith
            have h2 : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
                (∏ e ∈ E_rep.erase e₁, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region (s1Slot e))) (s1Dir e)) ≤ P_fac * B_inv := by
              have hRhoPl0 : 0 ≤ ∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i)) :=
                Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) k_eval _
              have hM := mul_le_mul_of_nonneg_left hKeepBeta hRhoPl0
              dsimp only [P_fac]; linarith only [hM]
            have hKB0 : 0 ≤ (K_fac ^ q.Mfac) * (B_pt * (1 / (n : ℝ))) := by positivity
            have hRhs1NN : 0 ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
                (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                ((2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
              mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) (Finset.prod_nonneg fun _ _ => by positivity))
                (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            have hM1 := mul_le_mul (mul_le_mul_of_nonneg_right hKPow (by positivity)) h1
              (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) hKB0
            have hM2 := mul_le_mul hM1 h2
              (mul_nonneg (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
                (Finset.prod_nonneg fun e _ => (hInvProd.2.1 ⟨s1Slot e, s1Dir e⟩ (Finset.mem_sigma.mpr ⟨(hS1Mem e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS1Mem e).2⟩⟩)).le))
              (mul_nonneg hKB0 hRhs1NN)
            linarith only [hM2]
        _ = _ := by unfold conResVScale; ring
    calc ∑ fw ∈ I_diag, ∏ a ∈ edgeOf fw, pCoord a
        ≤ ∑ rep ∈ (Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep, ∑ fw ∈ I_rep rep, ∏ a ∈ edgeOf fw, pCoord a :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovRep fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
            (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
      _ ≤ ∑ _rep ∈ (Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep, _ :=
          Finset.sum_le_sum fun rep hrep => hPerRep rep (Finset.mem_filter.mp hrep).2
      _ = ((((Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep).card : ℝ)) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q.Mfac : ℝ) ^ q.Mfac) * _ :=
          mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hRepCard)
            (mul_nonneg (by positivity) (mul_nonneg hPfacPos.le hVSNN))
      _ = _ := by ring
  · intro hANE
    have hPerRep : ∀ rep : Fin m_l1 → Fin m_l1, IsProperRep rep →
        (∑ fw ∈ (I_rep rep).filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a) ≤
          (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            C_pin0 * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := fun rep hRep => by
      set E_rep := (Finset.univ : Finset (Fin m_l1)).image rep
      let eEq := E_rep.equivFin
      let m' := E_rep.card
      let s1Slot' : Fin m' → Fin (2 * r.pathLen + 1) := fun i => s1Slot (eEq.symm i).1
      let s1Dir' : Fin m' → PaperBand1DirIdx p.R0 := fun i => s1Dir (eEq.symm i).1
      have hS1Mem' : ∀ i : Fin m', s1Slot' i ∈ r.freeOpenSlots ∧ r.template.sig (s1Slot' i) (s1Dir' i) = true :=
        fun i => hS1Mem (eEq.symm i).1
      have hS1Inj' : Function.Injective (fun i => (s1Slot' i, s1Dir' i)) := fun a b h =>
        eEq.symm.injective (Subtype.ext (hS1Inj h))
      have hB := con_base_partialExpect_nonempty_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
        hCstk1 zero_le_one q hQD (by unfold initFullState; exact stateInvariant_init n) (by simp [initFullState])
        hHS0 hStk1_0 hPreExt0 (conTierBoundAt_initFullState hn hm) hQSlLo hMomMicro hMomBdy hQSlWin hMLo hMHi
        r hBdyLive0 ∅ P_new (by simp [P_new]) (Finset.disjoint_empty_left _) (fun i hi _ => hLive i hi) A_win coordOf hCoordInj
        s1Slot' s1Dir' hS1Mem' hS1Inj' (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r)
        (fun f hf => Finset.mem_filter.mpr ⟨hf, fun i _ => by unfold IsSlotActiveAt; simp [initFullState]⟩)
        pCoord hp0 hKfac1 (fun j hj x hxA hxC => by
          rw [concreteQSlCell_zero_eq_one, div_one]; exact hPtFac j (Finset.mem_filter.mp hj).2 x hxA hxC)
        (fun i f hf => hWitSum (eEq.symm i).1 f hf) hBinv1 hInvProd A hANE
      let mapFW : (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m_l1 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) →
          (Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin m' → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) :=
        fun fw => ⟨fw.1, fun i => fw.2 (eEq.symm i).1⟩
      have hMapInj : Set.InjOn mapFW ((I_rep rep).filter (fun fw => A ⊆ edgeOf fw)) := by
        intro a ha b hb hEq
        have haF := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
        have hbF := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
        refine Sigma.ext (by simpa [mapFW] using congrArg Sigma.fst hEq) (heq_of_eq ?_)
        funext e; rw [haF e, hbF e]
        have hMem : rep e ∈ E_rep := Finset.mem_image_of_mem rep (Finset.mem_univ e)
        have hW : (mapFW a).2 (eEq ⟨rep e, hMem⟩) = (mapFW b).2 (eEq ⟨rep e, hMem⟩) := by rw [hEq]
        simpa [mapFW] using hW
      have hEdgeEq : ∀ fw ∈ (I_rep rep).filter (fun fw => A ⊆ edgeOf fw),
          edgeOf fw =
            (P_new.attach.filter (fun j => (mapFW fw).1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : (mapFW fw).1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then
                  coordOf (Sum.inl ((mapFW fw).1 (midSlot j.1))) h else hANE.choose) ∪
            ((Finset.univ : Finset (Fin m')).filter (fun i => seqGridWitActive spec st₀ A_win ((mapFW fw).2 i))).image
              (fun i => if h : seqGridWitActive spec st₀ A_win ((mapFW fw).2 i) then
                  coordOf ((mapFW fw).2 i) h else hANE.choose) := fun fw hfw => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1 with ⟨hfwD, hFEq, _⟩
        rcases (Finset.mem_filter.mp hfwD).2 with ⟨hPAct, hWAct⟩
        have hU : (Finset.univ : Finset α).Nonempty := ⟨hANE.choose, Finset.mem_univ _⟩
        ext a; dsimp only [edgeOf, mapFW]; rw [dif_pos hU]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩)
          · left; exact ⟨j, hj, by rw [dif_pos hj, dif_pos hj]⟩
          · right; rw [dif_pos he]
            have hMem : rep e ∈ E_rep := Finset.mem_image_of_mem rep (Finset.mem_univ e)
            refine ⟨eEq ⟨rep e, hMem⟩, by simpa using hWAct (rep e), ?_⟩
            have hW' := hFEq e; simp only [Equiv.symm_apply_apply]; rw [dif_pos (hWAct (rep e))]
            exact coordOf_congr coordOf _ _ hW'.symm
        · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
          · left; exact ⟨j, hj, by rw [dif_pos hj, dif_pos hj]⟩
          · right; rw [dif_pos hi]; exact ⟨(eEq.symm i).1, hi, by rw [dif_pos hi]⟩
      refine le_trans ?_ hB
      have hSumEq : (∑ fw ∈ (I_rep rep).filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a) =
          ∑ fw' ∈ ((I_rep rep).filter (fun fw => A ⊆ edgeOf fw)).image mapFW,
            ∏ a ∈ ((P_new.attach.filter (fun j => fw'.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
              (fun (j : {x // x ∈ P_new}) => if h : fw'.1 (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then
                  coordOf (Sum.inl (fw'.1 (midSlot j.1))) h else hANE.choose) ∪
              ((Finset.univ : Finset (Fin m')).filter (fun i => seqGridWitActive spec st₀ A_win (fw'.2 i))).image
                (fun i => if h : seqGridWitActive spec st₀ A_win (fw'.2 i) then
                    coordOf (fw'.2 i) h else hANE.choose)) \ A, pCoord a := by
        rw [Finset.sum_image (fun a ha b hb h => hMapInj ha hb h)]
        exact Finset.sum_congr rfl fun fw hfw => by rw [hEdgeEq fw hfw]
      rw [hSumEq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
      intro fw' hfw'; rcases Finset.mem_image.mp hfw' with ⟨fw, hfw, rfl⟩
      rcases Finset.mem_filter.mp hfw with ⟨hfwR, hASub⟩
      rcases Finset.mem_filter.mp hfwR with ⟨hfwD, _, hFInj⟩
      rcases Finset.mem_filter.mp hfwD with ⟨hSig, hPAct, hWAct⟩
      rcases Finset.mem_sigma.mp hSig with ⟨hfG, hwPi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hfG, mem_distinctWitTuples_iff.mpr ⟨
        Fintype.mem_piFinset.mpr fun i => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwPi).1) (eEq.symm i).1,
        fun i₁ i₂ h => eEq.symm.injective (Subtype.ext (hFInj (eEq.symm i₁).2 (eEq.symm i₂).2 h))⟩⟩,
        ⟨hPAct, fun i => hWAct (eEq.symm i).1⟩⟩, fun a ha => by have h1 := hASub ha; rw [hEdgeEq fw hfw] at h1; exact h1⟩
    have hCovFilt : I_diag.filter (fun fw => A ⊆ edgeOf fw) ⊆
        ((Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep).biUnion fun rep =>
          (I_rep rep).filter (fun fw => A ⊆ edgeOf fw) := by
      intro fw hfw; rcases Finset.mem_filter.mp hfw with ⟨hfwD, hASub⟩
      rcases Finset.mem_biUnion.mp (hCovRep hfwD) with ⟨rep, hrep, hfwR⟩
      exact Finset.mem_biUnion.mpr ⟨rep, hrep, Finset.mem_filter.mpr ⟨hfwR, hASub⟩⟩
    calc ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a
        ≤ ∑ rep ∈ (Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep,
            ∑ fw ∈ (I_rep rep).filter (fun fw => A ⊆ edgeOf fw), ∏ a ∈ edgeOf fw \ A, pCoord a :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovFilt fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
            (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
      _ ≤ ∑ _rep ∈ (Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep, _ :=
          Finset.sum_le_sum fun rep hrep => hPerRep rep (Finset.mem_filter.mp hrep).2
      _ = ((((Finset.univ : Finset (Fin m_l1 → Fin m_l1)).filter IsProperRep).card : ℝ)) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q.Mfac : ℝ) ^ q.Mfac) * _ :=
          mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hRepCard)
            (mul_nonneg (by positivity) (mul_nonneg hPfacPos.le hVSNN))
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
/-- **PROMOTION POLYNOMIAL `H_hi 2` (`I_prom`, `k₀ > 0`, `m_l1 = 0`) `partialExpect` BOUND FOR `ConResIdx` (`con_prom_partialExpect_le`)**:
    Polymorphic across ALL `M_aux ≤ M ≤ M_stk`! At `A = ∅`, saves `B_wit = O(m_eff / n)`; at `A.Nonempty`,
    uses `seqGrid_partialExpect_singleExtra_any` + `con_base_partialExpect_nonempty_le` + `card_conBase_band1_pin_le`
    to save `1 / RB2` against `B_inv`! -/
theorem con_prom_partialExpect_le
    {n M_dir RB2 R_bdy m_micro D₀ M k₀ k_eval m₁ : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    {C_con C_stk1 : ℝ} (hCcon : 0 ≤ C_con) (hCstk1 : 0 ≤ C_stk1)
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k₀ st₀.toProcessState)
    (hDisj0 : Disjoint st₀.openSet st₀.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k₀ st₀)
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k₀ st₀)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hQSlWin : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (1 / 2 : ℝ) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k_eval c)
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st₀.placed ∧ z ∉ st₀.placed
      | .tier1 L₁ z _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st₀.placed
      | .tier2 L₁ L₂ _ => (st₀.placed ∩ bdyLinePts L₁).card < 2 ∧ (st₀.placed ∩ bdyLinePts L₂).card < 2)
    (P_old P_new : Finset (Fin r.pathLen))
    (hPartP : P_old ∪ P_new = Finset.univ.filter (fun j : Fin r.pathLen => r.template.midPlaced j = true))
    (hDisjP : Disjoint P_old P_new)
    (hLive : ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    {α : Type*} [Fintype α] [DecidableEq α]
    (coordOf : (w : SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁) →
      seqGridWitActive (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win w → α)
    (hCoordInj : ∀ {w₁ w₂} (h₁ : _) (h₂ : _), coordOf w₁ h₁ = coordOf w₂ h₂ → w₁ = w₂)
    (Base : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hBaseSub : Base ⊆ (conResGeo (by omega) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      fun f => ∀ i : Fin (2 * r.pathLen + 1), ¬ r.isPinnedSlot i → IsSlotActiveAt st₀ P_old i (f i))
    (pCoord : α → ℝ) (hp0 : ∀ a, 0 ≤ pCoord a)
    {K_fac B_wit : ℝ} (hKfac1 : 1 ≤ K_fac) (hBwit0 : 0 ≤ B_wit)
    (hPtFac : ∀ (j : Fin r.pathLen), j ∈ P_new → ∀ (x : Fin n × Fin n)
      (hxA : x ∈ seqGridActiveOpen (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win),
      x ∈ paperRefinedCellPts (by omega) certScheduleBaseActual.R0 M_dir (band3RegionResCell (r.template.region (midSlot j))) →
      pCoord (coordOf (Sum.inl x) hxA) ≤
        K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
          concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))
    (hWitSumLe : ∀ (l : PaperBand1LineIdx n certScheduleBaseActual.R0) (excl : Finset (Fin n × Fin n)),
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (∑ w ∈ ((seqGridCandWit spec st₀ m₁ l excl).filter (seqGridWitActive spec st₀ A_win)).attach,
        pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) ≤ B_wit)
    {c_old B_inv : ℝ} (hcOldPos : 0 < c_old) (hcOld1 : c_old ≤ 1) (hBinv1 : 1 ≤ B_inv)
    (hOldGe : ∀ j ∈ P_old, c_old ≤ concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))))
    (hS1Ge : ∀ (i : Fin (2 * r.pathLen + 1)), i ∈ r.freeOpenSlots →
      ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = true →
        c_old ≤ concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region i)) d)
    (hInvProd :
      let S1 := r.freeOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r.template.sig i d = true
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r.pathLen + 1))) (S1_sub : Finset (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx certScheduleBaseActual.R0)),
        P_sub ⊆ r.template.placedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2) ≤ B_inv))
    (A : Finset α) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let S1 := r.freeOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true
    let BaseAct := Base.filter fun f => ∀ j ∈ P_new, f (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win
    let I_prom := (S1 ×ˢ BaseAct).sigma fun ef =>
      (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir ef.1.2 (ef.2 ef.1.1)) {ef.2 ef.1.1}).filter (seqGridWitActive spec st₀ A_win)
    let edgeProm : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
        SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → Finset α := fun x =>
      if hU : (Finset.univ : Finset α).Nonempty then
        (if hw : seqGridWitActive spec st₀ A_win x.2 then {coordOf x.2 hw} else ∅) ∪
        (P_new.attach.filter (fun j => x.1.2 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
          (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => if h : x.1.2 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
              coordOf (Sum.inl (x.1.2 (midSlot (m := r.pathLen) j.1))) h else hU.choose)
      else ∅
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    let P_fac : ℝ :=
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
      (∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)
    (A = ∅ →
      (∑ x ∈ I_prom, ∏ a ∈ edgeProm x, pCoord a) ≤
        ((q.Mfac : ℝ) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac) * B_wit) *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) ∧
    (A.Nonempty →
      (∑ x ∈ I_prom.filter (fun x => A ⊆ edgeProm x), ∏ a ∈ edgeProm x \ A, pCoord a) ≤
        ((q.Mfac : ℝ) * ((A.card : ℝ) + 1) * (1 + B_wit) *
          ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
          C_pin * (1 / (RB2 : ℝ)) * B_inv) *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) := by
  intro hn p D spec S1 BaseAct I_prom edgeProm C_pin P_fac
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hKfac0 : 0 ≤ K_fac := by linarith
  have hBinv0 : 0 ≤ B_inv := by linarith
  have hCpin0 : 0 ≤ C_pin := le_trans (by have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
  have hPfacPos : 0 < P_fac :=
    mul_pos (Finset.prod_pos fun i hi => hInvProd.1 i hi) (Finset.prod_pos fun e he => hInvProd.2.1 e he)
  have hPathLe : r.pathLen ≤ p.Mstk := by dsimp only [p] at *; cases r <;> dsimp [ConResIdx.pathLen] <;> omega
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
  have hS1CardLe : (S1.card : ℝ) ≤ (q.Mfac : ℝ) := by
    have hEq : S1.card = r.freeState1Count := by dsimp only [S1]; rw [Finset.card_sigma]; rfl
    rw [hEq]; exact_mod_cast le_trans (Nat.le_add_left _ _) (conRes_fac_le_Mfac q hQD hMHi r)
  have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
  have hVSNN : 0 ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
    unfold conResVScale
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card])
      (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hExtraDisj : ∀ x ∈ I_prom, ∀ j ∈ P_new, Sum.inl (x.1.2 (midSlot j)) ≠ x.2 := fun x hx j hj hEq => by
    rcases Finset.mem_sigma.mp hx with ⟨hEF, hwM⟩
    rcases Finset.mem_product.mp hEF with ⟨heS1, hfAct⟩
    have hfB := (Finset.mem_filter.mp hfAct).1
    have hfG := (Finset.mem_filter.mp (hBaseSub hfB)).1
    have hwC := (Finset.mem_filter.mp hwM).1; rw [← hEq] at hwC
    rcases Finset.mem_union.mp hwC with hR | hV
    · rcases Finset.mem_image.mp hR with ⟨u, hu, huEq⟩
      have huEq' := Sum.inl.inj huEq; subst huEq'
      have huOnL : x.1.2 (midSlot j) ∈ latticeLinePts (band1LineOfPtDir x.1.1.2 (x.1.2 x.1.1.1)).dir
          (band1LineOfPtDir x.1.1.2 (x.1.2 x.1.1.1)).toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
      have hSlotNe : midSlot j ≠ x.1.1.1 := fun h => by
        have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp heS1).1).1).2
        rw [← h, Band3PathTemplateRes.isPlaced_midSlot] at hF
        have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hj; rw [hPartP] at this
        rw [(Finset.mem_filter.mp this).2] at hF; cases hF
      exact conGeo_band1Line_ne_of_ne hn hm r hfG hSlotNe (fun ⟨h1, _⟩ => hMidNP j h1) x.1.1.2 huOnL
    · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
  have hUnpinBase := con_base_unpinned_expect_le (by omega) hm hMHi hCcon q hQD hCon hQSlWin r hBdyLive
    P_old P_new hPartP hDisjP hLive BaseAct (Finset.Subset.trans (Finset.filter_subset _ _) hBaseSub)
    hKfac1 hcOldPos hcOld1 hOldGe hS1Ge
  constructor
  · intro _
    have hPerX : ∀ x ∈ I_prom,
        (∏ a ∈ edgeProm x, pCoord a) ≤
          (if hw : seqGridWitActive spec st₀ A_win x.2 then pCoord (coordOf x.2 hw) else 0) *
          (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
            concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := fun x hx => by
      rcases Finset.mem_sigma.mp hx with ⟨hEF, hwM⟩
      rcases Finset.mem_product.mp hEF with ⟨_, hfAct⟩
      rcases Finset.mem_filter.mp hfAct with ⟨hfB, hfPAct⟩
      have hfG := (Finset.mem_filter.mp (hBaseSub hfB)).1
      have hInjF := (Finset.mem_filter.mp hfG).2.1
      have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
      have hwAct := (Finset.mem_filter.mp hwM).2
      rw [dif_pos hwAct]
      have hU : (Finset.univ : Finset α).Nonempty := ⟨coordOf x.2 hwAct, Finset.mem_univ _⟩
      let imgP := P_new.attach.image fun (j : {j : Fin r.pathLen // j ∈ P_new}) => coordOf (Sum.inl (x.1.2 (midSlot (m := r.pathLen) j.1))) (hfPAct j.1 j.2)
      have hEqEd : edgeProm x = insert (coordOf x.2 hwAct) imgP := by
        ext a; dsimp only [edgeProm]; rw [dif_pos hU, dif_pos hwAct]
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, imgP, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩); exact Or.inl rfl; right; rw [dif_pos hj]; exact ⟨j, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩); exact Or.inl rfl; right; exact ⟨j, hfPAct j.1 j.2, by rw [dif_pos (hfPAct j.1 j.2)]⟩
      have hNotIn : coordOf x.2 hwAct ∉ imgP := fun hM => by
        rcases Finset.mem_image.mp hM with ⟨j, _, hEq⟩
        exact hExtraDisj x hx j.1 j.2 (hCoordInj _ _ hEq)
      rw [hEqEd, Finset.prod_insert hNotIn]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 _)
      have hImgProd : (∏ a ∈ imgP, pCoord a) =
          ∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (x.1.2 (midSlot j.1))) (hfPAct j.1 j.2)) :=
        Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hInjF (Sum.inl.inj (hCoordInj _ _ h)))))
      rw [hImgProd, ← Finset.prod_attach P_new]
      exact Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ =>
        hPtFac j.1 j.2 (x.1.2 (midSlot j.1)) (hfPAct j.1 j.2)
          (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
    calc ∑ x ∈ I_prom, ∏ a ∈ edgeProm x, pCoord a
        ≤ ∑ x ∈ I_prom, (if hw : seqGridWitActive spec st₀ A_win x.2 then pCoord (coordOf x.2 hw) else 0) *
            (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) :=
          Finset.sum_le_sum hPerX
      _ = ∑ ef ∈ S1 ×ˢ BaseAct,
            (∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir ef.1.2 (ef.2 ef.1.1)) {ef.2 ef.1.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
              pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2)) *
            (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
          dsimp only [I_prom]; rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun ef _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_attach]
          congr 1; exact Finset.sum_congr rfl fun w _ => dif_pos (Finset.mem_filter.mp w.2).2
      _ ≤ ∑ _ef ∈ S1 ×ˢ BaseAct, B_wit *
            (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) :=
          Finset.sum_le_sum fun ef _ => mul_le_mul_of_nonneg_right (hWitSumLe _ _)
            (Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le)
      _ = (S1.card : ℝ) * B_wit * ((BaseAct.card : ℝ) *
            (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
              concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ (q.Mfac : ℝ) * B_wit *
            ((((2 : ℝ) ^ (D * (2 * p.Mstk + 1) + 2 * p.Mstk + 1)) * C_con * (K_fac ^ q.Mfac) / (c_old ^ q.Mfac)) *
              (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS1CardLe hBwit0) hUnpinBase
            (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le))
            (by positivity)
      _ = _ := by ring
  · intro hANE
    have hU : (Finset.univ : Finset α).Nonempty := ⟨hANE.choose, Finset.mem_univ _⟩
    have hACard1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hANE)
    let baseEd : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Finset α := fun f =>
      (P_new.attach.filter (fun j => f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
        (fun (j : {x // x ∈ P_new}) => if h : f (midSlot j.1) ∈ seqGridActiveOpen spec st₀ A_win then
            coordOf (Sum.inl (f (midSlot j.1))) h else hU.choose)
    have hBaseNE : ∀ A' : Finset α, A'.Nonempty → A'.card ≤ A.card →
        (∑ f ∈ BaseAct.filter (fun f => A' ⊆ baseEd f), ∏ a ∈ baseEd f \ A', pCoord a) ≤
          (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            C_pin * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := fun A' hA'NE hA'Le => by
      have hB := con_base_partialExpect_nonempty_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
        hCstk1 hCcon q hQD hInv hDisj0 hHS hStk1 hPreExt hCon hQSlLo hMomMicro hMomBdy hQSlWin hMLo hMHi
        r hBdyLive P_old P_new hPartP hDisjP (fun i hi hNP => hLive i (Finset.mem_filter.mp hi).2.1 hNP)
        A_win coordOf hCoordInj (m_l1 := 0) Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun a => Fin.elim0 a)
        BaseAct (Finset.Subset.trans (Finset.filter_subset _ _) (fun f hf =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBaseSub hf)).1, fun i hi =>
            (Finset.mem_filter.mp (hBaseSub hf)).2 i (Finset.mem_filter.mp hi).2.1⟩))
        pCoord hp0 hKfac1 hPtFac (fun e => Fin.elim0 e) hBinv1 hInvProd A' hA'NE
      have hEqSum : (∑ f ∈ BaseAct.filter (fun f => A' ⊆ baseEd f), ∏ a ∈ baseEd f \ A', pCoord a) =
          ∑ fw ∈ ((BaseAct.sigma fun f => distinctWitTuples (fun e : Fin 0 => seqGridCandWit spec st₀ m₁
              (band1LineOfPtDir (Fin.elim0 e) (f (Fin.elim0 e))) {f (Fin.elim0 e)})).filter
              (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧
                (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)))).filter (fun fw => A' ⊆ baseEd fw.1),
            ∏ a ∈ baseEd fw.1 \ A', pCoord a := by
        refine Finset.sum_bij (fun f _ => ⟨f, Fin.elim0⟩) ?_ ?_ ?_ ?_
        · intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfA, hSub⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hfA, mem_distinctWitTuples_iff.mpr
            ⟨Fintype.mem_piFinset.mpr fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩⟩,
            ⟨(Finset.mem_filter.mp hfA).2, fun e => Fin.elim0 e⟩⟩, hSub⟩
        · intro a _ b _ h; exact congrArg Sigma.fst h
        · intro fw hfw; refine ⟨fw.1, Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).1).1,
            (Finset.mem_filter.mp hfw).2⟩, Sigma.ext rfl (heq_of_eq (funext fun e => Fin.elim0 e))⟩
        · intro _ _; rfl
      have hEdSame : ∀ (fw : Σ _ : Fin (2 * r.pathLen + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n p.R0) m₁),
          baseEd fw.1 =
          (P_new.attach.filter (fun j => fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win)).image
            (fun (j : {x // x ∈ P_new}) => if h : fw.1 (midSlot (m := r.pathLen) j.1) ∈ seqGridActiveOpen spec st₀ A_win then
                coordOf (Sum.inl (fw.1 (midSlot (m := r.pathLen) j.1))) h else hA'NE.choose) ∪
          ((Finset.univ : Finset (Fin 0)).filter (fun e => seqGridWitActive spec st₀ A_win (fw.2 e))).image
            (fun e => if h : seqGridWitActive spec st₀ A_win (fw.2 e) then
                coordOf (fw.2 e) h else hA'NE.choose) := fun fw => by
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.image_empty, Finset.union_empty]
        ext a; simp only [baseEd, Finset.mem_image, Finset.mem_filter]
        constructor <;> rintro ⟨j, hj, rfl⟩ <;> exact ⟨j, hj, by rw [dif_pos hj.2, dif_pos hj.2]⟩
      rw [hEqSum]
      have hRewrite : (∑ fw ∈ ((BaseAct.sigma fun f => distinctWitTuples (fun e : Fin 0 => seqGridCandWit spec st₀ m₁
            (band1LineOfPtDir (Fin.elim0 e) (f (Fin.elim0 e))) {f (Fin.elim0 e)})).filter
            (fun fw => (∀ j ∈ P_new, fw.1 (midSlot j) ∈ seqGridActiveOpen spec st₀ A_win) ∧
              (∀ e : Fin 0, seqGridWitActive spec st₀ A_win (fw.2 e)))).filter (fun fw => A' ⊆ baseEd fw.1),
          ∏ a ∈ baseEd fw.1 \ A', pCoord a) ≤
        (((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A'.card : ℝ) ^ q.Mfac) *
          C_pin * (1 / (RB2 : ℝ)) * B_inv) *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
        dsimp only at hB
        refine le_trans (le_of_eq ?_) hB
        refine Finset.sum_congr ?_ fun fw _ => by rw [hEdSame fw]
        ext fw; simp only [Finset.mem_filter]; rw [hEdSame fw]
      refine le_trans hRewrite ?_
      have hPowA : (A'.card : ℝ) ^ q.Mfac ≤ (A.card : ℝ) ^ q.Mfac :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hA'Le) q.Mfac
      have hTail0 : 0 ≤ C_pin * (1 / (RB2 : ℝ)) * B_inv * (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCpin0 (div_nonneg zero_le_one (Nat.cast_nonneg RB2))) hBinv0) (mul_nonneg hPfacPos.le hVSNN)
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowA
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (q.Mfac + 2 * p.Mstk + 2)) (pow_nonneg hKfac0 q.Mfac))) hTail0
      linarith only [hM]
    have hPerE : ∀ e₀ ∈ S1,
        (∑ x ∈ (I_prom.filter (fun x => x.1.1 = e₀)).filter (fun x => A ⊆ edgeProm x), ∏ a ∈ edgeProm x \ A, pCoord a) ≤
          (((A.card : ℝ) + 1) * (1 + B_wit) *
            ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
            C_pin * (1 / (RB2 : ℝ)) * B_inv) *
            (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := fun e₀ he₀ => by
      set Ie := I_prom.filter (fun x => x.1.1 = e₀)
      let extraC : (Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n),
          SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) → α := fun x =>
        if hw : seqGridWitActive spec st₀ A_win x.2 then coordOf x.2 hw else hU.choose
      have hEdEq : ∀ x ∈ Ie, edgeProm x = insert (extraC x) (baseEd x.1.2) := fun x hx => by
        have hwA := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).2
        ext a; dsimp only [edgeProm, extraC, baseEd]; rw [dif_pos hU, dif_pos hwA, dif_pos hwA]; simp
      have hNotInB : ∀ x ∈ Ie, extraC x ∉ baseEd x.1.2 := fun x hx hMem => by
        have hxI := (Finset.mem_filter.mp hx).1
        have hwA := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxI).2).2
        dsimp only [extraC] at hMem; rw [dif_pos hwA] at hMem
        rcases Finset.mem_image.mp hMem with ⟨j, hj, hEq⟩
        have hjA := (Finset.mem_filter.mp hj).2; rw [dif_pos hjA] at hEq
        exact hExtraDisj x hxI j.1 j.2 (hCoordInj _ _ hEq)
      set M_unit : ℝ := ((2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2)) * (K_fac ^ q.Mfac) * ((A.card : ℝ) ^ q.Mfac) *
          C_pin * (1 / (RB2 : ℝ)) * B_inv *
          (P_fac * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval)
      have hMunit0 : 0 ≤ M_unit := by
        dsimp only [M_unit]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) hCpin0) (by positivity)) (by linarith))
          (mul_nonneg hPfacPos.le hVSNN)
      have hSplit := seqGrid_partialExpect_singleExtra_any Ie (fun _ => 1) (fun _ _ => zero_le_one)
        (fun x => baseEd x.1.2) extraC pCoord hp0 A (B_in := M_unit) (B_out := B_wit * M_unit) (B_coll := 0)
        (fun xA _ => by
          set S_in := Ie.filter fun x => extraC x ∉ baseEd x.1.2 ∧ extraC x = xA ∧ A.erase xA ⊆ baseEd x.1.2
          by_cases hSEmp : S_in = ∅
          · rw [hSEmp, Finset.sum_empty]; exact hMunit0
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSEmp
            have hx0A := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).1).2).2
            have hWFix : ∀ x ∈ S_in, x.2 = x₀.2 := fun x hx => by
              have hA1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2).2
              have hEq1 := (Finset.mem_filter.mp hx).2.2.1; have hEq0 := (Finset.mem_filter.mp hx₀).2.2.1
              dsimp only [extraC] at hEq1 hEq0; rw [dif_pos hA1] at hEq1; rw [dif_pos hx0A] at hEq0
              exact hCoordInj hA1 hx0A (hEq1.trans hEq0.symm)
            have hInjF : Set.InjOn (fun (x : Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n), SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) => x.1.2) S_in := fun a ha b hb hEq => by
              have ha' : a ∈ S_in := ha; have hb' : b ∈ S_in := hb
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
              exact Sigma.ext (Prod.ext (h1.trans h2.symm) hEq) (heq_of_eq ((hWFix a ha').trans (hWFix b hb').symm))
            by_cases hErNE : (A.erase xA).Nonempty
            · calc ∑ x ∈ S_in, 1 * ∏ i ∈ baseEd x.1.2 \ A.erase xA, pCoord i
                  = ∑ f ∈ S_in.image (fun x => x.1.2), ∏ i ∈ baseEd f \ A.erase xA, pCoord i := by
                    simp only [one_mul]; rw [Finset.sum_image (fun a ha b hb h => hInjF ha hb h)]
                _ ≤ ∑ f ∈ BaseAct.filter (fun f => A.erase xA ⊆ baseEd f), ∏ i ∈ baseEd f \ A.erase xA, pCoord i := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
                    intro f hf; rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
                    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2,
                      (Finset.mem_filter.mp hx).2.2.2⟩
                _ ≤ M_unit := hBaseNE (A.erase xA) hErNE (Finset.card_erase_le)
            · rw [Finset.not_nonempty_iff_eq_empty] at hErNE; rw [hErNE]
              let l₀ : PaperBand1LineIdx n p.R0 := match x₀.2 with
                | Sum.inl u => band1LineOfPtDir e₀.2 u
                | Sum.inr (_, l) => l
              have hSubB1 : S_in.image (fun x => x.1.2) ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                  (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st₀ P_old i (f i)) ∧
                  f e₀.1 ∈ latticeLinePts l₀.dir l₀.toLatticeIntercept := by
                intro f hf; rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
                have hxE := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                have hxI := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                have hfAct := (Finset.mem_product.mp (Finset.mem_sigma.mp hxI).1).2
                have hfB := (Finset.mem_filter.mp hfAct).1
                rcases Finset.mem_filter.mp (hBaseSub hfB) with ⟨hfG, hfA⟩
                refine Finset.mem_filter.mpr ⟨hfG, fun i hi => hfA i (Finset.mem_filter.mp hi).2.1, ?_⟩
                have hwC := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxI).2).1
                rw [hxE, hWFix x hx] at hwC
                cases hW0 : x₀.2 with
                | inl u =>
                  rw [hW0] at hwC; dsimp only [l₀]; rw [hW0]; dsimp only
                  rcases Finset.mem_union.mp hwC with hR | hV
                  · rcases Finset.mem_image.mp hR with ⟨u', hu', huEq⟩
                    rw [Sum.inl.inj huEq] at hu'
                    have huOnL : u ∈ latticeLinePts (band1LineOfPtDir e₀.2 (x.1.2 e₀.1)).dir
                        (band1LineOfPtDir e₀.2 (x.1.2 e₀.1)).toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu').1).1
                    have hLEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir (band1LineOfPtDir e₀.2 (x.1.2 e₀.1)) u).mp huOnL
                    have hLEq' : band1LineOfPtDir e₀.2 u = band1LineOfPtDir e₀.2 (x.1.2 e₀.1) := by
                      simpa [band1LineOfPtDir_dirIdx] using hLEq.symm
                    rw [hLEq']; exact mem_latticeLinePts_band1LineOfPtDir e₀.2 (x.1.2 e₀.1)
                  · rcases Finset.mem_image.mp hV with ⟨_, _, hC⟩; cases hC
                | inr tl =>
                  rw [hW0] at hwC; dsimp only [l₀]; rw [hW0]; dsimp only
                  rcases Finset.mem_union.mp hwC with hR | hV
                  · rcases Finset.mem_image.mp hR with ⟨_, _, hC⟩; cases hC
                  · rcases Finset.mem_image.mp hV with ⟨_, _, hEq⟩
                    rw [← congrArg Prod.snd (Sum.inr.inj hEq)]; exact mem_latticeLinePts_band1LineOfPtDir e₀.2 (x.1.2 e₀.1)
              have hiFree : e₀.1 ∈ conFreeSlots r ∅ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp he₀).1).2, fun _ h => (Finset.notMem_empty _ h).elim⟩
              have hiOpen : ¬ (∃ j ∈ P_old, e₀.1 = midSlot j) := by
                rintro ⟨j, hj, hEq⟩
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp he₀).1).1).2
                rw [hEq, Band3PathTemplateRes.isPlaced_midSlot] at hF
                have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hj; rw [hPartP] at this
                rw [(Finset.mem_filter.mp this).2] at hF; cases hF
              have hB1 := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
                hCstk1 hInv hDisj0 hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi
                r hBdyLive P_old e₀.1 hiFree hiOpen (fun i hi hNP => hLive i (Finset.mem_filter.mp hi).2.1 hNP) l₀
              have hPerF : ∀ f ∈ S_in.image (fun x => x.1.2),
                  (∏ i ∈ baseEd f, pCoord i) ≤
                    ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                      concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) := fun f hf => by
                rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
                have hfAct := (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2
                rcases Finset.mem_filter.mp hfAct with ⟨hfB, hfPAct⟩
                have hfG := (Finset.mem_filter.mp (hBaseSub hfB)).1
                have hInjF' := (Finset.mem_filter.mp hfG).2.1; have hfReg := (Finset.mem_filter.mp hfG).2.2.2.1
                have hEdEq' : baseEd x.1.2 = P_new.attach.image (fun (j : {j : Fin r.pathLen // j ∈ P_new}) => coordOf (Sum.inl (x.1.2 (midSlot (m := r.pathLen) j.1))) (hfPAct j.1 j.2)) := by
                  ext a; dsimp only [baseEd]; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
                  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, by rwa [dif_pos hj] at h⟩, fun ⟨j, h⟩ => ⟨j, hfPAct j.1 j.2, by rwa [dif_pos (hfPAct j.1 j.2)]⟩⟩
                have hImgProd : (∏ i ∈ P_new.attach.image (fun (j : {j : Fin r.pathLen // j ∈ P_new}) =>
                    coordOf (Sum.inl (x.1.2 (midSlot (m := r.pathLen) j.1))) (hfPAct j.1 j.2)), pCoord i) =
                    ∏ j ∈ P_new.attach, pCoord (coordOf (Sum.inl (x.1.2 (midSlot (m := r.pathLen) j.1))) (hfPAct j.1 j.2)) :=
                  Finset.prod_image (fun a _ b _ h => Subtype.ext (hMidInj (hInjF' (Sum.inl.inj (hCoordInj _ _ h)))))
                rw [hEdEq', hImgProd, ← Finset.prod_attach P_new]
                exact Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun j _ =>
                  hPtFac j.1 j.2 (x.1.2 (midSlot j.1)) (hfPAct j.1 j.2)
                    (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hfReg (midSlot j.1) (hMidNP j.1)))
              have hProdNN : 0 ≤ ∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                  concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
                Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg (by linarith) (div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)) (Real.exp_pos _).le
              have hWalk0 : (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
                  ((1 / (n : ℝ)) ^ P_old.card) *
                  (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
                  (∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
                have hPartW : conFreeSlots r ∅ = (P_old.image (midSlot (m := r.pathLen))) ∪
                    (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) := by
                  ext i; simp only [conFreeSlots, ConResIdx.freeOpenSlots, Band3PathTemplateRes.openSlots,
                    Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
                    and_true, Finset.mem_union, Finset.mem_image]
                  constructor
                  · intro hNP; by_cases hPl : r.template.isPlaced i = true
                    · unfold Band3PathTemplateRes.isPlaced at hPl; split at hPl
                      · let j : Fin r.pathLen := ⟨i.1 / 2, by have := i.2; omega⟩
                        have hiEq : i = midSlot j := Fin.ext (by dsimp [midSlot, j]; omega)
                        have hjU : j ∈ P_old ∪ P_new := by rw [hPartP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
                        rcases Finset.mem_union.mp hjU with hjO | hjN
                        · exact Or.inl ⟨j, hjO, hiEq.symm⟩
                        · exact Or.inr (Or.inr ⟨j, hjN, hiEq.symm⟩)
                      · cases hPl
                    · exact Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hPl, hNP⟩)
                  · rintro (⟨j, _, rfl⟩ | ⟨_, hNP⟩ | ⟨j, _, rfl⟩)
                    · exact hMidNP j
                    · exact hNP
                    · exact hMidNP j
                have hD1 : Disjoint (P_old.image (midSlot (m := r.pathLen))) (r.freeOpenSlots ∪ P_new.image (midSlot (m := r.pathLen))) :=
                  Finset.disjoint_left.mpr fun i h1 h2 => by
                    rcases Finset.mem_image.mp h1 with ⟨j, hjO, rfl⟩
                    rcases Finset.mem_union.mp h2 with hOp | hN
                    · have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hOp).1).2
                      rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
                      have : j ∈ P_old ∪ P_new := Finset.mem_union_left _ hjO; rw [hPartP] at this
                      rw [(Finset.mem_filter.mp this).2] at hF; cases hF
                    · rcases Finset.mem_image.mp hN with ⟨j', hjN, hEq⟩
                      exact Finset.disjoint_left.mp hDisjP hjO (hMidInj hEq ▸ hjN)
                have hD2 : Disjoint r.freeOpenSlots (P_new.image (midSlot (m := r.pathLen))) :=
                  Finset.disjoint_left.mpr fun i h1 h2 => by
                    rcases Finset.mem_image.mp h2 with ⟨j, hjN, rfl⟩
                    have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                    rw [Band3PathTemplateRes.isPlaced_midSlot] at hF
                    have : j ∈ P_old ∪ P_new := Finset.mem_union_right _ hjN; rw [hPartP] at this
                    rw [(Finset.mem_filter.mp this).2] at hF; cases hF
                rw [hPartW, Finset.prod_union hD1, Finset.prod_union hD2,
                    Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_image (fun a _ b _ h => hMidInj h)]
                have h1 : (∏ j ∈ P_old, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) = (1 / (n : ℝ)) ^ P_old.card := by
                  rw [Finset.prod_congr rfl (fun j hj => by unfold slotWtAt; rw [if_pos ⟨j, hj, rfl⟩]), Finset.prod_const]
                have h2 : (∏ i ∈ r.freeOpenSlots, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) =
                    ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)) :=
                  Finset.prod_congr rfl fun i hi => by
                    unfold slotWtAt; rw [if_neg]; rintro ⟨j, hjO, rfl⟩
                    exact Finset.disjoint_left.mp hD1 (Finset.mem_image_of_mem _ hjO) (Finset.mem_union_left _ hi)
                have h3 : (∏ j ∈ P_new, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region (midSlot j)) =
                    ∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))) :=
                  Finset.prod_congr rfl fun j hj => by
                    unfold slotWtAt; rw [if_neg]; rintro ⟨j', hjO, hEq⟩
                    exact Finset.disjoint_left.mp hDisjP (hMidInj hEq ▸ hjO) hj
                rw [h1, h2, h3]; ring
              have hInvMiss := hInvProd.2.2 (P_old.image (midSlot (m := r.pathLen))) S1
                (by rw [hPlEq]; exact Finset.image_subset_image Finset.subset_union_left) Finset.Subset.rfl
              have hNewRhoLe : (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) ≤ P_fac * B_inv := by
                have hPlSpl : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) =
                    (∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
                    (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) := by
                  rw [hPlEq, Finset.prod_image (fun a _ b _ h => hMidInj h), Finset.prod_union hDisjP]
                have hOPos : 0 < ∏ j ∈ P_old, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) :=
                  Finset.prod_pos fun j hj => hInvProd.1 (midSlot j) (by rw [hPlEq]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hj))
                have hSPos : 0 < ∏ e ∈ S1, concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2 :=
                  Finset.prod_pos fun e he => hInvProd.2.1 e he
                have hEqN : (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) =
                    P_fac * ((∏ i ∈ P_old.image (midSlot (m := r.pathLen)), 1 / concreteRhoCell n k_eval (band3RegionResCell (r.template.region i))) *
                      (∏ e ∈ S1, 1 / concreteBeta1Cell M_dir n k_eval (band3RegionResCell (r.template.region e.1)) e.2)) := by
                  dsimp only [P_fac]; rw [hPlSpl, Finset.prod_image (fun a _ b _ h => hMidInj h),
                      Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_const_one]
                  field_simp [hOPos.ne', hSPos.ne']
                rw [hEqN]; exact mul_le_mul_of_nonneg_left hInvMiss hPfacPos.le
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
                  field_simp [hQp.ne', hnPos.ne']
                rw [Finset.prod_congr rfl hC, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
              have hPlPow : ((1 / (n : ℝ)) ^ P_old.card) * ((1 / (n : ℝ)) ^ P_new.card) =
                  ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := by
                rw [← pow_add, Finset.prod_const, hPlEq, Finset.card_image_of_injective _ hMidInj, Finset.card_union_of_disjoint hDisjP]
              have hQOp : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
                  (2 : ℝ) ^ (2 * p.Mstk + 1) *
                    ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) := by
                have hOpLe : r.freeOpenSlots.card ≤ 2 * p.Mstk + 1 :=
                  le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
                calc _ ≤ ∏ i ∈ r.freeOpenSlots, (2 * concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i))) :=
                      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
                        have hW := mul_le_mul_of_nonneg_left (hQSlWin (band3RegionResCell (r.template.region i))) (by norm_num : (0 : ℝ) ≤ 2)
                        rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at hW; exact hW
                  _ = (2 : ℝ) ^ r.freeOpenSlots.card * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
                      by rw [Finset.prod_mul_distrib, Finset.prod_const]
                  _ ≤ (2 : ℝ) ^ (2 * p.Mstk + 1) * ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k_eval (band3RegionResCell (r.template.region i)) :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOpLe) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              have hKPow : K_fac ^ P_new.card ≤ K_fac ^ q.Mfac := pow_le_pow_right₀ hKfac1 (by
                have hLe : P_new.card ≤ p.Mstk := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
                unfold ScheduleBase.DEMParams.Mfac
                exact le_trans (le_trans hLe (Nat.le_add_right p.Mstk 2)) (Nat.le_mul_of_pos_left _ (by omega)))
              have h2A : (2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * (A.card : ℝ) ^ q.Mfac := by
                have h1 : (2 : ℝ) ^ (2 * p.Mstk + 1) ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have h2 : (1 : ℝ) ≤ (A.card : ℝ) ^ q.Mfac := one_le_pow₀ hACard1
                calc (2 : ℝ) ^ (2 * p.Mstk + 1) = (2 : ℝ) ^ (2 * p.Mstk + 1) * 1 := (mul_one _).symm
                  _ ≤ (2 : ℝ) ^ (q.Mfac + 2 * p.Mstk + 2) * (A.card : ℝ) ^ q.Mfac := mul_le_mul h1 h2 zero_le_one (by positivity)
              have hCLe : 40000 * (max 64 C_stk1) ^ M ≤ C_pin := le_max_right _ _
              calc ∑ x ∈ S_in, 1 * ∏ i ∈ baseEd x.1.2 \ ∅, pCoord i
                  = ∑ f ∈ S_in.image (fun x => x.1.2), ∏ i ∈ baseEd f, pCoord i := by
                    simp only [one_mul, Finset.sdiff_empty]; rw [Finset.sum_image (fun a ha b hb h => hInjF ha hb h)]
                _ ≤ ((S_in.image (fun x => x.1.2)).card : ℝ) *
                      (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                        concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) := by
                    calc _ ≤ ∑ _f ∈ S_in.image (fun x => x.1.2), _ := Finset.sum_le_sum hPerF
                      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
                      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k₀ m_micro D₀ r.pathLen P_old r.template.region i) * _ :=
                    mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubB1)) hB1) hProdNN
                _ = (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * (K_fac ^ P_new.card) *
                      (∏ j ∈ P_new, concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j)))) *
                      (conResGeoFloor r * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i)))) := by
                    rw [hWalk0]
                    calc _ = (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * conResGeoFloor r * ((1 / (n : ℝ)) ^ P_old.card) *
                          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) *
                          ((∏ j ∈ P_new, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j)))) *
                           (∏ j ∈ P_new, K_fac * (concreteRhoCell n k_eval (band3RegionResCell (r.template.region (midSlot j))) / (n : ℝ)) /
                             concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region (midSlot j))))) := by ring
                      _ = _ := by rw [hProdCancel, ← hPlPow]; ring
                _ ≤ C_pin * (1 / (RB2 : ℝ)) * (K_fac ^ q.Mfac) * (P_fac * B_inv) *
                      ((2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval) := by
                    have hM2 : conResGeoFloor r * (∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
                          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 k₀ (band3RegionResCell (r.template.region i))) ≤
                        (2 : ℝ) ^ (2 * p.Mstk + 1) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval := by
                      unfold conResVScale
                      have hFlLe : conResGeoFloor r ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r := by
                        linarith [Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]
                      have hInvN0 : 0 ≤ ∏ _i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ) := Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le
                      have hStep := mul_le_mul (mul_le_mul_of_nonneg_right hFlLe hInvN0) hQOp
                        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
                        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hFl0) hInvN0)
                      linarith only [hStep]
                    have hA1 := mul_le_mul (mul_le_mul_of_nonneg_right hCLe (by positivity : 0 ≤ 1 / (RB2 : ℝ))) hKPow (by positivity) (by positivity)
                    have hA2 := mul_le_mul hA1 hNewRhoLe (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _) (by positivity)
                    have hA3 := mul_le_mul hA2 hM2
                      (mul_nonneg (mul_nonneg hFl0 (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
                      (by positivity)
                    linarith only [hA3]
                _ ≤ M_unit := by
                    dsimp only [M_unit]
                    have hT0 : 0 ≤ C_pin * (1 / (RB2 : ℝ)) * (K_fac ^ q.Mfac) * (P_fac * B_inv) *
                        conResVScale hn M_dir RB2 R_bdy hm D₀ r k_eval :=
                      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpin0 (by positivity)) (by positivity)) (mul_nonneg hPfacPos.le (by linarith))) hVSNN
                    have hM := mul_le_mul_of_nonneg_right h2A hT0; linarith only [hM])
        (by
          set S_out := Ie.filter fun x => extraC x ∉ baseEd x.1.2 ∧ extraC x ∉ A ∧ A ⊆ baseEd x.1.2
          have hCov : S_out ⊆ (BaseAct.filter (fun f => A ⊆ baseEd f)).biUnion fun f => S_out.filter (fun x => x.1.2 = f) :=
            fun x hx => Finset.mem_biUnion.mpr ⟨x.1.2, Finset.mem_filter.mpr
              ⟨(Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2,
               (Finset.mem_filter.mp hx).2.2.2⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
          have hPerF : ∀ f ∈ BaseAct.filter (fun f => A ⊆ baseEd f),
              (∑ x ∈ S_out.filter (fun x => x.1.2 = f), 1 * pCoord (extraC x) * ∏ i ∈ baseEd x.1.2 \ A, pCoord i) ≤
                B_wit * ∏ i ∈ baseEd f \ A, pCoord i := fun f _ => by
            have hInjW : Set.InjOn (fun (x : Σ _ : (Σ _ : Fin (2 * r.pathLen + 1), PaperBand1DirIdx p.R0) × (Fin (2 * r.pathLen + 1) → Fin n × Fin n), SeqGridWit n (PaperBand1LineIdx n p.R0) m₁) => x.2) (S_out.filter (fun x => x.1.2 = f)) := fun a ha b hb hEq => by
              have ha' : a ∈ S_out.filter (fun x => x.1.2 = f) := ha; have hb' : b ∈ S_out.filter (fun x => x.1.2 = f) := hb
              have haE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).1).2
              have hbE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1).2
              exact Sigma.ext (Prod.ext (haE.trans hbE.symm) ((Finset.mem_filter.mp ha').2.trans (Finset.mem_filter.mp hb').2.symm)) (heq_of_eq hEq)
            calc ∑ x ∈ S_out.filter (fun x => x.1.2 = f), 1 * pCoord (extraC x) * ∏ i ∈ baseEd x.1.2 \ A, pCoord i
                = (∑ x ∈ S_out.filter (fun x => x.1.2 = f), pCoord (extraC x)) * (∏ i ∈ baseEd f \ A, pCoord i) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx => by rw [one_mul, (Finset.mem_filter.mp hx).2]
              _ ≤ B_wit * ∏ i ∈ baseEd f \ A, pCoord i := by
                  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => hp0 _)
                  have hSubW : (S_out.filter (fun x => x.1.2 = f)).attach.image (fun x =>
                      (⟨x.1.2, by
                        have hxE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1).2
                        have hxI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1).1
                        have hxF := (Finset.mem_filter.mp x.2).2
                        have hmW := (Finset.mem_sigma.mp hxI).2; rwa [hxE, hxF] at hmW⟩ :
                        {w // w ∈ (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e₀.2 (f e₀.1)) {f e₀.1}).filter (seqGridWitActive spec st₀ A_win)})) ⊆
                      ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e₀.2 (f e₀.1)) {f e₀.1}).filter (seqGridWitActive spec st₀ A_win)).attach :=
                    fun _ _ => Finset.mem_attach _ _
                  have hSumLe : (∑ x ∈ S_out.filter (fun x => x.1.2 = f), pCoord (extraC x)) ≤
                      ∑ w ∈ ((seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e₀.2 (f e₀.1)) {f e₀.1}).filter (seqGridWitActive spec st₀ A_win)).attach,
                        pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by
                    rw [← Finset.sum_attach (S_out.filter (fun x => x.1.2 = f))]
                    have hEqImg : (∑ x ∈ (S_out.filter (fun x => x.1.2 = f)).attach, pCoord (extraC x.1)) =
                        ∑ w ∈ (S_out.filter (fun x => x.1.2 = f)).attach.image (fun x =>
                          (⟨x.1.2, by
                            have hxE := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1).2
                            have hxI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1).1
                            have hxF := (Finset.mem_filter.mp x.2).2
                            have hmW := (Finset.mem_sigma.mp hxI).2; rwa [hxE, hxF] at hmW⟩ :
                            {w // w ∈ (seqGridCandWit spec st₀ m₁ (band1LineOfPtDir e₀.2 (f e₀.1)) {f e₀.1}).filter (seqGridWitActive spec st₀ A_win)})),
                          pCoord (coordOf w.1 (Finset.mem_filter.mp w.2).2) := by
                      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (hInjW a.2 b.2 (congrArg Subtype.val h)))]
                      refine Finset.sum_congr rfl fun x _ => ?_
                      have hwA := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1).1).2).2
                      dsimp only [extraC]; rw [dif_pos hwA]
                    rw [hEqImg]
                    exact Finset.sum_le_sum_of_subset_of_nonneg hSubW fun _ _ _ => hp0 _
                  exact le_trans hSumLe (hWitSumLe _ _)
          calc ∑ x ∈ S_out, 1 * pCoord (extraC x) * ∏ i ∈ baseEd x.1.2 \ A, pCoord i
              ≤ ∑ f ∈ BaseAct.filter (fun f => A ⊆ baseEd f),
                  ∑ x ∈ S_out.filter (fun x => x.1.2 = f), 1 * pCoord (extraC x) * ∏ i ∈ baseEd x.1.2 \ A, pCoord i :=
                le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCov fun _ _ _ => mul_nonneg (mul_nonneg zero_le_one (hp0 _)) (Finset.prod_nonneg fun _ _ => hp0 _))
                  (Finset.sum_biUnion_le fun _ _ => mul_nonneg (mul_nonneg zero_le_one (hp0 _)) (Finset.prod_nonneg fun _ _ => hp0 _))
            _ ≤ ∑ f ∈ BaseAct.filter (fun f => A ⊆ baseEd f), B_wit * ∏ i ∈ baseEd f \ A, pCoord i := Finset.sum_le_sum hPerF
            _ = B_wit * ∑ f ∈ BaseAct.filter (fun f => A ⊆ baseEd f), ∏ i ∈ baseEd f \ A, pCoord i := by rw [← Finset.mul_sum]
            _ ≤ B_wit * M_unit := mul_le_mul_of_nonneg_left (hBaseNE A hANE le_rfl) hBwit0)
        (by
          have hEmp : Ie.filter (fun x => extraC x ∈ baseEd x.1.2 ∧ A ⊆ baseEd x.1.2) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            exact hNotInB x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.1
          rw [hEmp, Finset.sum_empty])
      have hSumEq : (∑ x ∈ Ie.filter (fun x => A ⊆ edgeProm x), ∏ a ∈ edgeProm x \ A, pCoord a) =
          ∑ x ∈ Ie.filter (fun x => A ⊆ insert (extraC x) (baseEd x.1.2)),
            1 * ∏ a ∈ insert (extraC x) (baseEd x.1.2) \ A, pCoord a := by
        refine Finset.sum_congr ?_ fun x hx => by rw [one_mul, hEdEq x (Finset.mem_filter.mp hx).1]
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hEdEq x h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hEdEq x h1).symm ▸ h2⟩⟩
      rw [hSumEq]
      refine le_trans hSplit ?_
      have hDiff : (((A.card : ℝ) + 1) * (1 + B_wit) - ((A.card : ℝ) + B_wit)) * M_unit = (1 + (A.card : ℝ) * B_wit) * M_unit := by ring
      have hNN : 0 ≤ (1 + (A.card : ℝ) * B_wit) * M_unit := mul_nonneg (by nlinarith) hMunit0
      dsimp only [M_unit] at hSplit hDiff hNN ⊢
      linarith only [hSplit, hDiff, hNN]
    have hCovE : I_prom.filter (fun x => A ⊆ edgeProm x) ⊆
        S1.biUnion fun e₀ => (I_prom.filter (fun x => x.1.1 = e₀)).filter (fun x => A ⊆ edgeProm x) := fun x hx =>
      Finset.mem_biUnion.mpr ⟨x.1.1, (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩⟩
    calc ∑ x ∈ I_prom.filter (fun x => A ⊆ edgeProm x), ∏ a ∈ edgeProm x \ A, pCoord a
        ≤ ∑ e₀ ∈ S1, ∑ x ∈ (I_prom.filter (fun x => x.1.1 = e₀)).filter (fun x => A ⊆ edgeProm x), ∏ a ∈ edgeProm x \ A, pCoord a :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCovE fun _ _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
            (Finset.sum_biUnion_le fun _ _ => Finset.prod_nonneg fun _ _ => hp0 _)
      _ ≤ ∑ _e₀ ∈ S1, _ := Finset.sum_le_sum hPerE
      _ = (S1.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.Mfac : ℝ) * _ := mul_le_mul_of_nonneg_right hS1CardLe
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (by positivity)) (by positivity)) hCpin0) (by positivity)) (by linarith)) (mul_nonneg hPfacPos.le hVSNN))
      _ = _ := by ring

/-! ### 4. Polymorphic Upper-Sandwich Discharges (`M_aux ≤ M ≤ M_stk`) & Complete `E_con^+` Tail Theorem -/

lemma conResRawCount_eq_sum_filter {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st =
      ∑ f ∈ (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
        (IsBand3StateValidRes r.template r.isPinnedSlot st), (1 : ℝ) := by
  cases r <;> (unfold conResRawCount band3PathCountRes; rw [Finset.sum_filter]; rfl)

lemma conRes_isBand3StateValidRes_iff {n M_dir RB2 m_micro D₀ M : ℕ}
    (hn : 0 < n) (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st)
    (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n) :
    IsBand3StateValidRes r.template r.isPinnedSlot st f ↔
      (∀ z ∈ r.freeOpenSlots.image f, z ∈ st.openSet) ∧
      (∀ u ∈ r.template.placedSlots.image f, u ∈ st.placed) ∧
      (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = true →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
      (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = false →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 0) := by
  have h := isBand3StateValidRes_iff_microscopic hn certScheduleBaseActual.R0 M_dir RB2
    certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 r.template r.isPinnedSlot st hInv f
  dsimp only at h
  change IsBand3StateValidRes r.template r.isPinnedSlot st f ↔
    (∀ z ∈ r.freeOpenSlots.image f, z ∈ st.openSet) ∧
    (∀ u ∈ r.freePlacedSlots.image f, u ∈ st.placed) ∧
    (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = true →
      (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
    (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, r.template.sig i d = false →
      (st.lineState (band1LineOfPtDir d (f i))).1 = 0) at h
  rw [r.freePlacedSlots_eq_placedSlots] at h; exact h

noncomputable def conResEarlyHiProp
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (D₀ : ℕ) : Prop :=
    let p := certScheduleBaseActual
    let d : ℕ := q.Mfac + 2
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * Fintype.card (PaperBand1DirIdx p.R0)) * C_stk
    ∃ N_early : ℕ, 100 ≤ N_early ∧ ∀ n ≥ N_early, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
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
        ∀ {M : ℕ} (hMLo : p.Maux ≤ M) (hMHi : M ≤ p.Mstk)
          (r : ConResIdx n p.R0 M_dir m_micro D₀ M)
          (hElig : ConResIsEligible (RB2 := RB2) (R_bdy := R_bdy) hn hm r)
          (kFin : Fin (N + 1))
          (hk0Lt : conResK0 r < kFin.1)
          (hkLeAct : kFin.1 ≤ conResKAct (N := N) q r)
          (hkLe1 : kFin.1 ≤ conResK0 r + Nat.floor (((conResKAct (N := N) q r - conResK0 r : ℕ) : ℝ) / (egloL n) ^ 4)),
          let k₀ := conResK0 r
          let k₀Fin : Fin (N + 1) := ⟨k₀, Nat.lt_succ_of_le (le_trans hk0Lt.le (Nat.le_of_lt_succ kFin.2))⟩
          ∀ (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
            let st₀ := pref₀ (Fin.last k₀)
            let m₁ := kFin.1 - k₀
            let hmLe : m₁ ≤ N - k₀ := Nat.sub_le_sub_right (Nat.le_of_lt_succ kFin.2) k₀
            0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N) k₀Fin pref₀ →
            (∀ j : Fin (N + 1), (hj : j ≤ k₀Fin) →
              ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
            ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M hm C_con k₀ st₀ →
            StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k₀ st₀ →
            ¬ conResRetired r kFin.1 st₀ →
            ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell p.R0))
              (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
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
              (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
              (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
              (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
              (E_hi E'_hi : Fin 3 → ℝ),
              let μ_grid := seqGridProbSpace spec st₀ R_rej k₀ m₁ (N - k₀) A_win hAWin hFNe
                L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
              let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
              let G : ℝ := conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r kFin.1
              μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
              (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
              (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
              (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
              (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
              (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ (1 / 36 : ℝ) * G) ∧
              (partialExpect pHi (H_hi 0) (w_hi 0) ∅ ≤ (1 / 16 : ℝ) * G) ∧
              (conResVRef hn M_dir RB2 R_bdy hm D₀ r kFin.1 ≤ (1 / 16 : ℝ) * G) ∧
              (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ (1 / 8 : ℝ) * G) ∧
              (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ (N - k₀) A_win L_lo L_mid,
                0 < μ_grid.prob s →
                kFin.1 ≤ prefixStop rStop (gluePrefixSuffix k₀Fin pref₀ (fun i => (s.ω_seq i).st)) →
                ¬ conResRetired r kFin.1 (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st →
                ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
                conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (s.ω_seq ⟨m₁, Nat.lt_succ_of_le hmLe⟩).st ≤
                  hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
                  hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s))

lemma conSeq_not_rule_of_lt_prefixStop {S : Type*} {N j : ℕ}
    (r : FailureRule S N) (ω : Fin (N + 1) → S) (hjN : j ≤ N) (hjLt : j < prefixStop r ω) :
    ¬ r ⟨j, Nat.lt_succ_of_le hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN⟩) :=
  fun hBad => Nat.not_le_of_lt hjLt
    ((firstFailure_le_iff (fun i => r i (pathPrefix ω i)) ⟨j, Nat.lt_succ_of_le hjN⟩).mpr ⟨_, le_rfl, hBad⟩)

theorem conSeq_compile_seqGrid_upper_polys_ex
    {n : ℕ} {C L_idx Cfg PromIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq PromIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 d_base : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_base)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_prom : Finset PromIdx) (wt_prom : PromIdx → ℝ) (hwt_prom : ∀ a ∈ I_prom, 0 ≤ wt_prom a)
    (edge_prom : PromIdx → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))))
    (hDegProm : ∀ a ∈ I_prom, (edge_prom a).card ≤ d_base) :
    ∃ (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
      (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ),
      (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧
      (∀ j, ∀ e ∈ H_hi j, e.card ≤ d_base) ∧
      (∀ (I_dist' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeFW' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        (∀ fw, fw ∈ I_dist' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        (∀ fw, edgeFW' fw = seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
          partialExpect pHi (H_hi 0) (w_hi 0) A =
            ∑ fw ∈ I_dist'.filter (fun fw => A ⊆ edgeFW' fw),
              wt fw.1 * ∏ i ∈ edgeFW' fw \ A, pHi i) ∧
      (∀ (I_diag' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeFW' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        (∀ fw, fw ∈ I_diag' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          ¬ Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        (∀ fw, edgeFW' fw = seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        ∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
          partialExpect pHi (H_hi 1) (w_hi 1) A =
            ∑ fw ∈ I_diag'.filter (fun fw => A ⊆ edgeFW' fw),
              wt fw.1 * ∏ i ∈ edgeFW' fw \ A, pHi i) ∧
      (∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))),
        partialExpect pHi (H_hi 2) (w_hi 2) A =
          ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt_prom a * ∏ i ∈ edge_prom a \ A, pHi i) ∧
      (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
        (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))))) =
            hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) ∧
        (∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e))).filter (fun w => ¬ Function.Injective w),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))))) =
            hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) ∧
        (∑ a ∈ I_prom, wt_prom a * ∏ i ∈ edge_prom a, bitReal (seqGridPiHiFin s i)) =
          hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) := by
  have h := compile_seqGrid_upper_polys spec st₀ R_rej k₀ m₁ mFull A_win hDisj L_lo L_mid
    Base wt hwt placedNewPts hCardP reqLine1 exclPts I_prom wt_prom hwt_prom edge_prom hDegProm
  refine ⟨_, _, h.1, h.2.1, ?_, ?_, ?_, h.2.2.2.2.2⟩
  · intro I_dist' edgeFW' hI hE pHi A
    rw [h.2.2.1 pHi A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hE fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, hI, hE, and_assoc]
  · intro I_diag' edgeFW' hI hE pHi A
    rw [h.2.2.2.1 pHi A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hE fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, Fintype.mem_piFinset, hI, hE, and_assoc]
  · intro pHi A
    exact h.2.2.2.2.1 pHi A

theorem conSeq_compile_seqGrid_lower_base_and_losses_ex
    {n : ℕ} {C L_idx Cfg LossIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq LossIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 K_loss d_max : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_max)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_loss : Fin K_loss → Finset LossIdx)
    (wt_loss : Fin K_loss → LossIdx → ℝ)
    (hwt_loss : ∀ j, ∀ a ∈ I_loss j, 0 ≤ wt_loss j a)
    (edge_loss : Fin K_loss → LossIdx → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
    (hDegLoss : ∀ j, ∀ a ∈ I_loss j, (edge_loss j a).card ≤ d_max) :
    ∃ (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
      (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ),
      (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧
      (∀ j, ∀ e ∈ H_lo j, e.card ≤ d_max) ∧
      (∀ (I_base' : Finset (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁))
        (edgeBase' : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        (∀ fw, fw ∈ I_base' ↔
          fw.1 ∈ Base ∧
          (∀ e : Fin m_l1, fw.2 e ∈ seqGridCandWit spec st₀ m₁ (reqLine1 fw.1 e) (exclPts fw.1 e)) ∧
          Function.Injective fw.2 ∧
          (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
          (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))) →
        (∀ fw, edgeBase' fw = seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) →
        ∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
          partialExpect pLo (H_lo 0) (w_lo 0) A =
            ∑ fw ∈ I_base'.filter (fun fw => A ⊆ edgeBase' fw),
              wt fw.1 * ∏ i ∈ edgeBase' fw \ A, pLo i) ∧
      (∀ (j : Fin K_loss) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ)
          (A : Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))),
        partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
          ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i) ∧
      (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
        (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (fun e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))))) =
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) ∧
        (∀ j : Fin K_loss,
          (∑ a ∈ I_loss j, wt_loss j a * ∏ i ∈ edge_loss j a, bitReal (seqGridPiLoFin s i)) =
            hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s))) := by
  have h := compile_seqGrid_lower_base_and_losses spec st₀ R_rej k₀ m₁ mFull A_win hDisj L_lo L_mid
    Base wt hwt placedNewPts hCardP reqLine1 exclPts I_loss wt_loss hwt_loss edge_loss hDegLoss
  refine ⟨_, _, h.1, h.2.1, ?_, ?_, h.2.2.2.2⟩
  · intro I_base' edgeBase' hI hE pLo A
    rw [h.2.2.1 pLo A]
    refine Finset.sum_congr ?_ fun fw _ => by rw [hE fw]
    ext fw; simp only [Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset, hI, hE, and_assoc]
  · intro j pLo A
    exact h.2.2.2.1 j pLo A

theorem conSeq_lossD34Old_partialExpect_le_gen
    {n M_dir RB2 m₁ m d_max : ℕ} (hn : 0 < n)
    (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (freeOpenSlots : Finset (Fin (2 * m + 1))) (P_new : Finset (Fin m))
    (Base : Finset (Fin (2 * m + 1) → Fin n × Fin n))
    (hBaseNotBad : ∀ f ∈ Base, Function.Injective f ∧
      (∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), f i ∉ st₀.placed) ∧
      ∀ j ∈ P_new, ∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), i ≠ midSlot j →
        ∀ u ∈ st₀.placed, u ≠ f i → u ≠ f (midSlot j) →
          ¬ Collinear (Process.toZ u) (Process.toZ (f (midSlot j))) (Process.toZ (f i)))
    (extraPred : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (hExtraSub : ∀ f ∈ Base, ∀ w₁, extraPred f w₁ →
      w₁ ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win ∧
      w₁ ∉ freeOpenSlots.image f ∧
      ∃ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)),
        w₁ ≠ f i ∧ ∃ u ∈ st₀.placed, u ≠ f i ∧ u ≠ w₁ ∧ Collinear (Process.toZ u) (Process.toZ w₁) (Process.toZ (f i)))
    (pLo : Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win)) → ℝ)
    (hpLo0 : ∀ i, 0 ≤ pLo i)
    {B_gbSum E_base E'_base B_pinGB : ℝ}
    (hBgb0 : 0 ≤ B_gbSum) (hEb0 : 0 ≤ E_base) (hE'b0 : 0 ≤ E'_base) (hBpGB0 : 0 ≤ B_pinGB)
    (hGBSum : ∀ x : Fin n × Fin n, x ∉ st₀.placed →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (∑ w₁ ∈ ((seqGridActiveOpen spec st₀ A_win).filter fun w₁ => w₁ ∈ geometricBlocked st₀.placed x).attach,
        ∑ b : Bool, pLo (loPtCoord spec st₀ m₁ A_win b w₁.1 (Finset.mem_filter.mp w₁.2).1)) ≤ B_gbSum)
    (hDegBase : P_new.card + 1 ≤ d_max)
    (I_base' : Finset (Σ _ : Fin (2 * m + 1) → Fin n × Fin n,
      Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁))
    (hIbase' : ∀ fw, fw ∈ I_base' ↔
      fw.1 ∈ Base ∧
      ∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win)
    (hBase0 :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      (∑ fw ∈ I_base', ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo i) ≤ E_base)
    (hBaseNE :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      ∀ A' : Finset _, A'.Nonempty → A'.card ≤ d_max →
        (∑ fw ∈ I_base'.filter (fun fw => A' ⊆ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2),
          ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2 \ A', pLo i) ≤ E'_base)
    (hPinGB :
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      ∀ i ∈ freeOpenSlots ∪ P_new.image (midSlot (m := m)), ∀ w₁ : Fin n × Fin n,
        (∃ f ∈ Base, extraPred f w₁) →
        (∑ fw ∈ I_base'.filter (fun fw => fw.1 i ≠ w₁ ∧ fw.1 i ∈ geometricBlocked st₀.placed w₁ ∧ w₁ ∉ freeOpenSlots.image fw.1),
          ∏ a ∈ seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => fw.1 (midSlot j))) fw.2, pLo a) ≤ B_pinGB)
    (I_ext' : Finset (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁ × Bool))
    (hIext' :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      ∀ x, x ∈ I_ext' ↔
        x.1 ∈ I_base' ∧
        (∃ w₁, (w₁ ∈ seqGridActiveOpen spec st₀ A_win ∧ extraPred x.1.1 w₁) ∧ Sum.inl w₁ = x.2.1) ∧
        seqGridWitActive spec st₀ A_win x.2.1)
    (edgeExt' : (Σ _ : (Σ _ : Fin (2 * m + 1) → Fin n × Fin n, Fin 0 → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁),
      SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁ × Bool) →
      Finset (Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win))))
    (hEdgeExt' :
      let p := certScheduleBaseActual
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      ∀ x, edgeExt' x =
        (if h : seqGridWitActive spec st₀ A_win x.2.1 then {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (P_new.image (fun j => x.1.1 (midSlot j))) x.1.2) :
    (∑ x ∈ I_ext', (1 : ℝ) * ∏ i ∈ edgeExt' x, pLo i) ≤ ((2 * (m : ℝ) + 1) * B_gbSum) * E_base ∧
    (∀ A : Finset (Fin (Fintype.card (SeqGridLoIdx (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ m₁ A_win))),
      A.Nonempty →
      (∑ x ∈ I_ext'.filter (fun x => A ⊆ edgeExt' x), (1 : ℝ) * ∏ i ∈ edgeExt' x \ A, pLo i) ≤
        (d_max : ℝ) * max ((2 * (m : ℝ) + 1) * B_pinGB) E'_base + ((2 * (m : ℝ) + 1) * B_gbSum) * E'_base) := by
  have hEqB : I_base' = (Base.sigma fun _ => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win (fw.2 e)) := by
    ext fw; simp only [hIbase', Finset.mem_filter, Finset.mem_sigma, distinctWitTuples, Fintype.mem_piFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun e => Fin.elim0 e, fun a => Fin.elim0 a⟩, h2, fun e => Fin.elim0 e⟩,
      fun ⟨⟨h1, _, _⟩, h2, _⟩ => ⟨h1, h2⟩⟩
  subst hEqB
  have hRaw := seqGrid_lossD34Old_partialExpect_le hn st₀ A_win freeOpenSlots P_new Base hBaseNotBad
    extraPred hExtraSub pLo hpLo0 hBgb0 hEb0 hE'b0 hBpGB0 hGBSum hDegBase hBase0 hBaseNE hPinGB
  have hEqI : I_ext' = ((Base.sigma fun _ => distinctWitTuples (fun e : Fin 0 => Fin.elim0 e)).filter fun fw =>
      (∀ u ∈ P_new.image (fun j => fw.1 (midSlot j)),
        u ∈ seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win) ∧
      (∀ e : Fin 0, seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win (fw.2 e))).sigma fun fw =>
      ((((seqGridActiveOpen (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win).filter (extraPred fw.1)).image
        (Sum.inl : Fin n × Fin n → SeqGridWit n (PaperBand1LineIdx n certScheduleBaseActual.R0) m₁)).filter
        (seqGridWitActive (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) st₀ A_win)) ×ˢ (Finset.univ : Finset Bool) := by
    ext x; simp only [hIext', Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, and_true]
  constructor
  · refine (Finset.sum_congr hEqI fun x _ => by rw [hEdgeExt' x]).trans_le hRaw.1
  · intro A hANE
    refine (Finset.sum_congr ?_ fun x _ => by rw [hEdgeExt' x]).trans_le (hRaw.2 A hANE)
    ext x; simp only [Finset.mem_filter, hEqI, hEdgeExt' x]



end NoThreeInLine.Closure
