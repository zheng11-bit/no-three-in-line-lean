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
import NoThreeInLine.Closure.ConcreteConSeqGeoPin
import NoThreeInLine.Closure.ConcreteExtFullWiring
import NoThreeInLine.Closure.ConcreteConFrozenWindow
import NoThreeInLine.Closure.ConcreteGloFinalDischarge
import NoThreeInLine.Closure.ConcreteExtFinalDischarge
import NoThreeInLine.Closure.ConcreteConSeqDensity
import NoThreeInLine.Closure.ConcreteConFullWiring

/-!
# Shared Activation-Window Engine, Early Band-1 Lower Tail & `D3/D4` Pinning (`ConcreteConSeqAux`)

Provides the complete shared engine for **Phase 4 (`ConcreteStkSeqDischarge` and
`ConcreteConSeqDischarge`)** with **ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Retirement-Guarded Active-Window `SeqGrid` Tail Engine (`ruleFrozenWindowActive`,
   `concretePaperSpecFull_seqGrid_frozenWindow_tail_active`)**:
   - Upgrades `concretePaperSpecFull_seqGrid_frozenWindow_tail_pos` so that `rWin` only checks
     `¬ isRetired r (pref (Fin.last k.1))`, exposing `¬ isRetired r st₀` on the conditioning
     prefix and `¬ isRetired r stEnd` inside both deterministic sandwiches `hSandHi` and `hSandLo`!
2. **Early Band-1 Line Open-Loss Rule & Freedman Discharge (`ruleExtBand1LineEarlyLower`,
   `concretePaperSpecFull_band1LineEarlyLower_tail_discharged`)**:
   - Certifies `|linePts l \ st.openSet| ≤ n^{1 - (3/4) γ}` across `k ≤ ⌊n^{1 - γ}⌋` whenever
     `(st.lineState l).1 < 2`, discharged directly via `stopped_freedman_firstFailure_bound` +
     `fullThreeBandKernel_oneStep_bad_of_large_coin_count` + `card_cone_pairs_le` (ZERO `Stk`/`Con`
     dependency; bundled cleanly into `rExtExtra`!).
3. **Active-Cell 3-Band Geometric-Blocking & `D3^{ext}` / `D4` Pinning**:
   - `card_activeCell_geomBlocked_le`: `|(st₀.openSet ∩ cellPts c_w) ∩ geometricBlocked st₀.placed x| ≤ C_gb n ln n q_sl`
     (filtering Band-2 lines strictly to active lines containing `u ∈ st₀.placed` via `¬ ruleExtBand2Hazard`);
   - `card_triple_geomBlocked_pin_le`, `card_stkBase_geomBlocked_pin_le`,
     `card_conBase_geomBlocked_pin_le`: handles BOTH `j ∉ P_old` (`StkDepth1BoundAt` + `open_primLinePts`)
     and `j ∈ P_old` (`fourCycleBridgeFamily a w₁ ![true, true]` + `coneClosingFamily` + `¬ ruleExtBand2Hazard`);
   - `card_triple_highLine_pin_le`, `card_stkBase_highLine_pin_le`, `card_conBase_highLine_pin_le`:
     fixed Band-2/3 line pinning for `D4` (`A' = {w₁, w₂}`).
4. **Window-Coupling Envelopes, Early/Late Scaling & Generic Extra-Coordinate Partial Derivatives**:
   - `beta1Of_approx_load`, `early_band1_virt_env_k0_zero`, `early_band1_virt_env_k0_pos`,
     `concrete_thin_env`, `seqGrid_goodDens_of_not_gloFull`, `gv_newPower_and_early_ratio`,
     `partialExpect_singleExtra_split_bound`, `partialExpect_doubleExtra_split_bound`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma real_one_le_prod_aux {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

private lemma real_prod_le_prod_of_subset_of_one_le_aux {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hRest : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_one_le_prod_aux fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have hS : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0
  nlinarith

/-! ### 1. Retirement-Guarded Active-Window `SeqGrid` Tail Engine -/

/-- Retirement-guarded frozen-window failure rule: fires at `k = k₁ r` iff `r` is NOT retired at
    `pref (Fin.last k.1)` and `|V_pref r pref - v_ref r| > tol r`. -/
def ruleFrozenWindowActive {S ι : Type*} {N : ℕ}
    (k₁ : ι → Fin (N + 1)) (isRetired : ι → S → Prop)
    (V_pref : (r : ι) → (Fin ((k₁ r).1 + 1) → S) → ℝ)
    (v_ref tol : ι → ℝ) : FailureRule S N :=
  fun k pref => ∃ r : ι, ∃ hk : k = k₁ r,
    ¬ isRetired r (pref (Fin.last k.1)) ∧ tol r < |V_pref r (hk ▸ pref) - v_ref r|

/-- **RETIREMENT-GUARDED ACTIVE-WINDOW `SeqGrid` TAIL ENGINE**:
    Exposes `¬ isRetired r st₀` on the conditioning prefix `pref₀` AND `¬ isRetired r stEnd`
    inside BOTH `hSandHi` and `hSandLo`, directly guaranteeing `w₁ ∉ {root, v, z}` and
    `L(u, w₁) ∉ {L₁, L₂}` in `D3` and `D4`! -/
theorem concretePaperSpecFull_seqGrid_frozenWindow_tail_active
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
        ¬ ruleFrozenWindowActive k₁ isRetired V_pref v_ref tol j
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
          (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref r| ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_ref r| ≤ ε_mean r) ∧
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
    let rWin := ruleFrozenWindowActive k₁ isRetired V_pref v_ref tol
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
          tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := by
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
        refine ⟨r, ⟨?_, ?_, hNotRet0⟩, hk1Le, hNotRet1, hTol⟩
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
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := hSub
    _ ≤ ∑ r : ι_win, μ.probOf (fun ω =>
          GoodPref r (pathPrefix ω (k₀ r)) ∧
          ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|)) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _r : ι_win, B_kv := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine probOf_prefGood_and_bad_le_of_cond μ (k₀ r) (GoodPref r)
          (fun ω => ((k₁ r).1 ≤ prefixStop rStop ω ∧ ¬ isRetired r (ω (k₁ r)) ∧
            tol r < |V_pref r (pathPrefix ω (k₁ r)) - v_ref r|))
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
          (p_coup := p_coup) (lam := lam) (dev := dev r)
          (v := v_ref r) (ε_mean := ε_mean r) (ε_exc := ε_exc r) (ε_D := ε_D r)
          (condPrefixProbSpace μ (k₀ r) pref₀ hPos) μ_grid
          (fun s => gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st))
          (fun E => seqGridProbSpace_glue_marginal_eq_condPrefix spec N R_rej m₁ (k₀ r) hmLe A_win hAWin
            pref₀ hFNe hPos L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E)
          (fun s => SeqGridFailEvent hmLe ρ_min D_lo D_hi s ∨ μ_grid.prob s = 0)
          (by rw [probOf_or_prob_zero_eq] <;> exact hFailLe)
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
          (by rw [hExpPadHi 0] <;> exact hMeanHi)
          (by rw [hExpPadHi 1, hExpPadHi 2] <;> exact hExc)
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
        refine le_trans ?_ hMain
        apply (condPrefixProbSpace μ (k₀ r) pref₀ hPos).probOf_mono
        intro ω h
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    _ = (Fintype.card ι_win : ℝ) * B_kv := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 2. Early Band-1 Line Open-Loss Rule (`ruleExtBand1LineEarlyLower`) & Freedman Discharge -/

/-- **EARLY BAND-1 LINE OPEN-LOSS FAILURE RULE (`ruleExtBand1LineEarlyLower`)**:
    Fires during the early window `k ≤ ⌊n^{1 - γ}⌋` iff some Band-1 line `l` that is not yet
    closed (`(st.lineState l).1 < 2`) has lost more than `n^{1 - (3/4) γ}` open sites!
    Bundled into `rExtExtra` to certify the `k₀ = 0` upper virtual-coin envelope cleanly. -/
noncomputable def ruleExtBand1LineEarlyLower {n : ℕ} (R0 : ℕ) (γ : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    k.1 ≤ Nat.floor ((n : ℝ) ^ (1 - γ)) ∧
    ∃ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 ∧
      ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) <
        ((latticeLinePts l.dir l.toLatticeIntercept \ st.openSet).card : ℝ)

/-- Helper: every point `v ∈ (st.openSet ∩ linePts l) \ next.openSet` on `(next.lineState l).1 < 2`
    is hit by geometric blocking, real Band-1 closure on another direction (`≤ D`), virtual Band-1
    hit on another direction, or thinning! -/
lemma stepFromCoins_band1Line_lost_diff_le {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (l : PaperBand1LineIdx n R0)
    (w : Fin n × Fin n)
    (virtCoins : PaperBand1LineIdx n R0 → Bool)
    (thinCoins : (Fin n × Fin n) → Bool)
    (hNotClose : ((stepFromCoins (fun l' : PaperBand1LineIdx n R0 =>
      latticeLinePts l'.dir l'.toLatticeIntercept) st w virtCoins thinCoins).lineState l).1 < 2) :
    let linePts := fun l' : PaperBand1LineIdx n R0 => latticeLinePts l'.dir l'.toLatticeIntercept
    let next := stepFromCoins linePts st w virtCoins thinCoins
    let L := linePts l
    (((L \ next.openSet).card : ℝ) - ((L \ st.openSet).card : ℝ)) ≤
      (((st.openSet ∩ L) ∩ geometricBlocked st.placed w).card : ℝ) +
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) +
      bernHitCount (otherBand1LinesMeeting l.dirIdx L) virtCoins +
      bernHitCount (st.openSet ∩ L) thinCoins := by
  intro linePts next L
  have hOpenSub : next.openSet ⊆ st.openSet := fun v hv =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have hDiffSub : (L \ next.openSet) \ (L \ st.openSet) ⊆ (st.openSet ∩ L) \ next.openSet := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨h1, h2⟩
    rcases Finset.mem_sdiff.mp h1 with ⟨hvL, hvNotN⟩
    have hvO : v ∈ st.openSet := by
      by_contra hNo; exact h2 (Finset.mem_sdiff.mpr ⟨hvL, hNo⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvO, hvL⟩, hvNotN⟩
  have hCardSub : (L \ next.openSet).card ≤ (L \ st.openSet).card + ((st.openSet ∩ L) \ next.openSet).card := by
    have hU : L \ next.openSet ⊆ (L \ st.openSet) ∪ ((L \ next.openSet) \ (L \ st.openSet)) := fun v hv => by
      by_cases h : v ∈ L \ st.openSet
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    exact le_trans (Finset.card_le_card hU) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left (Finset.card_le_card hDiffSub) _))
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ L) ∩ geometricBlocked st.placed w
  let E_realB1 : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (PaperBand1DirIdx R0)).filter (fun d => d ≠ l.dirIdx)).biUnion fun d =>
      linePts (band1LineOfPtDir d w) ∩ L
  let E_virt : Finset (Fin n × Fin n) :=
    ((otherBand1LinesMeeting l.dirIdx L).filter (fun l' => virtCoins l' = true)).biUnion fun l' =>
      linePts l' ∩ L
  let E_thin : Finset (Fin n × Fin n) :=
    (st.openSet ∩ L).filter (fun v => thinCoins v = true)
  have hCover : (st.openSet ∩ L) \ next.openSet ⊆ E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvOL, hvNotN⟩
    rcases Finset.mem_inter.mp hvOL with ⟨hvO, hvL⟩
    by_cases hTc : thinCoins v = true
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvOL, hTc⟩)
    · have hTcF : thinCoins v = false := by cases h : thinCoins v; rfl; exact absurd h hTc
      have hInDel : v ∈ geometricBlocked st.placed w ∪
          ((Finset.univ : Finset (PaperBand1LineIdx n R0)).biUnion fun l' =>
            if w ∈ linePts l' ∧ st.lineState l' = 1 then linePts l' else ∅) ∪
          ((Finset.univ : Finset (PaperBand1LineIdx n R0)).biUnion fun l' =>
            if ((st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true) ∧
                (if (st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true then
                  bumpLineState (if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l')
                 else if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l') = 2
            then linePts l' else ∅) := by
        by_contra hNotIn
        exact hvNotN (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvO, hNotIn⟩, hTcF⟩)
      rcases Finset.mem_union.mp hInDel with hGR | hV
      · rcases Finset.mem_union.mp hGR with hG | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hvOL, hG⟩)))
        · rcases Finset.mem_biUnion.mp hR with ⟨l', _, hvMem⟩
          by_cases hCond : w ∈ linePts l' ∧ st.lineState l' = 1
          · rw [ite_eq_left_iff.mpr fun h => absurd hCond h] at hvMem
            have hlNe : l' ≠ l := by
              intro hEq; subst l'
              have hNext2 : next.lineState l = 2 := by
                dsimp only [next]; unfold stepFromCoins; dsimp only
                have hNF : ¬ ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) :=
                  fun h => h.2.1 hCond.1
                rw [ite_eq_right_iff.mpr fun h => (hNF h).elim, ite_eq_left_iff.mpr fun h => absurd hCond.1 h, hCond.2]
                rfl
              rw [hNext2] at hNotClose; exact lt_irrefl 2 hNotClose
            have hDirNe : l'.dirIdx ≠ l.dirIdx := by
              intro hDEq
              have h1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' v).mp hvMem
              have h2 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l v).mp hvL
              exact hlNe (by rw [h1, h2, hDEq])
            have hlEq : l' = band1LineOfPtDir l'.dirIdx w :=
              (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' w).mp hCond.1
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨l'.dirIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDirNe⟩,
                Finset.mem_inter.mpr ⟨hlEq ▸ hvMem, hvL⟩⟩)))
          · rw [ite_eq_right_iff.mpr fun h => absurd h hCond] at hvMem
            exact (Finset.notMem_empty v hvMem).elim
      · rcases Finset.mem_biUnion.mp hV with ⟨l', _, hvMem⟩
        by_cases hCond : ((st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true) ∧
            (if (st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true then
              bumpLineState (if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l')
             else if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l') = 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hCond h] at hvMem
          have hlNe : l' ≠ l := by
            intro hEq; subst l'
            have hNext2 : next.lineState l = 2 := by
              dsimp only [next]; unfold stepFromCoins; dsimp only; exact hCond.2
            rw [hNext2] at hNotClose; exact lt_irrefl 2 hNotClose
          have hDirNe : l'.dirIdx ≠ l.dirIdx := by
            intro hDEq
            have h1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' v).mp hvMem
            have h2 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l v).mp hvL
            exact hlNe (by rw [h1, h2, hDEq])
          have hlMeet : l' ∈ otherBand1LinesMeeting l.dirIdx L :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_inter.mpr ⟨hvMem, hvL⟩⟩⟩, hDirNe⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨l', Finset.mem_filter.mpr ⟨hlMeet, hCond.1.2.2⟩,
              Finset.mem_inter.mpr ⟨hvMem, hvL⟩⟩))
        · rw [ite_eq_right_iff.mpr fun h => absurd h hCond] at hvMem
          exact (Finset.notMem_empty v hvMem).elim
  have hRealBd : E_realB1.card ≤ Fintype.card (PaperBand1DirIdx R0) := by
    calc E_realB1.card
        ≤ ∑ d ∈ (Finset.univ : Finset (PaperBand1DirIdx R0)).filter (· ≠ l.dirIdx),
            (linePts (band1LineOfPtDir d w) ∩ L).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ (Finset.univ : Finset (PaperBand1DirIdx R0)).filter (· ≠ l.dirIdx), 1 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdNe : (band1LineOfPtDir d w).dirIdx ≠ l.dirIdx := by
              have hEq : (band1LineOfPtDir d w).dirIdx = d := by
                apply Subtype.ext; rfl
              rw [hEq]; exact (Finset.mem_filter.mp hd).2
            exact band1Line_otherDir_inter_le_one l (band1LineOfPtDir d w) hdNe
      _ ≤ Fintype.card (PaperBand1DirIdx R0) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_le_univ _
  have hVirtBd : (E_virt.card : ℝ) ≤ bernHitCount (otherBand1LinesMeeting l.dirIdx L) virtCoins := by
    have hNat : E_virt.card ≤ ((otherBand1LinesMeeting l.dirIdx L).filter (fun l' => virtCoins l' = true)).card := by
      calc E_virt.card
          ≤ ∑ l' ∈ (otherBand1LinesMeeting l.dirIdx L).filter (fun l' => virtCoins l' = true),
              (linePts l' ∩ L).card := Finset.card_biUnion_le
        _ ≤ ∑ _l' ∈ (otherBand1LinesMeeting l.dirIdx L).filter (fun l' => virtCoins l' = true), 1 :=
              Finset.sum_le_sum fun l' hl' =>
                band1Line_otherDir_inter_le_one l l' (Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).2
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hEqB : (((otherBand1LinesMeeting l.dirIdx L).filter (fun l' => virtCoins l' = true)).card : ℝ) =
        bernHitCount (otherBand1LinesMeeting l.dirIdx L) virtCoins := by
      simp only [bernHitCount, bitReal, Finset.sum_boole]
    rw [← hEqB]; exact_mod_cast hNat
  have hThinEq : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ L) thinCoins := by
    simp only [E_thin, bernHitCount, bitReal, Finset.sum_boole]
  have hSub4 : ((st.openSet ∩ L) \ next.openSet).card ≤ E_geom.card + E_realB1.card + E_virt.card + E_thin.card := by
    calc _ ≤ (E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin).card := Finset.card_le_card hCover
      _ ≤ (E_geom ∪ E_realB1 ∪ E_virt).card + E_thin.card := Finset.card_union_le _ _
      _ ≤ (E_geom ∪ E_realB1).card + E_virt.card + E_thin.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ E_geom.card + E_realB1.card + E_virt.card + E_thin.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hCardSubR : ((L \ next.openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) ≤
      (((st.openSet ∩ L) \ next.openSet).card : ℝ) := by
    have : ((L \ next.openSet).card : ℝ) ≤ ((L \ st.openSet).card : ℝ) + (((st.openSet ∩ L) \ next.openSet).card : ℝ) := by
      exact_mod_cast hCardSub
    linarith
  have hSub4R : (((st.openSet ∩ L) \ next.openSet).card : ℝ) ≤
      (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by exact_mod_cast hSub4
  have hRealR : (E_realB1.card : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) := by exact_mod_cast hRealBd
  linarith

/-- Helper: any primitive lattice line `primLinePts p₁ p₂` (`p₁ ≠ p₂`) in `Fin n × Fin n` has
    cardinality at most `n ≤ 2 * n`. -/
lemma card_primLinePts_le_two_mul_n {n : ℕ} (hn1 : 1 ≤ n) {p₁ p₂ : Fin n × Fin n} (hp : p₁ ≠ p₂) :
    ((primLinePts p₁ p₂).card : ℝ) ≤ 2 * (n : ℝ) := by
  have hLeN : (primLinePts p₁ p₂).card ≤ n := by
    by_cases hx : p₁.1 ≠ p₂.1
    · have hInj : Set.InjOn Prod.fst (primLinePts p₁ p₂ : Set (Fin n × Fin n)) := by
        intro a ha b hb hEq
        have hCa := (Finset.mem_filter.mp ha).2
        have hCb := (Finset.mem_filter.mp hb).2
        unfold Collinear Process.toZ at hCa hCb; dsimp only at hCa hCb
        have hdx : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) ≠ 0 := by
          intro h0; apply hx; exact Fin.ext (by omega)
        have hEqZ : (a.1 : ℤ) = (b.1 : ℤ) := by exact_mod_cast congrArg Fin.val hEq
        have hMul : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((a.2 : ℤ) - (b.2 : ℤ)) = 0 := by
          rw [hEqZ] at hCa; linarith
        have hdy : (a.2 : ℤ) = (b.2 : ℤ) := by linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
        exact Prod.ext hEq (Fin.ext (by omega))
      calc (primLinePts p₁ p₂).card = ((primLinePts p₁ p₂).image Prod.fst).card :=
            (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    · push Not at hx
      have hy : p₁.2 ≠ p₂.2 := fun h => hp (Prod.ext hx h)
      have hInj : Set.InjOn Prod.snd (primLinePts p₁ p₂ : Set (Fin n × Fin n)) := by
        intro a ha b hb hEq
        have hCa := (Finset.mem_filter.mp ha).2
        have hCb := (Finset.mem_filter.mp hb).2
        unfold Collinear Process.toZ at hCa hCb; dsimp only at hCa hCb
        have hdy : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ 0 := by
          intro h0; apply hy; exact Fin.ext (by omega)
        have hEqZ : (a.2 : ℤ) = (b.2 : ℤ) := by exact_mod_cast congrArg Fin.val hEq
        have hMul : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((a.1 : ℤ) - (b.1 : ℤ)) = 0 := by
          rw [hEqZ] at hCa; linarith
        have hdx : (a.1 : ℤ) = (b.1 : ℤ) := by linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
        exact Prod.ext (Fin.ext (by omega)) hEq
      calc (primLinePts p₁ p₂).card = ((primLinePts p₁ p₂).image Prod.snd).card :=
            (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
  have hR : ((primLinePts p₁ p₂).card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hLeN
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Helper: unconditional cone sum along ANY line `primLinePts p₁ p₂` from an off-line point `a`
    (splitting `r_∞ = 1` vs `r_∞ > 1` via `card_cone_pairs_le (RB2 := 1)`!). -/
lemma card_cone_pairs_all_le {n : ℕ} (hn3 : 3 ≤ n) {a p₁ p₂ : Fin n × Fin n}
    (hp : p₁ ≠ p₂) (hNotCol : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ a)) :
    (∑ w₀ ∈ primLinePts p₁ p₂, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) ≤
      55 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  set S_gt := (primLinePts p₁ p₂).filter fun w₀ =>
    1 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ)))
  set S_le := (primLinePts p₁ p₂).filter fun w₀ =>
    ¬ (1 < rInfVec (primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ))))
  have hSplit : (∑ w₀ ∈ primLinePts p₁ p₂, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) =
      (∑ w₀ ∈ S_gt, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) +
      (∑ w₀ ∈ S_le, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (primLinePts p₁ p₂) _ _).symm
  have hGt : (∑ w₀ ∈ S_gt, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) ≤
      35 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
    have hC := card_cone_pairs_le (RB2 := 1) hn1 le_rfl hp hNotCol
    have hEuc1 : (1 : ℝ) ≤ rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := by
      have hDiff : ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ (0, 0) := fun h0 => hp
        (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega)) (Fin.ext (by have := congrArg Prod.snd h0; omega)))
      have hPrim := isPrimitiveVec_primVec hDiff
      have hr1 : 1 ≤ rInfVec (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) := by
        unfold rInfVec; by_contra h0; push Not at h0
        unfold IsPrimitiveVec at hPrim
        have h1 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).1.natAbs = 0 := by omega
        have h2 : (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))).2.natAbs = 0 := by omega
        rw [h1, h2] at hPrim; simp at hPrim
      exact le_trans (by exact_mod_cast hr1) (Geometry.rInfVec_le_rEuclid _)
    have hBr : 1 / ((1 : ℕ) : ℝ) + (4 * Real.log (n : ℝ) + 6) /
        rEuclid (primVec ((p₂.1 : ℤ) - (p₁.1 : ℤ), (p₂.2 : ℤ) - (p₁.2 : ℤ))) ≤ 11 * Real.log (n : ℝ) := by
      have h2 := div_le_self (show (0 : ℝ) ≤ 4 * Real.log (n : ℝ) + 6 by linarith) hEuc1
      simp only [Nat.cast_one, div_one]; linarith
    calc _ ≤ 3 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (11 * Real.log (n : ℝ)) :=
          le_trans hC (mul_le_mul_of_nonneg_left hBr (by positivity))
      _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) by positivity]
  -- For `S_le`: every `w₀ ∈ S_le` has `w₀ ≠ a` (since `a ∉ primLinePts p₁ p₂`), so `primVec (w₀ - a)`
  -- lies in the `≤ 8` vectors of `[-1, 1]² \ {(0, 0)}`, and each direction hits `primLinePts p₁ p₂` in `≤ 1` point!
  have hLeCard : S_le.card ≤ 9 := by
    let dirMap : Fin n × Fin n → ℤ × ℤ := fun w₀ => primVec ((w₀.1 : ℤ) - (a.1 : ℤ), (w₀.2 : ℤ) - (a.2 : ℤ))
    have hImgSub : S_le.image dirMap ⊆ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w₀, hw₀, rfl⟩
      have hNotGt := (Finset.mem_filter.mp hw₀).2
      have hLe1 : rInfVec (dirMap w₀) ≤ 1 := Nat.le_of_not_lt hNotGt
      unfold rInfVec at hLe1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
    have hInj : Set.InjOn dirMap (S_le : Set _) := by
      intro x hx y hy hEq
      have hxL := (Finset.mem_filter.mp hx).1
      have hyL := (Finset.mem_filter.mp hy).1
      have hxa : x ≠ a := fun h => hNotCol (h ▸ (Finset.mem_filter.mp hxL).2)
      have hya : y ≠ a := fun h => hNotCol (h ▸ (Finset.mem_filter.mp hyL).2)
      have hColAXY : Collinear (Process.toZ a) (Process.toZ x) (Process.toZ y) := by
        rw [collinear_iff_det2_eq_zero]
        have hMx := mul_primVec_eq ((x.1 : ℤ) - (a.1 : ℤ), (x.2 : ℤ) - (a.2 : ℤ))
        have hMy := mul_primVec_eq ((y.1 : ℤ) - (a.1 : ℤ), (y.2 : ℤ) - (a.2 : ℤ))
        have h1 : (x.1 : ℤ) - (a.1 : ℤ) = (gcdVec ((x.1 : ℤ) - (a.1 : ℤ), (x.2 : ℤ) - (a.2 : ℤ)) : ℤ) * (dirMap x).1 :=
          (congrArg Prod.fst hMx).symm
        have h2 : (x.2 : ℤ) - (a.2 : ℤ) = (gcdVec ((x.1 : ℤ) - (a.1 : ℤ), (x.2 : ℤ) - (a.2 : ℤ)) : ℤ) * (dirMap x).2 :=
          (congrArg Prod.snd hMx).symm
        have h3 : (y.1 : ℤ) - (a.1 : ℤ) = (gcdVec ((y.1 : ℤ) - (a.1 : ℤ), (y.2 : ℤ) - (a.2 : ℤ)) : ℤ) * (dirMap y).1 :=
          (congrArg Prod.fst hMy).symm
        have h4 : (y.2 : ℤ) - (a.2 : ℤ) = (gcdVec ((y.1 : ℤ) - (a.1 : ℤ), (y.2 : ℤ) - (a.2 : ℤ)) : ℤ) * (dirMap y).2 :=
          (congrArg Prod.snd hMy).symm
        let gx : ℤ := gcdVec ((x.1 : ℤ) - (a.1 : ℤ), (x.2 : ℤ) - (a.2 : ℤ))
        let gy : ℤ := gcdVec ((y.1 : ℤ) - (a.1 : ℤ), (y.2 : ℤ) - (a.2 : ℤ))
        unfold det2 Process.toZ
        dsimp only
        calc _ = (gx * (dirMap x).1) * (gy * (dirMap y).2) -
            (gx * (dirMap x).2) * (gy * (dirMap y).1) :=
              congrArg₂ (· - ·) (congrArg₂ (· * ·) h1 h4) (congrArg₂ (· * ·) h2 h3)
          _ = 0 := by rw [hEq]; ring
      by_contra hxy
      have hCol1 := (Finset.mem_filter.mp hxL).2
      have hCol2 := (Finset.mem_filter.mp hyL).2
      have hpZ : Process.toZ p₁ ≠ Process.toZ p₂ := fun h => hp (toZ_injective h)
      have hxyZ : Process.toZ x ≠ Process.toZ y := fun h => hxy (toZ_injective h)
      have haxZ : Process.toZ a ≠ Process.toZ x := fun h => hxa (toZ_injective h.symm)
      have hp₁XY := collinear_trans_of_ne hpZ hCol1 hCol2
      have hp₂XY := collinear_trans_of_ne hpZ.symm (collinear_symm_123 hCol1).1 (collinear_symm_123 hCol2).1
      have hXYa := (collinear_symm_123 hColAXY).2.2.2.1
      have hx₁a := collinear_trans_of_ne hxyZ (collinear_symm_123 hp₁XY).2.2.2.1 hXYa
      have hx₂a := collinear_trans_of_ne hxyZ (collinear_symm_123 hp₂XY).2.2.2.1 hXYa
      have ha₁₂ := collinear_trans_of_ne haxZ (collinear_symm_123 hx₁a).2.2.2.2 (collinear_symm_123 hx₂a).2.2.2.2
      exact hNotCol (collinear_symm_123 ha₁₂).2.2.2.1
    rw [← Finset.card_image_of_injOn hInj]
    exact le_trans (Finset.card_le_card hImgSub) (by decide)
  have hLe : (∑ w₀ ∈ S_le, (((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card : ℝ)) ≤
      18 * (n : ℝ) := by
    calc _ ≤ ∑ _w₀ ∈ S_le, (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun w₀ hw₀ => ?_
          have hwa : w₀ ≠ a := fun h => hNotCol (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₀).1).2)
          have hP := card_primLinePts_le_two_mul_n hn1 hwa.symm
          have hSub : ((primLinePts a w₀).filter fun w₁ => w₁ ≠ a).card ≤ (primLinePts a w₀).card :=
            Finset.card_filter_le _ _
          exact le_trans (by exact_mod_cast hSub) hP
      _ = (S_le.card : ℝ) * (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hLeCard) (by positivity)
      _ = 18 * (n : ℝ) := by ring
  have h18 : 18 * (n : ℝ) ≤ 20 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith
    nlinarith
  linarith

/-- Helper: total geometric blocking summed over ALL `w ∈ [0, n)²` on a Band-1 line `l`. -/
lemma sum_geomBlocked_on_band1Line_le {n R0 : ℕ} (hn3 : 3 ≤ n) (l : PaperBand1LineIdx n R0)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    let L := latticeLinePts l.dir l.toLatticeIntercept
    (∑ w ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ((L.filter fun v => v = w ∨ ∃ u ∈ st.placed \ L, Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)) ≤
      2 * (n : ℝ) + (st.placed.card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) := by
  intro L
  have hn1 : 1 ≤ n := by omega
  have hLCard : (L.card : ℝ) ≤ 2 * (n : ℝ) := by
    by_cases hL2 : 2 ≤ L.card
    · obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hSub : L ⊆ primLinePts p₁ p₂ := fun x hx => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        exact collinear_of_mem_latticeLinePts l.dir_ne_zero hp₁ hp₂ hx
      exact le_trans (by exact_mod_cast Finset.card_le_card hSub) (card_primLinePts_le_two_mul_n hn1 hp12)
    · have : (L.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : L.card ≤ 1)
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
  have hSplitW : ∀ w : Fin n × Fin n,
      ((L.filter fun v => v = w ∨ ∃ u ∈ st.placed \ L, Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ) ≤
      (if w ∈ L then (1 : ℝ) else 0) +
      ∑ u ∈ st.placed \ L, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ) := fun w => by
    have hSub : L.filter (fun v => v = w ∨ ∃ u ∈ st.placed \ L, Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)) ⊆
        (if w ∈ L then {w} else ∅) ∪ (st.placed \ L).biUnion (fun u => L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with rfl | ⟨u, hu, hCol⟩
      · exact Finset.mem_union_left _ (by rw [if_pos (Finset.mem_filter.mp hv).1]; exact Finset.mem_singleton_self v)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hCol⟩⟩)
    have h1 := le_trans (Finset.card_le_card hSub) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hSing : ((if w ∈ L then ({w} : Finset _) else ∅).card : ℝ) = if w ∈ L then 1 else 0 := by
      split_ifs <;> simp
    have h1R : ((L.filter fun v => v = w ∨ ∃ u ∈ st.placed \ L, Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ) ≤
        ((if w ∈ L then ({w} : Finset _) else ∅).card : ℝ) +
        ∑ u ∈ st.placed \ L, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hSum1 : (∑ w : Fin n × Fin n, if w ∈ L then (1 : ℝ) else 0) = (L.card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hPerU : ∀ u ∈ st.placed \ L,
      (∑ w : Fin n × Fin n, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)) ≤
      60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
    intro u hu
    have huNotL : u ∉ L := (Finset.mem_sdiff.mp hu).2
    -- Swap sum over `w` and `v ∈ L`: each `v ∈ L` has `v ≠ u`, and `w ∈ primLinePts u v` (note `w = u` is excluded? No, `w = u` adds `+1` per `v`, still `≤ |primLinePts u v|`!):
    -- Wait: `(primLinePts u v).filter (· ≠ u)` excludes `w = u`, and `w = u` adds at most `L.card ≤ 2 n`!
    -- Even better: `∑ w, |(L.filter (Collinear u w v))| = ∑ v ∈ L, |(Finset.univ.filter (Collinear u · v))| = ∑ v ∈ L, |primLinePts u v|`!
    have hSwap : (∑ w : Fin n × Fin n, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)) =
        ∑ v ∈ L, ((primLinePts u v).card : ℝ) := by
      have hNat : (∑ w : Fin n × Fin n, (L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card) =
          ∑ v ∈ L, (primLinePts u v).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold primLinePts
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hIff : Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v) ↔
            Collinear (Process.toZ u) (Process.toZ v) (Process.toZ w) :=
          ⟨fun h => (collinear_symm_123 h).2.1, fun h => (collinear_symm_123 h).2.1⟩
        simp only [hIff]
      exact_mod_cast hNat
    rw [hSwap]
    have hAdd1 : ∀ v ∈ L, ((primLinePts u v).card : ℝ) ≤ (((primLinePts u v).filter (· ≠ u)).card : ℝ) + 1 := fun v _ => by
      have hSub : primLinePts u v ⊆ ((primLinePts u v).filter (· ≠ u)) ∪ {u} := fun x hx => by
        by_cases hxu : x = u
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxu)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxu⟩)
      exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans (Finset.card_union_le _ _) (by simp))
    -- Wait: `60 n τ ln n` ALREADY has room of `25 - 18 = 7 n τ ln n > 2 n`! Let's check `L.card ≤ 1` vs `2 ≤ L.card`:
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
    have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
    by_cases hL2 : 2 ≤ L.card
    · obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hNotCol : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ u) := by
        intro hCol
        apply huNotL
        -- `p₁ ≠ p₂ ∈ L` and `Collinear p₁ p₂ u` implies `u ∈ L`!
        have hd1 := (Finset.mem_filter.mp hp₁).2
        have hd2 := (Finset.mem_filter.mp hp₂).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        unfold Collinear Process.toZ at hCol
        dsimp only at hCol
        have hD : l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ)) := by linarith
        have hpDiff : (p₂.1 : ℤ) - (p₁.1 : ℤ) ≠ 0 ∨ (p₂.2 : ℤ) - (p₁.2 : ℤ) ≠ 0 := by
          by_contra h0; push Not at h0; apply hp12
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rcases hpDiff with hpx | hpy
        · have hMul : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) = 0 := by
            calc _ = ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((u.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((u.1 : ℤ) - (p₁.1 : ℤ))) := by
                  rw [← hd1]; ring
              _ = l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ))) -
                    (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((u.1 : ℤ) - (p₁.1 : ℤ)) := by ring
              _ = l.dir.1 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) -
                    (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((u.1 : ℤ) - (p₁.1 : ℤ)) := by rw [← hD, hCol]
              _ = 0 := by ring
          linarith [(mul_eq_zero.mp hMul).resolve_left hpx]
        · have hMul : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) = 0 := by
            calc _ = ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((u.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((u.1 : ℤ) - (p₁.1 : ℤ))) := by
                  rw [← hd1]; ring
              _ = (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
                    l.dir.2 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((u.1 : ℤ) - (p₁.1 : ℤ))) := by ring
              _ = (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((u.2 : ℤ) - (p₁.2 : ℤ)) -
                    l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((u.2 : ℤ) - (p₁.2 : ℤ))) := by rw [hD, ← hCol]
              _ = 0 := by ring
          linarith [(mul_eq_zero.mp hMul).resolve_left hpy]
      have hLSub : L ⊆ primLinePts p₁ p₂ := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, collinear_of_mem_latticeLinePts l.dir_ne_zero hp₁ hp₂ hx⟩
      have hC := card_cone_pairs_all_le hn3 hp12 hNotCol
      have hSum1' : (∑ v ∈ L, ((primLinePts u v).card : ℝ)) ≤
          (∑ v ∈ L, (((primLinePts u v).filter (· ≠ u)).card : ℝ)) + (L.card : ℝ) := by
        calc _ ≤ ∑ v ∈ L, ((((primLinePts u v).filter (· ≠ u)).card : ℝ) + 1) := Finset.sum_le_sum hAdd1
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hSubSum : (∑ v ∈ L, (((primLinePts u v).filter (· ≠ u)).card : ℝ)) ≤
          ∑ v ∈ primLinePts p₁ p₂, (((primLinePts u v).filter (· ≠ u)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hLSub fun _ _ _ => Nat.cast_nonneg _
      have h2n : 2 * (n : ℝ) ≤ 5 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith
        nlinarith
      linarith [hSum1', hSubSum, hC, hLCard, h2n]
    · -- `L.card ≤ 1`:
      calc ∑ v ∈ L, ((primLinePts u v).card : ℝ)
          ≤ ∑ _v ∈ L, (2 * (n : ℝ)) := Finset.sum_le_sum fun v hv =>
            card_primLinePts_le_two_mul_n hn1 (fun h => huNotL (h ▸ hv))
        _ = (L.card : ℝ) * (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : L.card ≤ 1)) (by positivity)
        _ ≤ 60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by
            have h1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by nlinarith
            nlinarith
  calc _ ≤ ∑ w : Fin n × Fin n, ((if w ∈ L then (1 : ℝ) else 0) +
          ∑ u ∈ st.placed \ L, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)) :=
        Finset.sum_le_sum fun w _ => hSplitW w
    _ = (L.card : ℝ) + ∑ u ∈ st.placed \ L,
          ∑ w : Fin n × Fin n, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ) := by
        rw [Finset.sum_add_distrib, hSum1, Finset.sum_comm]
    _ ≤ 2 * (n : ℝ) + ((st.placed \ L).card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) := by
        have hS : (∑ u ∈ st.placed \ L,
              ∑ w : Fin n × Fin n, ((L.filter fun v => Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)) ≤
            ∑ _u ∈ st.placed \ L, (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) :=
          Finset.sum_le_sum hPerU
        rw [Finset.sum_const, nsmul_eq_mul] at hS
        linarith
    _ ≤ 2 * (n : ℝ) + (st.placed.card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) := by
        have hSubC : ((st.placed \ L).card : ℝ) ≤ (st.placed.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hPos : 0 ≤ 60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith

/-- Helper: expected value of `bernHitCount S` under `bernWeight p` equals `∑ i ∈ S, p i`. -/
lemma sum_bernWeight_mul_hitCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (_hp0 : ∀ i, 0 ≤ p i) (_hp1 : ∀ i, p i ≤ 1) (S : Finset ι) :
    (∑ bits : ι → Bool, bernWeight p bits * bernHitCount S bits) = ∑ i ∈ S, p i := by
  have h1 : (∑ bits : ι → Bool, bernWeight p bits * bernHitCount S bits) =
      ∑ i ∈ S, ∑ bits : ι → Bool, bernWeight p bits * (if bits i = true then (1 : ℝ) else 0) := by
    simp only [bernHitCount, bitReal]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => sum_bernWeight_ite_true p i

private lemma aux_not_rule_of_lt_prefixStop {S : Type*} {N j : ℕ}
    (r : FailureRule S N) (ω : Fin (N + 1) → S) (hjN : j ≤ N) (hjLt : j < prefixStop r ω) :
    ¬ r ⟨j, Nat.lt_succ_of_le hjN⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN⟩) :=
  fun hBad => Nat.not_le_of_lt hjLt
    ((firstFailure_le_iff (fun i => r i (pathPrefix ω i)) ⟨j, Nat.lt_succ_of_le hjN⟩).mpr ⟨_, le_rfl, hBad⟩)

private lemma aux_path_init_eq {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω) :
    ω ⟨0, Nat.zero_lt_succ N⟩ = initFullState n L_idx :=
  (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hPos).1

private lemma aux_path_step_pos {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (j : Fin N) : 0 < fullThreeBandTrans spec j.1 (ω j.castSucc) (ω j.succ) := by
  by_contra hle
  have h0 : (fullThreeBandKernel spec).trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
    le_antisymm (not_lt.mp hle) ((fullThreeBandKernel spec).nonneg j.1 _ _)
  have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hw0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
    change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
    unfold pathWeight; rw [hProd0, mul_zero]
  linarith

private lemma aux_path_step_openSet_subset {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (j : Fin N) : (ω j.succ).openSet ⊆ (ω j.castSucc).openSet :=
  fullThreeBandTrans_openSet_subset spec j.1 (ω j.castSucc) (ω j.succ) (aux_path_step_pos spec ω hPos j)

private lemma aux_path_step_aborted_false {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (j : Fin N) (hPrev : (ω j.castSucc).aborted = false)
    (hNE : ∀ c ∈ spec.A_cur j.1, ((ω j.castSucc).openSet ∩ spec.cellPts c).card ≠ 0) :
    (ω j.succ).aborted = false :=
  fullThreeBandTrans_not_aborted_of_active_nonempty spec j.1 (ω j.castSucc) (ω j.succ)
    hPrev hNE (aux_path_step_pos spec ω hPos j)

private lemma aux_path_step_lineState_mono {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (j : Fin N) (l : L_idx) : ((ω j.castSucc).lineState l).1 ≤ ((ω j.succ).lineState l).1 :=
  fullThreeBandTrans_lineState_mono spec j.1 (ω j.castSucc) (ω j.succ) (aux_path_step_pos spec ω hPos j) l

/-- Frozen open-loss count on Band-1 line `l` up to `band1LineClosedRule l`. -/
noncomputable def frozenBand1Lost {n N : ℕ} {R0 : ℕ}
    (l : PaperBand1LineIdx n R0) :
    ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ
  | 0, ω =>
      if h0 : 0 ≤ N then
        ((latticeLinePts l.dir l.toLatticeIntercept \ (ω ⟨0, Nat.lt_succ_of_le h0⟩).openSet).card : ℝ)
      else 0
  | j + 1, ω =>
      if hN : j + 1 ≤ N then
        if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then
          ((latticeLinePts l.dir l.toLatticeIntercept \ (ω ⟨j + 1, Nat.lt_succ_of_le hN⟩).openSet).card : ℝ)
        else
          frozenBand1Lost l j ω
      else
        frozenBand1Lost l j ω

lemma frozenBand1Lost_eq_of_lt {n N R0 : ℕ} (l : PaperBand1LineIdx n R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    ∀ k : ℕ, (hk : k ≤ N) → k < prefixStop (band1LineClosedRule (N := N) l) ω →
      frozenBand1Lost (N := N) l k ω =
        ((latticeLinePts l.dir l.toLatticeIntercept \ (ω ⟨k, Nat.lt_succ_of_le hk⟩).openSet).card : ℝ)
  | 0, hk, _ => by unfold frozenBand1Lost; simp only [hk, ↓reduceDIte]
  | j + 1, hk, hLt => by unfold frozenBand1Lost; simp only [hk, ↓reduceDIte, hLt, ↓reduceIte]

lemma frozenBand1Lost_eq_of_not_lt {n N R0 : ℕ} (l : PaperBand1LineIdx n R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) (j : ℕ)
    (hNotLt : ¬ (j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω)) :
    frozenBand1Lost (N := N) l (j + 1) ω = frozenBand1Lost (N := N) l j ω := by
  by_cases hN : j + 1 ≤ N
  · change (if hN' : j + 1 ≤ N then if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then _
      else frozenBand1Lost (N := N) l j ω else frozenBand1Lost (N := N) l j ω) = _
    simp only [hN, ↓reduceDIte, hNotLt, ↓reduceIte]
  · change (if hN' : j + 1 ≤ N then if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then _
      else frozenBand1Lost (N := N) l j ω else frozenBand1Lost (N := N) l j ω) = _
    simp only [hN, ↓reduceDIte]

lemma frozenBand1Lost_isMeasurable {n N R0 : ℕ} (l : PaperBand1LineIdx n R0) :
    ∀ k ≤ N, IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (frozenBand1Lost (N := N) l k)
  | 0, _, ω₁, ω₂, hEq => by
      have h0 := agree_of_pathFiltration_eq (Nat.zero_le N) hEq ⟨0, Nat.zero_lt_succ N⟩ le_rfl
      unfold frozenBand1Lost; simp only [Nat.zero_le, ↓reduceDIte]; rw [h0]
  | j + 1, hj1, ω₁, ω₂, hEq => by
      have hPrev := frozenBand1Lost_isMeasurable l j (Nat.le_of_succ_le hj1)
      have hAt := agree_of_pathFiltration_eq hj1 hEq ⟨j + 1, Nat.lt_succ_of_le hj1⟩ le_rfl
      have hIff : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₁ ↔
          j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₂ := by
        have hLe := decide_eq_decide.mp (prefixStop_le_isMeasurable hj1 (band1LineClosedRule (N := N) l) ω₁ ω₂ hEq)
        omega
      unfold frozenBand1Lost; simp only [hj1, ↓reduceDIte]
      by_cases hLt : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₁
      · rw [ite_eq_left_iff.mpr fun h => absurd hLt h, ite_eq_left_iff.mpr fun h => absurd (hIff.mp hLt) h, hAt]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hLt, ite_eq_right_iff.mpr fun h => absurd h (mt hIff.mpr hLt)]
        exact isMeasurable_mono (Nat.le_succ j) hPrev ω₁ ω₂ hEq

/-- One-step increment of `frozenBand1Lost`. -/
noncomputable def frozenBand1LostDiff {n N R0 : ℕ} (l : PaperBand1LineIdx n R0) (j : ℕ) :
    (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  fun ω => frozenBand1Lost (N := N) l (j + 1) ω - frozenBand1Lost (N := N) l j ω

private lemma earlyBand1CoinBound {α : Type*} {i j : Fintype α}
    {f : α → ℝ} {b : ℝ} (h : (∑ x ∈ @Finset.univ α i, f x) ≤ b) :
    (∑ x ∈ @Finset.univ α j, f x) ≤ b := by
  cases Subsingleton.elim i j
  exact h

private abbrev earlyBand1TailConclusion (M_dir : ℕ) (γ : ℝ) : Prop :=
    ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn3
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump certScheduleBaseActual.R0 k pref) →
        μ.probOf (fun ω =>
            prefixStop (ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ) ω ≤ N ∧
            prefixStop (ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ) ω ≤ prefixStop rStop ω) ≤
          (Fintype.card (PaperBand1LineIdx n certScheduleBaseActual.R0) : ℝ) *
            ((2 * (N : ℝ) + 1) * Real.exp (-((Real.log (n : ℝ)) ^ 2)))

set_option Elab.async false in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
private theorem earlyBand1Tail_core
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγHi : γ ≤ 1 / 100) :
    earlyBand1TailConclusion M_dir γ := by
  unfold earlyBand1TailConclusion
  let p := certScheduleBaseActual
  let D : ℕ := Fintype.card (PaperBand1DirIdx p.R0)
  let c_beta : ℝ := ((45 / 100 : ℝ) * certEpsDir / 2) ^ D
  have hcBetaPos : 0 < c_beta := by dsimp only [c_beta]; unfold certEpsDir; positivity
  let C_thin : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax
  have hCthin0 : 0 ≤ C_thin := by
    dsimp only [C_thin]; unfold certAlphaDiscDerivMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
  let C_mean : ℝ := (640000 / c_beta) * 124 + (D : ℝ) + 2 * (D : ℝ) * certBand1RateConst + 2 * C_thin + 4
  have hCmeanPos : 0 < C_mean := by dsimp only [C_mean]; have := certBand1RateConst_pos; positivity
  have hAreaAcc := exists_N_areaAcc (R0 := p.R0) (M_dir := M_dir) hM
    (ε_area := (1 / 4 : ℝ)) (by norm_num)
  let N_area := Classical.choose hAreaAcc
  have hAreaAll := Classical.choose_spec hAreaAcc
  have hTauExistence := exists_N_tauMax_le_rpow (δ := γ / 4) (by linarith)
  let N_tau := Classical.choose hTauExistence
  have hTau := (Classical.choose_spec hTauExistence).2
  have hRoomExistence := exists_certStage_shortWindow_room hγ0
  let N_room := Classical.choose hRoomExistence
  have hRoom := (Classical.choose_spec hRoomExistence).2
  have hBcapExistence := exists_frozenWindow_band1_loadCap (R₀ := p.R0) hM hDiv80k hMSize
    (fun d hd x y => (certM400_all_directions_pure d hd x y).1)
  let N_bcap := Classical.choose hBcapExistence
  have hBcap := (Classical.choose_spec hBcapExistence).2
  have hLog1Existence := exists_N_const_mul_log_pow_le_rpow (C := 8 * C_mean) (δ := γ / 4) (by linarith) 1
  let N_log1 := Classical.choose hLog1Existence
  have hLog1 := (Classical.choose_spec hLog1Existence).2
  have hLog2Existence := exists_N_const_mul_log_pow_le_rpow
    (C := 2 * ((D : ℝ) + 4 * (D : ℝ) * certBand1RateConst + 4 * C_thin + 4))
    (δ := (14 / 1000 : ℝ) * certEps0) (by unfold certEps0; positivity) 2
  let N_log2 := Classical.choose hLog2Existence
  have hLog2 := (Classical.choose_spec hLog2Existence).2
  have hFrExistence := exists_N_const_mul_log_pow_le_rpow
    (C := 128 * (C_mean + 2)) (δ := (1 / 2 : ℝ)) (by norm_num) 3
  let N_fr := Classical.choose hFrExistence
  have hFr := (Classical.choose_spec hFrExistence).2
  have hExpSmallExistence := exists_N_const_mul_log_pow_le_rpow
    (C := 8 * (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip))
    (δ := γ / 2) (by linarith) 1
  let N_exp := Classical.choose hExpSmallExistence
  have hExpSmall := (Classical.choose_spec hExpSmallExistence).2
  let N_size : ℕ := Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_q2 : ℕ := max 8 (max N_area (max N_tau (max N_room (max N_bcap (max N_log1 (max N_log2 (max N_fr (max N_exp (max N_size (4 * certMassDen))))))))))
  have hCminExistence := exists_N_pos_area_cell_nonempty p.R0 M_dir hM
  let N_cmin := Classical.choose hCminExistence
  have hCmin := (Classical.choose_spec hCminExistence).2
  let N_rate : ℕ := Nat.ceil certBand1RateConst
  let N₀ : ℕ := max N_q2 (max (max N_cmin N_rate) 100)
  refine ⟨N₀, le_trans (le_max_left 8 _) (le_max_left _ _), fun n hnGe hn3 => ?_⟩
  have hQB : N_q2 ≤ n := (le_max_left N_q2 _).trans hnGe
  simp only [N_q2, max_le_iff] at hQB
  rcases hQB with ⟨_, hAreaN, hTauN, hRoomN, hBcapN, hLog1N, hLog2N, hFrN, hExpN, hSizeN, hMassN⟩
  have hExtraN : max N_cmin N_rate ≤ n := (le_max_left _ 100).trans ((le_max_right N_q2 _).trans hnGe)
  have hCminN : N_cmin ≤ n := (le_max_left _ _).trans hExtraN
  have hRateN : N_rate ≤ n := (le_max_right _ _).trans hExtraN
  have hRateLe : certBand1RateConst ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hRateN)
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn3
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  intro hn' N RB2 spec μ rStop hCovCore hCovCone
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
  let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - γ))
  have hmHiLe : (m_hi : ℝ) ≤ (n : ℝ) ^ (1 - γ) := Nat.floor_le (by positivity)
  have hmRoom : m_hi + 1 ≤ n / certMassDen := hRoom n hRoomN m_hi hmHiLe
  have hmHiLeN : m_hi ≤ N := by
    have h1 := certStage_shortWindow_end_le_horizon (0 : Fin 10594) hmRoom
    have h0 : certTick (unifiedCumMassNum (0 : Fin 10594).castSucc) n = 0 := by
      unfold certTick unifiedCumMassNum; simp [certMassDen]
    rw [h0, zero_add] at h1; exact h1
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; positivity
    have hCeilLe : Nat.ceil ((10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir)) ≤ n :=
      (Nat.le_succ _).trans hSizeN
    have h1 : (10594 : ℝ) * certMaxStageRate / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hCeilLe)
    have := (div_le_iff₀ hPos).mp h1; linarith
  -- Uniform `qSl ≥ 1/2` and `∏ β_tot ≥ c_beta` across `j ≤ m_hi`!
  have hQSlHalf : ∀ j ≤ m_hi, ∀ c : PaperRefinedCell p.R0,
      (1 / 2 : ℝ) ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
    intro j hj c
    -- `alphaTot(j, c) * ln n ≤ j * (C_thin + Lip) * ln n / n ≤ 1 / 4`, so `exp(-1/4) ≥ 1/2`!
    have hTele : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c * Real.log (n : ℝ) ≤ 1 / 4 := by
      have h0 : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 0 c = 0 := by
        unfold concreteAlphaTotGen; simp
      have hSumEq : concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c * Real.log (n : ℝ) =
          ∑ i ∈ Finset.range j,
            (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (i + 1) c -
             concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 i c) * Real.log (n : ℝ) := by
        rw [← Finset.sum_mul]
        let alpha := concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        let f : ℕ → ℝ := fun i => alpha i c
        change f j * _ = (∑ i ∈ Finset.range j, (f (i + 1) - f i)) * _
        rw [Finset.sum_range_sub f, show f 0 = 0 from h0, sub_zero]
      rw [hSumEq]
      have hStep : ∀ i ∈ Finset.range j,
          (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (i + 1) c -
           concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 i c) * Real.log (n : ℝ) ≤
          (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ)) := by
        intro i hi
        have hiLt : i < N := lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hi) hj) hmHiLeN
        have hQ := (concreteAlphaTotGen_step_sub_left_le hn3 p.R0 M_dir RB2
          (C0 := p.C0) (uMax := p.uMax) (eta1 := p.eta1) i c).2
        have hBar : concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 i c ≤ certAlphaDiscDerivMax := by
          unfold concreteAlphaDiscDerivBarGen finsetMaxReal; split_ifs with hNe
          · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hiLt.le v'
          · unfold certAlphaDiscDerivMax; norm_num
        have hLipNN : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
        have hDivN : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left hLogPos.le hnPos (by nlinarith)
        have hHazard : concreteHLowMax p.C0 p.uMax p.eta1 n i =
            (20 * p.C0 * p.uMax * p.eta1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          unfold concreteHLowMax
          ring
        rw [hHazard] at hQ
        have hMulBar := mul_le_mul_of_nonneg_right hBar (div_nonneg hLogPos.le hnPos.le)
        have hErr := mul_le_mul (show certAlphaDiscStepLip / 2 ≤ certAlphaDiscStepLip by linarith)
          hDivN (div_nonneg hLogPos.le (sq_nonneg _)) hLipNN
        nlinarith only [hQ, hMulBar, hErr]
      calc _ ≤ (j : ℝ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ))) := by
            calc _ ≤ ∑ _i ∈ Finset.range j, _ := Finset.sum_le_sum hStep
              _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (1 - γ) * ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ))) := by
            have hjLe : (j : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hj) hmHiLe
            have hNN : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * (Real.log (n : ℝ) / (n : ℝ)) := by
              have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
            exact mul_le_mul_of_nonneg_right hjLe hNN
        _ = ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) * Real.log (n : ℝ)) / ((n : ℝ) ^ γ) := by
            rw [Real.rpow_sub hnPos, Real.rpow_one]; field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos γ).ne']
        _ ≤ 1 / 4 := by
            have hE := hExpSmall n hExpN
            rw [pow_one] at hE
            have hGe : (n : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
            have hPos := Real.rpow_pos_of_pos hnPos γ
            rw [div_le_iff₀ hPos]
            have h8 := mul_le_mul_of_nonneg_left (hE.trans hGe) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
            nlinarith only [h8, hPos]
    unfold concreteQSlHatGen
    have h1 : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) := by norm_num
    have h2 : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr (by linarith))
  have hBetaLo : ∀ j ≤ N, ∀ c : PaperRefinedCell p.R0,
      c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c.band1Band d) := by
    intro j hj c
    dsimp only [c_beta, D]
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
    have hCap := hBcap n hBcapN j hj d (c.band1Band d)
    have hLo := betaTotOf_band1ParamOfLoad_ge_of_cap (Λ := band1CumLoadStep M_dir n j d.1 (c.band1Band d))
      (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) hCap
    change 45 / 100 * certEpsDir / 2 ≤ betaTotOf (band1ParamOfLoad (band1CumLoadStep M_dir n j d.1 (c.band1Band d)))
    convert hLo using 1 <;> ring
  -- Uniform `pCell / |open ∩ cellPts|` upper bound on `j < m_hi` under `¬ ruleGloCore`:
  have hPickMax : ∀ (j : ℕ) (hj : j < m_hi), ∀ ω, j < prefixStop rStop ω →
      ∀ c ∈ spec.A_cur j,
        ((ω ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hj) hmHiLeN)⟩).openSet ∩ spec.cellPts c).card ≠ 0 ∧
        spec.pCell j c / (((ω ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hj) hmHiLeN)⟩).openSet ∩ spec.cellPts c).card : ℝ) ≤
          (1280000 / c_beta) / ((n : ℝ) ^ 2) := by
    intro j hj ω hjI c hc
    have hjN : j < N := lt_of_lt_of_le hj hmHiLeN
    have hNotCore : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hjN.le⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) :=
      hCovCore _ _ (aux_not_rule_of_lt_prefixStop rStop ω hjN.le hjI)
    have hNotMac : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 ⟨j, Nat.lt_succ_of_le hjN.le⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) := fun h => hNotCore (Or.inl h)
    have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ (Fin.last j) = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by
      unfold pathPrefix; congr 1
    have hTrack : |(((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
        certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
      by_contra hGt; push Not at hGt
      apply hNotMac; refine ⟨hjN, c, hc, ?_⟩; rw [hPt]; exact hGt
    have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hjN hc
    have hcFin := hcProp.1
    have hCellNe : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 :=
      hCmin n hCminN hn c hcFin hcProp.2.1
    have hCellPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCellNe)
    have hQHatLo : (c_beta / 2) ≤ concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
      change c_beta / 2 ≤ (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c.band1Band d)) * _
      rw [div_eq_mul_inv]
      exact mul_le_mul (hBetaLo j hjN.le c) (by simpa only [one_div] using hQSlHalf j hj.le c)
        (by norm_num) (hcBetaPos.le.trans (hBetaLo j hjN.le c))
    have hQRefPos : 0 < concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
      unfold concreteQRef concreteQRefGen; exact mul_pos hCellPos (by linarith)
    have hTolHalf : certGloCoreRelTol ≤ 1 / 2 := by unfold certGloCoreRelTol; norm_num
    have hOpenGe : (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c ≤
        (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have hTolMul := mul_le_mul_of_nonneg_right hTolHalf hQRefPos.le
      linarith only [(abs_le.mp hTrack).1, hTolMul]
    have hOpenPos : (0 : ℝ) < (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hOpenGe
    have hOpenNe : ((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ spec.cellPts c).card ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hOpenPos)
    refine ⟨hOpenNe, ?_⟩
    have hOpenGe2 : (c_beta / 4) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
        (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * (c_beta / 2)) ≤
          (1 / 2 : ℝ) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        unfold concreteQRef concreteQRefGen
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQHatLo hCellPos.le) (by norm_num)
      linarith
    have hPCell : spec.pCell j c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n j) c * polyArea p.R0 M_dir c :=
      unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n j) hc
    have hVel : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c ≤ 160000 := stage_cell_velocity_le _ c
    have hArea := hAreaAll n hAreaN hn c hcFin hCellNe
    have hAreaDiv : polyArea p.R0 M_dir c / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hUp : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2 := by
        linarith [(abs_le.mp hArea.2).2]
      rw [div_le_div_iff₀ hCellPos (sq_pos_of_pos hnPos)]
      have := (div_le_iff₀ hCellPos).mp hUp; linarith
    have hp0 : 0 ≤ spec.pCell j c := spec.hp0 j c hc
    have hDiv : spec.pCell j c / (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤
        spec.pCell j c / ((c_beta / 4) * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) :=
      div_le_div_of_nonneg_left hp0 (by positivity) hOpenGe2
    calc _ ≤ (4 / c_beta) * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j) c *
          (polyArea p.R0 M_dir c / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) := by
          refine le_trans hDiv (le_of_eq ?_)
          change spec.pCell j c / _ = _; rw [hPCell]; field_simp [hcBetaPos.ne', hCellPos.ne'] <;> ring
      _ ≤ (4 / c_beta) * 160000 * (2 / ((n : ℝ) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVel (by positivity)) hAreaDiv
            (div_nonneg hArea.1.le hCellPos.le) (by positivity)
      _ = (1280000 / c_beta) / ((n : ℝ) ^ 2) := by ring
  -- Now union bound over all Band-1 lines `l : PaperBand1LineIdx n p.R0` via Freedman on `frozenBand1Lost l`!
  have hSubUnion : μ.probOf (fun ω =>
        prefixStop (ruleExtBand1LineEarlyLower p.R0 γ) ω ≤ N ∧
        prefixStop (ruleExtBand1LineEarlyLower p.R0 γ) ω ≤ prefixStop rStop ω) ≤
      ∑ l : PaperBand1LineIdx n p.R0, μ.probOf (fun ω =>
        ∃ k : Fin (N + 1), k.1 ≤ m_hi ∧ k.1 ≤ prefixStop rStop ω ∧
          ((ω k).lineState l).1 < 2 ∧
          ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) <
            ((latticeLinePts l.dir l.toLatticeIntercept \ (ω k).openSet).card : ℝ)) := by
    refine le_trans (μ.probOf_mono ?_) (μ.probOf_exists_univ_le _)
    rintro ω ⟨hLeN, hLeStop⟩
    let k : Fin (N + 1) := ⟨prefixStop (ruleExtBand1LineEarlyLower p.R0 γ) ω, Nat.lt_succ_of_le hLeN⟩
    have hF := ((firstFailure_eq_iff (fun j => ruleExtBand1LineEarlyLower p.R0 γ j (pathPrefix ω j)) k).mp rfl).1
    have hPt : pathPrefix ω k (Fin.last k.1) = ω k := by
      unfold pathPrefix
      congr 1
    change k.1 ≤ m_hi ∧ ∃ l : PaperBand1LineIdx n p.R0,
      ((pathPrefix ω k (Fin.last k.1)).lineState l).1 < 2 ∧
      ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) <
        ((latticeLinePts l.dir l.toLatticeIntercept \ (pathPrefix ω k (Fin.last k.1)).openSet).card : ℝ) at hF
    rw [hPt] at hF
    rcases hF with ⟨hkM, l, hLt2, hGt⟩
    exact ⟨l, k, hkM, hLeStop, hLt2, hGt⟩
  refine le_trans hSubUnion ?_
  calc _ ≤ ∑ _l : PaperBand1LineIdx n p.R0, ((2 * (N : ℝ) + 1) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        -- Single Band-1 line `l` Freedman discharge!
        let L := latticeLinePts (n := n) l.dir l.toLatticeIntercept
        have hLCard : (L.card : ℝ) ≤ 2 * (n : ℝ) := by
          by_cases hL2 : 2 ≤ L.card
          · obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
            have hSub : L ⊆ primLinePts p₁ p₂ := fun x hx =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, collinear_of_mem_latticeLinePts l.dir_ne_zero hp₁ hp₂ hx⟩
            exact le_trans (by exact_mod_cast Finset.card_le_card hSub) (card_primLinePts_le_two_mul_n (by omega) hp12)
          · have : (L.card : ℝ) ≤ 1 := (by exact_mod_cast (by omega : L.card ≤ 1)); linarith
        let rComb : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N :=
          orFailureRule (orFailureRule (ruleOrCut rStop m_hi) (band1LineClosedRule (N := N) l))
            (ruleStateAborted (n := n) (N := N))
        let I_comb := prefixStop rComb
        have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_comb ω)) := fun j hj ω₁ ω₂ hEq => by
          have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rComb ω₁ ω₂ hEq)
          dsimp only [I_comb]; exact decide_eq_decide.mpr (by omega)
        have hIlt : ∀ (j : ℕ) (hj : j ≤ N) ω, j < I_comb ω ↔
            j < prefixStop rStop ω ∧ j < m_hi ∧ j < prefixStop (band1LineClosedRule (N := N) l) ω ∧
            j < prefixStop (ruleStateAborted (n := n) (N := N)) ω := fun j hj ω => by
          dsimp only [I_comb, rComb]
          rw [prefixStop_orFailureRule, prefixStop_orFailureRule, lt_min_iff, lt_min_iff,
            lt_prefixStop_ruleOrCut_iff rStop m_hi ω hj]; tauto
        let M_v : ℝ := 2 * (D : ℝ) * certBand1RateConst
        let M_t : ℝ := 2 * C_thin * Real.log (n : ℝ)
        let L_ch : ℝ := (Real.log (n : ℝ)) ^ 2
        let B_step : ℝ := 2 * ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0))
        have hBstepPos : 0 < B_step := by dsimp only [B_step]; positivity
        have hBstepGe : ((n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)) + (D : ℝ) + (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_step := by
          have hL2 := hLog2 n hLog2N
          have hAlg : (D : ℝ) + (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤
              2 * ((D : ℝ) + 4 * (D : ℝ) * certBand1RateConst + 4 * C_thin + 4) * (Real.log (n : ℝ)) ^ 2 := by
            dsimp only [M_v, M_t, L_ch]
            have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
            have h2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
            have h3 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
            have h4 : 0 ≤ certBand1RateConst := certBand1RateConst_pos.le
            have h1m := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (D : ℝ) + 4 * (D : ℝ) * certBand1RateConst by positivity)
            have h2m := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C_thin by positivity)
            nlinarith [h1, h1m, h2m]
          dsimp only [B_step]; linarith
        let badJ : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop :=
          fun j ω => B_step < |frozenBand1LostDiff (N := N) l j ω|
        let Mt : PUnit.{1} → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → ℝ :=
          fun _ k ω => ∑ j ∈ Finset.range k,
            centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω
        -- Step A: `condExp (badIndicator (badJ j)) ≤ 2 * exp(-L_ch)` on `j < I_comb ω`!
        have hCondBad : ∀ j < N, ∀ ω, j < I_comb ω →
            μ.condExp ℱ j (badIndicator (badJ j)) ω ≤ 2 * Real.exp (-L_ch) := by
          intro j hj ω hjI
          rcases (hIlt j hj.le ω).mp hjI with ⟨hjStop, hjMhi, hjOpen, hjNotAb⟩
          by_cases hFib : μ.fiberProb ℱ j ω = 0
          · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          have hNotAbSt : st.aborted = false := by
            have hR := aux_not_rule_of_lt_prefixStop (ruleStateAborted (n := n) (N := N)) ω hj.le hjNotAb
            unfold ruleStateAborted at hR
            have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
            rw [hPt] at hR; exact Bool.eq_false_iff.mpr hR
          have hNE : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0 :=
            fun c hc => (hPickMax j hjMhi ω hjStop c hc).1
          have hNotCone : ¬ ruleExtConeJump p.R0 ⟨j, Nat.lt_succ_of_le hj.le⟩
              (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) :=
            hCovCone _ _ (aux_not_rule_of_lt_prefixStop rStop ω hj.le hjStop)
          have hPtJ : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
          have hGeomCap : ∀ w ∈ st.openSet,
              ((stepFromCoins spec.linePts st w (fun _ => false) (fun _ => false)).lineState l).1 < 2 ∨ True →
              (w ∉ L ∨ st.lineState l = 0) →
              (((st.openSet ∩ L) ∩ geometricBlocked st.placed w).card : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
            intro w hwO _ hNoCl
            by_cases hL2 : 2 ≤ L.card
            · obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
              by_cases hwL : w ∈ L
              · -- `w ∈ L` and `st.lineState l = 0`: every `v ∈ (st.openSet ∩ L) ∩ geometricBlocked st.placed w`
                -- must equal `w` (or else `u ∈ st.placed` collinear with `w, v ∈ L` lies in `L`, contradicting `st.lineState l = 0` —
                -- WAIT: use `hPos` fiber for `FullBand1Invariant`? Even simpler: `((st.openSet ∩ L) ∩ geometricBlocked st.placed w) ⊆ {w}`
                -- if `st.placed ∩ L = ∅`! And we get `st.placed ∩ L = ∅` from `hFiber ≠ 0` → `∃ ω'` with `0 < μ.prob ω'` → `FullBand1Invariant`!).
                have hExPos : ∃ ω', ℱ.hist j ω' = ℱ.hist j ω ∧ 0 < μ.prob ω' := by
                  by_contra hNone; push Not at hNone
                  apply hFib; unfold FinProbSpace.fiberProb
                  refine Finset.sum_eq_zero fun ω' _ => ?_
                  split_ifs with hH
                  · exact le_antisymm (hNone ω' hH) (μ.prob_nonneg ω')
                  · rfl
                rcases hExPos with ⟨ω', hH', hP'⟩
                have hAt' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH' _ le_rfl
                have hInv1 := hAt' ▸ fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hP' j hj.le
                have hSt0 : st.lineState l = 0 := hNoCl.resolve_left (fun h => h hwL)
                have hSubW : (st.openSet ∩ L) ∩ geometricBlocked st.placed w ⊆ {w} := by
                  intro v hv
                  rw [Finset.mem_singleton]
                  by_contra hvw
                  have hvL := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
                  rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2 with rfl | ⟨u, huPl, hCol⟩
                  · exact hvw rfl
                  · -- `w ≠ v ∈ L` and `Collinear u w v` imply `u ∈ L`!
                    have huL : u ∈ L := by
                      have hd1 := (Finset.mem_filter.mp hwL).2
                      have hd2 := (Finset.mem_filter.mp hvL).2
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                      unfold Collinear Process.toZ at hCol; dsimp only at hCol
                      have hD : l.dir.1 * ((v.2 : ℤ) - (w.2 : ℤ)) = l.dir.2 * ((v.1 : ℤ) - (w.1 : ℤ)) := by linarith
                      have hDiff : (v.1 : ℤ) - (w.1 : ℤ) ≠ 0 ∨ (v.2 : ℤ) - (w.2 : ℤ) ≠ 0 := by
                        by_contra h0; push Not at h0; apply hvw
                        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                      have hC' : ((v.1 : ℤ) - (w.1 : ℤ)) * ((u.2 : ℤ) - (w.2 : ℤ)) =
                          ((v.2 : ℤ) - (w.2 : ℤ)) * ((u.1 : ℤ) - (w.1 : ℤ)) := by linear_combination hCol
                      rcases hDiff with hdx | hdy
                      · have hMul : ((v.1 : ℤ) - (w.1 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                          calc _ = ((v.1 : ℤ) - (w.1 : ℤ)) * (l.dir.1 * ((u.2 : ℤ) - (w.2 : ℤ)) - l.dir.2 * ((u.1 : ℤ) - (w.1 : ℤ))) := by
                                rw [← hd1]; ring
                            _ = l.dir.1 * (((v.1 : ℤ) - (w.1 : ℤ)) * ((u.2 : ℤ) - (w.2 : ℤ))) -
                                  (l.dir.2 * ((v.1 : ℤ) - (w.1 : ℤ))) * ((u.1 : ℤ) - (w.1 : ℤ)) := by ring
                            _ = l.dir.1 * (((v.2 : ℤ) - (w.2 : ℤ)) * ((u.1 : ℤ) - (w.1 : ℤ))) -
                                  (l.dir.1 * ((v.2 : ℤ) - (w.2 : ℤ))) * ((u.1 : ℤ) - (w.1 : ℤ)) := by rw [← hD, hC']
                            _ = 0 := by ring
                        linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
                      · have hMul : ((v.2 : ℤ) - (w.2 : ℤ)) * (l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                          calc _ = ((v.2 : ℤ) - (w.2 : ℤ)) * (l.dir.1 * ((u.2 : ℤ) - (w.2 : ℤ)) - l.dir.2 * ((u.1 : ℤ) - (w.1 : ℤ))) := by
                                rw [← hd1]; ring
                            _ = (l.dir.1 * ((v.2 : ℤ) - (w.2 : ℤ))) * ((u.2 : ℤ) - (w.2 : ℤ)) -
                                  l.dir.2 * (((v.2 : ℤ) - (w.2 : ℤ)) * ((u.1 : ℤ) - (w.1 : ℤ))) := by ring
                            _ = (l.dir.2 * ((v.1 : ℤ) - (w.1 : ℤ))) * ((u.2 : ℤ) - (w.2 : ℤ)) -
                                  l.dir.2 * (((v.1 : ℤ) - (w.1 : ℤ)) * ((u.2 : ℤ) - (w.2 : ℤ))) := by rw [hD, ← hC']
                            _ = 0 := by ring
                        linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
                    have hGe1 : 1 ≤ (st.lineState l).1 := hInv1.2 l u huPl huL
                    rw [hSt0] at hGe1; simp at hGe1
                have hC1 : (((st.openSet ∩ L) ∩ geometricBlocked st.placed w).card : ℝ) ≤ 1 := by
                  exact_mod_cast le_trans (Finset.card_le_card hSubW) (by simp)
                exact le_trans hC1 (Real.one_le_rpow hn1 (by unfold certEps0; positivity))
              · -- `w ∉ L`: `¬ Collinear p₁ p₂ w`, so `¬ ruleExtConeJump` bounds directly!
                have hNC : ¬ Collinear (Process.toZ p₁) (Process.toZ p₂) (Process.toZ w) := by
                  intro hCol; apply hwL
                  have hd1 := (Finset.mem_filter.mp hp₁).2; have hd2 := (Finset.mem_filter.mp hp₂).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
                  unfold Collinear Process.toZ at hCol; dsimp only at hCol
                  have hD : l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ)) := by linarith
                  have hDiff : (p₂.1 : ℤ) - (p₁.1 : ℤ) ≠ 0 ∨ (p₂.2 : ℤ) - (p₁.2 : ℤ) ≠ 0 := by
                    by_contra h0; push Not at h0; apply hp12
                    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                  rcases hDiff with hdx | hdy
                  · have hMul : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                      calc _ = ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((w.1 : ℤ) - (p₁.1 : ℤ))) := by
                            rw [← hd1]; ring
                        _ = l.dir.1 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((w.2 : ℤ) - (p₁.2 : ℤ))) -
                              (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((w.1 : ℤ) - (p₁.1 : ℤ)) := by ring
                        _ = l.dir.1 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((w.1 : ℤ) - (p₁.1 : ℤ))) -
                              (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((w.1 : ℤ) - (p₁.1 : ℤ)) := by rw [← hD, hCol]
                        _ = 0 := by ring
                    linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
                  · have hMul : ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                      calc _ = ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (p₁.2 : ℤ)) - l.dir.2 * ((w.1 : ℤ) - (p₁.1 : ℤ))) := by
                            rw [← hd1]; ring
                        _ = (l.dir.1 * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
                              l.dir.2 * (((p₂.2 : ℤ) - (p₁.2 : ℤ)) * ((w.1 : ℤ) - (p₁.1 : ℤ))) := by ring
                        _ = (l.dir.2 * ((p₂.1 : ℤ) - (p₁.1 : ℤ))) * ((w.2 : ℤ) - (p₁.2 : ℤ)) -
                              l.dir.2 * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((w.2 : ℤ) - (p₁.2 : ℤ))) := by rw [hD, ← hCol]
                        _ = 0 := by ring
                    linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
                have hSub : (st.openSet ∩ L) ∩ geometricBlocked st.placed w ⊆ lineOffGeomDel st.placed st.openSet p₁ w p₂ := by
                  intro v hv
                  refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v,
                      collinear_of_mem_latticeLinePts l.dir_ne_zero hp₁ hp₂ (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2⟩⟩,
                    (Finset.mem_inter.mp hv).2⟩
                have hLeCone : ((lineOffGeomDel st.placed st.openSet p₁ w p₂).card : ℝ) ≤ (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
                  by_contra hGt; push Not at hGt
                  apply hNotCone; unfold ruleExtConeJump; rw [hPtJ]
                  exact ⟨p₁, w, p₂, hp12.symm, hwO, fun hC => hNC (collinear_symm_123 hC).2.1, hGt⟩
                exact le_trans (by exact_mod_cast Finset.card_le_card hSub) hLeCone
            · have hC1 : (((st.openSet ∩ L) ∩ geometricBlocked st.placed w).card : ℝ) ≤ 1 := by
                have hS : (st.openSet ∩ L) ∩ geometricBlocked st.placed w ⊆ L :=
                  Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_right
                exact_mod_cast le_trans (Finset.card_le_card hS) (by omega)
              exact le_trans hC1 (Real.one_le_rpow hn1 (by unfold certEps0; positivity))
          let badState : FullProcessState n (PaperBand1LineIdx n p.R0) → Prop :=
            fun next => (next.lineState l).1 < 2 ∧ B_step < ((L \ next.openSet).card : ℝ) - ((L \ st.openSet).card : ℝ)
          have hPtLe : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
              badIndicator (badJ j) ω' ≤ if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0 := by
            intro ω' hH hP'
            have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH _ le_rfl
            have hOpen' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by
              have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le (band1LineClosedRule (N := N) l) ω' ω hH)
              omega
            unfold badIndicator
            by_cases hB : badJ j ω'
            · rw [if_pos hB]
              have hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' := by
                by_contra hNL
                have hZ : frozenBand1LostDiff (N := N) l j ω' = 0 := by
                  unfold frozenBand1LostDiff; rw [frozenBand1Lost_eq_of_not_lt l ω' j hNL, sub_self]
                dsimp only [badJ] at hB; rw [hZ, abs_zero] at hB; linarith
              have hNextLt2 : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 < 2 := by
                have hNC : ¬ band1LineClosedRule (N := N) l ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
                  fun hBad => Nat.not_le_of_lt hLt1 ((firstFailure_le_iff _ ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr ⟨_, le_rfl, hBad⟩)
                unfold band1LineClosedRule at hNC
                have hPt1 : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
                  unfold pathPrefix; congr 1
                rw [hPt1] at hNC
                have hLt3 := ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).2
                have hNe2 : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 ≠ 2 := fun h => hNC (Fin.ext h)
                omega
              have hDiffEq : frozenBand1LostDiff (N := N) l j ω' =
                  ((L \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) := by
                unfold frozenBand1LostDiff
                rw [frozenBand1Lost_eq_of_lt l ω' (j + 1) (Nat.succ_le_of_lt hj) hLt1,
                    frozenBand1Lost_eq_of_lt l ω' j hj.le hOpen', hAtJ]
              have hOpenSub : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet ⊆ st.openSet := by
                have hStep := aux_path_step_openSet_subset spec ω' hP' ⟨j, hj⟩
                have hCast : (⟨j, hj⟩ : Fin N).castSucc = ⟨j, Nat.lt_succ_of_le hj.le⟩ := Fin.ext rfl
                have hSucc : (⟨j, hj⟩ : Fin N).succ = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext rfl
                rw [hCast, hSucc, hAtJ] at hStep; exact hStep
              have hMono : 0 ≤ ((L \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) := by
                have hSub : L \ st.openSet ⊆ L \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet :=
                  Finset.sdiff_subset_sdiff Finset.Subset.rfl hOpenSub
                have : ((L \ st.openSet).card : ℝ) ≤ ((L \ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hSub
                linarith
              dsimp only [badJ] at hB
              rw [hDiffEq, abs_of_nonneg hMono] at hB
              rw [if_pos ⟨hNextLt2, hB⟩]
            · rw [if_neg hB]; split_ifs <;> norm_num
          have hCE1 : μ.condExp ℱ j (badIndicator (badJ j)) ω ≤
              μ.condExp ℱ j (fun ω' => if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
            unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
            apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
            refine Finset.sum_le_sum fun ω' _ => ?_
            split_ifs with hH
            · by_cases hP' : 0 < μ.prob ω'
              · exact mul_le_mul_of_nonneg_left (hPtLe ω' hH hP') hP'.le
              · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
            · exact le_rfl
          have hCh := fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAbSt hNE
            badState (otherBand1LinesMeeting l.dirIdx L) (st.openSet ∩ L) (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)
            (2 * M_v + L_ch) (2 * M_t + L_ch) (fun c' hc' w hw vc tc hBS => by
              have hStLt2 : (st.lineState l).1 < 2 := by
                have hNC : ¬ band1LineClosedRule (N := N) l ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) :=
                  fun hBad => Nat.not_le_of_lt hjOpen ((firstFailure_le_iff _ ⟨j, Nat.lt_succ_of_le hj.le⟩).mpr ⟨_, le_rfl, hBad⟩)
                unfold band1LineClosedRule at hNC; rw [hPtJ] at hNC
                have hLt3 := (st.lineState l).2; have hNe2 : (st.lineState l).1 ≠ 2 := fun h => hNC (Fin.ext h); omega
              have hNoCl : w ∉ L ∨ st.lineState l = 0 := by
                by_contra hNot; push Not at hNot
                have hSt1 : st.lineState l = 1 := Fin.ext (by
                  have hNe0 : (st.lineState l).1 ≠ 0 := fun h => hNot.2 (Fin.ext h); omega)
                have hNext2 : (stepFromCoins spec.linePts st w vc tc).lineState l = 2 := by
                  unfold stepFromCoins; dsimp only
                  have hwL : w ∈ spec.linePts l := hNot.1
                  rw [ite_eq_right_iff.mpr fun h => (h.2.1 hwL).elim, ite_eq_left_iff.mpr fun h => absurd hwL h, hSt1]; rfl
                have hLt2 := hBS.1; rw [hNext2] at hLt2; exact lt_irrefl 2 hLt2
              have hG := hGeomCap w (Finset.mem_inter.mp hw).1 (Or.inr trivial) hNoCl
              have h4 : ((L \ (stepFromCoins spec.linePts st w vc tc).openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) ≤
                  ((st.openSet ∩ L ∩ geometricBlocked st.placed w).card : ℝ) + (D : ℝ) +
                    bernHitCount (otherBand1LinesMeeting l.dirIdx L) vc + bernHitCount (st.openSet ∩ L) tc :=
                stepFromCoins_band1Line_lost_diff_le st l w vc tc hBS.1
              have hBad : B_step < ((L \ (stepFromCoins spec.linePts st w vc tc).openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) :=
                hBS.2
              by_contra hNeither
              push Not at hNeither
              linarith only [h4, hG, hBad, hBstepGe, hNeither.1, hNeither.2])
          have hVirtSum : (∑ l' ∈ otherBand1LinesMeeting l.dirIdx L, pVirtOfState spec j st l') ≤ M_v := by
            calc _ ≤ ∑ _l' ∈ otherBand1LinesMeeting l.dirIdx L, (certBand1RateConst / (n : ℝ)) := by
                  refine Finset.sum_le_sum fun l' _ => ?_
                  have hT0 : 0 ≤ spec.targetRate j l' := by
                    change 0 ≤ band1BlockTargetRate M_dir n j l'.dir _
                    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
                    exact div_nonneg (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      M_dir (certStageOfStep n j) l'.dir ((l'.paperIntercept * (M_dir : ℤ)).ediv (n : ℤ))).le
                      (mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le hnPos.le)
                  have hP : pVirtOfState spec j st l' ≤ spec.targetRate j l' := by
                    unfold pVirtOfState; split_ifs
                    · have hB := realHitProb_bounds (spec.A_cur j) (spec.pCell j)
                        (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') (spec.hp0 j) (spec.hpSum j).le
                      unfold virtualHitProb; split_ifs with h1
                      · exact hT0
                      · have hDen : 0 < 1 - realHitProb (spec.A_cur j) (spec.pCell j)
                            (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') := by
                          linarith [lt_of_le_of_ne hB.2 h1]
                        refine le_trans (min_le_right _ _) (max_le hT0 ?_)
                        rw [div_le_iff₀ hDen]
                        have hT1 : spec.targetRate j l' ≤ 1 := by
                          have h1' := concreteTargetRate_le_of_dirCap hn hM hDiv80k
                            (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize hnSize hj.le l'
                          exact h1'.trans ((div_le_one hnPos).mpr hRateLe)
                        nlinarith [hB.1]
                    · exact hT0
                  exact le_trans hP (concreteTargetRate_le_of_dirCap hn hM hDiv80k
                    (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize hnSize hj.le l')
              _ = ((otherBand1LinesMeeting l.dirIdx L).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((D : ℝ) * (2 * (n : ℝ))) * (certBand1RateConst / (n : ℝ)) := by
                  have hC : ((otherBand1LinesMeeting l.dirIdx L).card : ℝ) ≤ (D : ℝ) * (L.card : ℝ) := by
                    exact_mod_cast card_otherBand1LinesMeeting_le l.dirIdx L
                  have hC2 : ((otherBand1LinesMeeting l.dirIdx L).card : ℝ) ≤ (D : ℝ) * (2 * (n : ℝ)) :=
                    le_trans hC (mul_le_mul_of_nonneg_left hLCard (Nat.cast_nonneg D))
                  exact mul_le_mul_of_nonneg_right hC2 (div_nonneg certBand1RateConst_pos.le hnPos.le)
              _ = M_v := by dsimp only [M_v]; field_simp [hnPos.ne'] <;> ring
          have hThinSum : (∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u) ≤ M_t := by
            calc _ ≤ ∑ _u ∈ st.openSet ∩ L, (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  have h1 : pThinOfState spec j st u ≤ spec.hLowMax j + spec.pSub j u := by
                    have hLow0 : 0 ≤ spec.hLowMax j := by
                      change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j; unfold concreteHLowMax
                      have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
                    have hP0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ _ _ _ _ _ u
                    have hB20 : 0 ≤ band2DelProb spec j st u :=
                      (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
                    unfold pThinOfState; split_ifs
                    · refine le_trans (min_le_right _ _) (max_le (by linarith) ?_)
                      have hM0 : max 0 (spec.hLowMax j - band2DelProb spec j st u) ≤ spec.hLowMax j :=
                        max_le hLow0 (by linarith)
                      linarith
                    · linarith
                  have h2 : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                    concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
                  have hEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                      C_thin * (Real.log (n : ℝ) / (n : ℝ)) := by
                    change concreteHLowMax p.C0 p.uMax p.eta1 n j + _ = _; unfold concreteHLowMax; dsimp only [C_thin]; ring
                  linarith
              _ = ((st.openSet ∩ L).card : ℝ) * (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * (n : ℝ)) * (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                  have hC : ((st.openSet ∩ L).card : ℝ) ≤ (L.card : ℝ) := by
                    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
                  exact mul_le_mul_of_nonneg_right (le_trans hC hLCard) (by positivity)
              _ = M_t := by dsimp only [M_t]; field_simp [hnPos.ne'] <;> ring
          have he1Lt2 : Real.exp 1 - 1 ≤ 2 := by linarith only [Real.exp_one_lt_d9]
          have he1NN : 0 ≤ Real.exp 1 - 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have hV0 : 0 ≤ ∑ l' ∈ otherBand1LinesMeeting l.dirIdx L, pVirtOfState spec j st l' :=
            Finset.sum_nonneg fun l' _ => (pVirtOfState_bounds spec j st l').1
          have hT0 : 0 ≤ ∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u :=
            Finset.sum_nonneg fun u _ => (pThinOfState_bounds spec j st u).1
          have hE1 : Real.exp ((Real.exp 1 - 1) * (∑ l' ∈ otherBand1LinesMeeting l.dirIdx L, pVirtOfState spec j st l') -
              1 * (2 * M_v + L_ch)) ≤ Real.exp (-L_ch) := Real.exp_le_exp.mpr (by nlinarith)
          have hE2 : Real.exp ((Real.exp 1 - 1) * (∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u) -
              1 * (2 * M_t + L_ch)) ≤ Real.exp (-L_ch) := Real.exp_le_exp.mpr (by nlinarith)
          refine hCE1.trans (le_trans ?_ ((add_le_add hE1 hE2).trans_eq (by ring)))
          convert hCh using 2 <;> try rfl
          funext η
          by_cases hBad : badState (η ⟨j + 1, Nat.succ_lt_succ hj⟩) <;> simp [hBad]
        -- Step B: One-step conditional mean `condExp (frozenBand1LostDiff l j) ≤ C_mean * ln n` on `j < I_comb ω`!
        have hCondMean : ∀ j < N, ∀ ω, j < I_comb ω →
            μ.condExp ℱ j (frozenBand1LostDiff (N := N) l j) ω ≤ C_mean * Real.log (n : ℝ) := by
          intro j hj ω hjI
          rcases (hIlt j hj.le ω).mp hjI with ⟨hjStop, hjMhi, hjOpen, hjNotAb⟩
          by_cases hFib : μ.fiberProb ℱ j ω = 0
          · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          have hNotAbSt : st.aborted = false := by
            have hR := aux_not_rule_of_lt_prefixStop (ruleStateAborted (n := n) (N := N)) ω hj.le hjNotAb
            unfold ruleStateAborted at hR
            have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
            rw [hPt] at hR; exact Bool.eq_false_iff.mpr hR
          have hNE : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0 :=
            fun c hc => (hPickMax j hjMhi ω hjStop c hc).1
          -- Get `|st.placed| ≤ j < m_hi` and `FullBand1Invariant st` from a positive-weight trajectory in fiber `j`!
          have hExPos : ∃ ω', ℱ.hist j ω' = ℱ.hist j ω ∧ 0 < μ.prob ω' := by
            by_contra hNone; push Not at hNone
            apply hFib; unfold FinProbSpace.fiberProb
            refine Finset.sum_eq_zero fun ω' _ => ?_
            split_ifs with hH; exact le_antisymm (hNone ω' hH) (μ.prob_nonneg ω'); rfl
          rcases hExPos with ⟨ω', hH', hP'⟩
          have hAt' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH' _ le_rfl
          have hInv1 := hAt' ▸ fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hP' j hj.le
          have hInvSt := hAt' ▸ (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω' hP').2.2 j hj.le
          have hPlCard : st.placed.card ≤ m_hi := by
            exact (hInvSt.2.2.2 hNotAbSt).le.trans hjMhi.le
          -- Pointwise upper bound on `frozenBand1LostDiff` by an explicit function `fNext (ω' (j+1))`:
          let fNext : FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ := fun next =>
            if (next.lineState l).1 < 2 then ((L \ next.openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) else 0
          have hPtDiff : ∀ ω'', ℱ.hist j ω'' = ℱ.hist j ω → 0 < μ.prob ω'' →
              frozenBand1LostDiff (N := N) l j ω'' ≤ fNext (ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
            intro ω'' hH'' _
            have hAt'' : ω'' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH'' _ le_rfl
            have hOpen'' : j < prefixStop (band1LineClosedRule (N := N) l) ω'' := by
              have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le (band1LineClosedRule (N := N) l) ω'' ω hH'')
              omega
            by_cases hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω''
            · have hNextLt2 : ((ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 < 2 := by
                have hNC : ¬ band1LineClosedRule (N := N) l ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
                  fun hBad => Nat.not_le_of_lt hLt1 ((firstFailure_le_iff _ ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr ⟨_, le_rfl, hBad⟩)
                unfold band1LineClosedRule at hNC
                have hPt1 : pathPrefix ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) = ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
                  unfold pathPrefix; congr 1
                rw [hPt1] at hNC
                have hLt3 := ((ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).2
                have hNe2 : ((ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 ≠ 2 := fun h => hNC (Fin.ext h)
                omega
              unfold frozenBand1LostDiff; dsimp only [fNext]
              rw [frozenBand1Lost_eq_of_lt l ω'' (j + 1) (Nat.succ_le_of_lt hj) hLt1,
                  frozenBand1Lost_eq_of_lt l ω'' j hj.le hOpen'', hAt'', if_pos hNextLt2]
            · unfold frozenBand1LostDiff; rw [frozenBand1Lost_eq_of_not_lt l ω'' j hLt1, sub_self]
              dsimp only [fNext]; split_ifs with hNextLt2
              · have hSub : L \ st.openSet ⊆ L \ (ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet := by
                  have hStep := aux_path_step_openSet_subset spec ω'' (by assumption) ⟨j, hj⟩
                  have hCast : (⟨j, hj⟩ : Fin N).castSucc = ⟨j, Nat.lt_succ_of_le hj.le⟩ := Fin.ext rfl
                  have hSucc : (⟨j, hj⟩ : Fin N).succ = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext rfl
                  rw [hCast, hSucc, hAt''] at hStep
                  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hStep
                have : ((L \ st.openSet).card : ℝ) ≤ ((L \ (ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hSub
                linarith
              · exact le_rfl
          have hCE1 : μ.condExp ℱ j (frozenBand1LostDiff (N := N) l j) ω ≤
              μ.condExp ℱ j (fun ω'' => fNext (ω'' ⟨j + 1, Nat.succ_lt_succ hj⟩)) ω := by
            unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
            apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω'' _ => by split_ifs; exact μ.prob_nonneg ω''; exact le_rfl)
            refine Finset.sum_le_sum fun ω'' _ => ?_
            split_ifs with hH''
            · by_cases hP'' : 0 < μ.prob ω''
              · exact mul_le_mul_of_nonneg_left (hPtDiff ω'' hH'' hP'') hP''.le
              · have h0 : μ.prob ω'' = 0 := le_antisymm (not_lt.mp hP'') (μ.prob_nonneg ω''); simp [h0]
            · exact le_rfl
          rw [fullThreeBandKernel_oneStep_expect spec hj fNext ω hFib hNotAbSt hNE] at hCE1
          -- Bound each `(c, w, vc, tc)` term via `stepFromCoins_band1Line_lost_diff_le`:
          let gGeom : (Fin n × Fin n) → ℝ := fun w =>
            ((L.filter fun v => v = w ∨ ∃ u ∈ st.placed \ L, Collinear (Process.toZ u) (Process.toZ w) (Process.toZ v)).card : ℝ)
          have hGeomSub : ∀ w vc tc, ((stepFromCoins spec.linePts st w vc tc).lineState l).1 < 2 →
              (((st.openSet ∩ L) ∩ geometricBlocked st.placed w).card : ℝ) ≤ gGeom w := fun w vc tc hNC => by
            dsimp only [gGeom]
            refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
            have hvL := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
            refine Finset.mem_filter.mpr ⟨hvL, ?_⟩
            rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2 with rfl | ⟨u, huPl, hCol⟩
            · exact Or.inl rfl
            · by_cases hvw : v = w
              · exact Or.inl hvw
              · right; refine ⟨u, Finset.mem_sdiff.mpr ⟨huPl, ?_⟩, hCol⟩
                intro huL
                -- `u, v ∈ L` with `v ≠ w` and `Collinear u w v` forces `w ∈ L` (if `u ≠ v`) or `u = v ∈ st.openSet ∩ st.placed` (impossible)!
                have huv : u ≠ v := fun hEq => by
                  have hvO := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
                  exact Finset.disjoint_left.mp hInvSt.2.1 hvO (hEq ▸ huPl)
                have hwL : w ∈ L := by
                  have hd1 := (Finset.mem_filter.mp huL).2; have hd2 := (Finset.mem_filter.mp hvL).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
                  unfold Collinear Process.toZ at hCol; dsimp only at hCol
                  have hD : l.dir.1 * ((v.2 : ℤ) - (u.2 : ℤ)) = l.dir.2 * ((v.1 : ℤ) - (u.1 : ℤ)) := by linarith
                  have hDiff : (v.1 : ℤ) - (u.1 : ℤ) ≠ 0 ∨ (v.2 : ℤ) - (u.2 : ℤ) ≠ 0 := by
                    by_contra h0; push Not at h0; apply huv
                    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                  have hC' : ((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) =
                      ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ)) := by linear_combination -hCol
                  rcases hDiff with hdx | hdy
                  · have hMul : ((v.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                      calc _ = ((v.1 : ℤ) - (u.1 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (u.2 : ℤ)) - l.dir.2 * ((w.1 : ℤ) - (u.1 : ℤ))) := by
                            rw [← hd1]; ring
                        _ = l.dir.1 * (((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ))) -
                              (l.dir.2 * ((v.1 : ℤ) - (u.1 : ℤ))) * ((w.1 : ℤ) - (u.1 : ℤ)) := by ring
                        _ = l.dir.1 * (((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))) -
                              (l.dir.1 * ((v.2 : ℤ) - (u.2 : ℤ))) * ((w.1 : ℤ) - (u.1 : ℤ)) := by rw [← hD, hC']
                        _ = 0 := by ring
                    linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
                  · have hMul : ((v.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) - l.toLatticeIntercept) = 0 := by
                      calc _ = ((v.2 : ℤ) - (u.2 : ℤ)) * (l.dir.1 * ((w.2 : ℤ) - (u.2 : ℤ)) - l.dir.2 * ((w.1 : ℤ) - (u.1 : ℤ))) := by
                            rw [← hd1]; ring
                        _ = (l.dir.1 * ((v.2 : ℤ) - (u.2 : ℤ))) * ((w.2 : ℤ) - (u.2 : ℤ)) -
                              l.dir.2 * (((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))) := by ring
                        _ = (l.dir.2 * ((v.1 : ℤ) - (u.1 : ℤ))) * ((w.2 : ℤ) - (u.2 : ℤ)) -
                              l.dir.2 * (((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ))) := by rw [hD, ← hC']
                        _ = 0 := by ring
                    linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
                -- `u ∈ st.placed ∩ L` implies `(st.lineState l).1 ≥ 1`, so `w ∈ L` forces `next.lineState l = 2`!
                have hGe1 : 1 ≤ (st.lineState l).1 := hInv1.2 l u huPl huL
                have hNext2 : ((stepFromCoins spec.linePts st w vc tc).lineState l).1 = 2 := by
                  unfold stepFromCoins; dsimp only
                  have hwL' : w ∈ spec.linePts l := hwL
                  have hNF : ¬ ((st.lineState l).1 < 2 ∧ w ∉ spec.linePts l ∧ vc l = true) := fun h => h.2.1 hwL'
                  rw [ite_eq_right_iff.mpr fun h => (hNF h).elim, ite_eq_left_iff.mpr fun h => absurd hwL' h]
                  have hLt3 := (st.lineState l).2
                  rcases (by omega : st.lineState l = 1 ∨ st.lineState l = 2) with h1 | h2
                  · rw [h1]; rfl
                  · rw [h2]; rfl
                omega
          have hTermLe : ∀ c ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c,
              (∑ v, bernWeight (pVirtOfState spec j st) v *
                ∑ t, bernWeight (pThinOfState spec j st) t *
                  fNext (stepFromCoins spec.linePts st w v t)) ≤
              gGeom w + ((D : ℝ) + M_v + M_t) := by
            intro c _ w _
            have hBWv0 : ∀ v, 0 ≤ bernWeight (pVirtOfState spec j st) v := fun v =>
              bernWeight_nonneg (fun l' => (pVirtOfState_bounds spec j st l').1) (fun l' => (pVirtOfState_bounds spec j st l').2) v
            have hBWt0 : ∀ t, 0 ≤ bernWeight (pThinOfState spec j st) t := fun t =>
              bernWeight_nonneg (fun z => (pThinOfState_bounds spec j st z).1) (fun z => (pThinOfState_bounds spec j st z).2) t
            have hBWv1 : (∑ v, bernWeight (pVirtOfState spec j st) v) = 1 :=
              sum_bernWeight _
            have hBWt1 : (∑ t, bernWeight (pThinOfState spec j st) t) = 1 :=
              sum_bernWeight _
            have hPt4 : ∀ v t, fNext (stepFromCoins spec.linePts st w v t) ≤
                (gGeom w + (D : ℝ)) + bernHitCount (otherBand1LinesMeeting l.dirIdx L) v + bernHitCount (st.openSet ∩ L) t := fun v t => by
              dsimp only [fNext]; split_ifs with hNC
              · have h1 : ((L \ (stepFromCoins spec.linePts st w v t).openSet).card : ℝ) - ((L \ st.openSet).card : ℝ) ≤
                    ((st.openSet ∩ L ∩ geometricBlocked st.placed w).card : ℝ) + (D : ℝ) +
                      bernHitCount (otherBand1LinesMeeting l.dirIdx L) v + bernHitCount (st.openSet ∩ L) t :=
                  stepFromCoins_band1Line_lost_diff_le st l w v t hNC
                have h2 := hGeomSub w v t hNC
                linarith only [h1, h2]
              · have hNN1 : 0 ≤ bernHitCount (otherBand1LinesMeeting l.dirIdx L) v := by
                  unfold bernHitCount
                  exact Finset.sum_nonneg fun i _ => bitReal_nonneg (v i)
                have hNN2 : 0 ≤ bernHitCount (st.openSet ∩ L) t := by
                  unfold bernHitCount
                  exact Finset.sum_nonneg fun i _ => bitReal_nonneg (t i)
                dsimp only [gGeom]
                positivity
            calc _ ≤ ∑ v, bernWeight (pVirtOfState spec j st) v *
                  ∑ t, bernWeight (pThinOfState spec j st) t *
                    ((gGeom w + (D : ℝ)) + bernHitCount (otherBand1LinesMeeting l.dirIdx L) v + bernHitCount (st.openSet ∩ L) t) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hPt4 v t) (hBWt0 t)) (hBWv0 v)
              _ = (gGeom w + (D : ℝ)) +
                  (∑ l' ∈ otherBand1LinesMeeting l.dirIdx L, pVirtOfState spec j st l') +
                  (∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u) := by
                  have hIn : ∀ v, (∑ t, bernWeight (pThinOfState spec j st) t *
                        ((gGeom w + (D : ℝ)) + bernHitCount (otherBand1LinesMeeting l.dirIdx L) v + bernHitCount (st.openSet ∩ L) t)) =
                      ((gGeom w + (D : ℝ)) + bernHitCount (otherBand1LinesMeeting l.dirIdx L) v) +
                        ∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u := fun v => by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hBWt1, one_mul]
                    rw [sum_bernWeight_mul_hitCount _ (fun z => (pThinOfState_bounds spec j st z).1)
                      (fun z => (pThinOfState_bounds spec j st z).2)]
                  simp_rw [hIn, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hBWv1, one_mul]
                  rw [sum_bernWeight_mul_hitCount _ (fun l' => (pVirtOfState_bounds spec j st l').1)
                    (fun l' => (pVirtOfState_bounds spec j st l').2)]
              _ ≤ gGeom w + ((D : ℝ) + M_v + M_t) := by
                  -- Reuse `hVirtSum` & `hThinSum` (just re-derived cleanly above):
                  have hVS : (∑ l' ∈ otherBand1LinesMeeting l.dirIdx L, pVirtOfState spec j st l') ≤ M_v := by
                    calc _ ≤ ∑ _l' ∈ otherBand1LinesMeeting l.dirIdx L, (certBand1RateConst / (n : ℝ)) := by
                          refine Finset.sum_le_sum fun l' _ => ?_
                          have hT0 : 0 ≤ spec.targetRate j l' := by
                            change 0 ≤ band1BlockTargetRate M_dir n j l'.dir _
                            unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
                            exact div_nonneg (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                              M_dir (certStageOfStep n j) l'.dir ((l'.paperIntercept * (M_dir : ℤ)).ediv (n : ℤ))).le
                              (mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le hnPos.le)
                          have hP : pVirtOfState spec j st l' ≤ spec.targetRate j l' := by
                            unfold pVirtOfState; split_ifs
                            · have hB := realHitProb_bounds (spec.A_cur j) (spec.pCell j)
                                (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') (spec.hp0 j) (spec.hpSum j).le
                              unfold virtualHitProb; split_ifs with h1
                              · exact hT0
                              · have hDen : 0 < 1 - realHitProb (spec.A_cur j) (spec.pCell j)
                                    (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') := by
                                  linarith [lt_of_le_of_ne hB.2 h1]
                                refine le_trans (min_le_right _ _) (max_le hT0 ?_)
                                rw [div_le_iff₀ hDen]
                                have hT1 : spec.targetRate j l' ≤ 1 := by
                                  have h1' := concreteTargetRate_le_of_dirCap hn hM hDiv80k
                                    (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize hnSize hj.le l'
                                  exact h1'.trans ((div_le_one hnPos).mpr hRateLe)
                                nlinarith [hB.1]
                            · exact hT0
                          exact le_trans hP (concreteTargetRate_le_of_dirCap hn hM hDiv80k
                            (fun d hd x y => (certM400_all_directions_pure d hd x y).1) hMSize hnSize hj.le l')
                      _ = ((otherBand1LinesMeeting l.dirIdx L).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ ((D : ℝ) * (2 * (n : ℝ))) * (certBand1RateConst / (n : ℝ)) := by
                          have hC : ((otherBand1LinesMeeting l.dirIdx L).card : ℝ) ≤ (D : ℝ) * (L.card : ℝ) := by
                            exact_mod_cast card_otherBand1LinesMeeting_le l.dirIdx L
                          exact mul_le_mul_of_nonneg_right (le_trans hC (mul_le_mul_of_nonneg_left hLCard (Nat.cast_nonneg D)))
                            (div_nonneg certBand1RateConst_pos.le hnPos.le)
                      _ = M_v := by dsimp only [M_v]; field_simp [hnPos.ne'] <;> ring
                  have hTS : (∑ u ∈ st.openSet ∩ L, pThinOfState spec j st u) ≤ M_t := by
                    calc _ ≤ ∑ _u ∈ st.openSet ∩ L, (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                          refine Finset.sum_le_sum fun u _ => ?_
                          have h1 : pThinOfState spec j st u ≤ spec.hLowMax j + spec.pSub j u := by
                            have hLow0 : 0 ≤ spec.hLowMax j := by
                              change 0 ≤ concreteHLowMax p.C0 p.uMax p.eta1 n j; unfold concreteHLowMax
                              have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
                            have hP0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ _ _ _ _ _ u
                            have hB20 : 0 ≤ band2DelProb spec j st u :=
                              (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
                            unfold pThinOfState; split_ifs
                            · refine le_trans (min_le_right _ _) (max_le (by linarith) ?_)
                              linarith [max_le hLow0 (show spec.hLowMax j - band2DelProb spec j st u ≤ spec.hLowMax j by linarith)]
                            · linarith
                          have h2 : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                            concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
                          have hEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                              C_thin * (Real.log (n : ℝ) / (n : ℝ)) := by
                            change concreteHLowMax p.C0 p.uMax p.eta1 n j + _ = _; unfold concreteHLowMax; dsimp only [C_thin]; ring
                          exact h1.trans ((add_le_add_right h2 (spec.hLowMax j)).trans_eq hEq)
                      _ = ((st.openSet ∩ L).card : ℝ) * (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ (2 * (n : ℝ)) * (C_thin * (Real.log (n : ℝ) / (n : ℝ))) := by
                          have hC : ((st.openSet ∩ L).card : ℝ) ≤ (L.card : ℝ) := by
                            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
                          exact mul_le_mul_of_nonneg_right (le_trans hC hLCard) (by positivity)
                      _ = M_t := by dsimp only [M_t]; field_simp [hnPos.ne'] <;> ring
                  linarith
          have hGeomExp : (∑ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ w ∈ st.openSet ∩ spec.cellPts c, gGeom w) ≤ (640000 / c_beta) * 124 * Real.log (n : ℝ) := by
            have hDisjCells : (spec.A_cur j : Set (PaperRefinedCell p.R0)).PairwiseDisjoint (fun c => st.openSet ∩ spec.cellPts c) := by
              intro c₁ _ c₂ _ hne
              exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
                hne (by
                  have h1 : paperRefinedCellOfPt hn p.R0 M_dir x = c₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
                  have h2 : paperRefinedCellOfPt hn p.R0 M_dir x = c₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
                  exact h1.symm.trans h2)
            calc _ ≤ ∑ c ∈ spec.A_cur j, ((1280000 / c_beta) / ((n : ℝ) ^ 2)) * ∑ w ∈ st.openSet ∩ spec.cellPts c, gGeom w := by
                  refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hPickMax j hjMhi ω hjStop c hc).2
                    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              _ = ((1280000 / c_beta) / ((n : ℝ) ^ 2)) * ∑ w ∈ (spec.A_cur j).biUnion (fun c => st.openSet ∩ spec.cellPts c), gGeom w := by
                  rw [← Finset.mul_sum, Finset.sum_biUnion hDisjCells]
              _ ≤ ((1280000 / c_beta) / ((n : ℝ) ^ 2)) * ∑ w : Fin n × Fin n, gGeom w :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ => Nat.cast_nonneg _) (by positivity)
              _ ≤ ((1280000 / c_beta) / ((n : ℝ) ^ 2)) *
                    (2 * (n : ℝ) + (st.placed.card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (sum_geomBlocked_on_band1Line_le hn3 l st) (by positivity)
              _ ≤ ((1280000 / c_beta) / ((n : ℝ) ^ 2)) * (62 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have hTauLe : (tauMax (4 * n ^ 2) : ℝ) ≤ ((4 * n ^ 2 : ℕ) : ℝ) ^ (γ / 4) :=
                    hTau (4 * n ^ 2) (le_trans hTauN (by nlinarith))
                  have h4Le : ((4 * n ^ 2 : ℕ) : ℝ) ^ (γ / 4) ≤ (n : ℝ) ^ γ := by
                    have hBase : ((4 * n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
                      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
                      have hFour : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn3r, sq_nonneg ((n : ℝ) - 3)]
                      push_cast
                      nlinarith only [mul_le_mul_of_nonneg_right hFour (sq_nonneg (n : ℝ))]
                    calc _ ≤ ((n : ℝ) ^ (4 : ℕ)) ^ (γ / 4) := Real.rpow_le_rpow (by positivity) hBase (by positivity)
                      _ = (n : ℝ) ^ ((4 : ℝ) * (γ / 4)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
                      _ = (n : ℝ) ^ γ := by congr 1; ring
                  have hPlLe : (st.placed.card : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hPlCard) hmHiLe
                  have hProd : (st.placed.card : ℝ) * (tauMax (4 * n ^ 2) : ℝ) ≤ (n : ℝ) := by
                    calc _ ≤ (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ :=
                          mul_le_mul hPlLe (le_trans hTauLe h4Le) (Nat.cast_nonneg _) (by positivity)
                      _ = (n : ℝ) := by rw [← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one]
                  have hT2 : (st.placed.card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) ≤
                      60 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
                    have := mul_le_mul_of_nonneg_right hProd (show 0 ≤ 60 * (n : ℝ) * Real.log (n : ℝ) by positivity)
                    linarith [show (st.placed.card : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * (60 * (n : ℝ) * Real.log (n : ℝ)) =
                      (st.placed.card : ℝ) * (60 * (n : ℝ) * (tauMax (4 * n ^ 2) : ℝ) * Real.log (n : ℝ)) by ring,
                      show (n : ℝ) * (60 * (n : ℝ) * Real.log (n : ℝ)) = 60 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) by ring]
                  have hT1 : 2 * (n : ℝ) ≤ 2 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by nlinarith
                  linarith
              _ = (640000 / c_beta) * 124 * Real.log (n : ℝ) := by field_simp [hnPos.ne'] <;> ring
          have hSumConst : (∑ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ _w ∈ st.openSet ∩ spec.cellPts c, ((D : ℝ) + M_v + M_t)) = (D : ℝ) + M_v + M_t := by
            have hEach : ∀ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                (∑ _w ∈ st.openSet ∩ spec.cellPts c, ((D : ℝ) + M_v + M_t)) = spec.pCell j c * ((D : ℝ) + M_v + M_t) := by
              intro c hc
              have hNeC : (((st.openSet ∩ spec.cellPts c).card : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (hNE c hc)
              rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hNeC]
            rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, spec.hpSum j, one_mul]
          refine le_trans hCE1 ?_
          dsimp only
          calc _ ≤ ∑ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                ∑ w ∈ st.openSet ∩ spec.cellPts c, (gGeom w + ((D : ℝ) + M_v + M_t)) := by
                refine Finset.sum_le_sum fun c hc => ?_
                rw [← mul_assoc, mul_one_div]
                exact mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun w hw => earlyBand1CoinBound (hTermLe c hc w hw))
                  (div_nonneg (spec.hp0 j c hc) (Nat.cast_nonneg _))
            _ = (∑ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  ∑ w ∈ st.openSet ∩ spec.cellPts c, gGeom w) +
                (∑ c ∈ spec.A_cur j, (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
                  ∑ _w ∈ st.openSet ∩ spec.cellPts c, ((D : ℝ) + M_v + M_t)) := by
                simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
            _ ≤ (640000 / c_beta) * 124 * Real.log (n : ℝ) + ((D : ℝ) + M_v + M_t) := by linarith [hGeomExp, hSumConst]
            _ ≤ C_mean * Real.log (n : ℝ) := by
                dsimp only [C_mean, M_v, M_t]
                have h1 : (D : ℝ) + 2 * (D : ℝ) * certBand1RateConst ≤ ((D : ℝ) + 2 * (D : ℝ) * certBand1RateConst) * Real.log (n : ℝ) := by
                  have : 0 ≤ (D : ℝ) + 2 * (D : ℝ) * certBand1RateConst := by have := certBand1RateConst_pos; positivity
                  nlinarith
                nlinarith
        -- Step C: Apply `stopped_freedman_firstFailure_bound` to `Mt` at `lam = (1/2) * n^{1 - (3/4) γ}`!
        let lam : ℝ := (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ))
        let V_max : ℝ := ((m_hi : ℝ) + 1) * (B_step * (C_mean * Real.log (n : ℝ)))
        have hLamPos : 0 < lam := by dsimp only [lam]; positivity
        have hVpos : 0 < V_max := by dsimp only [V_max]; positivity
        have hRatio : L_ch * (2 * (V_max + (2 * B_step) * lam / 3)) ≤ lam ^ 2 := by
          -- `V_max ≤ 2 n^{1 - γ} * 2 n^{0.014 ε₀} * C_mean ln n ≤ 4 C_mean n^{1 + 0.014 ε₀} ln n`,
          -- `(2 B_step) * lam / 3 ≤ 2 n^{1 + 0.014 ε₀}`, while `lam^2 = (1/4) n^{2 - (3/2) γ}`!
          have hFrB := hFr n hFrN
          have hExp1 : 1 + (14 / 1000 : ℝ) * certEps0 + (1 / 2 : ℝ) ≤ 2 - (3 / 2 : ℝ) * γ := by
            unfold certEps0; linarith
          have hPowCmp : (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((1 / 2 : ℝ)) ≤
              (n : ℝ) ^ (2 - (3 / 2 : ℝ) * γ) := by
            rw [← Real.rpow_add hnPos]; exact Real.rpow_le_rpow_of_exponent_le hn1 hExp1
          have hM1 : (m_hi : ℝ) + 1 ≤ 2 * (n : ℝ) := by
            have h1 : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hγ0])
                _ = _ := Real.rpow_one _
            linarith
          have hVLe : V_max ≤ 4 * C_mean * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ) := by
            dsimp only [V_max, B_step]
            have hEq : (2 * (n : ℝ)) * (2 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) * (C_mean * Real.log (n : ℝ))) =
                4 * C_mean * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ) := by
              rw [Real.rpow_add hnPos, Real.rpow_one]; ring
            calc _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) * (C_mean * Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right hM1 (by positivity)
              _ = _ := hEq
          have hBLe : (2 * B_step) * lam / 3 ≤ 4 * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ) := by
            dsimp only [B_step, lam]
            have h1 : (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hγ0])
                _ = _ := Real.rpow_one _
            have h2 : (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ) ≤
                (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) := by
              rw [Real.rpow_add hnPos, Real.rpow_one, mul_comm]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            have hPow0 := Real.rpow_nonneg hnPos.le (1 + (14 / 1000 : ℝ) * certEps0)
            have hPowLog := mul_le_mul_of_nonneg_left hLogGe1 hPow0
            nlinarith only [h2, hPowLog, hPow0]
          have hLamSq : lam ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (3 / 2 : ℝ) * γ) := by
            dsimp only [lam]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnPos.le]
            congr 1; ring; congr 1; ring
          rw [hLamSq]
          have hSumLe : 2 * (V_max + (2 * B_step) * lam / 3) ≤
              8 * (C_mean + 2) * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ) := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ) := by positivity
            nlinarith
          calc L_ch * (2 * (V_max + (2 * B_step) * lam / 3))
              ≤ (Real.log (n : ℝ)) ^ 2 * (8 * (C_mean + 2) * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hSumLe (sq_nonneg _)
            _ = (1 / 16 : ℝ) * (128 * (C_mean + 2) * (Real.log (n : ℝ)) ^ 3) * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) := by ring
            _ ≤ (1 / 16 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ)) * (n : ℝ) ^ (1 + (14 / 1000 : ℝ) * certEps0) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFrB (by norm_num : (0 : ℝ) ≤ 1 / 16))
                  (Real.rpow_nonneg hnPos.le (1 + (14 / 1000 : ℝ) * certEps0))
            _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (3 / 2 : ℝ) * γ) := by
                have hNon : 0 ≤ (n : ℝ) ^ (2 - (3 / 2 : ℝ) * γ) := by positivity
                nlinarith [hPowCmp]
        have hMtMeas : ∀ _ : PUnit.{1}, ∀ k ≤ N, IsMeasurable ℱ k (Mt PUnit.unit k) := fun _ k hk ω₁ ω₂ hEq => by
          dsimp only [Mt]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjLt : j < k := Finset.mem_range.mp hj
          have hDiffEq : frozenBand1LostDiff (N := N) l j ω₁ = frozenBand1LostDiff (N := N) l j ω₂ := by
            unfold frozenBand1LostDiff
            rw [isMeasurable_mono hjLt (frozenBand1Lost_isMeasurable l (j + 1) (le_trans hjLt hk)) ω₁ ω₂ hEq,
                isMeasurable_mono hjLt.le (frozenBand1Lost_isMeasurable l j (le_trans hjLt.le hk)) ω₁ ω₂ hEq]
          have hCEEq := isMeasurable_mono hjLt.le (μ.condExp_isMeasurable ℱ j
            (goodPart (badJ j) (frozenBand1LostDiff (N := N) l j))) ω₁ ω₂ hEq
          have hBadEq : badJ j ω₁ ↔ badJ j ω₂ := by
            dsimp only [badJ]
            rw [hDiffEq]
          have hGoodEq : goodPart (badJ j) (frozenBand1LostDiff (N := N) l j) ω₁ =
              goodPart (badJ j) (frozenBand1LostDiff (N := N) l j) ω₂ := by
            unfold goodPart
            by_cases hBad : badJ j ω₁
            · rw [if_pos hBad, if_pos (hBadEq.mp hBad)]
            · rw [if_neg hBad, if_neg (fun h => hBad (hBadEq.mpr h)), hDiffEq]
          unfold centeredTruncation
          rw [hGoodEq, hCEEq]
        have hQuadMt : ∀ _ : PUnit.{1}, ∀ k ≤ N, ∀ ω, k ≤ I_comb ω →
            (∑ j ∈ Finset.range k,
              if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt PUnit.unit (j + 1) ω' - Mt PUnit.unit j ω') ^ 2) ω else 0) ≤ V_max := by
          intro _ k hkN ω hkI
          have hkLeMhi : k ≤ m_hi := by
            by_cases hk0 : k = 0
            · omega
            · have hLt : k - 1 < I_comb ω := by omega
              have := ((hIlt (k - 1) (by omega) ω).mp hLt).2.1
              omega
          have hPerJ : ∀ j ∈ Finset.range k,
              (if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt PUnit.unit (j + 1) ω' - Mt PUnit.unit j ω') ^ 2) ω else 0) ≤
              B_step * (C_mean * Real.log (n : ℝ)) := by
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            have hjI : j < I_comb ω := lt_of_lt_of_le hjk hkI
            have hjN : j < N := lt_of_lt_of_le hjk hkN
            rw [if_pos hjI]
            have hStep : (fun ω' => (Mt PUnit.unit (j + 1) ω' - Mt PUnit.unit j ω') ^ 2) =
                (fun ω' => centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω' ^ 2) :=
              funext fun ω' => by dsimp only [Mt]; rw [Finset.sum_range_succ]; ring_nf
            rw [hStep]
            refine le_trans (centeredTruncation_variance_le μ ℱ j _ _ ω) ?_
            have hPtSq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
                goodPart (badJ j) (frozenBand1LostDiff (N := N) l j) ω' ^ 2 ≤
                B_step * frozenBand1LostDiff (N := N) l j ω' := by
              intro ω' hH' hP'
              have hNN : 0 ≤ frozenBand1LostDiff (N := N) l j ω' := by
                by_cases hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω'
                · have hOpen' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by omega
                  unfold frozenBand1LostDiff
                  rw [frozenBand1Lost_eq_of_lt l ω' (j + 1) (Nat.succ_le_of_lt hjN) hLt1,
                      frozenBand1Lost_eq_of_lt l ω' j hjN.le hOpen']
                  have hStepO := aux_path_step_openSet_subset spec ω' hP' ⟨j, hjN⟩
                  have hSub := Finset.sdiff_subset_sdiff (show L ⊆ L from Finset.Subset.rfl) hStepO
                  have : ((L \ (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet).card : ℝ) ≤
                      ((L \ (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩).openSet).card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
                  linarith
                · unfold frozenBand1LostDiff; rw [frozenBand1Lost_eq_of_not_lt l ω' j hLt1, sub_self]
              unfold goodPart; by_cases hB : badJ j ω'
              · rw [if_pos hB, zero_pow (by norm_num)]; exact mul_nonneg hBstepPos.le hNN
              · rw [if_neg hB]; dsimp only [badJ] at hB; push Not at hB
                rw [abs_of_nonneg hNN] at hB; nlinarith
            by_cases hFib : μ.fiberProb ℱ j ω = 0
            · unfold FinProbSpace.condExp; rw [if_pos hFib]; positivity
            have hCE1 : μ.condExp ℱ j (fun ω' => goodPart (badJ j) (frozenBand1LostDiff (N := N) l j) ω' ^ 2) ω ≤
                μ.condExp ℱ j (fun ω' => B_step * frozenBand1LostDiff (N := N) l j ω') ω := by
              unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
              apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
              refine Finset.sum_le_sum fun ω' _ => ?_
              split_ifs with hH'
              · by_cases hP' : 0 < μ.prob ω'
                · exact mul_le_mul_of_nonneg_left (hPtSq ω' hH' hP') hP'.le
                · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
              · exact le_rfl
            rw [μ.condExp_const_mul ℱ j] at hCE1
            exact le_trans hCE1 (mul_le_mul_of_nonneg_left (hCondMean j hjN ω hjI) hBstepPos.le)
          calc _ ≤ (k : ℝ) * (B_step * (C_mean * Real.log (n : ℝ))) := by
                calc _ ≤ ∑ _j ∈ Finset.range k, _ := Finset.sum_le_sum hPerJ
                  _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ((m_hi : ℝ) + 1) * (B_step * (C_mean * Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ m_hi + 1)) (by positivity)
        have hFrTail := stopped_freedman_firstFailure_bound μ ℱ N I_comb hIAdapt Mt
          (fun _ _ => by simp [Mt]) hMtMeas (by positivity) hVpos hLamPos hRatio
          (fun _ j _ ω _ => by
            have hFn : (fun ω' => Mt PUnit.unit (j + 1) ω' - Mt PUnit.unit j ω') =
                centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) :=
              funext fun ω' => by dsimp only [Mt]; rw [Finset.sum_range_succ]; ring
            rw [hFn, centeredTruncation_condExp_zero])
          (fun _ j _ ω _ => by
            have hEq : Mt PUnit.unit (j + 1) ω - Mt PUnit.unit j ω =
                centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω := by
              dsimp only [Mt]; rw [Finset.sum_range_succ]; ring
            rw [hEq]
            exact le_trans (le_abs_self _) (centeredTruncation_cap μ ℱ j _ _ ω hBstepPos.le fun _ hx => not_lt.mp hx))
          hQuadMt
        have hBadTail := probOf_exists_stopped_bad_le μ ℱ N I_comb hIAdapt badJ (by positivity) hCondBad
        -- Step D: Deterministic implication `excess loss → Mt ≥ lam ∨ ∃ badJ`!
        have hDetSub : μ.probOf (fun ω =>
              ∃ k : Fin (N + 1), k.1 ≤ m_hi ∧ k.1 ≤ prefixStop rStop ω ∧
                ((ω k).lineState l).1 < 2 ∧ ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) < ((L \ (ω k).openSet).card : ℝ)) ≤
            μ.probOf (fun ω => (∃ _ : PUnit.{1}, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt PUnit.unit k ω) ∨
              (∃ j < N, j < I_comb ω ∧ badJ j ω)) := by
          unfold FinProbSpace.probOf
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hP : 0 < μ.prob ω
          · split_ifs with hL hR
            · exact le_rfl
            · exfalso; push Not at hR
              rcases hL with ⟨k, hkMhi, hkStop, hLt2, hGt⟩
              have hkN : k.1 ≤ N := Nat.le_of_lt_succ k.2
              have hInit0 : (ω ⟨0, Nat.zero_lt_succ N⟩).openSet = Finset.univ := by
                have h0 := aux_path_init_eq spec ω hP; rw [h0]; rfl
              have hLost0 : frozenBand1Lost (N := N) l 0 ω = 0 := by
                have hInitZero : (ω (0 : Fin (N + 1))).openSet = Finset.univ := hInit0
                change ((L \ (ω (0 : Fin (N + 1))).openSet).card : ℝ) = 0
                rw [hInitZero]
                simp
              have hkOpen : k.1 < prefixStop (band1LineClosedRule (N := N) l) ω := by
                by_contra hCl; push Not at hCl
                rcases (firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω i)) k).mp hCl with
                  ⟨j₀, hj0k, hj0Eq2⟩
                unfold band1LineClosedRule at hj0Eq2
                have hPt0 : pathPrefix ω j₀ (Fin.last j₀.1) = ω j₀ := by unfold pathPrefix; congr 1
                rw [hPt0] at hj0Eq2
                have hMono := fun (j : Fin N) => aux_path_step_lineState_mono spec ω hP j l
                have hGe2 : 2 ≤ ((ω k).lineState l).1 := by
                  have hInd : ∀ m : ℕ, j₀.1 ≤ m → (hm : m ≤ N) → 2 ≤ ((ω ⟨m, Nat.lt_succ_of_le hm⟩).lineState l).1 := by
                    intro m hjm
                    induction m, hjm using Nat.le_induction with
                    | base => intro _; have hFin : (⟨j₀.1, _⟩ : Fin (N + 1)) = j₀ := Fin.ext rfl; rw [hFin, hj0Eq2]; decide
                    | succ t hjt ih =>
                        intro ht1
                        have htLt : t < N := Nat.lt_of_succ_le ht1
                        have hStep := hMono ⟨t, htLt⟩
                        have hCast : (⟨t, htLt⟩ : Fin N).castSucc = ⟨t, Nat.lt_succ_of_le htLt.le⟩ := Fin.ext rfl
                        have hSucc : (⟨t, htLt⟩ : Fin N).succ = ⟨t + 1, Nat.lt_succ_of_le ht1⟩ := Fin.ext rfl
                        rw [hCast, hSucc] at hStep; exact le_trans (ih htLt.le) hStep
                  exact hInd k.1 (Fin.le_iff_val_le_val.mp hj0k) hkN
                omega
              have hkIcomb : k.1 ≤ I_comb ω := by
                dsimp only [I_comb, rComb]
                rw [prefixStop_orFailureRule, prefixStop_orFailureRule]
                refine le_min (le_min (le_prefixStop_ruleOrCut_of_le rStop m_hi ω hkN hkMhi hkStop) hkOpen.le) ?_
                by_contra hAb; push Not at hAb
                rcases (firstFailure_le_iff (fun i => ruleStateAborted (n := n) (N := N) i (pathPrefix ω i))
                  ⟨prefixStop (ruleStateAborted (n := n) (N := N)) ω, Nat.lt_succ_of_le (le_trans hAb.le hkN)⟩).mp le_rfl with
                  ⟨j₀, hj0Le, hj0Ab⟩
                have hj0LtK : j₀.1 < k.1 := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj0Le) hAb
                have hInd : ∀ t : ℕ, t ≤ k.1 → (ht : t ≤ N) → (ω ⟨t, Nat.lt_succ_of_le ht⟩).aborted = false := by
                  intro t htk
                  induction t with
                  | zero => intro _; rw [aux_path_init_eq spec ω hP]; rfl
                  | succ t ih =>
                    intro ht1
                    have htLt : t < k.1 := by omega
                    have htN : t < N := lt_of_lt_of_le htLt hkN
                    have hPrevF := ih htLt.le htN.le
                    have hNEt : ∀ c ∈ spec.A_cur t, ((ω ⟨t, Nat.lt_succ_of_le htN.le⟩).openSet ∩ spec.cellPts c).card ≠ 0 :=
                      fun c hc => (hPickMax t (lt_of_lt_of_le htLt hkMhi) ω (lt_of_lt_of_le htLt hkStop) c hc).1
                    exact aux_path_step_aborted_false spec ω hP ⟨t, htN⟩ hPrevF hNEt
                unfold ruleStateAborted at hj0Ab
                have hPt0 : pathPrefix ω j₀ (Fin.last j₀.1) = ω j₀ := by unfold pathPrefix; congr 1
                rw [hPt0] at hj0Ab
                have hF := hInd j₀.1 hj0LtK.le (Nat.le_of_lt_succ j₀.2)
                have hFinEq : (⟨j₀.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j₀.2)⟩ : Fin (N + 1)) = j₀ := Fin.ext rfl
                rw [hFinEq, hj0Ab] at hF; cases hF
              have hMtLt : Mt PUnit.unit k.1 ω < lam := hR.1 PUnit.unit k.1 hkN hkIcomb
              have hNoBad : ∀ j < k.1, ¬ badJ j ω := fun j hj =>
                hR.2 j (lt_of_lt_of_le hj hkN) (lt_of_lt_of_le hj hkIcomb)
              -- Telescope `frozenBand1Lost l k ω = Mt k ω + ∑_{j < k} condExp (goodPart ...)`!
              have hTele : frozenBand1Lost (N := N) l k.1 ω ≤ Mt PUnit.unit k.1 ω + (k.1 : ℝ) * (C_mean * Real.log (n : ℝ)) := by
                have hSumDiff : frozenBand1Lost (N := N) l k.1 ω =
                    ∑ j ∈ Finset.range k.1, frozenBand1LostDiff (N := N) l j ω := by
                  unfold frozenBand1LostDiff
                  rw [Finset.sum_range_sub (fun j => frozenBand1Lost (N := N) l j ω), hLost0, sub_zero]
                rw [hSumDiff]; dsimp only [Mt]
                have hTerm : ∀ j ∈ Finset.range k.1,
                    frozenBand1LostDiff (N := N) l j ω ≤
                      centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω + C_mean * Real.log (n : ℝ) := by
                  intro j hj
                  have hjk : j < k.1 := Finset.mem_range.mp hj
                  have hNB := hNoBad j hjk
                  have hEq : centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω =
                      frozenBand1LostDiff (N := N) l j ω - μ.condExp ℱ j (goodPart (badJ j) (frozenBand1LostDiff (N := N) l j)) ω := by
                    unfold centeredTruncation goodPart; rw [if_neg hNB]
                  -- `goodPart (badJ j) diff ≤ diff` pointwise on positive-prob paths (since `diff ≥ 0` on positive-prob paths)!
                  have hGP : μ.condExp ℱ j (goodPart (badJ j) (frozenBand1LostDiff (N := N) l j)) ω ≤
                      μ.condExp ℱ j (frozenBand1LostDiff (N := N) l j) ω := by
                    by_cases hFib : μ.fiberProb ℱ j ω = 0
                    · unfold FinProbSpace.condExp; rw [if_pos hFib, if_pos hFib]
                    unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
                    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
                    refine Finset.sum_le_sum fun ω' _ => ?_
                    split_ifs with hH'
                    · by_cases hP' : 0 < μ.prob ω'
                      · apply mul_le_mul_of_nonneg_left _ hP'.le
                        unfold goodPart; split_ifs with hB
                        · by_cases hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω'
                          · unfold frozenBand1LostDiff
                            rw [frozenBand1Lost_eq_of_lt l ω' (j + 1) (Nat.succ_le_of_lt (lt_of_lt_of_le hjk hkN)) hLt1,
                                frozenBand1Lost_eq_of_lt l ω' j (le_trans hjk.le hkN) (by omega)]
                            have hStepO := aux_path_step_openSet_subset spec ω' hP' ⟨j, lt_of_lt_of_le hjk hkN⟩
                            have hSub := Finset.sdiff_subset_sdiff (show L ⊆ L from Finset.Subset.rfl) hStepO
                            have : ((L \ (ω' ⟨j, Nat.lt_succ_of_le (le_trans hjk.le hkN)⟩).openSet).card : ℝ) ≤
                                ((L \ (ω' ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hkN)⟩).openSet).card : ℝ) := by
                              exact_mod_cast Finset.card_le_card hSub
                            linarith
                          · unfold frozenBand1LostDiff; rw [frozenBand1Lost_eq_of_not_lt l ω' j hLt1, sub_self]
                        · exact le_rfl
                      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
                    · exact le_rfl
                  have hM := hCondMean j (lt_of_lt_of_le hjk hkN) ω (lt_of_lt_of_le hjk hkIcomb)
                  linarith
                calc _ ≤ ∑ j ∈ Finset.range k.1, (centeredTruncation μ ℱ j (badJ j) (frozenBand1LostDiff (N := N) l j) ω + C_mean * Real.log (n : ℝ)) :=
                      Finset.sum_le_sum hTerm
                  _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hMeanSmall : (k.1 : ℝ) * (C_mean * Real.log (n : ℝ)) ≤ lam := by
                have hkLe : (k.1 : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr hkMhi) hmHiLe
                have hL1 := hLog1 n hLog1N
                rw [pow_one] at hL1
                calc _ ≤ (n : ℝ) ^ (1 - γ) * (C_mean * Real.log (n : ℝ)) :=
                      mul_le_mul_of_nonneg_right hkLe (by positivity)
                  _ ≤ (n : ℝ) ^ (1 - γ) * ((1 / 8 : ℝ) * (n : ℝ) ^ (γ / 4)) :=
                      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                  _ = (1 / 8 : ℝ) * ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) := by
                      rw [← mul_assoc, mul_comm ((n : ℝ) ^ (1 - γ)), mul_assoc, ← Real.rpow_add hnPos]
                      congr 2; ring
                  _ ≤ lam := by dsimp only [lam]; linarith [Real.rpow_pos_of_pos hnPos (1 - (3 / 4 : ℝ) * γ)]
              have hEqK := frozenBand1Lost_eq_of_lt l ω k.1 hkN hkOpen
              have hFinK : (⟨k.1, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)) = k := Fin.ext rfl
              rw [hFinK] at hEqK
              dsimp only [lam] at hMtLt hMeanSmall
              linarith
            · exact μ.prob_nonneg ω
            · exact le_rfl
          · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω); simp [h0]
        have hOr := μ.probOf_or_le
          (fun ω => ∃ _ : PUnit.{1}, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt PUnit.unit k ω)
          (fun ω => ∃ j < N, j < I_comb ω ∧ badJ j ω)
        simp only [Fintype.card_punit, Nat.cast_one, one_mul] at hFrTail
        dsimp only [L_ch] at hFrTail hBadTail
        linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option Elab.async false in
/-- **COMPLETE FREEDMAN DISCHARGE OF `ruleExtBand1LineEarlyLower`**:
    For ANY `γ ∈ (0, 1 / 100]` and `M_dir` (`80000 ∣ M_dir`, `2 * certBandOscConst ≤ certEpsDir * M_dir`),
    whenever `rStop` covers `ruleGloCore` and `ruleExtConeJump`, the first-failure probability of
    `ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ` before `prefixStop rStop` is bounded by an explicit vanishing
    super-polynomial tail (`≤ (|PaperBand1LineIdx| * (exp(-(ln n)^2) + 2 N exp(-(ln n)^2))) → 0`)! -/
theorem concretePaperSpecFull_band1LineEarlyLower_tail_discharged
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγHi : γ ≤ 1 / 100) :
    ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn3
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
      ∀ (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloCore hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtConeJump certScheduleBaseActual.R0 k pref) →
        μ.probOf (fun ω =>
            prefixStop (ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ) ω ≤ N ∧
            prefixStop (ruleExtBand1LineEarlyLower certScheduleBaseActual.R0 γ) ω ≤ prefixStop rStop ω) ≤
          (Fintype.card (PaperBand1LineIdx n certScheduleBaseActual.R0) : ℝ) *
            ((2 * (N : ℝ) + 1) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by
  exact earlyBand1Tail_core hM hDiv80k hMSize hγ0 hγHi

/-! ### 3. Active-Cell 3-Band Geometric-Blocking & `D3^{ext}` / `D4` Pinning -/

/-- Helper: any two distinct points `a ≠ b` with `rInfVec (primVec (b - a)) ≤ R0` lie on the
    Band-1 line `band1LineOfPtDir d a` for a canonical direction `d : PaperBand1DirIdx R0`. -/
lemma exists_band1Dir_of_rInf_le {n R0 : ℕ} {a b : Fin n × Fin n}
    (hab : a ≠ b) (hLe : rInfVec (primVec ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))) ≤ R0) :
    ∃ d : PaperBand1DirIdx R0,
      b ∈ latticeLinePts (band1LineOfPtDir d a).dir (band1LineOfPtDir d a).toLatticeIntercept := by
  let Δ : ℤ × ℤ := ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))
  have hΔNe : Δ ≠ (0, 0) := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp [Δ] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨d, hd⟩ := exists_paperBand1Dir_parallel_of_rInf_le (isPrimitiveVec_primVec hΔNe) hLe
  have hDet : det2 d.1 Δ = 0 := by
    rw [← mul_primVec_eq Δ, det2_smul_right, hd, mul_zero]
  refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have ha := (Finset.mem_filter.mp (mem_latticeLinePts_band1LineOfPtDir d a)).2
  unfold det2 at hDet
  dsimp [Δ] at hDet
  calc _ = d.1.1 * (a.2 : ℤ) - d.1.2 * (a.1 : ℤ) := by
        change d.1.1 * (b.2 : ℤ) - d.1.2 * (b.1 : ℤ) = _
        linarith only [hDet]
    _ = _ := ha

/-- Helper: `lineThroughPt (canonDir (primVec (b - a))) a = primLinePts a b` for `a ≠ b`. -/
lemma lineThroughPt_canonDir_eq_primLinePts {n : ℕ} {a b : Fin n × Fin n} (hab : a ≠ b) :
    lineThroughPt (canonDir (primVec ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ)))) a = primLinePts a b := by
  let Δ : ℤ × ℤ := ((b.1 : ℤ) - (a.1 : ℤ), (b.2 : ℤ) - (a.2 : ℤ))
  have hΔNe : Δ ≠ (0, 0) := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp [Δ] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hg : (gcdVec Δ : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hΔNe).ne'
  ext x
  let δ : ℤ × ℤ := ((x.1 : ℤ) - (a.1 : ℤ), (x.2 : ℤ) - (a.2 : ℤ))
  let u := primVec Δ
  let v := canonDir u
  have hDet : det2 Δ δ = (gcdVec Δ : ℤ) * det2 u δ := by
    have hh := congrArg (fun q => det2 q δ) (mul_primVec_eq Δ)
    rw [det2_smul_left] at hh
    exact hh.symm
  have hCanon : det2 v δ = 0 ↔ det2 u δ = 0 := by
    dsimp only [v, canonDir]
    split_ifs
    · rfl
    · unfold det2
      dsimp only
      constructor <;> intro h <;> linarith only [h]
  change x ∈ lineThroughPt v a ↔ x ∈ primLinePts a b
  constructor
  · intro hx
    have hLine := (Finset.mem_filter.mp hx).2
    have hZero : det2 v δ = 0 := by
      unfold det2
      dsimp [δ]
      linarith only [hLine]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_iff_det2_eq_zero _ _ _).mpr ?_⟩
    change det2 Δ δ = 0
    rw [hDet, hCanon.mp hZero, mul_zero]
  · intro hx
    have hZero : det2 Δ δ = 0 := (collinear_iff_det2_eq_zero _ _ _).mp (Finset.mem_filter.mp hx).2
    rw [hDet] at hZero
    have hLine := hCanon.mpr ((mul_eq_zero.mp hZero).resolve_left hg)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change v.1 * (x.2 : ℤ) - v.2 * (x.1 : ℤ) = v.1 * (a.2 : ℤ) - v.2 * (a.1 : ℤ)
    unfold det2 at hLine
    dsimp [δ] at hLine
    linarith only [hLine]

lemma _root_.Finset.sum_union_le {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx =>
    h x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1))

lemma _root_.Finset.sum_biUnion_le {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (h : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert] at h
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hFirst :
        (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx =>
        h x (Finset.mem_union_left _ ((Finset.mem_inter.mp hx).1)))
    have hRest : ∀ x ∈ s.biUnion t, 0 ≤ f x :=
      fun x hx => h x (Finset.mem_union_right _ hx)
    exact hFirst.trans (add_le_add_right (ih hRest) _)

/-- Helper: Band-2 open-site count on ANY Band-2 line `lineThroughPt d x` (`R0 < r ≤ RB2`) inside
    an active cell `c_w ∈ spec.A_cur k₀` is bounded by `64 * (n / r) * qSl(k₀, c_w)`! -/
lemma card_activeCell_band2Line_le
    {n M_dir RB2 k₀ : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeN : RB2 ≤ n)
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hk₀N : k₀ < Nat.floor (certMass * (n : ℝ)))
    {pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hNotSubst : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotGraz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomRB2 : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (c_w : PaperRefinedCell certScheduleBaseActual.R0)
    (hcAct : c_w ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (x : Fin n × Fin n) {r : ℕ} (hr : r ∈ Finset.Ioc certScheduleBaseActual.R0 RB2)
    {d : ℤ × ℤ} (hd : d ∈ canonPrimDirsOfHeight r) :
    let hn : 0 < n := by omega
    let st₀ := pref₀ (Fin.last k₀)
    ((lineThroughPt d x ∩ (st₀.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c_w)).card : ℝ) ≤
      64 * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
  intro hn st₀
  let p := certScheduleBaseActual
  have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N hcAct
  have hrPos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hr).1
  have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
  have hrLeRB2 : r ≤ RB2 := (Finset.mem_Ioc.mp hr).2
  have hrLeN : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hrLeRB2 hRB2LeN
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c_w := Real.exp_pos _
  have hQLo := hQSlLo c_w hcProp.2.2.1 hcProp.2.2.2
  by_cases hSub : isBand2SubstCell hn p.R0 M_dir (lineThroughPt d x) c_w
  · have hLe : ((lineThroughPt d x ∩ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w)).card : ℝ) ≤
        (102 / 100 : ℝ) * band2Riccati 0 *
          subsetQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w
            (lineThroughPt d x ∩ paperRefinedCellPts hn p.R0 M_dir c_w) := by
      by_contra hGt; push Not at hGt
      exact hNotSubst ⟨x, r, hr, d, hd, c_w, hcProp.1, hcProp.2.2.1, hcProp.2.2.2, hSub, hGt⟩
    have hdProp := (Finset.mem_filter.mp hd).2
    have hdRInf : rInfVec d = r := hdProp.1
    have hdPrim : IsPrimitiveVec d := hdProp.2.2
    have hdNe : d ≠ (0, 0) := fun h0 => by simp [h0, rInfVec] at hdRInf; omega
    have hLineCard : ((lineThroughPt d x ∩ paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ 2 * ((n : ℝ) / (r : ℝ)) := by
      have h1 : ((lineThroughPt d x ∩ paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ ((lineThroughPt d x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h2 := card_lineThroughPt_le_div_rInf_add_one hdPrim hdNe x
      rw [hdRInf] at h2
      have h1Le : (1 : ℝ) ≤ (n : ℝ) / (r : ℝ) := (one_le_div hrPosR).mpr hrLeN
      linarith
    have hBetaLe1 : (∏ d' : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d'.1 (c_w.band1Band d')) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
        (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
    have hRic : (102 / 100 : ℝ) * band2Riccati 0 ≤ 2 := by unfold band2Riccati; norm_num
    have hQRefLe : subsetQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w
          (lineThroughPt d x ∩ paperRefinedCellPts hn p.R0 M_dir c_w) ≤
        (2 * ((n : ℝ) / (r : ℝ))) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
      unfold subsetQRef concreteQHatGen concreteQSlCell
      unfold band1BetaTotStep at hBetaLe1
      have h1 : (∏ d' : PaperBand1DirIdx p.R0, band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n k₀ d'.1 (c_w.band1Band d')) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w ≤
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w := by
        simpa only [concreteQSlCell, one_mul] using mul_le_mul_of_nonneg_right hBetaLe1 hQPos.le
      calc _ ≤ ((lineThroughPt d x ∩ paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) *
              concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hLineCard hQPos.le
    calc _ ≤ (102 / 100 : ℝ) * band2Riccati 0 * ((2 * ((n : ℝ) / (r : ℝ))) * concreteQSlCell hn M_dir RB2 k₀ c_w) :=
          le_trans hLe (mul_le_mul_of_nonneg_left hQRefLe (by unfold band2Riccati; positivity))
      _ ≤ 2 * ((2 * ((n : ℝ) / (r : ℝ))) * concreteQSlCell hn M_dir RB2 k₀ c_w) :=
          mul_le_mul_of_nonneg_right hRic (by positivity)
      _ ≤ 64 * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          have : 0 ≤ ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by positivity
          linarith
  · have hLe : ((lineThroughPt d x ∩ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w)).card : ℝ) ≤
        16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * concreteQSlCell hn M_dir RB2 k₀ c_w +
          (extMomentOrder n : ℝ)) := by
      by_contra hGt; push Not at hGt
      exact hNotGraz ⟨hk₀N, x, r, hr, d, hd, c_w, hcAct, hSub, hGt⟩
    have hGrazTerm : (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) ≤ (n : ℝ) / (r : ℝ) := by
      rw [Real.rpow_sub hnPos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hnPos.le hrPosR (le_trans (by exact_mod_cast hrLeRB2) hRB2Graz)
    have hMomTerm : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
      have hDiv : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_left hnPos.le hrPosR (by exact_mod_cast hrLeRB2)
      calc (extMomentOrder n : ℝ)
          ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := hMomRB2
        _ ≤ ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w :=
            mul_le_mul hDiv hQLo (Real.rpow_nonneg hnPos.le _) (by positivity)
    calc _ ≤ 16 * (3 * (((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w) +
              ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by
          refine le_trans hLe (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrazTerm (by norm_num : (0 : ℝ) ≤ 3)) hQPos.le
          linarith
      _ = 64 * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by ring

set_option maxHeartbeats 1600000 in
/-- **ACTIVE-CELL 3-BAND GEOMETRIC-BLOCKING BOUND (`card_activeCell_geomBlocked_le`)**:
    For ANY active cell `c_w ∈ spec.A_cur k₀` and ANY site `x ∉ st₀.placed`, filters Band-2 lines
    strictly to lines containing placed points `u ∈ st₀.placed` (using `¬ ruleExtBand2Hazard`!),
    proving `|(st₀.openSet ∩ cellPts c_w) ∩ geometricBlocked st₀.placed x| ≤ C_gb * n * ln n * qSl(k₀, c_w)`! -/
theorem card_activeCell_geomBlocked_le
    {n M_dir RB2 m_micro D₀ k₀ : ℕ} (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ n) (hm : 0 < m_micro)
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hBetaCap : ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, ∀ b : ℤ,
      band1CumLoadStep M_dir n k₀ d.1 b ≤ 2 - 0.45 * certEpsDir)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    (hk₀N : k₀ < Nat.floor (certMass * (n : ℝ)))
    {pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint (pref₀ (Fin.last k₀)).openSet (pref₀ (Fin.last k₀)).placed)
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)))
    (hNotB1 : ¬ ruleGloBand1LineOpenTrack (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotSubst : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotGraz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k₀ (pref₀ (Fin.last k₀)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomRB2 : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (c_w : PaperRefinedCell certScheduleBaseActual.R0)
    (hcAct : c_w ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    (x : Fin n × Fin n) (hxNotPl : x ∉ (pref₀ (Fin.last k₀)).placed) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st₀ := pref₀ (Fin.last k₀)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_gb : ℝ := 1 + (10 * (D : ℝ)) / (0.225 * certEpsDir) + 576 * p.C0 * p.eta1 + (K_ref : ℝ) * C_stk1
    (((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w) ∩ geometricBlocked st₀.placed x).card : ℝ) ≤
      C_gb * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
  intro hn p st₀ D K_ref C_gb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N hcAct
  have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c_w := Real.exp_pos _
  have hNQ1 : (1 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
    have h1 := hQSlLo c_w hcProp.2.2.1 hcProp.2.2.2
    have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
      rw [Real.rpow_add hnPos, Real.rpow_one]
    have hP1 : (1 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
      Real.one_le_rpow hn1 (by unfold certEps0; positivity)
    have hM := mul_le_mul_of_nonneg_left h1 hnPos.le
    linarith
  let S_all := (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w) ∩ geometricBlocked st₀.placed x
  let S_b1 := (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
    let l := band1LineOfPtDir d x
    st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept
  let S_b2 := (st₀.placed.filter fun u =>
      p.R0 < rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) ∧
      rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) ≤ RB2).biUnion fun u =>
    lineThroughPt (canonDir (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ)))) x ∩
      (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w)
  let S_b3 := S_all.filter fun w => w ≠ x ∧ RB2 < rInfVec (primVec ((w.1 : ℤ) - (x.1 : ℤ), (w.2 : ℤ) - (x.2 : ℤ)))
  have hCov : S_all ⊆ {x} ∪ (S_b1 ∪ (S_b2 ∪ S_b3)) := by
    intro w hw
    by_cases hwx : w = x
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hwx)
    · apply Finset.mem_union_right
      have hwO := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1
      have hwC := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).2
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2 with hEq | ⟨u, huPl, hCol⟩
      · exact (hwx hEq).elim
      · set r := rInfVec (primVec ((w.1 : ℤ) - (x.1 : ℤ), (w.2 : ℤ) - (x.2 : ℤ)))
        by_cases h1 : r ≤ p.R0
        · apply Finset.mem_union_left
          obtain ⟨d, hdW⟩ := exists_band1Dir_of_rInf_le (Ne.symm hwx) h1
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwO, hwC⟩, hdW⟩⟩
        · apply Finset.mem_union_right
          by_cases h2 : r ≤ RB2
          · apply Finset.mem_union_left
            have hux : u ≠ x := fun h => hxNotPl (h ▸ huPl)
            have hRInfEq : rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) = r := by
              exact bdyLineHeight_eq_of_collinear_ne (Ne.symm hux) (Ne.symm hwx)
                (collinear_symm_123 hCol).1
            have hwOnL : w ∈ lineThroughPt (canonDir (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ)))) x := by
              rw [lineThroughPt_canonDir_eq_primLinePts (Ne.symm hux)]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (collinear_symm_123 hCol).1⟩
            exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huPl, by omega, by omega⟩,
              Finset.mem_inter.mpr ⟨hwOnL, Finset.mem_inter.mpr ⟨hwO, hwC⟩⟩⟩
          · apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hw, hwx, by omega⟩
  -- Bound 1: Band-1 (`S_b1`) via `¬ ruleGloBand1LineOpenTrack`!
  have hB1 : (S_b1.card : ℝ) ≤ ((10 * (D : ℝ)) / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
    have hPerD : ∀ d : PaperBand1DirIdx p.R0,
        let l := band1LineOfPtDir d x
        ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
          (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
      intro d l
      by_cases hCl : (st₀.lineState l).1 = 2
      · have hE : st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hDisjL := hInv1.1 l (Fin.ext hCl)
          exact Finset.disjoint_left.mp hDisjL (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1 (Finset.mem_inter.mp hz).2
        rw [hE, Finset.card_empty, Nat.cast_zero]; unfold certEpsDir; positivity
      · have hLt2 : (st₀.lineState l).1 < 2 := by have := (st₀.lineState l).2; omega
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        let β : ℝ := band1BetaTotStep M_dir n k₀ l.dir b
        let qRef := concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w
        have hTrack : ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
            (1 + certGloCoreRelTol) *
              (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) +
            ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef := by
          by_contra hGt; push Not at hGt
          exact hNotB1 ⟨hk₀N, l, hLt2, c_w, hcAct, hGt⟩
        have hBetaGe : 0.225 * certEpsDir ≤ β := by
          have hCap := hBetaCap d b
          unfold band1CumLoadStep at hCap
          exact betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
            (by simpa [l, band1LineOfPtDir_dir] using hCap)
        have hBetaPos : 0 < β := lt_of_lt_of_le (by unfold certEpsDir; norm_num) hBetaGe
        have hProdLe1 : (∏ d' : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d'.1 (c_w.band1Band d')) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
            (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
        have hQRefLe : qRef ≤ ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          unfold qRef concreteQRef concreteQRefGen concreteQHatGen concreteQSlCell
          unfold band1BetaTotStep at hProdLe1
          have h1 := mul_le_mul_of_nonneg_right hProdLe1 hQPos.le
          rw [one_mul] at h1
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have hCellCardLe : ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast le_trans (Finset.card_le_univ _) (by simp [sq])
        have hLineCardLe : ((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) (card_latticeLinePts_le_n l.dir_ne_zero _)
        have hTerm1 : (1 + certGloCoreRelTol) *
              (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
                ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) ≤
            (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c_w).card = 0
          · simp [hC0]; unfold certEpsDir; positivity
          · have hCPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
            have hTol : 1 + certGloCoreRelTol ≤ 2 := by linarith only [certGloCoreRelTol_le_quarter]
            have hQuot : qRef / ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ concreteQSlCell hn M_dir RB2 k₀ c_w :=
              (div_le_iff₀ hCPos).mpr (by linarith)
            have hEq : (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
                  ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) =
                ((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) *
                  (qRef / ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) / β := by ring
            rw [mul_assoc, hEq]
            have hNum : ((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) *
                  (qRef / ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w :=
              mul_le_mul hLineCardLe hQuot (div_nonneg (by unfold qRef concreteQRef concreteQRefGen concreteQHatGen; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) hCPos.le) hnPos.le
            have hDivB : ((n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) / β ≤
                ((n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) / (0.225 * certEpsDir) :=
              div_le_div_of_nonneg_left (by positivity) (by unfold certEpsDir; norm_num) hBetaGe
            calc _ ≤ 2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) / (0.225 * certEpsDir)) :=
                  mul_le_mul hTol (le_trans (div_le_div_of_nonneg_right hNum hBetaPos.le) hDivB)
                    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by unfold qRef concreteQRef concreteQRefGen concreteQHatGen; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) hCPos.le)) hBetaPos.le) (by norm_num)
              _ = (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by ring
        have hTerm2 : ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef ≤
            (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          have h1 : qRef / (n : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w :=
            (div_le_iff₀ hnPos).mpr (le_trans hQRefLe (by nlinarith [mul_le_mul_of_nonneg_right hCellCardLe hQPos.le]))
          have hC : (5 / 10000 : ℝ) * certEpsDir ≤ 1 / (0.225 * certEpsDir) := by unfold certEpsDir; norm_num
          have hEq : ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef =
              ((5 / 10000 : ℝ) * certEpsDir) * (qRef / (n : ℝ)) := by ring
          rw [hEq, mul_assoc (1 / (0.225 * certEpsDir)) (n : ℝ)]
          exact mul_le_mul hC h1 (div_nonneg (by unfold qRef concreteQRef concreteQRefGen concreteQHatGen; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)) hnPos.le) (by unfold certEpsDir; positivity)
        have hPosT : 0 ≤ (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          unfold certEpsDir; positivity
        have h3Le10 : (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w +
            (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w ≤
            (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          have hEq3 : (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w +
              (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w =
              3 * ((1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by ring
          have hEq10 : (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w =
              10 * ((1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by ring
          linarith only [hEq3, hEq10, hPosT]
        linarith only [hTrack, hTerm1, hTerm2, h3Le10]
    calc (S_b1.card : ℝ)
        ≤ ∑ d : PaperBand1DirIdx p.R0,
            ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩
              latticeLinePts (band1LineOfPtDir d x).dir (band1LineOfPtDir d x).toLatticeIntercept).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx p.R0, ((10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) :=
          Finset.sum_le_sum fun d _ => hPerD d
      _ = ((10 * (D : ℝ)) / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Bound 2: Band-2 (`S_b2`) via `card_activeCell_band2Line_le` + `¬ ruleExtBand2Hazard`!
  have hB2 : (S_b2.card : ℝ) ≤ (576 * p.C0 * p.eta1) * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
    have hHaz : (∑ u ∈ st₀.placed, band2SiteWeight p.R0 RB2 x u) ≤ 9 * p.C0 * p.eta1 * Real.log (n : ℝ) := by
      by_contra hGt; push Not at hGt; exact hNotHaz ⟨x, hGt.le⟩
    let U2 := st₀.placed.filter fun u =>
      p.R0 < rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) ∧
      rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) ≤ RB2
    have hPerU : ∀ u ∈ U2,
        ((lineThroughPt (canonDir (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ)))) x ∩
          (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w)).card : ℝ) ≤
          64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * band2SiteWeight p.R0 RB2 x u := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hrLo, hrHi⟩
      let Δ : ℤ × ℤ := ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))
      let r := rInfVec (primVec Δ)
      have hrPos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hrLo
      have hPrimNe : primVec Δ ≠ (0, 0) := fun h0 => by simp [r, h0, rInfVec] at hrPos
      have hΔNe : Δ ≠ (0, 0) := fun h0 => hPrimNe (by simp [h0, primVec])
      have hdMem : canonDir (primVec Δ) ∈ canonPrimDirsOfHeight r :=
        canonDir_mem_canonPrimDirsOfHeight hPrimNe (isPrimitiveVec_primVec hΔNe)
      have hL := card_activeCell_band2Line_le hn3 hRB2 hRB2LeR hRB2Graz hk₀N hNotSubst hNotGraz hQSlLo hMomRB2
        c_w hcAct x (Finset.mem_Ioc.mpr ⟨hrLo, hrHi⟩) hdMem
      have hW : band2SiteWeight p.R0 RB2 x u = 1 / (r : ℝ) := by
        unfold band2SiteWeight; dsimp only; rw [if_pos ⟨hrLo, hrHi⟩]
      rw [hW]; linarith [show 64 * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w =
        64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * (1 / (r : ℝ)) by ring]
    calc (S_b2.card : ℝ)
        ≤ ∑ u ∈ U2, ((lineThroughPt (canonDir (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ)))) x ∩
            (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w)).card : ℝ) := by
          dsimp only [S_b2, U2]
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U2, (64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * band2SiteWeight p.R0 RB2 x u) :=
          Finset.sum_le_sum hPerU
      _ = 64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * ∑ u ∈ U2, band2SiteWeight p.R0 RB2 x u := by
          rw [← Finset.mul_sum]
      _ ≤ 64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * ∑ u ∈ st₀.placed, band2SiteWeight p.R0 RB2 x u :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ => (band2SiteWeight_bounds p.R0_pos x u).1) (by positivity)
      _ ≤ 64 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w * (9 * p.C0 * p.eta1 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hHaz (by positivity)
      _ = _ := by ring
  -- Bound 3: Band-3 (`S_b3`) via `StkDepth1BoundAt.2` summed over `c_u ∈ paperRefinedCellFinset`!
  have hB3 : (S_b3.card : ℝ) ≤ ((K_ref : ℝ) * C_stk1) * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
    let regW : Band3RegionRes p.R0 M_dir m_micro D₀ := (Sum.inl ⟨c_w, hcProp.1⟩, none)
    have hRegWPts : band3RegionResPts hn p.R0 M_dir hm D₀ regW = paperRefinedCellPts hn p.R0 M_dir c_w := rfl
    have hPerW : ∀ w ∈ S_b3, ∃ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
        ∃ u ∈ st₀.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u,
          w ∈ st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regW ∧
          x ≠ u ∧ x ≠ w ∧ u ≠ w ∧ Collinear (Process.toZ x) (Process.toZ u) (Process.toZ w) ∧
          RB2 < rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwAll, hwx, hrGt⟩
      rcases Finset.mem_inter.mp hwAll with ⟨hwOC, hwG⟩
      rcases (Finset.mem_filter.mp hwG).2 with hEq | ⟨u, huPl, hCol⟩
      · exact (hwx hEq).elim
      · let c_u := paperRefinedCellOfPt hn p.R0 M_dir u
        have hcuFin : c_u ∈ paperRefinedCellFinset p.R0 M_dir := paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u
        have huInC : u ∈ paperRefinedCellPts hn p.R0 M_dir c_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        have hux : u ≠ x := fun h => hxNotPl (h ▸ huPl)
        have huw : u ≠ w := fun h => Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hwOC).1 (h ▸ huPl)
        have hColXUW : Collinear (Process.toZ x) (Process.toZ u) (Process.toZ w) := (collinear_symm_123 hCol).1
        have hRInfEq : rInfVec (primVec ((u.1 : ℤ) - (x.1 : ℤ), (u.2 : ℤ) - (x.2 : ℤ))) =
            rInfVec (primVec ((w.1 : ℤ) - (x.1 : ℤ), (w.2 : ℤ) - (x.2 : ℤ))) :=
          bdyLineHeight_eq_of_collinear_ne (Ne.symm hux) (Ne.symm hwx) hColXUW
        refine ⟨c_u, hcuFin, u, Finset.mem_inter.mpr ⟨huPl, huInC⟩, hRegWPts ▸ hwOC,
          hux.symm, hwx.symm, huw, hColXUW, hRInfEq ▸ hrGt⟩
    have hCardLe : S_b3.card ≤ ∑ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
        band3CollinearPairs RB2 x (st₀.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u)
          (st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regW) := by
      have hSub : S_b3 ⊆ (paperRefinedCellFinset p.R0 M_dir).biUnion fun c_u =>
          ((st₀.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u) ×ˢ
            (st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regW) |>.filter fun pr =>
              x ≠ pr.1 ∧ x ≠ pr.2 ∧ pr.1 ≠ pr.2 ∧
              Collinear (Process.toZ x) (Process.toZ pr.1) (Process.toZ pr.2) ∧
              RB2 < rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ)))).image Prod.snd := by
        intro w hw; rcases hPerW w hw with ⟨c_u, hcu, u, hu, hwR, hux, hwx, huw, hCol, hrGt⟩
        exact Finset.mem_biUnion.mpr ⟨c_u, hcu, Finset.mem_image.mpr
          ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hwR⟩, hux, hwx, huw, hCol, hrGt⟩, rfl⟩⟩
      refine le_trans (Finset.card_le_card hSub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c_u _ => ?_))
      exact le_trans Finset.card_image_le (by unfold band3CollinearPairs; exact le_rfl)
    calc (S_b3.card : ℝ)
        ≤ ∑ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
            (band3CollinearPairs RB2 x (st₀.placed ∩ paperRefinedCellPts hn p.R0 M_dir c_u)
              (st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regW) : ℝ) := by exact_mod_cast hCardLe
      _ ≤ ∑ _c_u ∈ paperRefinedCellFinset p.R0 M_dir,
            (C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by
          refine Finset.sum_le_sum fun c_u hcu => ?_
          exact hStk1.2 x hxNotPl c_u hcu regW hcProp.2.2.1 hcProp.2.2.2
      _ = ((K_ref : ℝ) * C_stk1) * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hnPos.ne'] <;> ring
  have hUnionCard : (S_all.card : ℝ) ≤ 1 + (S_b1.card : ℝ) + (S_b2.card : ℝ) + (S_b3.card : ℝ) := by
    have hNat : S_all.card ≤ 1 + S_b1.card + S_b2.card + S_b3.card := by
      calc S_all.card ≤ ({x} ∪ (S_b1 ∪ (S_b2 ∪ S_b3))).card := Finset.card_le_card hCov
        _ ≤ ({x} : Finset _).card + (S_b1 ∪ (S_b2 ∪ S_b3)).card := Finset.card_union_le _ _
        _ ≤ 1 + (S_b1.card + (S_b2 ∪ S_b3).card) := by simp only [Finset.card_singleton]; exact Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ ≤ 1 + (S_b1.card + (S_b2.card + S_b3.card)) := Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) 1
        _ = _ := by omega
    exact_mod_cast hNat
  have h1Le : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by nlinarith
  have hB1Log : ((10 * (D : ℝ)) / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w ≤
      ((10 * (D : ℝ)) / (0.225 * certEpsDir)) * (n : ℝ) * Real.log (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
    have hNN : 0 ≤ ((10 * (D : ℝ)) / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
      unfold certEpsDir; positivity
    nlinarith
  dsimp only [C_gb]
  linarith

set_option maxHeartbeats 1600000 in
/-- **ACTIVE-CELL ANY-LINE OPEN BOUND (`card_activeCell_anyLine_le`)**:
    For ANY active cell `c_w ∈ spec.A_cur k₀` and ANY line `primLinePts w₁ x` (`w₁ ≠ x`),
    `|st₀.openSet ∩ cellPts c_w ∩ primLinePts w₁ x| ≤ C_line * (n / r(w₁, x)) * qSl(k₀, c_w)`
    (across ALL 3 bands uniformly, for `D4` `A' = {w₁}` and `E[D4]`)! -/
theorem card_activeCell_anyLine_le
    {n M_dir RB2 R_bdy m_micro D₀ k₀ : ℕ} (hn3 : 3 ≤ n)
    (hR0 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hBetaCap : ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, ∀ b : ℤ,
      band1CumLoadStep M_dir n k₀ d.1 b ≤ 2 - 0.45 * certEpsDir)
    (hk₀N : k₀ < Nat.floor (certMass * (n : ℝ)))
    {pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)))
    (hNotB1 : ¬ ruleGloBand1LineOpenTrack (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotSubst : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotGraz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k₀ (pref₀ (Fin.last k₀)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (c_w : PaperRefinedCell certScheduleBaseActual.R0)
    (hcAct : c_w ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    {w₁ x : Fin n × Fin n} (hne : w₁ ≠ x) :
    let hn : 0 < n := by omega
    let st₀ := pref₀ (Fin.last k₀)
    let C_line : ℝ := 64 + 10 * (certScheduleBaseActual.R0 : ℝ) / (0.225 * certEpsDir)
    let r := rInfVec (primVec ((x.1 : ℤ) - (w₁.1 : ℤ), (x.2 : ℤ) - (w₁.2 : ℤ)))
    ((st₀.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c_w ∩ primLinePts w₁ x).card : ℝ) ≤
      C_line * ((n : ℝ) / ((min RB2 r : ℕ) : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
  intro hn st₀ C_line r
  let p := certScheduleBaseActual
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c_w := Real.exp_pos _
  have hcProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N hcAct
  let Δ : ℤ × ℤ := ((x.1 : ℤ) - (w₁.1 : ℤ), (x.2 : ℤ) - (w₁.2 : ℤ))
  have hΔNe : Δ ≠ (0, 0) := by
    intro h0; apply hne
    have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
    dsimp [Δ] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have huPrim : IsPrimitiveVec (primVec Δ) := isPrimitiveVec_primVec hΔNe
  have huNe : primVec Δ ≠ (0, 0) := fun h0 => by unfold IsPrimitiveVec at huPrim; simp [h0] at huPrim
  have hrPos : 0 < r := by
    dsimp only [r, rInfVec]; by_contra h0; push Not at h0
    dsimp only [Δ] at huNe
    exact huNe (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
  have hMomRB2 : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
    refine le_trans hMomBdy (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hnPos.le (Nat.cast_pos.mpr hRB2) (by exact_mod_cast hRB2LeR)) (Real.rpow_nonneg hnPos.le _))
  by_cases h1 : r ≤ p.R0
  · obtain ⟨d, hxOnL⟩ := exists_band1Dir_of_rInf_le hne h1
    let l := band1LineOfPtDir d w₁
    have hSubL : primLinePts w₁ x ⊆ latticeLinePts l.dir l.toLatticeIntercept := by
      intro z hz
      have hwOnL : w₁ ∈ latticeLinePts l.dir l.toLatticeIntercept := mem_latticeLinePts_band1LineOfPtDir d w₁
      have hCol := (Finset.mem_filter.mp hz).2
      have hd1 := (Finset.mem_filter.mp hwOnL).2
      have hd2 := (Finset.mem_filter.mp hxOnL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      unfold Collinear Process.toZ at hCol; dsimp only at hCol
      have hD : l.dir.1 * ((x.2 : ℤ) - (w₁.2 : ℤ)) = l.dir.2 * ((x.1 : ℤ) - (w₁.1 : ℤ)) := by linarith
      have hDiff : (x.1 : ℤ) - (w₁.1 : ℤ) ≠ 0 ∨ (x.2 : ℤ) - (w₁.2 : ℤ) ≠ 0 := by
        by_contra h0; push Not at h0; apply hne
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rcases hDiff with hdx | hdy
      · have hMul : ((x.1 : ℤ) - (w₁.1 : ℤ)) * (l.dir.1 * (z.2 : ℤ) - l.dir.2 * (z.1 : ℤ) - l.toLatticeIntercept) = 0 := by
          calc _ = ((x.1 : ℤ) - (w₁.1 : ℤ)) * (l.dir.1 * ((z.2 : ℤ) - (w₁.2 : ℤ)) - l.dir.2 * ((z.1 : ℤ) - (w₁.1 : ℤ))) := by rw [← hd1]; ring
            _ = l.dir.1 * (((x.1 : ℤ) - (w₁.1 : ℤ)) * ((z.2 : ℤ) - (w₁.2 : ℤ))) - (l.dir.2 * ((x.1 : ℤ) - (w₁.1 : ℤ))) * ((z.1 : ℤ) - (w₁.1 : ℤ)) := by ring
            _ = l.dir.1 * (((x.2 : ℤ) - (w₁.2 : ℤ)) * ((z.1 : ℤ) - (w₁.1 : ℤ))) - (l.dir.1 * ((x.2 : ℤ) - (w₁.2 : ℤ))) * ((z.1 : ℤ) - (w₁.1 : ℤ)) := by rw [← hD, hCol]
            _ = 0 := by ring
        linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
      · have hMul : ((x.2 : ℤ) - (w₁.2 : ℤ)) * (l.dir.1 * (z.2 : ℤ) - l.dir.2 * (z.1 : ℤ) - l.toLatticeIntercept) = 0 := by
          calc _ = ((x.2 : ℤ) - (w₁.2 : ℤ)) * (l.dir.1 * ((z.2 : ℤ) - (w₁.2 : ℤ)) - l.dir.2 * ((z.1 : ℤ) - (w₁.1 : ℤ))) := by rw [← hd1]; ring
            _ = (l.dir.1 * ((x.2 : ℤ) - (w₁.2 : ℤ))) * ((z.2 : ℤ) - (w₁.2 : ℤ)) - l.dir.2 * (((x.2 : ℤ) - (w₁.2 : ℤ)) * ((z.1 : ℤ) - (w₁.1 : ℤ))) := by ring
            _ = (l.dir.2 * ((x.1 : ℤ) - (w₁.1 : ℤ))) * ((z.2 : ℤ) - (w₁.2 : ℤ)) - l.dir.2 * (((x.1 : ℤ) - (w₁.1 : ℤ)) * ((z.2 : ℤ) - (w₁.2 : ℤ))) := by rw [hD, ← hCol]
            _ = 0 := by ring
        linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
    have hCardSub : ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ primLinePts w₁ x).card : ℝ) ≤
        ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hSubL))
    have hMinEq : min RB2 r = r := Nat.min_eq_right (le_trans h1 hR0)
    rw [hMinEq]
    by_cases hCl : (st₀.lineState l).1 = 2
    · have hE : st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        exact Finset.disjoint_left.mp (hInv1.1 l (Fin.ext hCl)) (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1 (Finset.mem_inter.mp hz).2
      rw [hE, Finset.card_empty, Nat.cast_zero] at hCardSub
      exact le_trans hCardSub (by dsimp only [C_line]; unfold certEpsDir; positivity)
    · have hLt2 : (st₀.lineState l).1 < 2 := by have := (st₀.lineState l).2; omega
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      let β : ℝ := band1BetaTotStep M_dir n k₀ l.dir b
      let qRef := concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ c_w
      have hTrack : ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
          (1 + certGloCoreRelTol) *
            (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
              ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) +
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef := by
        by_contra hGt; push Not at hGt; exact hNotB1 ⟨hk₀N, l, hLt2, c_w, hcAct, hGt⟩
      have hBetaGe : 0.225 * certEpsDir ≤ β := by
        have hCap := hBetaCap d b
        unfold band1CumLoadStep at hCap
        exact betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _)
          (by simpa [l, band1LineOfPtDir_dir] using hCap)
      have hBetaPos : 0 < β := lt_of_lt_of_le (by unfold certEpsDir; norm_num) hBetaGe
      have hProdLe1 : (∏ d' : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k₀ d'.1 (c_w.band1Band d')) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le)
          (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
      have hQRefLe : qRef ≤ ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        unfold qRef concreteQRef concreteQRefGen concreteQHatGen concreteQSlCell
        unfold band1BetaTotStep at hProdLe1
        have h1' := mul_le_mul_of_nonneg_right hProdLe1 hQPos.le
        rw [one_mul] at h1'
        exact mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
      have hCellCardLe : ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp [sq])
      have hLineCardLe : ((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) (card_latticeLinePts_le_n l.dir_ne_zero _)
      have hB1Total : ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
          (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        by_cases hC0 : (paperRefinedCellPts hn p.R0 M_dir c_w).card = 0
        · simp [hC0] at hTrack
          have hQ0 : qRef = 0 := by unfold qRef concreteQRef concreteQRefGen; simp [hC0]
          rw [hQ0, mul_zero] at hTrack
          refine le_trans ?_ (by unfold certEpsDir; positivity)
          simpa only [Finset.inter_assoc] using hTrack
        · have hCPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
          have hTol : 1 + certGloCoreRelTol ≤ 2 := by linarith only [certGloCoreRelTol_le_quarter]
          have hQRef0 : 0 ≤ qRef := by
            unfold qRef concreteQRef concreteQRefGen concreteQHatGen
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) hQPos.le)
          have hQuot : qRef / ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤ concreteQSlCell hn M_dir RB2 k₀ c_w :=
            (div_le_iff₀ hCPos).mpr (by linarith)
          have hT1 : (1 + certGloCoreRelTol) *
                (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
                  ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) ≤
              (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
            have hEq : (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) /
                  ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ)) * (qRef / β) =
                (((paperRefinedCellPts hn p.R0 M_dir c_w ∩ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) *
                  (qRef / ((paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ))) / β := by ring
            rw [mul_assoc, hEq]
            have hNum := mul_le_mul hLineCardLe hQuot (div_nonneg hQRef0 hCPos.le) hnPos.le
            have hDivB := div_le_div_of_nonneg_left (show 0 ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w by positivity)
              (by unfold certEpsDir; norm_num) hBetaGe
            calc _ ≤ 2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) / (0.225 * certEpsDir)) :=
                  mul_le_mul hTol (le_trans (div_le_div_of_nonneg_right hNum hBetaPos.le) hDivB)
                    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hQRef0 hCPos.le)) hBetaPos.le) (by norm_num)
              _ = _ := by ring
          have hT2 : ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef ≤
              (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
            have h1' : qRef / (n : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w :=
              (div_le_iff₀ hnPos).mpr (le_trans hQRefLe (by nlinarith [mul_le_mul_of_nonneg_right hCellCardLe hQPos.le]))
            have hC : (5 / 10000 : ℝ) * certEpsDir ≤ 1 / (0.225 * certEpsDir) := by unfold certEpsDir; norm_num
            have hEq : ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * qRef =
                ((5 / 10000 : ℝ) * certEpsDir) * (qRef / (n : ℝ)) := by ring
            rw [hEq, mul_assoc (1 / (0.225 * certEpsDir)) (n : ℝ)]
            exact mul_le_mul hC h1' (div_nonneg hQRef0 hnPos.le) (by unfold certEpsDir; positivity)
          have hPosT : 0 ≤ (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
            unfold certEpsDir; positivity
          have h3Le10 : (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w +
              (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w ≤
              (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
            have hEq3 : (2 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w +
                (1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w =
                3 * ((1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by ring
            have hEq10 : (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w =
                10 * ((1 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w) := by ring
            linarith only [hEq3, hEq10, hPosT]
          linarith only [hTrack, hT1, hT2, h3Le10]
      have hrLeR0 : (r : ℝ) ≤ (p.R0 : ℝ) := by exact_mod_cast h1
      have hDivR : (n : ℝ) ≤ (p.R0 : ℝ) * ((n : ℝ) / (r : ℝ)) := by
        have h1' : (n : ℝ) / (p.R0 : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_left hnPos.le (Nat.cast_pos.mpr hrPos) hrLeR0
        have := (div_le_iff₀ (Nat.cast_pos.mpr p.R0_pos)).mp h1'; linarith
      refine le_trans (le_trans hCardSub hB1Total) ?_
      dsimp only [C_line]
      have hP1 : (10 / (0.225 * certEpsDir)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c_w ≤
          (10 * (p.R0 : ℝ) / (0.225 * certEpsDir)) * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        have hA := mul_le_mul_of_nonneg_left hDivR (show 0 ≤ (10 / (0.225 * certEpsDir)) by unfold certEpsDir; positivity)
        have hB := mul_le_mul_of_nonneg_right hA hQPos.le
        convert hB using 1 <;> ring
      have h64 : 0 ≤ 64 * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by positivity
      linarith
  · by_cases h2 : r ≤ RB2
    · have hMinEq : min RB2 r = r := Nat.min_eq_right h2
      rw [hMinEq]
      have hdMem : canonDir (primVec Δ) ∈ canonPrimDirsOfHeight r :=
        canonDir_mem_canonPrimDirsOfHeight huNe huPrim
      have hL := card_activeCell_band2Line_le hn3 hRB2 (le_trans hRB2LeR hRLeN) hRB2Graz hk₀N
        hNotSubst hNotGraz hQSlLo hMomRB2 c_w hcAct w₁ (Finset.mem_Ioc.mpr ⟨by dsimp only [p] at h1; omega, h2⟩) hdMem
      have hSetEq : st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ primLinePts w₁ x =
          lineThroughPt (canonDir (primVec Δ)) w₁ ∩ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w) := by
        rw [lineThroughPt_canonDir_eq_primLinePts hne, Finset.inter_comm]
      rw [hSetEq]
      refine le_trans hL ?_
      dsimp only [C_line]
      have hNN : 0 ≤ (10 * (p.R0 : ℝ) / (0.225 * certEpsDir)) * ((n : ℝ) / (r : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        unfold certEpsDir; positivity
      linarith
    · have hMinEq : min RB2 r = RB2 := Nat.min_eq_left (by omega)
      rw [hMinEq]
      let regW : Band3RegionRes p.R0 M_dir m_micro D₀ := (Sum.inl ⟨c_w, hcProp.1⟩, none)
      have hRegPts : band3RegionResPts hn p.R0 M_dir hm D₀ regW = paperRefinedCellPts hn p.R0 M_dir c_w := rfl
      have hO := open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hne (by omega) regW hcProp.2.2.1 hcProp.2.2.2
      rw [hRegPts] at hO
      have hSetEq : st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_w ∩ primLinePts w₁ x =
          st₀.openSet ∩ primLinePts w₁ x ∩ paperRefinedCellPts hn p.R0 M_dir c_w := by
        ext z; simp only [Finset.mem_inter]; tauto
      rw [hSetEq]
      have hOpen : ((st₀.openSet ∩ primLinePts w₁ x ∩ paperRefinedCellPts hn p.R0 M_dir c_w).card : ℝ) ≤
          64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        simpa [regW, band3RegionResCell, band3RegionCell, st₀] using hO.1
      refine le_trans hOpen ?_
      dsimp only [C_line]
      have hNN : 0 ≤ (10 * (p.R0 : ℝ) / (0.225 * certEpsDir)) * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ c_w := by
        unfold certEpsDir; positivity
      linarith

set_option maxHeartbeats 1200000 in
/-- **ACTIVE-CELL COLLINEAR PAIR SUM (`sum_activeOpen_collinearPairs_le`)**:
    Bounds `∑_{c₁, c₂ ∈ A_win} ∑_{w₁ ∈ F_{c₁}, w₂ ∈ F_{c₂}, w₁ ≠ w₂, Collinear w₁ w₂ x} p₁(w₁) * p₂(w₂)`
    for ANY site `x ∉ st₀.placed` and ANY per-cell weights `p_w c ≤ K_p * m₁ / (n² * qSl(k₀, c))`,
    giving **`C_D4 * (m₁ / n)² * ln n`** (`E[D4]`!) cleanly across all 3 bands! -/
theorem sum_activeOpen_collinearPairs_le
    {n M_dir RB2 R_bdy m_micro D₀ k₀ : ℕ} (hn3 : 3 ≤ n)
    (hR0 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Graz : (RB2 : ℝ) ≤ (n : ℝ) ^ ((9999 / 100000 : ℝ) * certEps0))
    (hBetaCap : ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0, ∀ b : ℤ,
      band1CumLoadStep M_dir n k₀ d.1 b ≤ 2 - 0.45 * certEpsDir)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    (hk₀N : k₀ < Nat.floor (certMass * (n : ℝ)))
    {pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref₀ (Fin.last k₀)))
    (hNotB1 : ¬ ruleGloBand1LineOpenTrack (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotSubst : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hNotGraz : ¬ ruleExtBand2CornerGrazing (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1 ⟨k₀, Nat.lt_succ_of_le hk₀N.le⟩ pref₀)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k₀ (pref₀ (Fin.last k₀)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k₀ (pref₀ (Fin.last k₀)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k₀ ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (A_win : Finset (PaperRefinedCell certScheduleBaseActual.R0))
    (hASub : A_win ⊆ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur k₀)
    {wtP : (Fin n × Fin n) → ℝ} {B_w : ℝ} (hB0 : 0 ≤ B_w)
    (hWt0 : ∀ w, 0 ≤ wtP w)
    (hWtLe : ∀ c ∈ A_win, ∀ w ∈ (pref₀ (Fin.last k₀)).openSet ∩ paperRefinedCellPts (by omega) certScheduleBaseActual.R0 M_dir c,
      wtP w ≤ B_w / (((n : ℝ) ^ 2) * concreteQSlCell (by omega : 0 < n) M_dir RB2 k₀ c))
    (x : Fin n × Fin n) (hxNotPl : x ∉ (pref₀ (Fin.last k₀)).placed) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st₀ := pref₀ (Fin.last k₀)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_line : ℝ := 64 + 10 * (p.R0 : ℝ) / (0.225 * certEpsDir)
    let U := A_win.biUnion fun c => st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c
    (∑ w₁ ∈ U, ∑ w₂ ∈ U.filter (fun w₂ => w₁ ≠ w₂ ∧ w₁ ≠ x ∧ w₂ ≠ x ∧ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x)),
        wtP w₁ * wtP w₂) ≤
      ((D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 + 16 * (64 * (K_ref : ℝ)) ^ 2 + (K_ref : ℝ) ^ 2 * C_stk1) *
        (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
  intro hn p st₀ D K_ref C_line U
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hACard : (A_win.card : ℝ) ≤ (K_ref : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun c hc => (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N (hASub hc)).1)
  have hMomRB2 : (extMomentOrder n : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) :=
    le_trans hMomBdy (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hnPos.le (Nat.cast_pos.mpr hRB2) (by exact_mod_cast hRB2LeR)) (Real.rpow_nonneg hnPos.le _))
  -- Helper: total `wtP`-mass of `U ∩ L` for any line `L`!
  have hLineWt : ∀ (S_line : Finset (Fin n × Fin n)) (M_c : ℝ), 0 ≤ M_c →
      (∀ c ∈ A_win, ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line).card : ℝ) ≤
        M_c * concreteQSlCell hn M_dir RB2 k₀ c) →
      (∑ w ∈ U ∩ S_line, wtP w) ≤ (K_ref : ℝ) * M_c * (B_w / ((n : ℝ) ^ 2)) := by
    intro S_line M_c hMc0 hPerC
    have hSub : U ∩ S_line ⊆ A_win.biUnion fun c => st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line := by
      intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwU, hwS⟩
      rcases Finset.mem_biUnion.mp hwU with ⟨c, hc, hwc⟩
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hwc, hwS⟩⟩
    calc (∑ w ∈ U ∩ S_line, wtP w)
        ≤ ∑ w ∈ A_win.biUnion (fun c => st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line), wtP w :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun w _ _ => hWt0 w
      _ ≤ ∑ c ∈ A_win, ∑ w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line, wtP w :=
          Finset.sum_biUnion_le (f := wtP) (fun w _ => hWt0 w)
      _ ≤ ∑ c ∈ A_win, (M_c * (B_w / ((n : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hQPos : 0 < concreteQSlCell hn M_dir RB2 k₀ c := Real.exp_pos _
          calc ∑ w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line, wtP w
              ≤ ∑ _w ∈ st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line,
                  (B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) :=
                Finset.sum_le_sum fun w hw => hWtLe c hc w (Finset.mem_inter.mp hw).1
            _ = ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ S_line).card : ℝ) *
                  (B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M_c * concreteQSlCell hn M_dir RB2 k₀ c) * (B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ c)) :=
                mul_le_mul_of_nonneg_right (hPerC c hc) (by positivity)
            _ = M_c * (B_w / ((n : ℝ) ^ 2)) := by field_simp [hnPos.ne', hQPos.ne'] <;> ring
      _ = (A_win.card : ℝ) * (M_c * (B_w / ((n : ℝ) ^ 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_ref : ℝ) * M_c * (B_w / ((n : ℝ) ^ 2)) := by
          have := mul_le_mul_of_nonneg_right hACard (show 0 ≤ M_c * (B_w / ((n : ℝ) ^ 2)) by positivity)
          linarith
  -- Split pairs `(w₁, w₂)` by `r = rInfVec (primVec (w₁ - x))` into Band-1, Band-2, Band-3!
  let Pairs := (U ×ˢ U).filter fun pr =>
    pr.1 ≠ pr.2 ∧ pr.1 ≠ x ∧ pr.2 ≠ x ∧ Collinear (Process.toZ pr.1) (Process.toZ pr.2) (Process.toZ x)
  have hSumEq : (∑ w₁ ∈ U, ∑ w₂ ∈ U.filter (fun w₂ => w₁ ≠ w₂ ∧ w₁ ≠ x ∧ w₂ ≠ x ∧ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x)),
      wtP w₁ * wtP w₂) = ∑ pr ∈ Pairs, wtP pr.1 * wtP pr.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_filter]
  rw [hSumEq]
  let P1 := Pairs.filter fun pr => rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ))) ≤ p.R0
  let P2 := Pairs.filter fun pr =>
    p.R0 < rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ))) ∧
    rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ))) ≤ RB2
  let P3 := Pairs.filter fun pr => RB2 < rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ)))
  have hCovP : Pairs ⊆ P1 ∪ (P2 ∪ P3) := by
    intro pr hpr
    set r := rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ)))
    by_cases h1 : r ≤ p.R0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, h1⟩)
    · apply Finset.mem_union_right
      by_cases h2 : r ≤ RB2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, by omega, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, by omega⟩)
  -- Band-1 sum:
  have hS1 : (∑ pr ∈ P1, wtP pr.1 * wtP pr.2) ≤ (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 := by
    have hSub1 : P1 ⊆ (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
        let L := latticeLinePts (band1LineOfPtDir d x).dir (band1LineOfPtDir d x).toLatticeIntercept
        (U ∩ L) ×ˢ (U ∩ L) := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hP, hr1⟩
      rcases Finset.mem_filter.mp hP with ⟨hUU, h12, h1x, h2x, hCol⟩
      obtain ⟨d, hd1⟩ := exists_band1Dir_of_rInf_le (Ne.symm h1x) hr1
      let l := band1LineOfPtDir d x
      have hxL : x ∈ latticeLinePts l.dir l.toLatticeIntercept := mem_latticeLinePts_band1LineOfPtDir d x
      have hd2 : pr.2 ∈ latticeLinePts l.dir l.toLatticeIntercept := by
        have h1 := (Finset.mem_filter.mp hxL).2; have h2 := (Finset.mem_filter.mp hd1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ pr.2, ?_⟩
        have hCol' := (collinear_symm_123 hCol).2.2.2.2
        unfold Collinear Process.toZ at hCol'; dsimp only at hCol'
        have hD : l.dir.1 * ((pr.1.2 : ℤ) - (x.2 : ℤ)) = l.dir.2 * ((pr.1.1 : ℤ) - (x.1 : ℤ)) := by linarith
        have hDiff : (pr.1.1 : ℤ) - (x.1 : ℤ) ≠ 0 ∨ (pr.1.2 : ℤ) - (x.2 : ℤ) ≠ 0 := by
          by_contra h0; push Not at h0; apply h1x
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rcases hDiff with hdx | hdy
        · have hMul : ((pr.1.1 : ℤ) - (x.1 : ℤ)) * (l.dir.1 * (pr.2.2 : ℤ) - l.dir.2 * (pr.2.1 : ℤ) - l.toLatticeIntercept) = 0 := by
            calc _ = ((pr.1.1 : ℤ) - (x.1 : ℤ)) * (l.dir.1 * ((pr.2.2 : ℤ) - (x.2 : ℤ)) - l.dir.2 * ((pr.2.1 : ℤ) - (x.1 : ℤ))) := by rw [← h1]; ring
              _ = l.dir.1 * (((pr.1.1 : ℤ) - (x.1 : ℤ)) * ((pr.2.2 : ℤ) - (x.2 : ℤ))) - (l.dir.2 * ((pr.1.1 : ℤ) - (x.1 : ℤ))) * ((pr.2.1 : ℤ) - (x.1 : ℤ)) := by ring
              _ = l.dir.1 * (((pr.1.2 : ℤ) - (x.2 : ℤ)) * ((pr.2.1 : ℤ) - (x.1 : ℤ))) - (l.dir.1 * ((pr.1.2 : ℤ) - (x.2 : ℤ))) * ((pr.2.1 : ℤ) - (x.1 : ℤ)) := by rw [← hD, hCol']
              _ = 0 := by ring
          linarith [(mul_eq_zero.mp hMul).resolve_left hdx]
        · have hMul : ((pr.1.2 : ℤ) - (x.2 : ℤ)) * (l.dir.1 * (pr.2.2 : ℤ) - l.dir.2 * (pr.2.1 : ℤ) - l.toLatticeIntercept) = 0 := by
            calc _ = ((pr.1.2 : ℤ) - (x.2 : ℤ)) * (l.dir.1 * ((pr.2.2 : ℤ) - (x.2 : ℤ)) - l.dir.2 * ((pr.2.1 : ℤ) - (x.1 : ℤ))) := by rw [← h1]; ring
              _ = (l.dir.1 * ((pr.1.2 : ℤ) - (x.2 : ℤ))) * ((pr.2.2 : ℤ) - (x.2 : ℤ)) - l.dir.2 * (((pr.1.2 : ℤ) - (x.2 : ℤ)) * ((pr.2.1 : ℤ) - (x.1 : ℤ))) := by ring
              _ = (l.dir.2 * ((pr.1.1 : ℤ) - (x.1 : ℤ))) * ((pr.2.2 : ℤ) - (x.2 : ℤ)) - l.dir.2 * (((pr.1.1 : ℤ) - (x.1 : ℤ)) * ((pr.2.2 : ℤ) - (x.2 : ℤ))) := by rw [hD, ← hCol']
              _ = 0 := by ring
          linarith [(mul_eq_zero.mp hMul).resolve_left hdy]
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hUU).1, hd1⟩,
         Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hUU).2, hd2⟩⟩⟩
    calc (∑ pr ∈ P1, wtP pr.1 * wtP pr.2)
        ≤ ∑ d : PaperBand1DirIdx p.R0, ∑ pr ∈ (U ∩ latticeLinePts (band1LineOfPtDir d x).dir (band1LineOfPtDir d x).toLatticeIntercept) ×ˢ
              (U ∩ latticeLinePts (band1LineOfPtDir d x).dir (band1LineOfPtDir d x).toLatticeIntercept), wtP pr.1 * wtP pr.2 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub1 fun pr _ _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2))
            (Finset.sum_biUnion_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2))
      _ ≤ ∑ _d : PaperBand1DirIdx p.R0, ((C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun d _ => ?_
          let l := band1LineOfPtDir d x
          let L : Finset (Fin n × Fin n) := latticeLinePts l.dir l.toLatticeIntercept
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hCLineNN : 0 ≤ C_line := by dsimp only [C_line]; unfold certEpsDir; positivity
          have hW : (∑ w ∈ U ∩ L, wtP w) ≤ (C_line * (K_ref : ℝ)) * (B_w / (n : ℝ)) := by
            have h1 := hLineWt L (C_line * (n : ℝ)) (mul_nonneg hCLineNN hnPos.le) (fun c hc => by
              by_cases hE : (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card = 0
              · rw [hE, Nat.cast_zero]; exact mul_nonneg (mul_nonneg hCLineNN hnPos.le) (Real.exp_pos _).le
              · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
                by_cases hzx : z = x
                · by_cases hE2 : (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card ≤ 1
                  · have hQ1 : (1 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c := by
                      have hcP := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N (hASub hc)
                      have hQ := hQSlLo c hcP.2.2.1 hcP.2.2.2
                      have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
                        conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
                        rw [Real.rpow_add hnPos, Real.rpow_one]
                      have hP1 : (1 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
                        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by unfold certEps0; positivity)
                      have := mul_le_mul_of_nonneg_left hQ hnPos.le; linarith
                    have hC1 : (1 : ℝ) ≤ C_line := by
                      dsimp only [C_line]
                      have hR0NN : 0 ≤ 10 * (p.R0 : ℝ) / (0.225 * certEpsDir) := by unfold certEpsDir; positivity
                      linarith
                    have hLe1 : ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card : ℝ) ≤ 1 := by exact_mod_cast hE2
                    nlinarith
                  · obtain ⟨z₁, hz₁, z₂, hz₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card)
                    have hSubP : L ⊆ primLinePts z₁ z₂ := fun u hu =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
                        collinear_of_mem_latticeLinePts l.dir_ne_zero (Finset.mem_inter.mp hz₁).2 (Finset.mem_inter.mp hz₂).2 hu⟩
                    have hA := card_activeCell_anyLine_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Graz hBetaCap hk₀N
                      hInv1 hNotB1 hNotSubst hNotGraz hHS hQSlLo hMomMicro hMomBdy c (hASub hc) h12
                    have hMinGe1 : (1 : ℝ) ≤ ((min RB2 (rInfVec (primVec ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ)))) : ℕ) : ℝ) := by
                      have hNe : ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ)) ≠ (0, 0) := fun h0 => h12
                        (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega)) (Fin.ext (by have := congrArg Prod.snd h0; omega)))
                      have hPr := isPrimitiveVec_primVec hNe
                      have hr1 : 1 ≤ rInfVec (primVec ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ))) := by
                        unfold rInfVec; by_contra h0; push Not at h0; unfold IsPrimitiveVec at hPr
                        have ha : (primVec ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ))).1.natAbs = 0 := by omega
                        have hb : (primVec ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ))).2.natAbs = 0 := by omega
                        rw [ha, hb] at hPr; simp at hPr
                      exact_mod_cast le_min hRB2 hr1
                    have hDivLe : (n : ℝ) / ((min RB2 (rInfVec (primVec ((z₂.1 : ℤ) - (z₁.1 : ℤ), (z₂.2 : ℤ) - (z₁.2 : ℤ)))) : ℕ) : ℝ) ≤ (n : ℝ) :=
                      div_le_self hnPos.le hMinGe1
                    calc ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card : ℝ)
                        ≤ ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ primLinePts z₁ z₂).card : ℝ) :=
                          Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hSubP))
                      _ ≤ C_line * ((n : ℝ) / _) * concreteQSlCell hn M_dir RB2 k₀ c := hA
                      _ ≤ C_line * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe hCLineNN) (Real.exp_pos _).le
                · have hSubP : L ⊆ primLinePts x z := fun u hu =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ u,
                      collinear_of_mem_latticeLinePts l.dir_ne_zero (mem_latticeLinePts_band1LineOfPtDir d x) (Finset.mem_inter.mp hz).2 hu⟩
                  have hA := card_activeCell_anyLine_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Graz hBetaCap hk₀N
                    hInv1 hNotB1 hNotSubst hNotGraz hHS hQSlLo hMomMicro hMomBdy c (hASub hc) (Ne.symm hzx)
                  have hMinGe1 : (1 : ℝ) ≤ ((min RB2 (rInfVec (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ)))) : ℕ) : ℝ) := by
                    have hNe : ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ)) ≠ (0, 0) := fun h0 => hzx
                      (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega)) (Fin.ext (by have := congrArg Prod.snd h0; omega)))
                    have hPr := isPrimitiveVec_primVec hNe
                    have hr1 : 1 ≤ rInfVec (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ))) := by
                      unfold rInfVec; by_contra h0; push Not at h0; unfold IsPrimitiveVec at hPr
                      have ha : (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ))).1.natAbs = 0 := by omega
                      have hb : (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ))).2.natAbs = 0 := by omega
                      rw [ha, hb] at hPr; simp at hPr
                    exact_mod_cast le_min hRB2 hr1
                  have hDivLe : (n : ℝ) / ((min RB2 (rInfVec (primVec ((z.1 : ℤ) - (x.1 : ℤ), (z.2 : ℤ) - (x.2 : ℤ)))) : ℕ) : ℝ) ≤ (n : ℝ) :=
                    div_le_self hnPos.le hMinGe1
                  calc ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ L).card : ℝ)
                      ≤ ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ primLinePts x z).card : ℝ) :=
                        Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hSubP))
                    _ ≤ C_line * ((n : ℝ) / _) * concreteQSlCell hn M_dir RB2 k₀ c := hA
                    _ ≤ C_line * (n : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe hCLineNN) (Real.exp_pos _).le)
            refine le_trans h1 (le_of_eq ?_); field_simp [hnPos.ne'] <;> ring
          have hW0 : 0 ≤ ∑ w ∈ U ∩ L, wtP w := Finset.sum_nonneg fun w _ => hWt0 w
          have hSq := mul_le_mul hW hW hW0 (mul_nonneg (mul_nonneg hCLineNN (Nat.cast_nonneg _)) (div_nonneg hB0 hnPos.le))
          linarith [show ((C_line * (K_ref : ℝ)) * (B_w / (n : ℝ))) * ((C_line * (K_ref : ℝ)) * (B_w / (n : ℝ))) =
            (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 by ring]
      _ = (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Band-2 sum (`∑_{r ∈ (R0, RB2]} (8 r) * (64 K_ref B_w / (r n))² ≤ 16 (64 K_ref)² (B_w / n)² ln n`):
  have hS2 : (∑ pr ∈ P2, wtP pr.1 * wtP pr.2) ≤ 16 * (64 * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
    have hSub2 : P2 ⊆ (Finset.Ioc p.R0 RB2).biUnion fun r =>
        (canonPrimDirsOfHeight r).biUnion fun d => (U ∩ lineThroughPt d x) ×ˢ (U ∩ lineThroughPt d x) := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hP, hrLo, hrHi⟩
      rcases Finset.mem_filter.mp hP with ⟨hUU, _, h1x, _, hCol⟩
      let Δ : ℤ × ℤ := ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ))
      let r := rInfVec (primVec Δ)
      have hΔNe : Δ ≠ (0, 0) := by
        intro h0; apply h1x
        have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
        dsimp [Δ] at hx hy
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have huPrim := isPrimitiveVec_primVec hΔNe
      have huNe : primVec Δ ≠ (0, 0) := fun h0 => by unfold IsPrimitiveVec at huPrim; simp [h0] at huPrim
      have hdMem : canonDir (primVec Δ) ∈ canonPrimDirsOfHeight r :=
        canonDir_mem_canonPrimDirsOfHeight huNe huPrim
      have hEqL := lineThroughPt_canonDir_eq_primLinePts (Ne.symm h1x)
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hrLo, hrHi⟩,
        Finset.mem_biUnion.mpr ⟨canonDir (primVec Δ), hdMem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hUU).1,
          by rw [hEqL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hUU).2,
          by rw [hEqL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.2.2.2⟩⟩
    have hHarm : (∑ r ∈ Finset.Ioc p.R0 RB2, (1 : ℝ) / (r : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hSubR : Finset.Ioc p.R0 RB2 ⊆ Finset.Icc 1 n := fun r hr =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hr).1; omega, le_trans (Finset.mem_Ioc.mp hr).2 (le_trans hRB2LeR hRLeN)⟩
      have h1 : (∑ r ∈ Finset.Ioc p.R0 RB2, (1 : ℝ) / (r : ℝ)) ≤ ∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ => by positivity
      have h2 : (∑ r ∈ Finset.Icc 1 n, (1 : ℝ) / (r : ℝ)) ≤ 1 + Real.log (n : ℝ) :=
        harmonic_sum_le_one_add_log n (by omega : 1 ≤ n)
      linarith
    calc (∑ pr ∈ P2, wtP pr.1 * wtP pr.2)
        ≤ ∑ r ∈ Finset.Ioc p.R0 RB2, ∑ d ∈ canonPrimDirsOfHeight r,
            ∑ pr ∈ (U ∩ lineThroughPt d x) ×ˢ (U ∩ lineThroughPt d x), wtP pr.1 * wtP pr.2 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub2 fun pr _ _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)) ?_
          refine le_trans (Finset.sum_biUnion_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)) (Finset.sum_le_sum fun r _ => ?_)
          exact Finset.sum_biUnion_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)
      _ ≤ ∑ r ∈ Finset.Ioc p.R0 RB2, ((8 : ℝ) * (64 * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * ((1 : ℝ) / (r : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrPos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hr).1
          have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
          have hPerD : ∀ d ∈ canonPrimDirsOfHeight r,
              (∑ pr ∈ (U ∩ lineThroughPt d x) ×ˢ (U ∩ lineThroughPt d x), wtP pr.1 * wtP pr.2) ≤
                ((64 * (K_ref : ℝ)) * (B_w / (n : ℝ)) / (r : ℝ)) ^ 2 := fun d hd => by
            rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            have hW := hLineWt (lineThroughPt d x) (64 * ((n : ℝ) / (r : ℝ))) (by positivity) fun c hc => by
              have hEq : st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c ∩ lineThroughPt d x =
                  lineThroughPt d x ∩ (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c) := Finset.inter_comm _ _
              rw [hEq]
              exact card_activeCell_band2Line_le hn3 hRB2 (le_trans hRB2LeR hRLeN) hRB2Graz hk₀N
                hNotSubst hNotGraz hQSlLo hMomRB2 c (hASub hc) x hr hd
            have hW' : (∑ w ∈ U ∩ lineThroughPt d x, wtP w) ≤ (64 * (K_ref : ℝ)) * (B_w / (n : ℝ)) / (r : ℝ) :=
              le_trans hW (le_of_eq (by field_simp [hnPos.ne', hrPosR.ne'] <;> ring))
            have hW0 : 0 ≤ ∑ w ∈ U ∩ lineThroughPt d x, wtP w := Finset.sum_nonneg fun w _ => hWt0 w
            rw [sq]; exact mul_le_mul hW' hW' hW0 (by positivity)
          calc _ ≤ ((canonPrimDirsOfHeight r).card : ℝ) * (((64 * (K_ref : ℝ)) * (B_w / (n : ℝ)) / (r : ℝ)) ^ 2) := by
                refine le_trans (Finset.sum_le_sum hPerD) ?_; rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * (r : ℝ)) * (((64 * (K_ref : ℝ)) * (B_w / (n : ℝ)) / (r : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (card_canonPrimDirsOfHeight_le hrPos).trans (by omega : 4 * r ≤ 8 * r)) (sq_nonneg _)
            _ = (8 : ℝ) * (64 * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * ((1 : ℝ) / (r : ℝ)) := by
                field_simp [hrPosR.ne'] <;> ring
      _ = (8 : ℝ) * (64 * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * ∑ r ∈ Finset.Ioc p.R0 RB2, (1 : ℝ) / (r : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (8 : ℝ) * (64 * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hHarm (by positivity)
      _ = _ := by ring
  -- Band-3 sum (`StkDepth1BoundAt.1` summed over `(c₁, c₂) ∈ A_win ×ˢ A_win`!):
  have hS3 : (∑ pr ∈ P3, wtP pr.1 * wtP pr.2) ≤ (K_ref : ℝ) ^ 2 * C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
    have hSub3 : P3 ⊆ (A_win ×ˢ A_win).biUnion fun cc =>
        ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir cc.1) ×ˢ
          (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir cc.2)).filter fun pr =>
            x ≠ pr.1 ∧ x ≠ pr.2 ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ))) := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hP, hrGt1⟩
      rcases Finset.mem_filter.mp hP with ⟨hUU, h12, h1x, h2x, hCol⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_product.mp hUU).1 with ⟨c₁, hc₁, h1c⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_product.mp hUU).2 with ⟨c₂, hc₂, h2c⟩
      exact Finset.mem_biUnion.mpr ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁, hc₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1c, h2c⟩, h1x.symm, h2x.symm, h12, (collinear_symm_123 hCol).2.2.2.2, hrGt1⟩⟩
    calc (∑ pr ∈ P3, wtP pr.1 * wtP pr.2)
        ≤ ∑ cc ∈ A_win ×ˢ A_win, ∑ pr ∈ ((st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir cc.1) ×ˢ
              (st₀.openSet ∩ paperRefinedCellPts hn p.R0 M_dir cc.2)).filter (fun pr =>
                x ≠ pr.1 ∧ x ≠ pr.2 ∧ pr.1 ≠ pr.2 ∧
                Collinear (Process.toZ x) (Process.toZ pr.1) (Process.toZ pr.2) ∧
                RB2 < rInfVec (primVec ((pr.1.1 : ℤ) - (x.1 : ℤ), (pr.1.2 : ℤ) - (x.2 : ℤ)))), wtP pr.1 * wtP pr.2 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub3 fun pr _ _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2))
            (Finset.sum_biUnion_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2))
      _ ≤ ∑ _cc ∈ A_win ×ˢ A_win, (C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun cc hcc => ?_
          rcases Finset.mem_product.mp hcc with ⟨hc₁, hc₂⟩
          have hc₁P := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N (hASub hc₁)
          have hc₂P := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk₀N (hASub hc₂)
          have hQ1Pos : 0 < concreteQSlCell hn M_dir RB2 k₀ cc.1 := Real.exp_pos _
          have hQ2Pos : 0 < concreteQSlCell hn M_dir RB2 k₀ cc.2 := Real.exp_pos _
          let reg₁ : Band3RegionRes p.R0 M_dir m_micro D₀ := (Sum.inl ⟨cc.1, hc₁P.1⟩, none)
          let reg₂ : Band3RegionRes p.R0 M_dir m_micro D₀ := (Sum.inl ⟨cc.2, hc₂P.1⟩, none)
          have hSt := hStk1.1 x hxNotPl reg₁ reg₂ hc₁P.2.2.1 hc₁P.2.2.2 hc₂P.2.2.1 hc₂P.2.2.2
          calc _ ≤ ((band3CollinearPairs RB2 x (st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₁)
                  (st₀.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₂) : ℝ)) *
                ((B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ cc.1)) *
                 (B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ cc.2))) := by
                refine le_trans (Finset.sum_le_sum fun pr hpr => mul_le_mul
                  (hWtLe cc.1 hc₁ pr.1 (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1)
                  (hWtLe cc.2 hc₂ pr.2 (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).2)
                  (hWt0 pr.2) (by positivity)) ?_
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ (C_stk1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 k₀ cc.1 *
                  concreteQSlCell hn M_dir RB2 k₀ cc.2) *
                ((B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ cc.1)) *
                 (B_w / (((n : ℝ) ^ 2) * concreteQSlCell hn M_dir RB2 k₀ cc.2))) :=
                mul_le_mul_of_nonneg_right hSt (by positivity)
            _ = C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
                field_simp [hnPos.ne', hQ1Pos.ne', hQ2Pos.ne'] <;> ring
      _ = ((A_win.card : ℝ) ^ 2) * (C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, pow_two (A_win.card : ℝ)]
      _ ≤ (K_ref : ℝ) ^ 2 * C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
          have hSq : (A_win.card : ℝ) ^ 2 ≤ (K_ref : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) A_win.card]
          have := mul_le_mul_of_nonneg_right hSq (show 0 ≤ C_stk1 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) by positivity)
          linarith
  have hSumSplit : (∑ pr ∈ Pairs, wtP pr.1 * wtP pr.2) ≤
      (∑ pr ∈ P1, wtP pr.1 * wtP pr.2) + (∑ pr ∈ P2, wtP pr.1 * wtP pr.2) + (∑ pr ∈ P3, wtP pr.1 * wtP pr.2) := by
    calc (∑ pr ∈ Pairs, wtP pr.1 * wtP pr.2)
        ≤ ∑ pr ∈ P1 ∪ (P2 ∪ P3), wtP pr.1 * wtP pr.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hCovP fun pr _ _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)
      _ ≤ (∑ pr ∈ P1, wtP pr.1 * wtP pr.2) + ∑ pr ∈ P2 ∪ P3, wtP pr.1 * wtP pr.2 :=
          Finset.sum_union_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)
      _ ≤ (∑ pr ∈ P1, wtP pr.1 * wtP pr.2) + ((∑ pr ∈ P2, wtP pr.1 * wtP pr.2) + ∑ pr ∈ P3, wtP pr.1 * wtP pr.2) :=
          add_le_add_right (Finset.sum_union_le fun pr _ => mul_nonneg (hWt0 pr.1) (hWt0 pr.2)) _
      _ = _ := by ring
  have hS1Log : (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 ≤
      (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by
    have hNN : 0 ≤ (D : ℝ) * (C_line * (K_ref : ℝ)) ^ 2 * (B_w / (n : ℝ)) ^ 2 := by
      dsimp only [C_line]; unfold certEpsDir; positivity
    nlinarith
  linarith

/-- Helper: `fourCycleBaseScale` ratio when `midPlaced 1 = true` (`w₂ = 1 / n`), covering BOTH
    `plOther = false` (`midPlaced = ![false, true]`) AND `plOther = true` (`midPlaced = ![true, true]`)! -/
lemma fourCycleBaseScale_placedRight_div_normal_le {n M_dir RB2 k : ℕ} (hn : 1 ≤ n) (hRB2 : 1 ≤ RB2)
    (plOther : Bool) (c₀ c₁ c₂ : PaperRefinedCell certScheduleBaseActual.R0)
    (hQ₀ : plOther = false →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₀)
    (hQ₁ : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c₁) :
    let hn0 : 0 < n := by omega
    let w₀ : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn0 M_dir RB2 k c₀
    let q₁ : ℝ := concreteQSlCell hn0 M_dir RB2 k c₁
    ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        fourCycleBaseScale hn0 M_dir RB2 k ![plOther, true] c₀ c₁ c₂ ≤
      7 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * q₁ * w₀ := by
  intro hn0 w₀ q₁
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hQ1Pos : 0 < q₁ := Real.exp_pos _
  have hQ1Le1 : q₁ ≤ 1 := by
    unfold q₁ concreteQSlCell concreteQSlHatGen
    exact Real.exp_le_one_iff.mpr (by
      have h0 := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn0 certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0_pos.le (le_trans zero_le_one certScheduleBaseActual.huMax_ge1) certScheduleBaseActual.eta1_pos.le k c₁
      have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      nlinarith)
  have hW0Pos : 0 < w₀ := by dsimp only [w₀]; split_ifs; positivity; exact Real.exp_pos _
  have hW0Le1 : w₀ ≤ 1 := by
    dsimp only [w₀]; split_ifs
    · exact div_le_one_of_le₀ hn1 hnPos.le
    · unfold concreteQSlCell concreteQSlHatGen
      exact Real.exp_le_one_iff.mpr (by
        have h0 := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn0 certScheduleBaseActual.R0 M_dir RB2
          certScheduleBaseActual.C0_pos.le (le_trans zero_le_one certScheduleBaseActual.huMax_ge1) certScheduleBaseActual.eta1_pos.le k c₀
        have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        nlinarith)
  set P : ℝ := (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)
  have hPGe1 : (1 : ℝ) ≤ P := Real.one_le_rpow hn1 (by unfold certEps0; positivity)
  have hPLeN : P ≤ (n : ℝ) := by
    have hExp : (96 / 100 : ℝ) * certEps0 ≤ 1 := by unfold certEps0; norm_num
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hExp
  have hNQ1 : P ≤ (n : ℝ) * q₁ := by
    have hEq : P = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
      dsimp only [P]
      conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
      rw [Real.rpow_add hnPos, Real.rpow_one]
    rw [hEq]; exact mul_le_mul_of_nonneg_left hQ₁ hnPos.le
  have hNW0 : (1 : ℝ) ≤ (n : ℝ) * w₀ := by
    dsimp only [w₀]; split_ifs with h
    · rw [mul_one_div_cancel hnPos.ne']
    · have hQ := hQ₀ (Bool.eq_false_iff.mpr h)
      have hEq : P = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        dsimp only [P]
        conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
        rw [Real.rpow_add hnPos, Real.rpow_one]
      have hM := mul_le_mul_of_nonneg_left hQ hnPos.le; linarith
  have hInvRB2 : (1 : ℝ) / (RB2 : ℝ) ≤ 1 := div_le_one_of_le₀ hRB2Ge1 (by positivity)
  have hDivRB2 : (n : ℝ) / (RB2 : ℝ) ≤ (n : ℝ) := div_le_self hnPos.le hRB2Ge1
  -- Show `P * fourCycleBaseScale ≤ 7 * n² * q₁ * w₀`!
  have hFScale : fourCycleBaseScale hn0 M_dir RB2 k ![plOther, true] c₀ c₁ c₂ =
      1 + (n : ℝ) * w₀ * q₁ + ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (w₀ + 1 / (n : ℝ)) +
        (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * (1 / (n : ℝ)) := by
    unfold fourCycleBaseScale; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ↓reduceIte]
    dsimp only [w₀, q₁]
    field_simp [hnPos.ne'] <;> ring
  have hT1 : P * 1 ≤ (n : ℝ) ^ 2 * q₁ * w₀ := by
    have := mul_le_mul hNQ1 hNW0 zero_le_one (by positivity)
    linarith [show ((n : ℝ) * q₁) * ((n : ℝ) * w₀) = (n : ℝ) ^ 2 * q₁ * w₀ by ring]
  have hT2 : P * ((n : ℝ) * w₀ * q₁) ≤ (n : ℝ) ^ 2 * q₁ * w₀ := by
    have := mul_le_mul_of_nonneg_right hPLeN (show 0 ≤ (n : ℝ) * w₀ * q₁ by positivity); linarith
  have hT3 : P * (((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * w₀) ≤ 2 * (n : ℝ) ^ 2 * q₁ * w₀ := by
    have h1 : ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * w₀ ≤ (n : ℝ) * 2 * w₀ := by
      have : q₁ + 1 ≤ 2 := by linarith
      nlinarith [mul_le_mul hDivRB2 this (by positivity) hnPos.le]
    have h2 : P * ((n : ℝ) * 2 * w₀) ≤ ((n : ℝ) * q₁) * ((n : ℝ) * 2 * w₀) :=
      mul_le_mul_of_nonneg_right hNQ1 (by positivity)
    have h3 : P * (((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * w₀) ≤ P * ((n : ℝ) * 2 * w₀) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show ((n : ℝ) * q₁) * ((n : ℝ) * 2 * w₀) = 2 * (n : ℝ) ^ 2 * q₁ * w₀ by ring]
  have hT4 : P * (((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (1 / (n : ℝ))) ≤ 2 * (n : ℝ) ^ 2 * q₁ * w₀ := by
    have h1 : ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (1 / (n : ℝ)) = (1 / (RB2 : ℝ)) * (q₁ + 1) := by
      field_simp [hnPos.ne'] <;> ring
    rw [h1]
    have h2 : (1 / (RB2 : ℝ)) * (q₁ + 1) ≤ 2 := by nlinarith
    have h3 : P * ((1 / (RB2 : ℝ)) * (q₁ + 1)) ≤ P * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hT5 : P * ((((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * (1 / (n : ℝ))) ≤ (n : ℝ) ^ 2 * q₁ * w₀ := by
    have h1 : (((n : ℝ) / (RB2 : ℝ)) ^ 2) * w₀ * (1 / (n : ℝ)) = ((n : ℝ) / ((RB2 : ℝ) ^ 2)) * w₀ := by
      field_simp [hnPos.ne', (Nat.cast_pos.mpr hRB2).ne'] <;> ring
    rw [h1]
    have h2 : (n : ℝ) / ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) := div_le_self hnPos.le (by nlinarith)
    have h3 : P * (((n : ℝ) / ((RB2 : ℝ) ^ 2)) * w₀) ≤ ((n : ℝ) * q₁) * ((n : ℝ) * w₀) :=
      mul_le_mul hNQ1 (mul_le_mul_of_nonneg_right h2 hW0Pos.le) (by positivity) (by positivity)
    linarith [show ((n : ℝ) * q₁) * ((n : ℝ) * w₀) = (n : ℝ) ^ 2 * q₁ * w₀ by ring]
  have hExpand : ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (w₀ + 1 / (n : ℝ)) =
      ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * w₀ + ((n : ℝ) / (RB2 : ℝ)) * (q₁ + 1) * (1 / (n : ℝ)) := by ring
  have hSum : P * fourCycleBaseScale hn0 M_dir RB2 k ![plOther, true] c₀ c₁ c₂ ≤ 7 * (n : ℝ) ^ 2 * q₁ * w₀ := by
    rw [hFScale, hExpand]; linarith
  have hPow : ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) =
      ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * P := by
    dsimp only [P]; rw [← Real.rpow_add hnPos]; congr 1; ring
  rw [hPow, mul_assoc]
  have := mul_le_mul_of_nonneg_left hSum (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le
  linarith

set_option maxHeartbeats 1200000 in
/-- **DYNAMIC NON-COLLINEAR 1-TRIPLE GEOMETRIC-BLOCKING PINNING (`card_triple_geomBlocked_noncol_le`)**:
    Counts `(pr.1, pr.2)` collinear with `a ≠ w₁` (`RB2 < bdyLineHeight (a, pr.1)`) where `pr.1` is
    geometrically blocked by `w₁` (`pr.1 ≠ w₁`, `∃ u ∈ st₀.placed, Collinear u w₁ pr.1`) AND
    **`¬ Collinear a w₁ pr.1`**, saving **`n^{-0.955 * certEps0}`** (crushing `bridgeFamily`'s `n^{+0.005 ε₀}`!)
    across ALL 3 bands and BOTH `plOther = false` and `plOther = true`! -/
theorem card_triple_geomBlocked_noncol_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a w₁ : Fin n × Fin n) (haw : a ≠ w₁) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        ¬ Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ pr.1) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      C_gbT * ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn p st D K_ref wPin wOther C_gbT
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hWPinPos : 0 < wPin := Real.exp_pos _
  have hWOtherPos : 0 < wOther := by dsimp only [wOther]; split_ifs; positivity; exact Real.exp_pos _
  have hQPin := hQSlLo _ hLivePin.1 hLivePin.2
  let F := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
    pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
    Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
    ¬ Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ pr.1) ∧
    RB2 < bdyLineHeight (a, pr.1) ∧
    pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
    (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
    pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther
  let F1 := F.filter fun pr => bdyLineHeight (w₁, pr.1) ≤ p.R0
  let F2 := F.filter fun pr => p.R0 < bdyLineHeight (w₁, pr.1) ∧ bdyLineHeight (w₁, pr.1) ≤ RB2
  let F3 := F.filter fun pr => RB2 < bdyLineHeight (w₁, pr.1)
  have hCov : F ⊆ F1 ∪ (F2 ∪ F3) := by
    intro pr hpr
    by_cases h1 : bdyLineHeight (w₁, pr.1) ≤ p.R0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, h1⟩)
    · apply Finset.mem_union_right
      by_cases h2 : bdyLineHeight (w₁, pr.1) ≤ RB2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, by omega, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, by omega⟩)
  -- Band-1: union over `≤ D` Band-1 lines through `w₁` via `card_triple_band1_pin_le`!
  have hB1 : (F1.card : ℝ) ≤ (64 * (D : ℝ)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    have hSub1 : F1 ⊆ (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
        let l := band1LineOfPtDir d w₁
        (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hF, hr1⟩
      rcases (Finset.mem_filter.mp hF).2 with ⟨h1a, h2a, h12, h1w, hCol, _, hGt, hInP, hOthS, hOthR⟩
      obtain ⟨d, hd1⟩ := exists_band1Dir_of_rInf_le (Ne.symm h1w) hr1
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_filter.mpr ⟨Finset.mem_univ pr,
        h1a, h2a, h12, hCol, hGt,
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1, hd1⟩, (Finset.mem_inter.mp hInP).2⟩,
        hOthS, hOthR⟩⟩
    calc (F1.card : ℝ)
        ≤ ∑ d : PaperBand1DirIdx p.R0, _ := by exact_mod_cast le_trans (Finset.card_le_card hSub1) Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx p.R0, (64 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther) :=
          Finset.sum_le_sum fun d _ =>
            card_triple_band1_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS hPreExt hQSlLo hMomMicro hMomBdy
              a (band1LineOfPtDir d w₁) true plOther regPin regOther hLivePin hLiveOther
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Band-2: `≤ 9 C0 η₁ RB2 ln n` placed points `u`, each invoking `hPreExt.2.1` (`coneClosingFamily a w₁ u`)!
  have hB2 : (F2.card : ℝ) ≤ (27 * p.C0 * p.eta1) * ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    let U2 := st.placed.filter fun u =>
      p.R0 < rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) ∧
      rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) ≤ RB2
    have hU2Card : (U2.card : ℝ) ≤ 9 * p.C0 * p.eta1 * (RB2 : ℝ) * Real.log (n : ℝ) := by
      have hHaz : (∑ u ∈ st.placed, band2SiteWeight p.R0 RB2 w₁ u) ≤ 9 * p.C0 * p.eta1 * Real.log (n : ℝ) := by
        by_contra hGt; push Not at hGt; exact hNotHaz ⟨w₁, hGt.le⟩
      have hLo : (U2.card : ℝ) / (RB2 : ℝ) ≤ ∑ u ∈ U2, band2SiteWeight p.R0 RB2 w₁ u := by
        calc (U2.card : ℝ) / (RB2 : ℝ) = ∑ _u ∈ U2, (1 / (RB2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ u ∈ U2, band2SiteWeight p.R0 RB2 w₁ u := Finset.sum_le_sum fun u hu => by
              rcases Finset.mem_filter.mp hu with ⟨_, hrLo, hrHi⟩
              unfold band2SiteWeight; dsimp only; rw [if_pos ⟨hrLo, hrHi⟩]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hrHi)
      have hSumLe : (∑ u ∈ U2, band2SiteWeight p.R0 RB2 w₁ u) ≤ 9 * p.C0 * p.eta1 * Real.log (n : ℝ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => (band2SiteWeight_bounds p.R0_pos w₁ u).1) hHaz
      have := (div_le_iff₀ (Nat.cast_pos.mpr hRB2)).mp (le_trans hLo hSumLe); linarith
    let cPin := band3RegionResCell regPin
    let cOth := band3RegionResCell regOther
    have hSub2 : F2 ⊆ U2.biUnion fun u =>
        (preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st).image
          (fun f => (f 0, f 1)) := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hF, hrLo, hrHi⟩
      rcases (Finset.mem_filter.mp hF).2 with ⟨h1a, h2a, h12, h1w, hCol, _, hGt, hInP, hOthS, hOthR⟩
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2).2 with hEq | ⟨u, huPl, hColU⟩
      · exact (h1w hEq).elim
      · have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
        have hReq : rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) = bdyLineHeight (w₁, pr.1) :=
          bdyLineHeight_eq_of_collinear_ne (Ne.symm huw) (Ne.symm h1w) (collinear_symm_123 hColU).1
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huPl, by omega, by omega⟩, ?_⟩
        let g : Fin 2 → Fin n × Fin n := ![pr.1, pr.2]
        refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢; exact (h12 hij).elim; exact (h12 hij.symm).elim
        · exact h1a
        · exact h2a
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ pr.1, (collinear_symm_123 hColU).1⟩
        · exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regPin (Finset.mem_inter.mp hInP).2
        · exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regOther hOthR
        · exact hCol
        · exact hGt
        · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · fin_cases i
            · simp at hi
            · simp only [Matrix.cons_val_one, Matrix.head_cons] at hi
              have hFlag : plOther = true := by simpa using hi
              simpa [g, hFlag] using hOthS
          · fin_cases i
            · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1
            · simp only [Matrix.cons_val_one, Matrix.head_cons] at hi
              have hFlag : plOther = false := by simpa using hi
              simpa [g, hFlag] using hOthS
    have hPerU : ∀ u ∈ U2,
        (((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st).image
          (fun f => (f 0, f 1))).card : ℝ) ≤
          3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huPl, hrLo, hrHi⟩
      have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
      by_cases hColA : Collinear (Process.toZ w₁) (Process.toZ u) (Process.toZ a)
      · -- If `Collinear w₁ u a`, then `coneClosingFamily` is EMPTY (since `f 0 ∈ primLinePts w₁ u` would give `bdyLineHeight (a, f 0) ≤ RB2`)!
        have hEmp : preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
          have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have h0OnL : g 0 ∈ primLinePts w₁ u := hG.2.2.2.1
          have hGt : RB2 < bdyLineHeight (a, g 0) := hG.2.2.2.2.2.2.2
          have hEqH : bdyLineHeight (a, g 0) = bdyLineHeight (w₁, u) := by
            have hC1 : Collinear (Process.toZ w₁) (Process.toZ u) (Process.toZ (g 0)) := (Finset.mem_filter.mp h0OnL).2
            have hC2 := collinear_trans_of_ne (fun h => huw.symm (toZ_injective h)) hColA hC1
            have h1 := bdyLineHeight_eq_of_collinear_ne (Ne.symm huw) (Ne.symm haw) hColA
            have h2 : bdyLineHeight (a, w₁) = bdyLineHeight (a, g 0) :=
              bdyLineHeight_eq_of_collinear_ne haw (Ne.symm hG.2.1) (collinear_symm_123 hC2).1
            rw [← h2, bdyLineHeight_symm, ← h1]
          rw [hEqH] at hGt
          exact (not_lt_of_ge (show bdyLineHeight (w₁, u) ≤ RB2 from hrHi)) hGt
        rw [hEmp, Finset.image_empty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hPre := hPreExt.2.1 a w₁ u (Ne.symm huw) hColA ![false, plOther] cPin cOth
          (band3RegionResCell_mem regPin) (band3RegionResCell_mem regOther)
          (fun _ => hLivePin) (fun h => hLiveOther (by simpa using h))
        have hCone := coneBaseScale_band1_div_normal_le (by omega) hRB2 w₁ u ![false, plOther] cPin cOth
          rfl hQPin (fun h => hQSlLo _ (hLiveOther (by simpa using h)).1 (hLiveOther (by simpa using h)).2)
        have hIm : (((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st).image
            (fun f => (f 0, f 1))).card : ℝ) ≤
            ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st).card : ℝ) :=
          Nat.cast_le.mpr Finset.card_image_le
        exact le_trans (le_trans hIm hPre) (by dsimp only [wPin, wOther, cPin, cOth] at hCone ⊢; exact hCone)
    calc (F2.card : ℝ)
        ≤ ∑ u ∈ U2, (((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ u cPin cOth) ![false, plOther] st).image
            (fun f => (f 0, f 1))).card : ℝ) := by exact_mod_cast le_trans (Finset.card_le_card hSub2) Finset.card_biUnion_le
      _ ≤ (U2.card : ℝ) * (3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther) := by
          refine le_trans (Finset.sum_le_sum hPerU) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * p.C0 * p.eta1 * (RB2 : ℝ) * Real.log (n : ℝ)) *
            (3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther) :=
          mul_le_mul_of_nonneg_right hU2Card (by positivity)
      _ = _ := by ring
  -- Band-3: `fourCycleBridgeFamily a w₁ cOth cPin c_u` with `![plOther, true]` summed over `c_u`!
  have hB3 : (F3.card : ℝ) ≤ (7 * (K_ref : ℝ)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther := by
    let cPin := band3RegionResCell regPin
    let cOth := band3RegionResCell regOther
    have hSub3 : F3 ⊆ (paperRefinedCellFinset p.R0 M_dir).biUnion fun c_u =>
        (preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a w₁ cOth cPin c_u)
          (fourCycleIsPl ![plOther, true]) st).image (fun f => (f 1, f 0)) := by
      intro pr hpr
      rcases Finset.mem_filter.mp hpr with ⟨hF, hrGtW⟩
      rcases (Finset.mem_filter.mp hF).2 with ⟨h1a, h2a, h12, h1w, hCol, hNotColAW, hGtA, hInP, hOthS, hOthR⟩
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2).2 with hEq | ⟨u, huPl, hColU⟩
      · exact (h1w hEq).elim
      · let c_u := paperRefinedCellOfPt hn p.R0 M_dir u
        have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
        have h1u : pr.1 ≠ u := fun h => by
          have h1O := (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1
          exact Finset.disjoint_left.mp hInv.2.1 h1O (h ▸ huPl)
        have h2u : pr.2 ≠ u := fun h => by
          apply hNotColAW
          have hCol2 : Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ u) := h ▸ hCol
          have hCol3 : Collinear (Process.toZ pr.1) (Process.toZ u) (Process.toZ w₁) := (collinear_symm_123 hColU).2.2.2.2
          exact (collinear_symm_123 (collinear_trans_of_ne (fun h' => h1u (toZ_injective h'))
            (collinear_symm_123 hCol2).2.2.2.1 hCol3)).2.2.2.1
        let g : Fin 3 → Fin n × Fin n := ![pr.2, pr.1, u]
        refine Finset.mem_biUnion.mpr ⟨c_u, paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u,
          Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl⟩⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
          · exact (h12 hij.symm).elim
          · exact (h2u hij).elim
          · exact (h12 hij).elim
          · exact (h1u hij).elim
          · exact (h2u hij.symm).elim
          · exact (h1u hij.symm).elim
        · exact h2a
        · exact h1a
        · exact h1w
        · exact huw
        · exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regOther hOthR
        · exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regPin (Finset.mem_inter.mp hInP).2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        · exact hNotColAW
        · exact (collinear_symm_123 hCol).2.1
        · exact (collinear_symm_123 hColU).1
        · exact hGtA
        · exact hrGtW
        · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · fin_cases i
            · simp only [fourCycleIsPl, Matrix.cons_val_zero] at hi
              simpa [g, hi] using hOthS
            · simp [fourCycleIsPl] at hi
            · exact huPl
          · fin_cases i
            · simp only [fourCycleIsPl, Matrix.cons_val_zero] at hi
              simpa [g, hi] using hOthS
            · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1
            · simp [fourCycleIsPl] at hi
    calc (F3.card : ℝ)
        ≤ ∑ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
            ((preExtRealized (fourCycleBridgeFamily hn p.R0 M_dir RB2 a w₁ cOth cPin c_u)
              (fourCycleIsPl ![plOther, true]) st).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub3)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      _ ≤ ∑ _c_u ∈ paperRefinedCellFinset p.R0 M_dir,
            (7 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther) := by
          refine Finset.sum_le_sum fun c_u hcu => ?_
          have hPre := hPreExt.2.2 a w₁ haw ![plOther, true] cOth cPin c_u
            (band3RegionResCell_mem regOther) (band3RegionResCell_mem regPin) hcu
            (fun h => hLiveOther (by simpa using h)) hLivePin (fun h => by simp at h)
          have h4 := fourCycleBaseScale_placedRight_div_normal_le (by omega) hRB2 plOther cOth cPin c_u
            (fun h => hQSlLo _ (hLiveOther h).1 (hLiveOther h).2) hQPin
          exact le_trans hPre (by dsimp only [wPin, wOther, cPin, cOth] at h4 ⊢; exact h4)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hUnion : (F.card : ℝ) ≤ (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) := by
    have hNat : F.card ≤ F1.card + F2.card + F3.card := by
      have h1 := le_trans (Finset.card_le_card hCov) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    exact_mod_cast hNat
  have hSclNN : 0 ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    positivity
  have hB1' : (F1.card : ℝ) ≤ (64 * (D : ℝ)) * ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) *
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2Ge1 (show 0 ≤ 64 * (D : ℝ) by positivity)) hSclNN
    linarith
  have hB3' : (F3.card : ℝ) ≤ (7 * (K_ref : ℝ)) * ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) *
      ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    have hLog1 : ((n : ℝ) ^ 2) * wPin * wOther ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
      have : 0 ≤ ((n : ℝ) ^ 2) * wPin * wOther := by positivity
      nlinarith
    have h1 : (F3.card : ℝ) ≤ (7 * (K_ref : ℝ)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
        ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
      have := mul_le_mul_of_nonneg_left hLog1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Nat.cast_nonneg K_ref)) (Real.rpow_nonneg hnPos.le (-(955 / 1000 : ℝ) * certEps0)))
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2Ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Nat.cast_nonneg K_ref))) hSclNN
    linarith
  dsimp only [C_gbT]; linarith

set_option maxHeartbeats 800000 in
/-- **BOUNDARY-ENDPOINT GEOMETRIC-BLOCKING PINNING (`card_bdy_geomBlocked_pin_le`)**:
    For a valid boundary line `L` (`IsValidBdyLine RB2 R_bdy L`, `R_bdy ≤ n^{0.20 ε₀}`) and off-line
    `w₁ ∉ st₀.placed` (`¬ Collinear L.1 L.2 w₁`), counts open sites on `bdyLinePts L` blocked by `w₁`,
    saving **`n^{-0.755 * certEps0}`** (times `RB2`, still `≪ 1 / RB2`!)! -/
theorem card_bdy_geomBlocked_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hm : 0 < m_micro) (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (L : Band3BdyLineIdx n) (hVal : IsValidBdyLine RB2 R_bdy L)
    (w₁ : Fin n × Fin n) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (hNotColL : ¬ Collinear (Process.toZ L.1) (Process.toZ L.2) (Process.toZ w₁))
    (reg₀ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLive₀ : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₀) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₀)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    (((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).filter fun x =>
        x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁).card : ℝ) ≤
      C_bdy * ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
        ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
  intro hn p st D K_ref C_bdy
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hHLe : (bdyLineHeight L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := by
    have h1 : (bdyLineHeight L : ℝ) ≤ (R_bdy : ℝ) := by exact_mod_cast hVal.2.2
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := Real.one_le_rpow hn1 (by unfold certEps0; positivity)
    linarith
  have hHPos : (0 : ℝ) < (bdyLineHeight L : ℝ) + 1 := by positivity
  have hQ0Pos : 0 < concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := Real.exp_pos _
  have hBaseLo : (1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0)) ≤
      ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
    have hQ := hQSlLo _ hLive₀.1 hLive₀.2
    have hNum : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
      have hEq : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) = (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
        conv_lhs => rw [show (96 / 100 : ℝ) * certEps0 = 1 + -(1 - (96 / 100 : ℝ) * certEps0) by ring]
        rw [Real.rpow_add hnPos, Real.rpow_one]
      rw [hEq]; exact mul_le_mul_of_nonneg_left hQ hnPos.le
    rw [show ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) =
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) / ((bdyLineHeight L : ℝ) + 1) by ring,
      le_div_iff₀ hHPos]
    calc (1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0)) * ((bdyLineHeight L : ℝ) + 1)
        ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0)) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) :=
          mul_le_mul_of_nonneg_left hHLe (by positivity)
      _ = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
          rw [show (1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0)) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) =
            (n : ℝ) ^ ((76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) by ring, ← Real.rpow_add hnPos]
          congr 1; ring
      _ ≤ _ := hNum
  have h1ToScale : (1 : ℝ) ≤ 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) := by
    have hMul := mul_le_mul_of_nonneg_left hBaseLo (show 0 ≤ 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) by positivity)
    have hId : 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * ((1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0))) = 1 := by
      rw [show 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * ((1 / 2 : ℝ) * ((n : ℝ) ^ ((76 / 100 : ℝ) * certEps0))) =
        (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((76 / 100 : ℝ) * certEps0) by ring, ← Real.rpow_add hnPos]
      simp
    linarith
  have hP005ToScale : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) ≤ 2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) := by
    have hMul := mul_le_mul_of_nonneg_left h1ToScale (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le
    have hId : (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) =
        (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
    rw [mul_one, show (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * (2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀))) =
      2 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0))) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) by ring, hId] at hMul
    exact hMul
  let S := (st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).filter fun x =>
    x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁
  let S1 := S.filter fun x => bdyLineHeight (w₁, x) ≤ p.R0
  let S2 := S.filter fun x => p.R0 < bdyLineHeight (w₁, x) ∧ bdyLineHeight (w₁, x) ≤ RB2
  let S3 := S.filter fun x => RB2 < bdyLineHeight (w₁, x)
  have hCov : S ⊆ S1 ∪ (S2 ∪ S3) := by
    intro x hx; by_cases h1 : bdyLineHeight (w₁, x) ≤ p.R0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
    · apply Finset.mem_union_right; by_cases h2 : bdyLineHeight (w₁, x) ≤ RB2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by omega, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  -- Band-1 (`≤ D`): each Band-1 line meets `bdyLinePts L` in `≤ 1` point (`card_bdyLinePts_inter_band1Line_le_one`)!
  have hB1 : (S1.card : ℝ) ≤ (D : ℝ) := by
    have hSub : S1 ⊆ (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
        let l := band1LineOfPtDir d w₁
        bdyLinePts L ∩ latticeLinePts l.dir l.toLatticeIntercept := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hS, hr1⟩
      rcases Finset.mem_filter.mp hS with ⟨hIn, hxw, _⟩
      obtain ⟨d, hd⟩ := exists_band1Dir_of_rInf_le (Ne.symm hxw) hr1
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).2, hd⟩⟩
    have hNat : S1.card ≤ D := by
      calc
        S1.card ≤ (∑ d : PaperBand1DirIdx p.R0, (bdyLinePts L ∩ latticeLinePts (band1LineOfPtDir d w₁).dir (band1LineOfPtDir d w₁).toLatticeIntercept).card) :=
          le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
        _ ≤ (∑ _d : PaperBand1DirIdx p.R0, 1) := Finset.sum_le_sum fun d _ =>
          card_bdyLinePts_inter_band1Line_le_one hR0 hVal (band1LineOfPtDir d w₁)
        _ = D := by simp [D]
    exact_mod_cast hNat
  -- Band-2 (`≤ 9 C0 η₁ RB2 ln n`): each Band-2 line `primLinePts w₁ u` meets `bdyLinePts L` in `≤ 1` point!
  have hB2 : (S2.card : ℝ) ≤ 9 * p.C0 * p.eta1 * (RB2 : ℝ) * Real.log (n : ℝ) := by
    let U2 := st.placed.filter fun u =>
      p.R0 < rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) ∧
      rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) ≤ RB2
    have hU2Card : (U2.card : ℝ) ≤ 9 * p.C0 * p.eta1 * (RB2 : ℝ) * Real.log (n : ℝ) := by
      have hHaz : (∑ u ∈ st.placed, band2SiteWeight p.R0 RB2 w₁ u) ≤ 9 * p.C0 * p.eta1 * Real.log (n : ℝ) := by
        by_contra hGt; push Not at hGt; exact hNotHaz ⟨w₁, hGt.le⟩
      have hLo : (U2.card : ℝ) / (RB2 : ℝ) ≤ ∑ u ∈ U2, band2SiteWeight p.R0 RB2 w₁ u := by
        calc _ = ∑ _u ∈ U2, (1 / (RB2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun u hu => by
              rcases Finset.mem_filter.mp hu with ⟨_, hrLo, hrHi⟩
              unfold band2SiteWeight; dsimp only; rw [if_pos ⟨hrLo, hrHi⟩]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hrHi)
      have := (div_le_iff₀ (Nat.cast_pos.mpr hRB2)).mp (le_trans hLo (le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => (band2SiteWeight_bounds p.R0_pos w₁ u).1) hHaz))
      linarith
    have hSub2 : S2 ⊆ U2.biUnion fun u => bdyLinePts L ∩ primLinePts w₁ u := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hS, hrLo, hrHi⟩
      rcases Finset.mem_filter.mp hS with ⟨hIn, hxw, hxG⟩
      rcases (Finset.mem_filter.mp hxG).2 with hEq | ⟨u, huPl, hCol⟩
      · exact (hxw hEq).elim
      · have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
        have hReq : rInfVec (primVec ((u.1 : ℤ) - (w₁.1 : ℤ), (u.2 : ℤ) - (w₁.2 : ℤ))) = bdyLineHeight (w₁, x) :=
          bdyLineHeight_eq_of_collinear_ne (Ne.symm huw) (Ne.symm hxw) (collinear_symm_123 hCol).1
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huPl, by omega, by omega⟩,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (collinear_symm_123 hCol).1⟩⟩⟩
    have hInter1 : ∀ u ∈ U2, (bdyLinePts L ∩ primLinePts w₁ u).card ≤ 1 := by
      intro u hu; refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
      by_contra h12
      rcases Finset.mem_filter.mp hu with ⟨huPl, _, hrHi⟩
      have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
      have hOnL1 : x₁ ∈ primLinePts L.1 L.2 := (Finset.mem_inter.mp hx₁).1
      have hOnL2 : x₂ ∈ primLinePts L.1 L.2 := (Finset.mem_inter.mp hx₂).1
      have hOnU1 : x₁ ∈ primLinePts w₁ u := (Finset.mem_inter.mp hx₁).2
      have hOnU2 : x₂ ∈ primLinePts w₁ u := (Finset.mem_inter.mp hx₂).2
      have hH1 : bdyLineHeight (x₁, x₂) = bdyLineHeight L :=
        bdyLineHeight_eq_of_two_on_primLinePts hVal.1 h12 hOnL1 hOnL2
      have hH2 := bdyLineHeight_eq_of_two_on_primLinePts huw.symm h12 hOnU1 hOnU2
      have hGt : RB2 < bdyLineHeight L := hVal.2.1
      rw [← hH1, hH2] at hGt
      exact (not_lt_of_ge (show bdyLineHeight (w₁, u) ≤ RB2 from hrHi)) hGt
    have hNat : S2.card ≤ U2.card := by
      calc S2.card ≤ ∑ u ∈ U2, (bdyLinePts L ∩ primLinePts w₁ u).card := le_trans (Finset.card_le_card hSub2) Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U2, 1 := Finset.sum_le_sum hInter1
        _ = U2.card := by simp
    exact le_trans (by exact_mod_cast hNat) hU2Card
  -- Band-3: `hPreExt.2.1` (`coneClosingFamily w₁ L.1 L.2 c₀ c_u` with `![false, true]`, `coneBaseScale ≤ 3`)!
  have hB3 : (S3.card : ℝ) ≤ (3 * (K_ref : ℝ)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) := by
    let c₀ := band3RegionResCell reg₀
    have hSub3 : S3 ⊆ (paperRefinedCellFinset p.R0 M_dir).biUnion fun c_u =>
        (preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 w₁ L.1 L.2 c₀ c_u) ![false, true] st).image (fun f => f 0) := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hS, hrGt⟩
      rcases Finset.mem_filter.mp hS with ⟨hIn, hxw, hxG⟩
      rcases (Finset.mem_filter.mp hxG).2 with hEq | ⟨u, huPl, hCol⟩
      · exact (hxw hEq).elim
      · let c_u := paperRefinedCellOfPt hn p.R0 M_dir u
        have huw : u ≠ w₁ := fun h => hw1NotPl (h ▸ huPl)
        have hxu : x ≠ u := fun h => by
          have hO := (Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).1
          exact Finset.disjoint_left.mp hDisj hO (h ▸ huPl)
        let g : Fin 2 → Fin n × Fin n := ![x, u]
        refine Finset.mem_biUnion.mpr ⟨c_u, paperRefinedCellOfPt_mem_finset hn p.R0 M_dir u,
          Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g,
            ?_, hxw, huw, (Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).2,
            band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ reg₀ (Finset.mem_inter.mp hIn).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩,
            (collinear_symm_123 hCol).2.2.2.1, hrGt⟩, ?_⟩, rfl⟩⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
          · exact (hxu hij).elim
          · exact (hxu hij.symm).elim
        · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · fin_cases i
            · simp at hi
            · exact huPl
          · fin_cases i
            · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hIn).1).1
            · simp at hi
    calc (S3.card : ℝ)
        ≤ ∑ c_u ∈ paperRefinedCellFinset p.R0 M_dir,
            ((preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 w₁ L.1 L.2 c₀ c_u) ![false, true] st).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSub3)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      _ ≤ ∑ _c_u ∈ paperRefinedCellFinset p.R0 M_dir, (3 * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) := by
          refine Finset.sum_le_sum fun c_u hcu => ?_
          have hPre := hPreExt.2.1 w₁ L.1 L.2 hVal.1 hNotColL ![false, true] c₀ c_u
            (band3RegionResCell_mem reg₀) hcu (fun _ => hLive₀) (fun h => by simp at h)
          have hC3 : coneBaseScale hn M_dir RB2 k L.1 L.2 ![false, true] c₀ c_u ≤ 3 := by
            unfold coneBaseScale; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Bool.false_eq_true, ↓reduceIte]
            have hQ0Le1 : concreteQSlCell hn M_dir RB2 k c₀ ≤ 1 := by
              unfold concreteQSlCell concreteQSlHatGen
              exact Real.exp_le_one_iff.mpr (by
                have h0 := concreteAlphaTotGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn p.R0 M_dir RB2
                  p.C0_pos.le (le_trans (by norm_num) p.huMax_ge1) p.eta1_pos.le k c₀
                have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1; nlinarith)
            have hMin1 : (1 : ℝ) ≤ ((min RB2 (max 1 (rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))))) : ℕ) : ℝ) := by
              exact_mod_cast le_min hRB2 (le_max_left 1 _)
            have h1 : ((n : ℝ) / ((min RB2 (max 1 (rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))))) : ℕ) : ℝ)) *
                concreteQSlCell hn M_dir RB2 k c₀ * (1 / (n : ℝ)) ≤ 1 := by
              have hEq : ((n : ℝ) / ((min RB2 (max 1 (rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))))) : ℕ) : ℝ)) *
                  concreteQSlCell hn M_dir RB2 k c₀ * (1 / (n : ℝ)) =
                  concreteQSlCell hn M_dir RB2 k c₀ / (((min RB2 (max 1 (rInfVec (primVec ((L.2.1 : ℤ) - (L.1.1 : ℤ), (L.2.2 : ℤ) - (L.1.2 : ℤ))))) : ℕ) : ℝ)) := by
                field_simp [hnPos.ne'] <;> ring
              rw [hEq]; exact div_le_one_of_le₀ (le_trans hQ0Le1 hMin1) (by positivity)
            have h2 : ((n : ℝ) / (RB2 : ℝ)) * (1 / (n : ℝ)) ≤ 1 := by
              rw [show ((n : ℝ) / (RB2 : ℝ)) * (1 / (n : ℝ)) = 1 / (RB2 : ℝ) by field_simp [hnPos.ne'] <;> ring]
              exact div_le_one_of_le₀ hRB2Ge1 (by positivity)
            linarith
          exact le_trans hPre (by linarith [mul_le_mul_of_nonneg_left hC3 (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hUnion : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hNat : S.card ≤ S1.card + S2.card + S3.card := by
      have h1 := le_trans (Finset.card_le_card hCov) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    exact_mod_cast hNat
  have hP005Ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0) :=
    Real.one_le_rpow hn1 (by unfold certEps0; positivity)
  have hScaleNN : 0 ≤ ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) := by
    positivity
  have hPowCmp : (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) ≤ (n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; linarith)
  have h1S : (1 : ℝ) ≤ 2 * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) *
      (((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowCmp (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) by positivity)
    linarith
  have hRL1 : (1 : ℝ) ≤ (RB2 : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hC1 : (S1.card : ℝ) ≤ 2 * (D : ℝ) * ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
      ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
    have hA := mul_le_mul_of_nonneg_left h1S (Nat.cast_nonneg D)
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRL1 (show 0 ≤ 2 * (D : ℝ) by positivity)) hScaleNN
    linarith
  have hC2 : (S2.card : ℝ) ≤ (18 * p.C0 * p.eta1) * ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
      ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
    have hA := mul_le_mul_of_nonneg_left h1S (show 0 ≤ 9 * p.C0 * p.eta1 * (RB2 : ℝ) * Real.log (n : ℝ) by
      have := p.C0_pos; have := p.eta1_pos; positivity)
    linarith
  have hC3 : (S3.card : ℝ) ≤ (6 * (K_ref : ℝ)) * ((RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0))) *
      ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
    have hA := mul_le_mul_of_nonneg_left hP005ToScale (show 0 ≤ 3 * (K_ref : ℝ) by positivity)
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRL1 (show 0 ≤ 6 * (K_ref : ℝ) by positivity)) hScaleNN
    linarith
  dsimp only [C_bdy]; linarith

/-- Helper: collinear 1-triple bound when `pr.1, pr.2` both lie on a fixed high-slope line `primLinePts a b`
    (`RB2 < bdyLineHeight (a, b)`), saving **`1 / RB2`** (or `1 / (RB2² * ln n)` when `plOther = false`)! -/
lemma card_triple_fixedHighLine_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {a b : Fin n × Fin n} (hab : a ≠ b) (hHigh : RB2 < bdyLineHeight (a, b))
    (plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ∈ st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn p wPin wOther
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hOpenReg (reg : Band3RegionRes p.R0 M_dir m_micro D₀)
      (hLive : paperRefinedCellIsLive p.R0 (band3RegionResCell reg))
      (hExit : k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg)) :
      ((st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg).card : ℝ) ≤
        64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg) := by
    have hOpen := (open_primLinePts_inter_region_le hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
      hab hHigh reg hLive hExit).1
    by_cases hMicro : reg.1.isRight = true
    · rw [if_pos hMicro] at hOpen
      refine hOpen.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.exp_pos _).le)
      apply div_le_div_of_nonneg_left hnPos.le hRB2Pos
      have hm1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast (show 1 ≤ m_micro from hm)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hRB2Pos.le
    · simpa only [if_neg hMicro] using hOpen
  have hPinLe := hOpenReg regPin hLivePin.1 hLivePin.2
  have hPinNN : 0 ≤ wPin := (Real.exp_pos _).le
  have hPinBoundNN : 0 ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wPin :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hnPos.le hRB2Pos.le)) hPinNN
  set A1 := st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin
  set A2 := (if plOther then st.placed else st.openSet) ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther
  have hSubProd : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ∈ A1 ∧ (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆ A1 ×ˢ A2 := by
    intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2S, h2R⟩
    have h2S' : pr.2 ∈ (if plOther then st.placed else st.openSet) := by
      cases plOther <;> exact h2S
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h2S', (Finset.mem_inter.mp h2R).1⟩, (Finset.mem_inter.mp h2R).2⟩⟩
  have hProdCard : (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ∈ A1 ∧ (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ) ≤
      (A1.card : ℝ) * (A2.card : ℝ) := by
    have hNat := le_trans (Finset.card_le_card hSubProd) (by rw [Finset.card_product])
    exact_mod_cast hNat
  cases plOther
  · -- `plOther = false`: `|A2| ≤ 64 * (n / RB2) * wOther`!
    have hL2 := hLiveOther rfl
    have hOtherNN : 0 ≤ wOther := (Real.exp_pos _).le
    have hA2Le : (A2.card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * wOther := by
      simpa only [A2, wOther, Bool.false_eq_true, if_false] using hOpenReg regOther hL2.1 hL2.2
    have hInvRB2 : 1 / ((RB2 : ℝ) ^ 2) ≤ 1 / (RB2 : ℝ) :=
      one_div_le_one_div_of_le hRB2Pos (by nlinarith)
    calc _ ≤ (64 * ((n : ℝ) / (RB2 : ℝ)) * wPin) * (64 * ((n : ℝ) / (RB2 : ℝ)) * wOther) :=
          le_trans hProdCard (mul_le_mul hPinLe hA2Le (Nat.cast_nonneg _) hPinBoundNN)
      _ = 4096 * (1 / ((RB2 : ℝ) ^ 2)) * ((n : ℝ) ^ 2) * wPin * wOther := by ring
      _ ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
          have h1 : 4096 * (1 / ((RB2 : ℝ) ^ 2)) * ((n : ℝ) ^ 2) * wPin * wOther ≤
              4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * wPin * wOther := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvRB2 (by norm_num : (0 : ℝ) ≤ 4096))
              (mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hPinNN) hOtherNN)
            linarith
          have hNN : 0 ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * wPin * wOther :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr hRB2Pos.le))
              (sq_nonneg _)) hPinNN) hOtherNN
          nlinarith
  · -- `plOther = true`: by general position (`hInv.genPos`), `|A2| ≤ |st.placed ∩ primLinePts a b| ≤ 2`!
    have hA2Le : (A2.card : ℝ) ≤ 2 := by
      have hSubPl : A2 ⊆ st.placed ∩ primLinePts a b := Finset.inter_subset_left
      have hLe2 : (st.placed ∩ primLinePts a b).card ≤ 2 := by
        by_contra hGt; push Not at hGt
        obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hGt
        have hc1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).2).2
        have hc2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).2).2
        have hc3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₃).2).2
        have hCol123 : Collinear (Process.toZ x₁) (Process.toZ x₂) (Process.toZ x₃) := by
          by_cases h1a : x₁ = a
          · rw [h1a]; exact collinear_trans_of_ne (fun h => hab (toZ_injective h)) hc2 hc3
          · have hA12 := collinear_trans_of_ne (fun h => hab (toZ_injective h)) hc1 hc2
            have hA13 := collinear_trans_of_ne (fun h => hab (toZ_injective h)) hc1 hc3
            exact collinear_trans_of_ne (fun h => h1a (toZ_injective h))
              (collinear_symm_123 hA12).1 (collinear_symm_123 hA13).1
        exact hInv.1 x₁ (Finset.mem_inter.mp hx₁).1 x₂ (Finset.mem_inter.mp hx₂).1
          x₃ (Finset.mem_inter.mp hx₃).1 h12 h23 h13 hCol123
      exact_mod_cast le_trans (Finset.card_le_card hSubPl) hLe2
    have hEqW : wOther = 1 / (n : ℝ) := by simp [wOther]
    rw [hEqW]
    calc _ ≤ (64 * ((n : ℝ) / (RB2 : ℝ)) * wPin) * 2 :=
          le_trans hProdCard (mul_le_mul hPinLe hA2Le (Nat.cast_nonneg _) hPinBoundNN)
      _ = 128 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * wPin * (1 / (n : ℝ)) := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
      _ ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * (1 / (n : ℝ)) := by
          have hNN : 0 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * wPin * (1 / (n : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hRB2Pos.le) (sq_nonneg _)) hPinNN)
              (one_div_nonneg.mpr hnPos.le)
          nlinarith

set_option maxHeartbeats 800000 in
/-- **FULL 1-TRIPLE GEOMETRIC-BLOCKING PINNING (`card_triple_geomBlocked_pin_le`)**:
    Combines `card_triple_geomBlocked_noncol_le` (saving `RB2 * n^{-0.955 ε₀} ≤ 1 / RB2`) with
    `card_triple_fixedHighLine_le` (saving `1 / RB2` on collinear `Collinear a w₁ pr.1`)! -/
theorem card_triple_geomBlocked_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a w₁ : Fin n × Fin n) (haw : a ≠ w₁) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      C_gbAll * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn p st D K_ref wPin wOther C_gbAll
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hWPinPos : 0 < wPin := Real.exp_pos _
  have hWOtherPos : 0 < wOther := by dsimp only [wOther]; split_ifs; positivity; exact Real.exp_pos _
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hSaveRB2 : (RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) := by
          have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
          have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le
          linarith
      _ = (n : ℝ) ^ (-(575 / 1000 : ℝ) * certEps0) := by
          rw [show (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) =
            ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) by ring,
            ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      _ = 1 := Real.rpow_zero _
  let F := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
    pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
    Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
    RB2 < bdyLineHeight (a, pr.1) ∧
    pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
    (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
    pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther
  let F_nc := F.filter fun pr => ¬ Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ pr.1)
  let F_c := F.filter fun pr => Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ pr.1)
  have hSplit : (F.card : ℝ) = (F_c.card : ℝ) + (F_nc.card : ℝ) := by
    have hNat : F_c.card + F_nc.card = F.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext pr; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    exact_mod_cast hNat.symm
  have hNC := card_triple_geomBlocked_noncol_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hkN hInv hHS hPreExt hNotHaz
    hQSlLo hMomMicro hMomBdy a w₁ haw hw1NotPl plOther regPin regOther hLivePin hLiveOther
  have hNC_le : (F_nc.card : ℝ) ≤ (64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)) *
      (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    have hSub : F_nc ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        ¬ Collinear (Process.toZ a) (Process.toZ w₁) (Process.toZ pr.1) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
      intro pr hpr; rcases Finset.mem_filter.mp hpr with ⟨hF, hN⟩
      rcases (Finset.mem_filter.mp hF).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ pr, h1, h2, h3, h4, h5, hN, h6, h7, h8, h9⟩
    have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hNC
    have hC0 : 0 ≤ 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
        (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg K_ref))
    have hS0 : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveRB2 hC0) hS0
    linarith
  have hC_le : (F_c.card : ℝ) ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
    by_cases hH : RB2 < bdyLineHeight (a, w₁)
    · have hSub : F_c ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ∈ st.openSet ∩ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ primLinePts a w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
        intro pr hpr; rcases Finset.mem_filter.mp hpr with ⟨hF, hColAW⟩
        rcases (Finset.mem_filter.mp hF).2 with ⟨h1a, _, _, _, hCol12, _, hInP, hOthS, hOthR⟩
        have h1On : pr.1 ∈ primLinePts a w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColAW⟩
        have h2On : pr.2 ∈ primLinePts a w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          collinear_trans_of_ne (fun h => h1a.symm (toZ_injective h))
            (collinear_symm_123 hColAW).2.1 hCol12⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1, h1On⟩, (Finset.mem_inter.mp hInP).2⟩,
          hOthS, Finset.mem_inter.mpr ⟨h2On, hOthR⟩⟩
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
        (card_triple_fixedHighLine_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS hQSlLo hMomMicro hMomBdy
          haw hH plOther regPin regOther hLivePin hLiveOther)
    · have hEmp : F_c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
        rcases Finset.mem_filter.mp hpr with ⟨hF, hColAW⟩
        rcases (Finset.mem_filter.mp hF).2 with ⟨h1a, _, _, _, _, hGt, _, _, _⟩
        have hEq := bdyLineHeight_eq_of_collinear_ne haw (Ne.symm h1a) hColAW
        omega
      rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
  dsimp only [C_gbAll]; linarith

/-- **NON-COLLINEAR ANY-LINE 1-TRIPLE PINNING (`card_triple_anyLine_noncol_le`, for `D4`)**:
    For ANY two distinct points `w₁ ≠ w₂` and anchor `a` with `¬ Collinear w₁ w₂ a`, saves
    **`n^{-0.955 * certEps0}`** directly via `hPreExt.2.1` (`coneClosingFamily a w₁ w₂`)! -/
theorem card_triple_anyLine_noncol_le {n M_dir RB2 m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (a w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂)
    (hNotCol : ¬ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ a))
    (plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn p wPin wOther
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  let cPin := band3RegionResCell regPin
  let cOth := band3RegionResCell regOther
  have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
      Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
      RB2 < bdyLineHeight (a, pr.1) ∧
      pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
      (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
      (preExtRealized (coneClosingFamily hn p.R0 M_dir RB2 a w₁ w₂ cPin cOth) ![false, plOther] st).image
        (fun f => (f 0, f 1)) := by
    intro pr hpr
    rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, h2a, h12, hCol, hGt, hInP, hOthS, hOthR⟩
    let g : Fin 2 → Fin n × Fin n := ![pr.1, pr.2]
    refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      ?_, h1a, h2a, (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2,
      band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regPin (Finset.mem_inter.mp hInP).2,
      band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ regOther hOthR, hCol, hGt⟩, ?_⟩, rfl⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact (h12 hij).elim
      · exact (h12 hij.symm).elim
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · fin_cases i
        · simp at hi
        · simp only [Matrix.cons_val_one, Matrix.head_cons] at hi
          have hFlag : plOther = true := by simpa using hi
          simpa [g, hFlag] using hOthS
      · fin_cases i
        · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).1
        · simp only [Matrix.cons_val_one, Matrix.head_cons] at hi
          have hFlag : plOther = false := by simpa using hi
          simpa [g, hFlag] using hOthS
  have hPre := hPreExt.2.1 a w₁ w₂ hw12 hNotCol ![false, plOther] cPin cOth
    (band3RegionResCell_mem regPin) (band3RegionResCell_mem regOther)
    (fun _ => hLivePin) (fun h => hLiveOther (by simpa using h))
  have hCone := coneBaseScale_band1_div_normal_le (by omega) hRB2 w₁ w₂ ![false, plOther] cPin cOth
    rfl (hQSlLo _ hLivePin.1 hLivePin.2) (fun h => hQSlLo _ (hLiveOther (by simpa using h)).1 (hLiveOther (by simpa using h)).2)
  have h1 : (((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter _).card : ℝ) ≤
      3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther :=
    le_trans (Nat.cast_le.mpr (le_trans (Finset.card_le_card hSub) Finset.card_image_le))
      (le_trans hPre (by dsimp only [wPin, wOther, cPin, cOth] at hCone ⊢; exact hCone))
  have hWPin0 : 0 ≤ wPin := (Real.exp_pos _).le
  have hWOther0 : 0 ≤ wOther := by dsimp only [wOther]; split_ifs; positivity; exact (Real.exp_pos _).le
  have hNN : 0 ≤ 3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2) * wPin * wOther := by
    positivity
  nlinarith

set_option maxHeartbeats 800000 in
/-- **FULL ANY-LINE 1-TRIPLE PINNING (`card_triple_anyLine_pin_le`, for `D4`)**:
    For ANY `w₁ ≠ w₂` and ANY `a` (collinear OR non-collinear!), saves **`1 / RB2`**! -/
theorem card_triple_anyLine_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (a w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂)
    (plOther : Bool)
    (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (hLivePin : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin))
    (hLiveOther : plOther = false →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
    let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
    ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.1) ∧
        pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
      4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by
  intro hn p wPin wOther
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hWPinPos : 0 < wPin := Real.exp_pos _
  have hWOtherPos : 0 < wOther := by dsimp only [wOther]; split_ifs; positivity; exact Real.exp_pos _
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  by_cases hCol : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ a)
  · by_cases hHigh : RB2 < bdyLineHeight (w₁, w₂)
    · have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
        intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, _, _, hCol12, _, hInP, hOthS, hOthR⟩
        have h1On : pr.1 ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2
        have haOn : a ∈ primLinePts w₁ w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hCol⟩
        have h2On : pr.2 ∈ primLinePts w₁ w₂ := mem_primLinePts_of_collinear_two (Ne.symm h1a) haOn h1On hCol12
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInP, hOthS, Finset.mem_inter.mpr ⟨h2On, hOthR⟩⟩
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
        (card_triple_fixedHighLine_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS hQSlLo hMomMicro hMomBdy
          hw12 hHigh plOther regPin regOther hLivePin hLiveOther)
    · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
        rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, _, _, _, hGt, hInP, _, _⟩
        have h1C : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ pr.1) :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2).2
        have hEqH : bdyLineHeight (a, pr.1) = bdyLineHeight (w₁, w₂) := by
          by_cases haw1 : a = w₁
          · rw [haw1]; exact (bdyLineHeight_eq_of_collinear_ne hw12 (Ne.symm (haw1 ▸ h1a)) h1C).symm
          · have h1 := bdyLineHeight_eq_of_collinear_ne hw12 (Ne.symm haw1) hCol
            have hC2 := collinear_trans_of_ne (fun h => hw12 (toZ_injective h)) hCol h1C
            have h2 := bdyLineHeight_eq_of_collinear_ne haw1 (Ne.symm h1a) (collinear_symm_123 hC2).1
            rw [← h2, bdyLineHeight_symm, h1]
        omega
      rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hNC := card_triple_anyLine_noncol_le hn3 hRB2 hm hPreExt hQSlLo a w₁ w₂ hw12 hCol plOther regPin regOther hLivePin hLiveOther
    have hSave : (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
      rw [le_div_iff₀ hRB2Pos]
      calc (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (RB2 : ℝ)
          ≤ (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
            mul_le_mul_of_nonneg_left hRB2Bound (Real.rpow_pos_of_pos hnPos _).le
        _ = (n : ℝ) ^ (-(765 / 1000 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
        _ = 1 := Real.rpow_zero _
    have hNN : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSave (by norm_num : (0 : ℝ) ≤ 3)) hNN
    linarith

section

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1200000 in
/-- **GENERIC ROOTED-WALK (`StkResIdx`) PREDICATE PINNING (`card_stkBase_pred_pin_le`)**:
    Factorizes ANY rooted walk `r : StkResIdx` at `jStar = (iStar.1 - 1) / 2` around an arbitrary
    pinning set `E_pin` (with triple-pinning bound `C_tri * save`) — instant 10-line corollaries for
    BOTH `D3^{ext}` (`card_stkBase_geomBlocked_pin_le`) AND `D4` (`card_stkBase_anyLine_pin_le`)! -/
theorem card_stkBase_pred_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_tri save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ st.placed)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hi0 : iStar.1 ≠ 0)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (E_pin : Finset (Fin n × Fin n)) (badAnchor : Fin n × Fin n → Prop)
    (hTriplePin : ∀ (a : Fin n × Fin n), ¬ badAnchor a → ∀ (plOther : Bool)
      (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) →
      let hn : 0 < n := by omega
      let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
      let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ E_pin ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let jStar : Fin r.pathLen := ⟨(iStar.1 - 1) / 2, by have := iStar.2; omega⟩
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ E_pin ∧ ¬ badAnchor (f (spineSlot jStar.castSucc))).card : ℝ) ≤
      (C_tri * C_w ^ (r.pathLen - 1)) * ((m_micro : ℝ) ^ 2 * save) *
        stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
          slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w jStarFin
  let p := certScheduleBaseActual
  let m := r.pathLen
  have hmLen : r.pathLen = m := rfl
  have hmDef : m = r.len.1 + 1 := rfl
  have hm1 : 1 ≤ m := by dsimp only [m, StkResIdx.pathLen]; omega
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  let jStar : ℕ := jStarFin.1
  have hjLt : jStar < m := jStarFin.2
  have hjVal : jStar = (iStar.1 - 1) / 2 := rfl
  have hiLt : iStar.1 < 2 * m + 1 := iStar.isLt
  let isMid : Bool := decide (iStar.1 % 2 = 1)
  have hiVal : iStar.1 = if isMid then 2 * jStar + 1 else 2 * jStar + 2 := by
    by_cases h : iStar.1 % 2 = 1
    · simp only [isMid, h, decide_true, Bool.true_eq, if_true]
      omega
    · simp only [isMid, h, decide_false, Bool.false_eq_true, if_false]
      omega
  let F := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin m)), IsSlotActiveAt st P_old i (f i)) ∧
    f iStar ∈ E_pin ∧ ¬ badAnchor (f (spineSlot jStarFin.castSucc))
  let P_pre : Finset (Fin jStar) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m) ∈ P_old
  let reg_pre : Fin (2 * jStar + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1, by have := i.2; omega⟩
  let F_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jStar r.root reg_pre).filter fun g =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), IsSlotActiveAt st P_pre i (g i)) ∧
    ¬ badAnchor (g (spineSlot (Fin.last jStar)))
  let mSuf := m - 1 - jStar
  have hSufLen : 1 + jStar + mSuf = m := by dsimp only [mSuf]; omega
  let P_suf : Finset (Fin mSuf) := Finset.univ.filter fun j => (⟨j.1 + jStar + 1, by have := j.2; omega⟩ : Fin m) ∈ P_old
  let reg_suf : Fin (2 * mSuf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
  have hPreBd : (F_pre.card : ℝ) ≤ (C_w ^ jStar) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jStar *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i := by
    have hSub : F_pre ⊆ (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jStar r.root reg_pre).filter fun g =>
        ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), IsSlotActiveAt st P_pre i (g i) :=
      fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩
    have hS := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
      hQSlLo hMomMicro hMomBdy jStar r.root hRoot P_pre ∅ reg_pre (fun i hi hNP => by
        refine hLive ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
          fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩
        have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
        exact hNP ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
          Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩) (fun _ => r.root)
    simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] at hS
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hS
  let plOther : Bool := if isMid then false else decide ((⟨jStar, hjLt⟩ : Fin m) ∈ P_old)
  let iPin : Fin (2 * m + 1) := iStar
  let iOther : Fin (2 * m + 1) := if isMid then spineSlot ⟨jStar + 1, by omega⟩ else midSlot ⟨jStar, hjLt⟩
  have hOtherVal : iOther.1 = if isMid then 2 * jStar + 2 else 2 * jStar + 1 := by
    by_cases hM : isMid = true <;> simp [iOther, hM, spineSlot, midSlot] <;> omega
  have hOtherLo : 2 * jStar + 1 ≤ iOther.1 := by split at hOtherVal <;> omega
  have hOtherHi : iOther.1 ≤ 2 * jStar + 2 := by split at hOtherVal <;> omega
  have hPinMem : iPin ∈ walkFreeSlots (∅ : Finset (Fin m)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hOtherMem : iOther ∈ walkFreeSlots (∅ : Finset (Fin m)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot],
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hLivePin := hLive iPin hPinMem hiOpen
  have hLiveOther : plOther = false →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region iOther)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region iOther)) := fun hF => by
    refine hLive iOther hOtherMem ?_
    rintro ⟨j, hj, hEq⟩; dsimp only [plOther, iOther] at hF hEq
    split_ifs at hF hEq with hM
    · have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
    · have hjEq : j = ⟨jStar, hjLt⟩ := Fin.ext (by
        have hVal := congrArg Fin.val hEq
        dsimp [midSlot] at hVal
        change j.1 = jStar
        omega)
      subst hjEq; simp [hj] at hF
  let prefOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * jStar + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let sufOf : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * mSuf + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
  have hPartPre : (F.card : ℝ) ≤ ∑ g ∈ F_pre, ((F.filter fun f => prefOf f = g).card : ℝ) := by
    have hSub : F ⊆ F_pre.biUnion fun g => F.filter fun f => prefOf f = g := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hfAnchor⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hReg, _, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨prefOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hRt,
        fun i hi0' => hReg ⟨i.1, by have := i.2; omega⟩ hi0',
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        ⟨fun i hi => ?_, by simpa [prefOf, spineSlot, jStar] using hfAnchor⟩⟩,
        Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA ⊢; dsimp only [prefOf]; simpa only [hIff] using hA
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hFibPre : ∀ g ∈ F_pre, ((F.filter fun f => prefOf f = g).card : ℝ) ≤
      (C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
      ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := fun g hg => by
    let a := g (spineSlot (Fin.last jStar))
    have haGood : ¬ badAnchor a := (Finset.mem_filter.mp hg).2.2
    let G1 := F.filter fun f => prefOf f = g
    let Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
      Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
      RB2 < bdyLineHeight (a, pr.1) ∧
      pr.1 ∈ st.openSet ∩ E_pin ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region iPin) ∧
      (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region iOther)
    have hTripBd := hTriplePin a haGood plOther (r.template.region iPin) (r.template.region iOther) hLivePin hLiveOther
    have hPartT : (G1.card : ℝ) ≤ ∑ pr ∈ Trip, ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).card : ℝ) := by
      have hSub : G1 ⊆ Trip.biUnion fun pr => G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfPre⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfOnE, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, _, hTrip, _⟩
        have hfa : f (spineSlot ⟨jStar, by omega⟩) = a := by
          have := congrFun hfPre (spineSlot (Fin.last jStar)); dsimp only [prefOf, a] at this
          convert this using 2 <;> exact Fin.ext rfl
        have h1a : f iPin ≠ a := fun h => by
          have := congrArg Fin.val (hInj (h.trans hfa.symm)); dsimp [iPin, spineSlot] at this
          by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
        have h2a : f iOther ≠ a := fun h => by
          have hEq : iOther.1 = 2 * jStar := congrArg Fin.val (hInj (h.trans hfa.symm))
          omega
        have h12 : f iPin ≠ f iOther := fun h => by
          have := congrArg Fin.val (hInj h); dsimp [iPin, iOther, spineSlot, midSlot] at this
          by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at hiVal this <;> omega
        have hT := hTrip ⟨jStar, hjLt⟩
        have hCol : Collinear (Process.toZ a) (Process.toZ (f iPin)) (Process.toZ (f iOther)) := by
          rw [← hfa]
          by_cases hM : isMid = true
          · have h1E : iPin = midSlot ⟨jStar, hjLt⟩ := Fin.ext (by dsimp [iPin, midSlot]; rw [hiVal, if_pos hM])
            have h2E : iOther = spineSlot ⟨jStar + 1, by omega⟩ := by dsimp [iOther]; rw [if_pos hM]
            rw [h1E, h2E]; exact hT.1
          · have h1E : iPin = spineSlot ⟨jStar + 1, by omega⟩ := Fin.ext (by dsimp [iPin, spineSlot]; rw [hiVal, if_neg hM] <;> omega)
            have h2E : iOther = midSlot ⟨jStar, hjLt⟩ := by dsimp [iOther]; rw [if_neg hM]
            rw [h1E, h2E]; exact (collinear_symm_123 hT.1).2.1
        have hGt : RB2 < bdyLineHeight (a, f iPin) := by
          rw [← hfa]
          by_cases hM : isMid = true
          · have h1E : iPin = midSlot ⟨jStar, hjLt⟩ := Fin.ext (by dsimp [iPin, midSlot]; rw [hiVal, if_pos hM])
            rw [h1E]
            have hNe1 : f (spineSlot ⟨jStar, by omega⟩) ≠ f (spineSlot ⟨jStar + 1, by omega⟩) :=
              fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
            have hNe2 : f (spineSlot ⟨jStar, by omega⟩) ≠ f (midSlot ⟨jStar, hjLt⟩) :=
              fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot, midSlot] at this; omega
            rw [bdyLineHeight_eq_of_collinear_ne hNe2 hNe1 hT.1]; exact hT.2
          · have h1E : iPin = spineSlot ⟨jStar + 1, by omega⟩ := Fin.ext (by dsimp [iPin, spineSlot]; rw [hiVal, if_neg hM] <;> omega)
            rw [h1E]; exact hT.2
        have hPinOp : f iPin ∈ st.openSet := by
          have hA := hfAct iPin hPinMem; unfold IsSlotActiveAt at hA; rw [if_neg hiOpen] at hA; exact hA
        have hOthSt : if plOther then f iOther ∈ st.placed else f iOther ∈ st.openSet := by
          have hA := hfAct iOther hOtherMem
          dsimp only [plOther]
          by_cases hM : isMid = true
          · simp only [if_pos hM, Bool.false_eq_true, ↓reduceIte]
            have hE : iOther = spineSlot ⟨jStar + 1, by omega⟩ := by dsimp [iOther]; rw [if_pos hM]
            rw [hE] at hA ⊢; exact (isSlotActiveAt_spineSlot st P_old ⟨jStar + 1, by omega⟩ _).mp hA
          · simp only [if_neg hM]
            have hE : iOther = midSlot ⟨jStar, hjLt⟩ := by dsimp [iOther]; rw [if_neg hM]
            rw [hE] at hA ⊢; simpa using (isSlotActiveAt_midSlot st P_old ⟨jStar, hjLt⟩ _).mp hA
        refine Finset.mem_biUnion.mpr ⟨(f iPin, f iOther), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h1a, h2a, h12, hCol, hGt,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hPinOp, hfOnE⟩, hReg iPin hi0⟩,
          hOthSt, hReg iOther (Finset.mem_filter.mp hOtherMem).2.1⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFibT : ∀ pr ∈ Trip, ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).card : ℝ) ≤
        (C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i := fun pr hpr => by
      let zNext : Fin n × Fin n := if isMid then pr.2 else pr.1
      have hzNextNP : zNext ∉ st.placed := by
        have h := (Finset.mem_filter.mp hpr).2
        dsimp only [zNext]; split_ifs with hM
        · have hPlF : plOther = false := by simp [plOther, hM]
          rw [hPlF] at h; exact Finset.disjoint_left.mp hDisj (by simpa using h.2.2.2.2.2.2.1)
        · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp h.2.2.2.2.2.1).1).1
      have hInjS : Set.InjOn sufOf ((G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2) : Set _) := by
        intro fA hfA fB hfB hEq
        have hA := Finset.mem_filter.mp hfA; have hB := Finset.mem_filter.mp hfB
        have hpA := (Finset.mem_filter.mp hA.1).2; have hpB := (Finset.mem_filter.mp hB.1).2
        funext i
        by_cases hLt : i.1 < 2 * jStar + 1
        · have := congrFun (hpA.trans hpB.symm) ⟨i.1, hLt⟩; simpa [prefOf] using this
        · by_cases hEq1 : i.1 = 2 * jStar + 1
          · by_cases hM : isMid = true
            · have hiE : i = iPin := Fin.ext (by dsimp [iPin]; rw [hiVal, if_pos hM]; omega)
              rw [hiE, hA.2.1, hB.2.1]
            · have hiE : i = iOther := Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
              rw [hiE, hA.2.2, hB.2.2]
          · have hT := congrFun hEq ⟨i.1 - (2 * jStar + 2), by have := i.2; omega⟩
            dsimp only [sufOf] at hT
            have hIdx : (⟨i.1 - (2 * jStar + 2) + 2 * jStar + 2, by have := i.2; omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp only [Fin.val_mk]; omega)
            rwa [hIdx] at hT
      have hSubS : (G1.filter fun f => f iPin = pr.1 ∧ f iOther = pr.2).image sufOf ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ mSuf zNext reg_suf).filter fun h =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), IsSlotActiveAt st P_suf i (h i) := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfG1, hf1, hf2⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hfG1).1 with ⟨hfG, hfAct, _, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInjF, _, hRegF, _, hTripF, hDistF⟩
        have hSpSuf : ∀ (j : Fin (mSuf + 1)),
            sufOf f (spineSlot j) = f (spineSlot ⟨j.1 + jStar + 1, by have := j.2; omega⟩) :=
          fun j => congrArg f (Fin.ext (by dsimp [spineSlot]; omega))
        have hMidSuf : ∀ (j : Fin mSuf),
            sufOf f (midSlot j) = f (midSlot ⟨j.1 + jStar + 1, by have := j.2; omega⟩) :=
          fun j => congrArg f (Fin.ext (by dsimp [midSlot]; omega))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega), ?_,
          fun i hi0' => hRegF ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ (by simp only [Fin.val_mk]; omega),
          fun j => by
            rw [hSpSuf j.castSucc, hMidSuf j, hSpSuf j.succ]
            simpa only [spineSlot, midSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              using hTripF ⟨j.1 + jStar + 1, by have := j.2; omega⟩,
          fun j₁ j₂ hne => by
            rw [hSpSuf j₁.castSucc, hSpSuf j₁.succ, hSpSuf j₂.castSucc, hSpSuf j₂.succ]
            have hDist := hDistF ⟨j₁.1 + jStar + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + jStar + 1, by have := j₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            simpa only [spineSlot, midSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              using hDist⟩, fun i hi => ?_⟩
        · dsimp only [sufOf, zNext]; split_ifs with hM
          · convert hf2 using 2; dsimp [iOther]; rw [if_pos hM]; exact Fin.ext (by dsimp [spineSlot]; omega)
          · convert hf1 using 2; exact Fin.ext (by dsimp [iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
        · have hA := hfAct ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [Fin.val_mk]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ : Fin (2 * m + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jStar + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
              refine ⟨⟨j.1 - jStar - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              have hEqJ : (⟨j.1 - jStar - 1 + jStar + 1, by have := j.2; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rwa [hEqJ]
          unfold IsSlotActiveAt at hA ⊢; dsimp only [sufOf]; simpa only [hIff] using hA
      have hSufBd := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hQSlLo hMomMicro hMomBdy mSuf zNext hzNextNP P_suf ∅ reg_suf (fun i _ hNP => by
          refine hLive ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [Fin.val_mk]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          refine hNP ⟨⟨j.1 - jStar - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hEqJ : (⟨j.1 - jStar - 1 + jStar + 1, by have := j.2; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rwa [hEqJ]) (fun _ => zNext)
      simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true] at hSufBd
      have hCardLe := (Finset.card_image_of_injOn hInjS).symm.le.trans (Finset.card_le_card hSubS)
      exact le_trans (Nat.cast_le.mpr hCardLe) hSufBd
    have hWtPin : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iPin)) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin := by unfold slotWtAt; rw [if_neg hiOpen]
    have hWtOther : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iOther))) =
        slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther := by
      by_cases hM : isMid = true
      · simpa [plOther, iOther, hM] using
          (slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ m P_old r.template.region ⟨jStar + 1, by omega⟩).symm
      · simpa [plOther, iOther, hM] using
          (slotWtAt_midSlot hn M_dir RB2 k m_micro D₀ m P_old r.template.region ⟨jStar, hjLt⟩).symm
    dsimp only at hTripBd
    rw [hWtPin, hWtOther] at hTripBd
    calc (G1.card : ℝ)
        ≤ (Trip.card : ℝ) * _ := by refine le_trans (le_trans hPartT (Finset.sum_le_sum hFibT)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTripBd (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
  -- Recombine `F_pre * Trip * F_suf` product weights identically to `card_stkBase_band1_pin_le`:
  have hProdEq : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) *
      (slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
       slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
    let f1 : Fin (2 * jStar + 1) → Fin (2 * m + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    let f2 : Fin (2 * mSuf + 1) → Fin (2 * m + 1) := fun i => ⟨i.1 + 2 * jStar + 2, by have := i.2; omega⟩
    have hE1 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin jStar))).image f1, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
      rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, f1 i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jStar := by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this ⊢; omega)⟩
      unfold slotWtAt; simp only [hIff, reg_pre, f1] <;> rfl
    have hE2 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin mSuf))).image f2, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
      rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f2] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, f2 i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jStar + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [f2, midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [f2, midSlot] at this
          refine ⟨⟨j.1 - jStar - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hEqJ : (⟨j.1 - jStar - 1 + jStar + 1, by have := j.2; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rwa [hEqJ]
      unfold slotWtAt; simp only [hIff, reg_suf, f2] <;> rfl
    have hNePO : iPin ≠ iOther := fun h => by
      have := congrArg Fin.val h; dsimp [iPin, iOther, spineSlot, midSlot] at this
      by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at hiVal this <;> omega
    have hPartU : walkFreeSlots (∅ : Finset (Fin m)) =
        (walkFreeSlots (∅ : Finset (Fin jStar))).image f1 ∪
        ({iPin, iOther} ∪ (walkFreeSlots (∅ : Finset (Fin mSuf))).image f2) := by
      ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi0'
        by_cases h1 : i.1 < 2 * jStar + 1
        · exact Or.inl ⟨⟨i.1, h1⟩, hi0', Fin.ext rfl⟩
        · by_cases h2 : i.1 = 2 * jStar + 1
          · refine Or.inr (Or.inl ?_); by_cases hM : isMid = true
            · exact Or.inl (Fin.ext (by dsimp [iPin]; rw [hiVal, if_pos hM]; omega))
            · exact Or.inr (Fin.ext (by dsimp [iOther]; rw [if_neg hM]; dsimp [midSlot]; omega))
          · by_cases h3 : i.1 = 2 * jStar + 2
            · refine Or.inr (Or.inl ?_); by_cases hM : isMid = true
              · exact Or.inr (Fin.ext (by dsimp [iOther]; rw [if_pos hM]; dsimp [spineSlot]; omega))
              · exact Or.inl (Fin.ext (by dsimp [iPin]; rw [hiVal, if_neg hM]; omega))
            · exact Or.inr (Or.inr ⟨⟨i.1 - (2 * jStar + 2), by have := i.2; omega⟩, by simp only [Fin.val_mk]; omega, Fin.ext (by dsimp [f2]; omega)⟩)
      · rintro (⟨x, hx, rfl⟩ | (rfl | rfl) | ⟨x, hx, rfl⟩)
        · exact hx
        · exact hi0
        · exact (Finset.mem_filter.mp hOtherMem).2.1
        · dsimp [f2]; omega
    have hD1 : Disjoint ((walkFreeSlots (∅ : Finset (Fin jStar))).image f1)
        ({iPin, iOther} ∪ (walkFreeSlots (∅ : Finset (Fin mSuf))).image f2) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      rcases Finset.mem_image.mp hi1 with ⟨x, _, rfl⟩
      rcases Finset.mem_union.mp hi2 with hPO | hi2'
      · rcases Finset.mem_insert.mp hPO with hP | hO
        · have := congrArg Fin.val hP; dsimp [f1, iPin] at this; have := x.2
          by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
        · have hEq : x.1 = iOther.1 := congrArg Fin.val (Finset.mem_singleton.mp hO)
          have := x.2
          omega
      · rcases Finset.mem_image.mp hi2' with ⟨y, hy, hEq⟩
        have := congrArg Fin.val hEq; dsimp [f1, f2] at this; have := x.2; omega
    have hD2 : Disjoint ({iPin, iOther} : Finset _) ((walkFreeSlots (∅ : Finset (Fin mSuf))).image f2) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      rcases Finset.mem_image.mp hi2 with ⟨y, hy, hEq⟩
      have hy0 : y.1 ≠ 0 := (Finset.mem_filter.mp hy).2.1
      rcases Finset.mem_insert.mp hi1 with rfl | hO
      · have := congrArg Fin.val hEq; dsimp [f2, iPin] at this
        by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
      · have := Finset.mem_singleton.mp hO; subst this
        have hEqVal : y.1 + 2 * jStar + 2 = iOther.1 := congrArg Fin.val hEq
        omega
    rw [hPartU, Finset.prod_union hD1, Finset.prod_union hD2, Finset.prod_pair hNePO, ← hE1, ← hE2]; ring
  have hFloorLe : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m ≤
      (m_micro : ℝ) ^ 2 * stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor; split_ifs with hD1
    · have hMpos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
      have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
        unfold egloScaleB
        have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hMpos]; push_cast
          have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
          exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
        simpa using pow_le_pow_left₀ (by positivity) h1 2
      have hmEq : m = r.len.1 + 1 := rfl
      rw [hmEq, pow_succ']
      calc ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1
          = (m_micro : ℝ) ^ 2 * ((((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) := by
              field_simp [hMpos.ne']
        _ ≤ (m_micro : ℝ) ^ 2 * (egloScaleB n m_micro * Real.log (n : ℝ) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleBGe (by positivity)) (by positivity)) (by positivity)
    · have h1 : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := by nlinarith
      have hP0 : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m := by positivity
      nlinarith
  have hComb : (F.card : ℝ) ≤ (C_tri * C_w ^ (m - 1)) * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
    have hSum : (F.card : ℝ) ≤ (F_pre.card : ℝ) *
        ((C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
        ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i)) := by
      refine le_trans (le_trans hPartPre (Finset.sum_le_sum hFibPre)) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hRHS0 : 0 ≤ (C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
        ((C_w ^ mSuf) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hPreBd hRHS0)) (le_of_eq ?_)
    have hExp1 : jStar + mSuf = m - 1 := by dsimp [mSuf]; omega
    have hExp2 : jStar + 1 + mSuf = m := by dsimp [mSuf]; omega
    calc _ = (C_tri * (C_w ^ jStar * C_w ^ mSuf)) * save *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jStar * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ mSuf) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jStar)), slotWtAt hn M_dir RB2 k m_micro D₀ jStar P_pre reg_pre i) *
             (slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iPin *
              slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region iOther) *
             (∏ i ∈ walkFreeSlots (∅ : Finset (Fin mSuf)), slotWtAt hn M_dir RB2 k m_micro D₀ mSuf P_suf reg_suf i)) := by ring
      _ = _ := by
          rw [← pow_add, hExp1, ← pow_succ, ← pow_add, hExp2, hProdEq]
  refine le_trans hComb ?_
  have hFacNN : 0 ≤ (C_tri * C_w ^ (m - 1)) * save *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  have := mul_le_mul_of_nonneg_left hFloorLe hFacNN
  linarith

/-- **COROLLARY 1: `StkResIdx` `D3^{ext}` GEOMETRIC-BLOCKING PINNING (`card_stkBase_geomBlocked_pin_le`)**! -/
theorem card_stkBase_geomBlocked_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ (pref (Fin.last k)).placed)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hi0 : iStar.1 ≠ 0)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ : Fin n × Fin n) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
        (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)).card : ℝ) ≤
      (C_gbAll * C_w ^ (r.pathLen - 1)) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) *
        stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
          slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p st D K_ref C_w C_gbAll
  have hMain := card_stkBase_pred_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    (C_tri := C_gbAll) (by dsimp only [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity)
    (save := 1 / (RB2 : ℝ)) (by positivity) hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
    r hRoot P_old iStar hi0 hiOpen hLive (geometricBlocked st.placed w₁ \ {w₁}) (fun a => a = w₁)
    (fun a haw plOther regPin regOther hLP hLO => by
      have hSub : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.1) ∧
          pr.1 ∈ st.openSet ∩ (geometricBlocked st.placed w₁ \ {w₁}) ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.1) ∧
            pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
        intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        have hSdiff := (Finset.mem_inter.mp (Finset.mem_inter.mp h6).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3,
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hSdiff).2, h4, h5,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h6).1).1,
            (Finset.mem_sdiff.mp hSdiff).1⟩, (Finset.mem_inter.mp h6).2⟩, h7, h8⟩
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
        (card_triple_geomBlocked_pin_le hn3 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hkN hInv hHS hPreExt hNotHaz
          hQSlLo hMomMicro hMomBdy a w₁ haw hw1NotPl plOther regPin regOther hLP hLO))
  have hSubF : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
      f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
      (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)) ⊆
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ geometricBlocked st.placed w₁ \ {w₁} ∧
        ¬ (f (spineSlot (⟨(iStar.1 - 1) / 2, by have := iStar.2; omega⟩ : Fin r.pathLen).castSucc) = w₁)) := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hG, hA, hNe, hMem, hSp⟩
    exact Finset.mem_filter.mpr ⟨hG, hA, Finset.mem_sdiff.mpr ⟨hMem, Finset.notMem_singleton.mpr hNe⟩, hSp _⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubF)) ?_
  dsimp only [hn, p, st, C_w] at hMain ⊢
  simp only [mul_one_div] at hMain
  convert hMain using 1
  apply congrArg (fun s : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n) => (s.card : ℝ))
  ext f
  simp only [Finset.mem_filter]

/-- **COROLLARY 2: `StkResIdx` `D4` ANY-LINE PINNING (`card_stkBase_anyLine_pin_le`)**! -/
theorem card_stkBase_anyLine_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ st.placed)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hi0 : iStar.1 ≠ 0)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let C_w : ℝ := max 64 C_stk1
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ primLinePts w₁ w₂).card : ℝ) ≤
      (4096 * C_w ^ (r.pathLen - 1)) * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) *
        stkResGeoFloor p.R0 M_dir m_micro D₀ M_stk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
          slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p C_w
  have hMain := card_stkBase_pred_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    (C_tri := 4096) (by norm_num) (save := 1 / (RB2 : ℝ)) (by positivity)
    hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r hRoot P_old iStar hi0 hiOpen hLive
    (primLinePts w₁ w₂) (fun _ => False)
    (fun a _ plOther regPin regOther hLP hLO =>
      card_triple_anyLine_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hInv hHS hPreExt
        hQSlLo hMomMicro hMomBdy a w₁ w₂ hw12 plOther regPin regOther hLP hLO)
  simpa only [not_false_eq_true, and_true, mul_one_div] using hMain

end

/-- Helper: unpinned `ConResIdx` count at length `M'` bounded directly by `ConTierBoundAt ... M' C_con`
    (summing `con_parent_bound_at_k0` over all Band-1 signatures, ZERO `n^{+0.005 ε₀}`!)! -/
lemma card_conRes_unpinned_le_of_conTierBound {n M_dir RB2 R_bdy m_micro D₀ M' k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hMLo : certScheduleBaseActual.Maux ≤ M') (hMHi : M' ≤ certScheduleBaseActual.Mstk)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hCon : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con k st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M')
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)).card : ℝ) ≤
      ((2 : ℝ) ^ (D * (2 * M' + 1)) * C_con * (600 * (24 : ℝ) ^ M' + 1)) *
        conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  have hM5 : 5 ≤ M' := by
    have hM60 := le_trans certScheduleBaseActual.Maux_ge_60 hMLo
    omega
  exact card_conRes_unpinned_active_le hn8 hRB2 (le_trans hRB2LeR hRLeN) hm hM5 hCcon hCon r hBdyLive P_old hLive

section

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1200000 in
/-- Helper: interior non-collinear segment pinning for `geoSegResFamily` (left walk of length `s = m' - L`
    containing `iS` via `card_stkBase_pred_pin_le` + `L`-step bridge via `hPreExt.1`), saving
    `save * n^{+0.005 ε₀}`! -/
private lemma card_geoSeg_left_pred_pin_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_tri save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    {m' : ℕ} (hm'Lo : certScheduleBaseActual.Maux - 2 ≤ m') (hm'Hi : m' ≤ certScheduleBaseActual.Mstk)
    (a b : Fin n × Fin n) (ha : a ∉ st.placed)
    (P' : Finset (Fin m'))
    (reg' : Fin (2 * m' + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (iS : Fin (2 * m' + 1)) (hiS0 : iS.1 ≠ 0) (hiSL : iS.1 ≠ 2 * m')
    (hiSLeft : (iS.1 - 1) / 2 + certScheduleBaseActual.Lblk < m')
    (hiSOpen : ¬ (∃ j ∈ P', iS = midSlot j))
    (hLive' : ∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), ¬ (∃ j ∈ P', i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg' i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg' i)))
    (predTriple : (Fin n × Fin n) → (Fin n × Fin n) → Prop) (badAnchor : Fin n × Fin n → Prop)
    (hTriplePin : ∀ (x₀ : Fin n × Fin n), ¬ badAnchor x₀ → ∀ (plOther : Bool)
      (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) →
      let hn : 0 < n := by omega
      let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
      let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (x₀, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
          predTriple x₀ pr.1 ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let C_w : ℝ := max 64 C_stk1
    let jS : Fin m' := ⟨(iS.1 - 1) / 2, by have := iS.2; omega⟩
    (((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
        (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
          p.R0 < bdyLineHeight (f i, f j)) ∧
        predTriple (f (spineSlot jS.castSucc)) (f iS) ∧
        ¬ badAnchor (f (spineSlot jS.castSucc))).card : ℝ) ≤
      (C_tri * C_w ^ (m' - 1)) * (save * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
  intro hn p C_w jSFin
  let L := p.Lblk
  let s := m' - L
  have hL4 : 4 ≤ L := by
    have h4 := p.Lblk_ge_four_div_eps0; rw [certScheduleBaseActual_eps0] at h4
    exact_mod_cast (le_trans (by unfold certEps0; norm_num : (4 : ℝ) ≤ 4 / certEps0) h4)
  have hsGe2 : 2 ≤ s := by
    have hM := p.Maux_ge_Kpin_blocks
    have hK : 2 ≤ p.Kpin := by unfold ScheduleBase.Kpin; omega
    have hM2 : 2 * (p.Lblk + 1) + 6 ≤ p.Maux :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p.Lblk + 1) hK) 6) hM
    have hm'Lo' : p.Maux - 2 ≤ m' := hm'Lo
    dsimp only [s, L]
    omega
  have hsSum : s + L = m' := by dsimp only [s, L] at hsGe2 ⊢; omega
  have hLLeMstk : L ≤ p.Mstk := by
    have hm'Hi' : m' ≤ p.Mstk := hm'Hi
    omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  let G := (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m' a b reg').filter fun f =>
    (∀ i ∈ segFreeSlots (∅ : Finset (Fin m')), IsSlotActiveAt st P' i (f i)) ∧
    (∀ i j : Fin (2 * m' + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m') → ¬ (i.1 = 2 * m' ∧ j.1 = 0) →
      p.R0 < bdyLineHeight (f i, f j)) ∧
    predTriple (f (spineSlot jSFin.castSucc)) (f iS) ∧
    ¬ badAnchor (f (spineSlot jSFin.castSucc))
  -- Split `G` into left walk `[0, s)` containing `iS` + right `L`-step bridge `[s, m')` via `hPreExt.1`:
  let jS : ℕ := jSFin.1
  have hjSLt : jS < s := by
    have hLeft' : (iS.1 - 1) / 2 + L < m' := hiSLeft
    dsimp only [jS, jSFin, s]
    omega
  have hjSLtM : jS < m' := lt_of_lt_of_le hjSLt (by omega)
  let isMid : Bool := decide (iS.1 % 2 = 1)
  have hiVal : iS.1 = if isMid then 2 * jS + 1 else 2 * jS + 2 := by
    by_cases hOdd : iS.1 % 2 = 1
    · simp only [isMid, hOdd, decide_true, ↓reduceIte, jS, jSFin]; omega
    · simp only [isMid, hOdd, decide_false, Bool.false_eq_true, ↓reduceIte, jS, jSFin]; omega
  let P_L : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let regL : Fin (2 * s + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
  let P1 : Finset (Fin jS) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg1 : Fin (2 * jS + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1, by have := i.2; omega⟩
  let m2 := s - 1 - jS
  have hm2Def : m2 = s - 1 - jS := rfl
  let P2 : Finset (Fin m2) := Finset.univ.filter fun j => (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin m') ∈ P'
  let reg2 : Fin (2 * m2 + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg' ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
  let iPin : Fin (2 * m' + 1) := iS
  let iOther : Fin (2 * m' + 1) := if isMid then spineSlot ⟨jS + 1, by omega⟩ else midSlot ⟨jS, hjSLtM⟩
  let plOther : Bool := if isMid then false else decide ((⟨jS, hjSLtM⟩ : Fin m') ∈ P')
  let F_walk := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ s a regL).filter fun g =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin s)), IsSlotActiveAt st P_L i (g i)) ∧
    predTriple (g (spineSlot ⟨jS, by omega⟩)) (g ⟨iS.1, by by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega⟩) ∧
    ¬ badAnchor (g (spineSlot ⟨jS, by omega⟩)) ∧
    g (spineSlot (Fin.last s)) ≠ b
  -- Bound `F_walk` by `C_tri * C_w^(s - 1) * save * (n² ln n)^s * ∏_{walkFreeSlots s} slotWtAt` (NO `m_micro^2`!):
  have hFwalkBd : (F_walk.card : ℝ) ≤ (C_tri * C_w ^ (s - 1)) * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s *
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i := by
    let F1 := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jS a reg1).filter fun g =>
      (∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st P1 i (g i)) ∧
      ¬ badAnchor (g (spineSlot (Fin.last jS)))
    have hF1Bd : (F1.card : ℝ) ≤ (C_w ^ jS) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i := by
      have hSub : F1 ⊆ (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jS a reg1).filter fun g =>
          ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st P1 i (g i) :=
        fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩
      have hS := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
        hQSlLo hMomMicro hMomBdy jS a ha P1 ∅ reg1 (fun i hi hNP => by
          refine hLive' ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
            by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
          rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact hNP ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
            Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩) (fun _ => a)
      simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true] at hS
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hS
    have hLivePin : paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' iPin)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' iPin)) :=
      hLive' iPin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS0, hiSL, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiSOpen
    have hLiveOth : plOther = false →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (reg' iOther)) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg' iOther)) := fun hF => by
      refine hLive' iOther (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp [iOther]; split_ifs <;> simp [spineSlot, midSlot],
        by dsimp [iOther]; split_ifs <;> (dsimp [spineSlot, midSlot]; omega),
        fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
      rintro ⟨j, hj, hEq⟩; dsimp only [plOther, iOther] at hF hEq
      by_cases hM : isMid = true
      · simp only [hM, ↓reduceIte] at hEq
        have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega
      · simp only [hM, ↓reduceIte] at hF hEq
        have hjEq : j = ⟨jS, hjSLtM⟩ := Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)
        rw [hjEq] at hj; simp [hj] at hF
    let pref1 : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * jS + 1) → Fin n × Fin n) :=
      fun g i => g ⟨i.1, by have := i.2; omega⟩
    let suf2 : (Fin (2 * s + 1) → Fin n × Fin n) → (Fin (2 * m2 + 1) → Fin n × Fin n) :=
      fun g i => g ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
    let iPinS : Fin (2 * s + 1) := ⟨iPin.1, by dsimp [iPin]; by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega⟩
    let iOthS : Fin (2 * s + 1) := ⟨iOther.1, by dsimp [iOther]; by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] <;> omega⟩
    have hP1 : (F_walk.card : ℝ) ≤ ∑ g₁ ∈ F1, ((F_walk.filter fun g => pref1 g = g₁).card : ℝ) := by
      have hSub : F_walk ⊆ F1.biUnion fun g₁ => F_walk.filter fun g => pref1 g = g₁ := by
        intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgG, hgAct, _, hgAnc, _⟩
        rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, hRt, hReg, hTrip, hDist⟩
        refine Finset.mem_biUnion.mpr ⟨pref1 g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hRt,
          fun i hi0' => hReg ⟨i.1, by have := i.2; omega⟩ hi0',
          fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
          fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
          ⟨fun i hi => ?_, by simpa [pref1, spineSlot] using hgAnc⟩⟩,
          Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
        have hA := hgAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
          fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
            exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [pref1]
        by_cases hP : ∃ j ∈ P1, i = midSlot j
        · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
        · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib1 : ∀ g₁ ∈ F1, ((F_walk.filter fun g => pref1 g = g₁).card : ℝ) ≤
        (C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
        ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) := fun g₁ hg₁ => by
      let x₀ := g₁ (spineSlot (Fin.last jS))
      have hx0Good : ¬ badAnchor x₀ := (Finset.mem_filter.mp hg₁).2.2
      let Gw := F_walk.filter fun g => pref1 g = g₁
      let Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
        Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
        RB2 < bdyLineHeight (x₀, pr.1) ∧
        pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iPin) ∧
        predTriple x₀ pr.1 ∧
        (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
        pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg' iOther)
      have hTripBd := hTriplePin x₀ hx0Good plOther (reg' iPin) (reg' iOther) hLivePin hLiveOth
      have hPartT : (Gw.card : ℝ) ≤ ∑ pr ∈ Trip, ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).card : ℝ) := by
        have hSub : Gw ⊆ Trip.biUnion fun pr => Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2 := by
          intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgW, hgPre⟩
          rcases Finset.mem_filter.mp hgW with ⟨hgG, hgAct, hgPred, _, _⟩
          rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, _, hReg, hTrip, _⟩
          have hfx0 : g (spineSlot ⟨jS, by omega⟩) = x₀ := by
            have := congrFun hgPre (spineSlot (Fin.last jS))
            simpa [pref1, spineSlot, x₀] using this
          have h1a : g iPinS ≠ x₀ := fun h => by
            have := congrArg Fin.val (hInj (h.trans hfx0.symm)); dsimp [iPinS, iPin, spineSlot] at this
            by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
          have h2a : g iOthS ≠ x₀ := fun h => by
            have := congrArg Fin.val (hInj (h.trans hfx0.symm)); dsimp [iOthS, iOther, spineSlot] at this
            by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at this <;> omega
          have h12 : g iPinS ≠ g iOthS := fun h => by
            have := congrArg Fin.val (hInj h); dsimp [iPinS, iOthS, iPin, iOther] at this
            by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at hiVal this <;> omega
          have hT := hTrip ⟨jS, hjSLt⟩
          have hCol : Collinear (Process.toZ x₀) (Process.toZ (g iPinS)) (Process.toZ (g iOthS)) := by
            rw [← hfx0]; by_cases hM : isMid = true
            · have h1E : iPinS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iPinS, iPin, midSlot]; rw [hiVal, if_pos hM])
              have h2E : iOthS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_pos hM]; rfl)
              rw [h1E, h2E]; exact hT.1
            · have h1E : iPinS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [iPinS, iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
              have h2E : iOthS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; rfl)
              rw [h1E, h2E]; exact (collinear_symm_123 hT.1).2.1
          have hGt : RB2 < bdyLineHeight (x₀, g iPinS) := by
            rw [← hfx0]; by_cases hM : isMid = true
            · have h1E : iPinS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iPinS, iPin, midSlot]; rw [hiVal, if_pos hM])
              rw [h1E]
              have hNe1 : g (spineSlot ⟨jS, by omega⟩) ≠ g (spineSlot ⟨jS + 1, by omega⟩) :=
                fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega
              have hNe2 : g (spineSlot ⟨jS, by omega⟩) ≠ g (midSlot ⟨jS, hjSLt⟩) :=
                fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot, midSlot] at this; omega
              rw [bdyLineHeight_eq_of_collinear_ne hNe2 hNe1 hT.1]; exact hT.2
            · have h1E : iPinS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [iPinS, iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
              rw [h1E]; exact hT.2
          have hPinOp : g iPinS ∈ st.openSet := by
            have hA := hgAct iPinS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS0, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            unfold IsSlotActiveAt at hA; rw [if_neg] at hA; exact hA
            rintro ⟨j, hj, hEq⟩; exact hiSOpen ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
          have hOthSt : if plOther then g iOthS ∈ st.placed else g iOthS ∈ st.openSet := by
            have hA := hgAct iOthS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [iOthS, iOther]; by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot],
              fun _ h => (Finset.notMem_empty _ h).elim⟩)
            by_cases hM : isMid = true
            · have hPlF : plOther = false := by simp [plOther, hM]
              rw [hPlF]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hE : iOthS = spineSlot ⟨jS + 1, by omega⟩ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_pos hM]; rfl)
              rw [hE] at hA ⊢; exact (isSlotActiveAt_spineSlot st P_L ⟨jS + 1, by omega⟩ _).mp hA
            · have hPlE : plOther = decide ((⟨jS, hjSLtM⟩ : Fin m') ∈ P') := by simp [plOther, hM]
              rw [hPlE]
              have hE : iOthS = midSlot ⟨jS, hjSLt⟩ := Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; rfl)
              rw [hE] at hA ⊢; have hIffP : (⟨jS, hjSLt⟩ : Fin s) ∈ P_L ↔ (⟨jS, hjSLtM⟩ : Fin m') ∈ P' := by simp [P_L]
              have := (isSlotActiveAt_midSlot st P_L ⟨jS, hjSLt⟩ _).mp hA; simp only [hIffP] at this; simpa using this
          refine Finset.mem_biUnion.mpr ⟨(g iPinS, g iOthS), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h1a, h2a, h12, hCol, hGt,
            Finset.mem_inter.mpr ⟨hPinOp, hReg iPinS hiS0⟩,
            by simpa [hfx0, iPinS, iPin] using hgPred,
            hOthSt, hReg iOthS (by dsimp [iOthS, iOther]; by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot])⟩,
            Finset.mem_filter.mpr ⟨hg, rfl, rfl⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hFibT : ∀ pr ∈ Trip, ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).card : ℝ) ≤
          (C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
            ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i := fun pr hpr => by
        let zNext : Fin n × Fin n := if isMid then pr.2 else pr.1
        have hzNextNP : zNext ∉ st.placed := by
          have h := (Finset.mem_filter.mp hpr).2
          dsimp only [zNext]; split_ifs with hM
          · have hPlF : plOther = false := by simp [plOther, hM]
            rw [hPlF] at h; exact Finset.disjoint_left.mp hDisj (by simpa using h.2.2.2.2.2.2.2.1)
          · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp h.2.2.2.2.2.1).1
        have hInjS : Set.InjOn suf2 ((Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2) : Set _) := by
          intro gA hgA gB hgB hEq
          have hA := Finset.mem_filter.mp hgA; have hB := Finset.mem_filter.mp hgB
          have hpA := (Finset.mem_filter.mp hA.1).2; have hpB := (Finset.mem_filter.mp hB.1).2
          funext i
          by_cases hLt : i.1 < 2 * jS + 1
          · have := congrFun (hpA.trans hpB.symm) ⟨i.1, hLt⟩; simpa [pref1] using this
          · by_cases hEq1 : i.1 = 2 * jS + 1
            · by_cases hM : isMid = true
              · have hiE : i = iPinS := Fin.ext (by dsimp [iPinS, iPin]; rw [hiVal, if_pos hM]; omega)
                rw [hiE, hA.2.1, hB.2.1]
              · have hiE : i = iOthS := Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; dsimp [midSlot]; omega)
                rw [hiE, hA.2.2, hB.2.2]
            · have hT := congrFun hEq ⟨i.1 - (2 * jS + 2), by have := i.2; omega⟩
              dsimp only [suf2] at hT
              have hIdx : (⟨i.1 - (2 * jS + 2) + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = i := Fin.ext (by dsimp; omega)
              rwa [hIdx] at hT
        have hSubS : (Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).image suf2 ⊆
            (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m2 zNext reg2).filter fun h =>
              ∀ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), IsSlotActiveAt st P2 i (h i) := by
          intro h hh; rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
          rcases Finset.mem_filter.mp hg with ⟨hgW, hg1, hg2⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hgW).1 with ⟨hgG, hgAct, _, _, _⟩
          rcases (Finset.mem_filter.mp hgG).2 with ⟨hInjF, _, hRegF, hTripF, hDistF⟩
          have hSpCast : ∀ (j : Fin m2),
              suf2 g (spineSlot j.castSucc) = g (spineSlot (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin s).castSucc) :=
            fun j => congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
          have hSpSucc : ∀ (j : Fin m2),
              suf2 g (spineSlot j.succ) = g (spineSlot (⟨j.1 + jS + 1, by have := j.2; omega⟩ : Fin s).succ) :=
            fun j => congrArg g (Fin.ext (by dsimp [spineSlot]; omega))
          have hMidSuf : ∀ (j : Fin m2),
              suf2 g (midSlot j) = g (midSlot ⟨j.1 + jS + 1, by have := j.2; omega⟩) :=
            fun j => congrArg g (Fin.ext (by dsimp [midSlot]; omega))
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInjF hEq); dsimp at this; omega), ?_,
            fun i hi0' => hRegF ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (by dsimp; omega),
            fun j => by
              rw [hSpCast j, hMidSuf j, hSpSucc j]
              exact hTripF ⟨j.1 + jS + 1, by have := j.2; omega⟩,
            fun j₁ j₂ hne => by
              rw [hSpCast j₁, hSpSucc j₁, hSpCast j₂, hSpSucc j₂]
              exact hDistF ⟨j₁.1 + jS + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + jS + 1, by have := j₂.2; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩
          · dsimp only [suf2, zNext]; split_ifs with hM
            · convert hg2 using 2; exact Fin.ext (by dsimp [iOthS, iOther, spineSlot]; rw [if_pos hM]; dsimp [spineSlot]; omega)
            · convert hg1 using 2; exact Fin.ext (by dsimp [iPinS, iPin, spineSlot]; rw [hiVal, if_neg hM]; omega)
          · have hA := hgAct ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
            have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P_L, (⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ : Fin (2 * s + 1)) = midSlot j) := by
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
              · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
                refine ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
                have hEqJ : (⟨j.1 - jS - 1 + jS + 1, by have := j.2; omega⟩ : Fin m') = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp; omega)
                rw [hEqJ]; exact (Finset.mem_filter.mp hj).2
            unfold IsSlotActiveAt at hA ⊢; dsimp only [suf2]
            by_cases hP : ∃ j ∈ P2, i = midSlot j
            · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
            · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
        have hSufBd := card_walk_pin_simple_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1
          hQSlLo hMomMicro hMomBdy m2 zNext hzNextNP P2 ∅ reg2 (fun i _ hNP => by
            refine hLive' ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
            rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            refine hNP ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hEqJ : (⟨j.1 - jS - 1 + jS + 1, by have := j.2; omega⟩ : Fin m') = j := Fin.ext (by dsimp; omega)
            rwa [hEqJ]) (fun _ => zNext)
        simp only [Finset.card_empty, pow_zero, mul_one, div_one, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, and_true] at hSufBd
        have hCardLe : (Gw.filter fun g => g iPinS = pr.1 ∧ g iOthS = pr.2).card ≤
            ((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ m2 zNext reg2).filter fun h =>
              ∀ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), IsSlotActiveAt st P2 i (h i)).card := by
          rw [← Finset.card_image_of_injOn hInjS]; exact Finset.card_le_card hSubS
        exact le_trans (by exact_mod_cast hCardLe) hSufBd
      have hWtPin : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iPin)) =
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin := by unfold slotWtAt; rw [if_neg hiSOpen]
      have hWtOther : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (reg' iOther))) =
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther := by
        by_cases hM : isMid = true
        · have hPl : plOther = false := by simp [plOther, hM]
          have hI : iOther = spineSlot ⟨jS + 1, by omega⟩ := by simp [iOther, hM]
          rw [hPl, hI]; simp [slotWtAt_spineSlot]
        · have hPl : plOther = decide ((⟨jS, hjSLtM⟩ : Fin m') ∈ P') := by simp [plOther, hM]
          have hI : iOther = midSlot ⟨jS, hjSLtM⟩ := by simp [iOther, hM]
          rw [hPl, hI, slotWtAt_midSlot]
          by_cases hjP : (⟨jS, hjSLtM⟩ : Fin m') ∈ P' <;> simp [hjP]
      dsimp only at hTripBd
      rw [hWtPin, hWtOther] at hTripBd
      calc (Gw.card : ℝ) ≤ (Trip.card : ℝ) * _ := by refine le_trans (le_trans hPartT (Finset.sum_le_sum hFibT)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hTripBd (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    have hProdWalk : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
        (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
         slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
        (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) =
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i := by
      let f1 : Fin (2 * jS + 1) → Fin (2 * s + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
      let f2 : Fin (2 * m2 + 1) → Fin (2 * s + 1) := fun i => ⟨i.1 + 2 * jS + 2, by have := i.2; omega⟩
      have hE1 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin jS))).image f1, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i := by
        rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P1, i = midSlot j) ↔ (∃ j ∈ P_L, f1 i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < jS := by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this; have := i.2; omega
            exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [f1, midSlot] at this ⊢; omega)⟩
        unfold slotWtAt; dsimp only [reg1, regL, f1]
        by_cases hP : ∃ j ∈ P1, i = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hE2 : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i) =
          ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin m2))).image f2, slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i := by
        rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f2] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P2, i = midSlot j) ↔ (∃ j ∈ P_L, f2 i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + jS + 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext (by dsimp [f2, midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [f2, midSlot] at this
            refine ⟨⟨j.1 - jS - 1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hEqJ : (⟨j.1 - jS - 1 + jS + 1, by have := j.2; omega⟩ : Fin m') = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hEqJ]; exact (Finset.mem_filter.mp hj).2
        unfold slotWtAt; dsimp only [reg2, regL, f2]
        by_cases hP : ∃ j ∈ P2, i = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hPinW : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin = slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL iPinS := by
        have hIff : (∃ j ∈ P', iPin = midSlot j) ↔ (∃ j ∈ P_L, iPinS = midSlot j) := by
          constructor
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [iPin, midSlot] at this; by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iPinS, iPin, midSlot] at this ⊢; exact this)⟩
        unfold slotWtAt; dsimp only [regL, iPinS]
        by_cases hP : ∃ j ∈ P', iPin = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hOthW : slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther = slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL iOthS := by
        have hIff : (∃ j ∈ P', iOther = midSlot j) ↔ (∃ j ∈ P_L, iOthS = midSlot j) := by
          constructor
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := congrArg Fin.val hEq; dsimp [iOther, midSlot] at this; by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at this <;> omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [iOthS, iOther, midSlot] at this ⊢; exact this)⟩
          · rintro ⟨j, hj, hEq⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2,
              Fin.ext (by have := congrArg Fin.val hEq; dsimp [iOthS, iOther, midSlot] at this ⊢; exact this)⟩
        unfold slotWtAt; dsimp only [regL, iOthS]
        by_cases hP : ∃ j ∈ P', iOther = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hNePO : iPinS ≠ iOthS := fun h => by
        have := congrArg Fin.val h; dsimp [iPinS, iOthS, iPin, iOther] at this
        by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot] at hiVal this <;> omega
      have hPartU : walkFreeSlots (∅ : Finset (Fin s)) =
          (walkFreeSlots (∅ : Finset (Fin jS))).image f1 ∪
          ({iPinS, iOthS} ∪ (walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi0'
          by_cases h1 : i.1 < 2 * jS + 1
          · exact Or.inl ⟨⟨i.1, h1⟩, hi0', Fin.ext rfl⟩
          · by_cases h2 : i.1 = 2 * jS + 1
            · refine Or.inr (Or.inl ?_); by_cases hM : isMid = true
              · exact Or.inl (Fin.ext (by dsimp [iPinS, iPin]; rw [hiVal, if_pos hM]; omega))
              · exact Or.inr (Fin.ext (by dsimp [iOthS, iOther]; rw [if_neg hM]; dsimp [midSlot]; omega))
            · by_cases h3 : i.1 = 2 * jS + 2
              · refine Or.inr (Or.inl ?_); by_cases hM : isMid = true
                · exact Or.inr (Fin.ext (by dsimp [iOthS, iOther]; rw [if_pos hM]; dsimp [spineSlot]; omega))
                · exact Or.inl (Fin.ext (by dsimp [iPinS, iPin]; rw [hiVal, if_neg hM]; omega))
              · exact Or.inr (Or.inr ⟨⟨i.1 - (2 * jS + 2), by have := i.2; omega⟩, by dsimp; omega, Fin.ext (by dsimp [f2]; omega)⟩)
        · rintro (⟨x, hx, rfl⟩ | (rfl | rfl) | ⟨x, hx, rfl⟩)
          · exact hx
          · exact hiS0
          · dsimp [iOthS, iOther]; by_cases hM : isMid = true <;> simp [hM, spineSlot, midSlot]
          · dsimp [f2]; omega
      have hD1 : Disjoint ((walkFreeSlots (∅ : Finset (Fin jS))).image f1)
          ({iPinS, iOthS} ∪ (walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
        rcases Finset.mem_image.mp hi1 with ⟨x, _, rfl⟩
        rcases Finset.mem_union.mp hi2 with hPO | hi2'
        · rcases Finset.mem_insert.mp hPO with hP | hO
          · have := congrArg Fin.val hP; dsimp [f1, iPinS, iPin] at this; have := x.2
            by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
          · have hEq := congrArg Fin.val (Finset.mem_singleton.mp hO)
            dsimp [f1] at hEq
            have hxLt := x.2
            by_cases hM : isMid = true
            · have hOth : iOthS.1 = 2 * (jS + 1) := by dsimp [iOthS, iOther]; rw [if_pos hM]; rfl
              rw [hOth] at hEq; omega
            · have hOth : iOthS.1 = 2 * jS + 1 := by dsimp [iOthS, iOther]; rw [if_neg hM]; rfl
              rw [hOth] at hEq; omega
        · rcases Finset.mem_image.mp hi2' with ⟨y, _, hEq⟩
          have := congrArg Fin.val hEq; dsimp [f1, f2] at this; have := x.2; omega
      have hD2 : Disjoint ({iPinS, iOthS} : Finset _) ((walkFreeSlots (∅ : Finset (Fin m2))).image f2) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
        rcases Finset.mem_image.mp hi2 with ⟨y, hy, hEq⟩
        have hy0 : y.1 ≠ 0 := (Finset.mem_filter.mp hy).2.1
        rcases Finset.mem_insert.mp hi1 with rfl | hO
        · have := congrArg Fin.val hEq; dsimp [f2, iPinS, iPin] at this
          by_cases hM : isMid = true <;> simp [hM] at hiVal <;> omega
        · have := Finset.mem_singleton.mp hO; subst this
          have := congrArg Fin.val hEq; dsimp [f2] at this
          by_cases hM : isMid = true
          · have hOth : iOthS.1 = 2 * (jS + 1) := by dsimp [iOthS, iOther]; rw [if_pos hM]; rfl
            rw [hOth] at this; omega
          · have hOth : iOthS.1 = 2 * jS + 1 := by dsimp [iOthS, iOther]; rw [if_neg hM]; rfl
            rw [hOth] at this; omega
      rw [hPartU, Finset.prod_union hD1, Finset.prod_union hD2, Finset.prod_pair hNePO, ← hE1, ← hE2, ← hPinW, ← hOthW]; ring
    let fiberBound : ℝ := (C_tri * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
          slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
        ((C_w ^ m2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2 *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i)
    have hRHS0 : 0 ≤ fiberBound :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le) (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
    have hSum : (F_walk.card : ℝ) ≤ (F1.card : ℝ) * fiberBound := by
      refine le_trans (le_trans hP1 (Finset.sum_le_sum hFib1)) ?_
      rw [Finset.sum_const, nsmul_eq_mul]

    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hF1Bd hRHS0)) (le_of_eq ?_)
    have hE1 : jS + m2 = s - 1 := by dsimp [m2]; omega
    have hE2 : jS + 1 + m2 = s := by dsimp [m2]; omega
    dsimp only [fiberBound]
    calc _ = (C_tri * (C_w ^ jS * C_w ^ m2)) * save *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m2) *
            ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P1 reg1 i) *
             (slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iPin *
              slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' iOther) *
             (∏ i ∈ walkFreeSlots (∅ : Finset (Fin m2)), slotWtAt hn M_dir RB2 k m_micro D₀ m2 P2 reg2 i)) := by ring
      _ = _ := by rw [← pow_add, hE1, ← pow_succ, ← pow_add, hE2, hProdWalk]
  -- Now close the `L`-step bridge `[s, m')` via `hPreExt.1` (exact same calculation as `card_conSeg_pin_split_le`)!
  let leftOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * s + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let midOf : (Fin (2 * m' + 1) → Fin n × Fin n) → (Fin (2 * L - 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * s + 1 + i.1, by have := i.2; omega⟩
  let midPlB : Fin L → Bool := fun j => decide ((⟨s + j.1, by have := j.2; omega⟩ : Fin m') ∈ P')
  let cellB : Fin (2 * L - 1) → PaperRefinedCell p.R0 :=
    fun i => band3RegionResCell (reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩)
  have hPartL : (G.card : ℝ) ≤ ∑ g ∈ F_walk, ((G.filter fun f => leftOf f = g).card : ℝ) := by
    have hSub : G ⊆ F_walk.biUnion fun g => G.filter fun f => leftOf f = g := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, _, hfPred, hfAnc⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hfa, hfb, hReg, hTrip, hDist⟩
      refine Finset.mem_biUnion.mpr ⟨leftOf f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), hfa,
        fun i hi0' => hReg ⟨i.1, by have := i.2; omega⟩ (by dsimp; exact hi0') (by dsimp; have := i.2; omega),
        fun j => hTrip ⟨j.1, by have := j.2; omega⟩,
        fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        fun i hi => ?_, by simpa [leftOf, spineSlot] using hfPred, by simpa [leftOf, spineSlot] using hfAnc,
        fun hEq => by
          have := congrArg Fin.val (hInj (hEq.trans hfb.symm))
          dsimp [leftOf, spineSlot] at this; omega⟩, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      have hA := hfAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; exact (Finset.mem_filter.mp hi).2.1, by dsimp; have := i.2; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', (⟨i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < s := by have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this ⊢; omega)⟩
      unfold IsSlotActiveAt at hA ⊢; dsimp only [leftOf]
      by_cases hP : ∃ j ∈ P_L, i = midSlot j
      · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
      · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
    exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
  have hFibL : ∀ g ∈ F_walk, ((G.filter fun f => leftOf f = g).card : ℝ) ≤
      ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
        ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
          ∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩) := by
    intro g hg
    let x_s := g (spineSlot (Fin.last s))
    have hNeB : x_s ≠ b := (Finset.mem_filter.mp hg).2.2.2.2
    have hInjM : Set.InjOn midOf ((G.filter fun f => leftOf f = g) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have hL1 := (Finset.mem_filter.mp hf₁).2; have hL2 := (Finset.mem_filter.mp hf₂).2
      have hfb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.2.1
      have hfb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.2.1
      funext i
      by_cases h1 : i.1 < 2 * s + 1
      · have := congrFun (hL1.trans hL2.symm) ⟨i.1, h1⟩; simpa [leftOf] using this
      · by_cases h2 : i.1 = 2 * m'
        · have hiE : i = spineSlot (Fin.last m') := Fin.ext (by dsimp [spineSlot]; omega)
          rw [hiE, hfb1, hfb2]
        · have hM := congrFun hEq ⟨i.1 - (2 * s + 1), by have := i.2; omega⟩
          dsimp only [midOf] at hM
          have hIdx : (⟨2 * s + 1 + (i.1 - (2 * s + 1)), by have := i.2; omega⟩ : Fin (2 * m' + 1)) = i := Fin.ext (by dsimp; omega)
          rwa [hIdx] at hM
    have hIffB : ∀ (i : Fin (2 * L - 1)),
        bridgeIsPl midPlB i = true ↔ ∃ j ∈ P', (⟨2 * s + 1 + i.1, by have := i.2; omega⟩ : Fin (2 * m' + 1)) = midSlot j := fun i => by
      unfold bridgeIsPl midPlB; split_ifs with hEven
      · simp only [decide_eq_true_eq]; constructor
        · intro hj; exact ⟨⟨s + i.1 / 2, by have := i.2; omega⟩, hj, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          have hEqJ : (⟨s + i.1 / 2, by have := i.2; omega⟩ : Fin m') = j := Fin.ext (by dsimp; omega)
          rwa [hEqJ]
      · simp only [Bool.false_eq_true, false_iff]; rintro ⟨j, _, hEq⟩
        have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega
    have hSubB : (G.filter fun f => leftOf f = g).image midOf ⊆
        preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L x_s b cellB) (bridgeIsPl midPlB) st := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfF, hfL⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _, _, _⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hfb, hReg, hTrip, hDist⟩
      have hxsEq : f (spineSlot ⟨s, by omega⟩) = x_s := by
        have := congrFun hfL (spineSlot (Fin.last s))
        simpa [leftOf, spineSlot, x_s] using this
      have hBridgeExt : ∀ (k : Fin (2 * L + 1)),
          bridgeExt x_s b (midOf f) k = f ⟨2 * s + k.1, by have := k.2; omega⟩ := by
        intro k; unfold bridgeExt
        split_ifs with h0 hL'
        · rw [← hxsEq]; congr 1; exact Fin.ext (by dsimp [spineSlot]; omega)
        · rw [← hfb]; congr 1; exact Fin.ext (by dsimp [spineSlot]; omega)
        · dsimp only [midOf]; congr 1; exact Fin.ext (by dsimp; have := k.2; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [midOf] at this; omega),
        fun i => ⟨
          fun hEq => by have := congrArg Fin.val (hInj (hEq.trans hxsEq.symm)); dsimp [midOf, spineSlot] at this; omega,
          fun hEq => by have := congrArg Fin.val (hInj (hEq.trans hfb.symm)); dsimp [midOf, spineSlot] at this; have := i.2; omega,
          band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg ⟨2 * s + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega) (by have := i.2; dsimp; omega))⟩,
        fun j => ?_, fun j₁ j₂ hne => ?_⟩, ⟨fun i hPl => ?_, fun i hOp => ?_⟩⟩
      · rw [hBridgeExt, hBridgeExt, hBridgeExt]
        have hTj := hTrip ⟨s + j.1, by have := j.2; omega⟩
        have h1 : (⟨2 * s + 2 * j.1, by have := j.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m').castSucc :=
          Fin.ext (by dsimp [spineSlot]; omega)
        have h2 : (⟨2 * s + (2 * j.1 + 1), by have := j.2; omega⟩ : Fin (2 * m' + 1)) = midSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m') :=
          Fin.ext (by dsimp [midSlot]; omega)
        have h3 : (⟨2 * s + (2 * j.1 + 2), by have := j.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j.1, by have := j.2; omega⟩ : Fin m').succ :=
          Fin.ext (by dsimp [spineSlot]; omega)
        rw [h1, h2, h3]; exact hTj
      · rw [hBridgeExt, hBridgeExt, hBridgeExt, hBridgeExt]
        have hDj := hDist ⟨s + j₁.1, by have := j₁.2; omega⟩ ⟨s + j₂.1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have h1 : (⟨2 * s + 2 * j₁.1, by have := j₁.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m').castSucc :=
          Fin.ext (by dsimp [spineSlot]; omega)
        have h2 : (⟨2 * s + (2 * j₁.1 + 2), by have := j₁.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j₁.1, by have := j₁.2; omega⟩ : Fin m').succ :=
          Fin.ext (by dsimp [spineSlot]; omega)
        have h3 : (⟨2 * s + 2 * j₂.1, by have := j₂.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m').castSucc :=
          Fin.ext (by dsimp [spineSlot]; omega)
        have h4 : (⟨2 * s + (2 * j₂.1 + 2), by have := j₂.2; omega⟩ : Fin (2 * m' + 1)) = spineSlot (⟨s + j₂.1, by have := j₂.2; omega⟩ : Fin m').succ :=
          Fin.ext (by dsimp [spineSlot]; omega)
        rw [h1, h2, h3, h4]; exact hDj
      · have hA := hfAct ⟨2 * s + 1 + i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega, by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hA; rw [if_pos ((hIffB i).mp hPl)] at hA; exact hA
      · have hA := hfAct ⟨2 * s + 1 + i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega, by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        have hNotPl : bridgeIsPl midPlB i ≠ true := by simp [hOp]
        unfold IsSlotActiveAt at hA; rw [if_neg (mt (hIffB i).mpr hNotPl)] at hA; exact hA
    have hPre := hPreExt.1 L le_rfl hLLeMstk x_s b hNeB midPlB cellB
      (fun i => band3RegionResCell_mem _) (fun i hF => by
        refine hLive' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega, by have := i.2; dsimp; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
        rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
        have hEven : i.1 % 2 = 0 := by omega
        unfold bridgeIsPl midPlB at hF; simp only [hEven, ↓reduceDIte] at hF
        have hMem : (⟨s + i.1 / 2, by have := i.2; omega⟩ : Fin m') ∈ P' := by
          have hEqJ : (⟨s + i.1 / 2, by have := i.2; omega⟩ : Fin m') = j := Fin.ext (by dsimp; omega)
          rwa [hEqJ]
        simp [hMem] at hF)
    have hBridgeScale : bridgeBaseScale hn M_dir RB2 k L midPlB cellB =
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
          ∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩ := by
      unfold bridgeBaseScale
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold slotWtAt; dsimp only [cellB]
      by_cases hP : bridgeIsPl midPlB i = true
      · rw [if_pos hP, if_pos ((hIffB i).mp hP)]
      · rw [if_neg hP, if_neg (mt (hIffB i).mpr hP)]
    have hCardLe : (G.filter fun f => leftOf f = g).card ≤
        (preExtRealized (bridgeFamily hn p.R0 M_dir RB2 L x_s b cellB) (bridgeIsPl midPlB) st).card := by
      rw [← Finset.card_image_of_injOn hInjM]; exact Finset.card_le_card hSubB
    exact le_trans (le_trans (Nat.cast_le.mpr hCardLe) hPre) (le_of_eq (by rw [hBridgeScale]))
  have hProdSeg : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i) *
      (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩) =
      ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
    let fL : Fin (2 * s + 1) → Fin (2 * m' + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
    let fB : Fin (2 * L - 1) → Fin (2 * m' + 1) := fun i => ⟨2 * s + 1 + i.1, by have := i.2; omega⟩
    have hEL : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin s))).image fL, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
      rw [Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fL] at this; omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIff : (∃ j ∈ P_L, i = midSlot j) ↔ (∃ j ∈ P', fL i = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · rintro ⟨j, hj, hEq⟩; have hjL : j.1 < s := by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this; have := i.2; omega
          exact ⟨⟨j.1, hjL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by have := congrArg Fin.val hEq; dsimp [fL, midSlot] at this ⊢; omega)⟩
      unfold slotWtAt; dsimp only [regL, fL]
      by_cases hP : ∃ j ∈ P_L, i = midSlot j
      · rw [if_pos hP, if_pos (hIff.mp hP)]
      · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
    have hEB : (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' (fB i)) =
        ∏ i ∈ Finset.univ.image fB, slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i :=
      (Finset.prod_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fB] at this; omega))).symm
    have hU : segFreeSlots (∅ : Finset (Fin m')) = (walkFreeSlots (∅ : Finset (Fin s))).image fL ∪ Finset.univ.image fB := by
      ext i; simp only [segFreeSlots, walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hi0, hiL⟩
        by_cases h1 : i.1 < 2 * s + 1
        · exact Or.inl ⟨⟨i.1, h1⟩, hi0, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.1 - (2 * s + 1), by have := i.2; omega⟩, Fin.ext (by dsimp [fB]; omega)⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
        · exact ⟨hx, by dsimp [fL]; have := x.2; omega⟩
        · dsimp [fB]; have := x.2; omega
    have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin s))).image fL) (Finset.univ.image fB) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      rcases Finset.mem_image.mp hi1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp hi2 with ⟨y, _, hEq⟩
      have := congrArg Fin.val hEq; dsimp [fL, fB] at this; have := x.2; omega
    rw [hU, Finset.prod_union hD, ← hEL, ← hEB]
  let bridgeBound : ℝ := ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
      ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L / ((n : ℝ) ^ 2)) *
        ∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩)
  have hRHS0 : 0 ≤ bridgeBound :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
  have hSum : (G.card : ℝ) ≤ (F_walk.card : ℝ) * bridgeBound := by
    refine le_trans (le_trans hPartL (Finset.sum_le_sum hFibL)) ?_; rw [Finset.sum_const, nsmul_eq_mul]
  have hPowC : C_w ^ (s - 1) ≤ C_w ^ (m' - 1) := pow_le_pow_right₀ hCwGe1 (by omega)
  refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hFwalkBd hRHS0)) ?_
  dsimp only [bridgeBound]
  calc _ = (C_tri * C_w ^ (s - 1)) * (save * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
          ((((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ s * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) / ((n : ℝ) ^ 2)) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin s)), slotWtAt hn M_dir RB2 k m_micro D₀ s P_L regL i) *
           (∏ i : Fin (2 * L - 1), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' ⟨2 * s + 1 + i.1, by have := i.2; omega⟩)) := by ring
    _ = (C_tri * C_w ^ (s - 1)) * (save * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0))) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ m' / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin m')), slotWtAt hn M_dir RB2 k m_micro D₀ m' P' reg' i := by
        rw [← pow_add, hsSum, hProdSeg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPowC hCtri) (by positivity)) (by positivity))
          (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)

end

section

attribute [local implicit_reducible] StkResIdx.pathLen ConResIdx.pathLen

private lemma mem_conFreeSlots_tier0_empty {n R0 M_dir m_micro D₀ M : ℕ}
    {v z : Fin n × Fin n} {T : Band3PathTemplateRes R0 M_dir m_micro D₀ M} {i : Fin (2 * M + 1)} :
    i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅ ↔ ¬ (i.1 = 0 ∨ i.1 = 2 * M) := by
  unfold conFreeSlots
  simp [Finset.mem_filter, ConResIdx.isPinnedSlot, ConResIdx.pathLen]

private lemma mem_conFreeSlots_tier1_empty {n R0 M_dir m_micro D₀ M : ℕ}
    {L₁ : Band3BdyLineIdx n} {z : Fin n × Fin n} {T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1)}
    {i : Fin (2 * (M - 1) + 1)} :
    i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ ↔ i.1 ≠ 2 * (M - 1) := by
  unfold conFreeSlots
  simp [Finset.mem_filter, ConResIdx.isPinnedSlot, ConResIdx.pathLen]

private lemma mem_conFreeSlots_tier2_empty {n R0 M_dir m_micro D₀ M : ℕ}
    {L₁ L₂ : Band3BdyLineIdx n} {T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2)}
    {i : Fin (2 * (M - 2) + 1)} :
    i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ := by
  simp [conFreeSlots, ConResIdx.isPinnedSlot]

set_option maxHeartbeats 1200000 in
/-- Helper: reversing a `ConResIdx` realization `f ↦ fun i => f i.rev` maps `conResGeo r` bijectively
    onto `conResGeo rRev` (preserving `tier0`, `tier2`, and swapping `tier1` endpoints via `geoSegResFamily`)!
    In particular, for ANY `r : ConResIdx ... M` with `M_aux + 1 ≤ M ≤ M_stk`:
    1. Peeling boundary endpoint `f 0 ∈ E_bdy` on `tier1 L₁ z` or `tier2 L₁ L₂` uses `hConPrev` at `M - 1`!
    2. Peeling collinear triple `0` on fixed line `primLinePts v w_dir` on `tier0 v z` (or triple `m - 1` on
       `tier0 v z` / `tier1 L₁ z` via reversal) uses `card_triple_fixedHighLine_le` + `hConPrev` at `M - 1`! -/
private lemma card_conRes_bdyLeft_peel_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_con C_bdy save : ℝ} (hCcon : 0 ≤ C_con) (hCbdy : 0 ≤ C_bdy) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotT0 : ∀ v z T, r ≠ .tier0 v z T)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (E_bdy : Finset (Fin n × Fin n))
    (hBdyCard : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (match r with | .tier0 _ _ _ => False | .tier1 L₁ _ _ => L = L₁ | .tier2 L₁ _ _ => L = L₁) →
      ((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts (by omega) certScheduleBaseActual.R0 M_dir hm D₀
          (r.template.region (spineSlot (0 : Fin (r.pathLen + 1)))) ∩ E_bdy).card : ℝ) ≤
        C_bdy * save * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell (r.template.region (spineSlot (0 : Fin (r.pathLen + 1)))))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (0 : Fin (r.pathLen + 1))) ∈ E_bdy).card : ℝ) ≤
      (2 * C_prev * C_bdy) * save * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_prev
  classical
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hCprevMono : (2 : ℝ) ^ (D * (2 * (M - 1) + 1)) * C_con * (600 * (24 : ℝ) ^ (M - 1) + 1) ≤ C_prev := by
    dsimp only [C_prev]
    have h1 : (2 : ℝ) ^ (D * (2 * (M - 1) + 1)) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
    have h2 : 600 * (24 : ℝ) ^ (M - 1) + 1 ≤ 600 * (24 : ℝ) ^ M + 1 := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (Nat.sub_le M 1); linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hCcon) h2 (by positivity) (by positivity)
  let F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot (0 : Fin (r.pathLen + 1))) ∈ E_bdy
  by_cases hFEmp : F = ∅
  · change (F.card : ℝ) ≤ _
    rw [hFEmp, Finset.card_empty, Nat.cast_zero]
    have hFl0 : 0 ≤ conResGeoFloor r := by
      cases r <;> unfold conResGeoFloor <;> positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hSave0) hFl0)
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFEmp
  cases r with
  | tier0 v z T => exact (hNotT0 v z T rfl).elim
  | tier1 L₁ z T =>
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    let s0 : Fin (2 * (M - 1) + 1) := spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))
    let B₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region s0) ∩ E_bdy
    have hB0Card : (B₀.card : ℝ) ≤ C_bdy * save * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) := hBdyCard L₁ hVal1 rfl
    have hPart : (F.card : ℝ) ≤ ∑ x₀ ∈ B₀, ((F.filter fun f => f s0 = x₀).card : ℝ) := by
      have hSub : F ⊆ B₀.biUnion fun x₀ => F.filter fun f => f s0 = x₀ := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
        have h0Free : s0 ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ := by
          rw [mem_conFreeSlots_tier1_empty]; simp only [s0, spineSlot, Fin.val_zero]; omega
        have h0Op : f s0 ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct s0 h0Free)
        have h0Reg := hReg s0 (by simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, s0, spineSlot, Fin.val_zero]; omega)
        exact Finset.mem_biUnion.mpr ⟨f s0,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.1⟩, h0Reg⟩, hfE⟩,
          Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ x₀ ∈ B₀, ((F.filter fun f => f s0 = x₀).card : ℝ) ≤
        C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) x₀ z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) x₀ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun x₀ hx₀ => by
      let r' : ConResIdx n p.R0 M_dir m_micro D₀ (M - 1) := .tier0 x₀ z T
      have hx0NP : x₀ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx₀).1).1).1
      have hSub : F.filter (fun f => f s0 = x₀) ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun f =>
            ∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P_old i (f i) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfx0⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
        have hx0NeZ : x₀ ≠ z := fun h => by
          have := congrArg Fin.val (hInj ((hfx0.trans h).trans hBdy.2.2.1.symm))
          dsimp [s0, spineSlot] at this; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj,
          ⟨hx0NeZ, hfx0, hBdy.2.2.1⟩,
          fun i hi => hReg i (by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, r'] at hi ⊢; rw [not_or] at hi; exact hi.2),
          fun i j hne _ => hR0 i j hne (by
            intro hBoth
            exact hne (Fin.ext (hBoth.1.trans hBoth.2.symm))),
          hTrip, hDist⟩, fun i hi => hfAct i (by
            have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * (M - 1)) := mem_conFreeSlots_tier0_empty.mp hi
            rw [mem_conFreeSlots_tier1_empty]; rw [not_or] at hi'; exact hi'.2)⟩
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm (by omega) (by omega)
        hCcon hConPrev r' ⟨hx0NP, hBdyLive.2⟩ P_old (fun i hi hNP => hLive i (by
          have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * (M - 1)) := mem_conFreeSlots_tier0_empty.mp hi
          rw [mem_conFreeSlots_tier1_empty]; rw [not_or] at hi'; exact hi'.2) hNP)
      have hFl0 : 0 ≤ conResGeoFloor r' := by unfold r' conResGeoFloor; positivity
      refine le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hU) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCprevMono hFl0)
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hSlotSplit : ∀ x₀,
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
        (∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) x₀ z T) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := fun x₀ => by
      have hIns : conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ =
          insert s0
            (conFreeSlots (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) x₀ z T) ∅) := by
        ext i; rw [mem_conFreeSlots_tier1_empty, Finset.mem_insert, mem_conFreeSlots_tier0_empty, not_or]
        constructor
        · intro hi; by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext (by dsimp [s0, spineSlot]; exact h0))
          · exact Or.inr ⟨h0, hi⟩
        · rintro (rfl | ⟨_, hi⟩)
          · simp only [s0, spineSlot, Fin.val_zero]; omega
          · exact hi
      have hNotMem : s0 ∉ conFreeSlots (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) x₀ z T) ∅ := by
        intro hs
        exact (mem_conFreeSlots_tier0_empty.mp hs) (Or.inl rfl)
      dsimp only [ConResIdx.pathLen, ConResIdx.template] at hIns ⊢
      rw [hIns]
      simp only [Finset.prod_insert hNotMem, s0, slotWtAt_spineSlot] <;> rfl
    have hFloorEq : ∀ x₀, ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) x₀ z T) =
        (1 / 2 : ℝ) * conResGeoFloor (ConResIdx.tier1 (M := M) L₁ z T) := fun x₀ => by
      dsimp only [conResGeoFloor]; rw [show M - 1 - 2 = M - 3 by omega]; ring
    have hSum : (F.card : ℝ) ≤ (B₀.card : ℝ) *
        (C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) z z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
      refine le_trans hPart ?_
      calc _ ≤ ∑ _x₀ ∈ B₀, (C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) z z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
              Finset.sum_le_sum fun x₀ hx₀ => hFib x₀ hx₀
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hRHS0 : 0 ≤ C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) z z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T) := by
        unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hFl0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hB0Card hRHS0)) ?_
    have hAlg : (C_bdy * save * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1)))))) *
        (C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) z z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        (C_prev * C_bdy) * save *
          (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) z z T)) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 1) + 1))))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) z z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
    rw [hAlg, hFloorEq z, hSlotSplit z]
    have hNN : 0 ≤ (C_prev * C_bdy) * save * conResGeoFloor (ConResIdx.tier1 (M := M) L₁ z T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 L₁ z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (M := M) L₁ z T) := by unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hSave0) hFl0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    simp only [ConResIdx.pathLen, ConResIdx.template]
    convert (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 2 by norm_num) hNN) using 1 <;> ring <;> rfl
  | tier2 L₁ L₂ T =>
    have hOldLen : (ConResIdx.tier2 (M := M) L₁ L₂ T).pathLen = M - 2 := rfl
    -- Reversing `(x₀, ..., x_{M-2})` turns `tier2 L₁ L₂` (fixed `x₀`) into `tier1 L₂ x₀` at `M - 1`!
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1.1
    let s0 : Fin (2 * (M - 2) + 1) := spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))
    let B₀ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region s0) ∩ E_bdy
    have hB0Card : (B₀.card : ℝ) ≤ C_bdy * save * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) := hBdyCard L₁ hVal1 rfl
    have hM2Eq : M - 1 - 1 = M - 2 := by omega
    have hPart : (F.card : ℝ) ≤ ∑ x₀ ∈ B₀, ((F.filter fun f => f s0 = x₀).card : ℝ) := by
      have hSub : F ⊆ B₀.biUnion fun x₀ => F.filter fun f => f s0 = x₀ := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
        have h0Free : s0 ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ := mem_conFreeSlots_tier2_empty
        have h0Op : f s0 ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old 0 _).mp (hfAct s0 h0Free)
        have h0Reg := hReg s0 not_false
        exact Finset.mem_biUnion.mpr ⟨f s0,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.2.1⟩, h0Reg⟩, hfE⟩,
          Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    let Trev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 1 - 1) :=
      { midPlaced := fun j => T.midPlaced ⟨M - 2 - 1 - j.1, by have := j.2; omega⟩
        region := fun i => T.region ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
        sig := fun i => T.sig ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ }
    let P_rev : Finset (Fin (M - 1 - 1)) := Finset.univ.filter fun j => (⟨M - 2 - 1 - j.1, by have := j.2; omega⟩ : Fin (M - 2)) ∈ P_old
    let revMap : (Fin (2 * (M - 2) + 1) → Fin n × Fin n) → (Fin (2 * (M - 1 - 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
    have hRevInj : Function.Injective revMap := fun f₁ f₂ hEq => funext fun i => by
      have h1 := congrFun hEq ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
      dsimp only [revMap] at h1
      have hIdx : (⟨2 * (M - 2) - (2 * (M - 2) - i.1), by have := i.2; omega⟩ : Fin (2 * (M - 2) + 1)) = i :=
        Fin.ext (by dsimp; have := i.2; omega)
      rwa [hIdx] at h1
    have hFib : ∀ x₀ ∈ B₀, ((F.filter fun f => f s0 = x₀).card : ℝ) ≤
        C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ x₀ Trev) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ x₀ Trev) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i := fun x₀ hx₀ => by
      let r' : ConResIdx n p.R0 M_dir m_micro D₀ (M - 1) := .tier1 L₂ x₀ Trev
      have hNewLen : r'.pathLen = M - 1 - 1 := rfl
      have hTrevLen : (ConResIdx.tier1 (M := M - 1) L₂ x₀ Trev).pathLen = M - 1 - 1 := rfl
      have hShift (j : Fin (M - 1 - 1)) :
          (⟨M - 2 - 1 - j.1, by have := j.2; omega⟩ : Fin (M - 2)).succ =
          (⟨M - 2 - j.1, by have := j.2; omega⟩ : Fin (M - 2 + 1)) := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_mk]
        have hjLt := j.2
        omega
      have hx0NP : x₀ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx₀).1).1).1
      have hSub : (F.filter fun f => f s0 = x₀).image revMap ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun g =>
            ∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P_rev i (g i) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hfx0⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
        dsimp only [r', ConResIdx.pathLen, ConResIdx.template, ConResIdx.isPinnedSlot]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [revMap] at this; have := i₁.2; have := i₂.2; omega),
          ⟨hBdy.2.1, ?_, ?_, ?_⟩, fun i _ => ?_, fun i₁ i₂ hne _ => ?_, fun j => ?_, fun j₁ j₂ hne => ?_⟩, fun i hi => ?_⟩
        · have hEq : revMap f (spineSlot (m := M - 1 - 1) (0 : Fin ((M - 1 - 1) + 1))) =
              f (spineSlot (m := M - 2) (Fin.last (M - 2))) :=
            congrArg f (Fin.ext (by simp only [spineSlot, Fin.val_zero, Fin.val_last]; omega))
          rw [hEq]; exact hBdy.2.2.2.1
        · have hEq : revMap f (spineSlot (m := M - 1 - 1) (Fin.last (M - 1 - 1))) = f s0 :=
            congrArg f (Fin.ext (by simp only [s0, spineSlot, Fin.val_zero, Fin.val_last]; omega))
          rw [hEq]; exact hfx0
        · intro j ⟨h1, h2⟩
          apply (hBdy.2.2.2.2 ⟨M - 2 - 1 - j.1, by have := j.2; omega⟩).2
          refine ⟨?_, ?_⟩
          · have hEq : f (spineSlot (m := M - 2) (⟨M - 2 - 1 - j.1, by have := j.2; omega⟩ : Fin (M - 2)).castSucc) =
                revMap f (spineSlot (m := M - 1 - 1) j.succ) :=
              congrArg f (Fin.ext (by dsimp [spineSlot]; have := j.2; omega))
            rw [hEq]; exact h2
          · have hEq : f (spineSlot (m := M - 2) (⟨M - 2 - 1 - j.1, by have := j.2; omega⟩ : Fin (M - 2)).succ) =
                revMap f (spineSlot (m := M - 1 - 1) j.castSucc) :=
              congrArg f (Fin.ext (by dsimp [spineSlot]; have := j.2; omega))
            rw [hEq]; exact h1
        · exact hReg ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ not_false
        · exact hR0 ⟨2 * (M - 2) - i₁.1, by have := i₁.2; omega⟩ ⟨2 * (M - 2) - i₂.1, by have := i₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := i₁.2; have := i₂.2; omega)))
            (fun h => h.1)
        · have hT := hTrip ⟨M - 2 - 1 - j.1, by have := j.2; omega⟩
          have h1 : revMap f (spineSlot (m := M - 1 - 1) j.castSucc) = f (spineSlot (m := M - 2) ⟨M - 2 - j.1, by have := j.2; omega⟩) := by
            dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j.2; omega)
          have h2 : revMap f (midSlot (m := M - 1 - 1) j) = f (midSlot (m := M - 2) ⟨M - 2 - 1 - j.1, by have := j.2; omega⟩) := by
            dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega)
          have h3 : revMap f (spineSlot (m := M - 1 - 1) j.succ) = f (spineSlot (m := M - 2) ⟨M - 2 - 1 - j.1, by have := j.2; omega⟩) := by
            dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j.2; omega)
          change Collinear (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j.castSucc))) (Process.toZ (revMap f (midSlot (m := M - 1 - 1) j))) (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j.succ))) ∧ RB2 < bdyLineHeight (revMap f (spineSlot (m := M - 1 - 1) j.castSucc), revMap f (spineSlot (m := M - 1 - 1) j.succ))
          rw [h1, h2, h3]
          simp only [hShift j, Fin.castSucc] at hT
          exact ⟨(collinear_symm_123 hT.1).2.2.1, by rw [bdyLineHeight_symm]; exact hT.2⟩
        · have hD := hDist ⟨M - 2 - 1 - j₁.1, by have := j₁.2; omega⟩ ⟨M - 2 - 1 - j₂.1, by have := j₂.2; omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega)))
          have hL1 : revMap f (spineSlot (m := M - 1 - 1) j₁.castSucc) = f (spineSlot (m := M - 2) ⟨M - 2 - j₁.1, by have := j₁.2; omega⟩) := by dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j₁.2; omega)
          have hR1 : revMap f (spineSlot (m := M - 1 - 1) j₁.succ) = f (spineSlot (m := M - 2) ⟨M - 2 - 1 - j₁.1, by have := j₁.2; omega⟩) := by dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j₁.2; omega)
          have hL2 : revMap f (spineSlot (m := M - 1 - 1) j₂.castSucc) = f (spineSlot (m := M - 2) ⟨M - 2 - j₂.1, by have := j₂.2; omega⟩) := by dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j₂.2; omega)
          have hR2 : revMap f (spineSlot (m := M - 1 - 1) j₂.succ) = f (spineSlot (m := M - 2) ⟨M - 2 - 1 - j₂.1, by have := j₂.2; omega⟩) := by dsimp [revMap]; congr 1; exact Fin.ext (by dsimp [spineSlot]; have := j₂.2; omega)
          change ¬ Collinear (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₁.castSucc))) (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₁.succ))) (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₂.castSucc))) ∨ ¬ Collinear (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₁.castSucc))) (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₁.succ))) (Process.toZ (revMap f (spineSlot (m := M - 1 - 1) j₂.succ)))
          rw [hL1, hR1, hL2, hR2]
          simp only [hShift j₁, hShift j₂, Fin.castSucc] at hD
          rcases hD with hD1 | hD2
          · exact Or.inr fun h => hD1 (by exact (collinear_symm_123 h).1)
          · exact Or.inl fun h => hD2 (by exact (collinear_symm_123 h).1)
        · have hA := hfAct ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ mem_conFreeSlots_tier2_empty
          have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ : Fin (2 * (M - 2) + 1)) = midSlot j) := by
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨M - 2 - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; have := j.2; omega)⟩
            · rintro ⟨j, hj, hEq⟩
              refine ⟨⟨M - 2 - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hEqJ : (⟨M - 2 - 1 - (M - 2 - 1 - j.1), by have := j.2; omega⟩ : Fin (M - 2)) = j := Fin.ext (by dsimp; have := j.2; omega)
                rwa [hEqJ]
              · have := congrArg Fin.val hEq; dsimp [midSlot] at this; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega)
          unfold IsSlotActiveAt at hA ⊢; dsimp only [revMap]
          by_cases hP : ∃ j ∈ P_rev, i = midSlot j
          · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
          · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm (by omega) (by omega)
        hCcon hConPrev r' ⟨hBdyLive.2, hx0NP⟩ P_rev (fun i _ hNP => by
          refine hLive ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩ mem_conFreeSlots_tier2_empty ?_
          rintro ⟨j, hj, hEq⟩; apply hNP
          refine ⟨⟨M - 2 - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hEqJ : (⟨M - 2 - 1 - (M - 2 - 1 - j.1), by have := j.2; omega⟩ : Fin (M - 2)) = j := Fin.ext (by dsimp; have := j.2; omega)
            rwa [hEqJ]
          · have := congrArg Fin.val hEq; dsimp [midSlot] at this; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega))
      have hCardLe : (F.filter fun f => f s0 = x₀).card ≤
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun g =>
            ∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P_rev i (g i)).card := by
        rw [← Finset.card_image_of_injective _ hRevInj]; exact Finset.card_le_card hSub
      have hFl0 : 0 ≤ conResGeoFloor r' := by unfold r' conResGeoFloor; positivity
      refine le_trans (le_trans (Nat.cast_le.mpr hCardLe) hU) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCprevMono hFl0)
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hProdRev : ∀ x₀,
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
        (∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ x₀ Trev) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := fun x₀ => by
      let mapI : Fin (2 * (M - 1 - 1) + 1) → Fin (2 * (M - 2) + 1) := fun i => ⟨2 * (M - 2) - i.1, by have := i.2; omega⟩
      have hImg : (conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ x₀ Trev) ∅).image mapI =
          (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅).erase s0 := by
        ext i; rw [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : x.1 ≠ 2 * (M - 1 - 1) := mem_conFreeSlots_tier1_empty.mp hx
          refine ⟨fun h => by have := congrArg Fin.val h; simp only [mapI, s0, spineSlot, Fin.val_zero] at this; omega, mem_conFreeSlots_tier2_empty⟩
        · rintro ⟨hne0, _⟩
          refine ⟨⟨2 * (M - 2) - i.1, by have := i.2; omega⟩, ?_, Fin.ext (by dsimp [mapI]; have := i.2; omega)⟩
          rw [mem_conFreeSlots_tier1_empty]; intro h; apply hne0; exact Fin.ext (by simp only [s0, spineSlot, Fin.val_zero] at h ⊢; have := i.2; omega)
      have hE : (∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ x₀ Trev) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) =
          ∏ i ∈ (conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅).erase s0,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
        rw [← hImg]
        dsimp only [ConResIdx.pathLen]
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [mapI] at this; have := a.2; have := b.2; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hTrevLen : (ConResIdx.tier1 (M := M - 1) L₂ x₀ Trev).pathLen = M - 1 - 1 := rfl
        have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, mapI i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨M - 2 - 1 - j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [mapI, midSlot]; have := j.2; omega)⟩
          · rintro ⟨j, hj, hEq⟩
            refine ⟨⟨M - 2 - 1 - j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hEqJ : (⟨M - 2 - 1 - (M - 2 - 1 - j.1), by have := j.2; omega⟩ : Fin (M - 2)) = j := Fin.ext (by dsimp; have := j.2; omega)
              rwa [hEqJ]
            · have := congrArg Fin.val hEq; dsimp [mapI, midSlot] at this; exact Fin.ext (by dsimp [midSlot]; have := j.2; omega)
        unfold slotWtAt
        simp only [hIff, Trev, mapI] <;> rfl
      rw [hE, ← slotWtAt_spineSlot hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region 0]
      exact Finset.mul_prod_erase _ _ mem_conFreeSlots_tier2_empty
    have hFloorEq : ∀ x₀, ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ x₀ Trev) =
        conResGeoFloor (ConResIdx.tier2 (M := M) L₁ L₂ T) := fun x₀ => by
      dsimp only [conResGeoFloor]
      rw [show M - 1 - 3 = M - 4 by omega]
      have h1 : (bdyLineHeight L₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (bdyLineHeight L₂ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2] <;> ring
    have hSum : (F.card : ℝ) ≤ (B₀.card : ℝ) *
        (C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ L₁.1 Trev) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) := by
      refine le_trans hPart ?_
      calc _ ≤ ∑ _x₀ ∈ B₀, (C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ L₁.1 Trev) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) :=
              Finset.sum_le_sum fun x₀ hx₀ => hFib x₀ hx₀
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hRHS0 : 0 ≤ C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ L₁.1 Trev) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i := by
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev) := by
        unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hFl0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hB0Card hRHS0)) ?_
    have hAlg : (C_bdy * save * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1)))))) *
        (C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ L₁.1 Trev) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) =
        (C_prev * C_bdy) * save *
          (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₂ L₁.1 Trev)) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region (spineSlot (0 : Fin ((M - 2) + 1))))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₂ L₁.1 Trev) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_rev Trev.region i) := by ring
    rw [hAlg, hFloorEq L₁.1, hProdRev L₁.1]
    have hNN : 0 ≤ (C_prev * C_bdy) * save * conResGeoFloor (ConResIdx.tier2 (M := M) L₁ L₂ T) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 L₁ L₂ T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hSave0) hFl0) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    simp only [ConResIdx.pathLen, ConResIdx.template]
    convert (mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 by norm_num) hNN) using 1 <;> ring <;> rfl

end

section

attribute [local implicit_reducible] StkResIdx.pathLen ConResIdx.pathLen

set_option maxHeartbeats 1200000 in
/-- Helper: peeling collinear triple `0` on a fixed high-slope line `primLinePts v w_dir` for `tier0 v z`
    (or via reversal on `tier0 v z` / `tier1 L₁ z` at the fixed right endpoint `z`) using
    `card_triple_fixedHighLine_le` + `hConPrev` at `M - 1` (ZERO `n^{+0.005 ε₀}` factor!)! -/
private lemma card_conRes_tier0Left_collinear_peel_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (v z : Fin n × Fin n) (hv : v ∉ st.placed) (hz : z ∉ st.placed)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old : Finset (Fin M))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (w_dir : Fin n × Fin n) (hvw : v ≠ w_dir) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M) ⟨1, by have := p.Maux_ge_60; omega⟩) ∈ primLinePts v w_dir).card : ℝ) ≤
      (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
  intro hn p D C_prev r
  classical
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hFl0 : 0 ≤ conResGeoFloor r := by unfold r conResGeoFloor; positivity
  let j1 : Fin (M + 1) := ⟨1, by omega⟩
  let F : Finset (Fin (2 * M + 1) → Fin n × Fin n) := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot j1) ∈ primLinePts v w_dir
  by_cases hHigh : RB2 < bdyLineHeight (v, w_dir)
  · have hCprevMono : (2 : ℝ) ^ (D * (2 * (M - 1) + 1)) * C_con * (600 * (24 : ℝ) ^ (M - 1) + 1) ≤ C_prev := by
      dsimp only [C_prev]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))) hCcon)
        (by have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (Nat.sub_le M 1); linarith) (by positivity) (by positivity)
    have h0LtM : 0 < M := by omega
    let pl0 : Bool := decide ((⟨0, h0LtM⟩ : Fin M) ∈ P_old)
    let reg2 := T.region (spineSlot j1)
    let reg1 := T.region (midSlot ⟨0, h0LtM⟩)
    let Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ∈ st.openSet ∩ primLinePts v w_dir ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg2 ∧
      (if pl0 then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ primLinePts v w_dir ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg1
    have hLive2 : paperRefinedCellIsLive p.R0 (band3RegionResCell reg2) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg2) :=
      hLive (spineSlot j1) (by rw [mem_conFreeSlots_tier0_empty]; dsimp [spineSlot, j1]; omega)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot, j1] at this; omega)
    have hLive1 : pl0 = false → paperRefinedCellIsLive p.R0 (band3RegionResCell reg1) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell reg1) := fun hF =>
      hLive (midSlot ⟨0, h0LtM⟩) (by rw [mem_conFreeSlots_tier0_empty]; dsimp [midSlot]; omega)
        (by
          rintro ⟨j, hj, hEq⟩
          have hVal : 1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          have hj0 : j = ⟨0, h0LtM⟩ := Fin.ext (by change j.1 = 0; omega)
          rw [hj0] at hj
          simp [pl0, hj] at hF)
    have hTripBd := card_triple_fixedHighLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS
      hQSlLo hMomMicro hMomBdy hvw hHigh pl0 reg2 reg1 hLive2 hLive1
    dsimp only at hTripBd
    let T_suf : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 1) :=
      { midPlaced := fun j => T.midPlaced ⟨j.1 + 1, by have := j.2; omega⟩
        region := fun i => T.region ⟨i.1 + 2, by have := i.2; omega⟩
        sig := fun i => T.sig ⟨i.1 + 2, by have := i.2; omega⟩ }
    let P_suf : Finset (Fin (M - 1)) := Finset.univ.filter fun j => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin M) ∈ P_old
    let sufMap : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * (M - 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1 + 2, by have := i.2; omega⟩
    have hPart : (F.card : ℝ) ≤ ∑ pr ∈ Trip, ((F.filter fun f => f (spineSlot j1) = pr.1 ∧ f (midSlot ⟨0, h0LtM⟩) = pr.2).card : ℝ) := by
      have hSub : F ⊆ Trip.biUnion fun pr => F.filter fun f => f (spineSlot j1) = pr.1 ∧ f (midSlot ⟨0, h0LtM⟩) = pr.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfOnL⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0, _⟩, hReg, _, hTrip, _⟩
        have h2Op : f (spineSlot j1) ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old j1 _).mp (hfAct _ (by dsimp only [r]; rw [mem_conFreeSlots_tier0_empty]; dsimp [spineSlot, j1]; omega))
        have h1St : if pl0 then f (midSlot ⟨0, h0LtM⟩) ∈ st.placed else f (midSlot ⟨0, h0LtM⟩) ∈ st.openSet := by
          have hA := (isSlotActiveAt_midSlot st P_old ⟨0, h0LtM⟩ _).mp (hfAct _ (by dsimp only [r]; rw [mem_conFreeSlots_tier0_empty]; dsimp [midSlot]; omega))
          by_cases hP : (⟨0, h0LtM⟩ : Fin M) ∈ P_old <;> simp [pl0, hP] at hA ⊢ <;> exact hA
        have h1OnL : f (midSlot ⟨0, h0LtM⟩) ∈ primLinePts v w_dir := by
          have hT0 := (hTrip ⟨0, h0LtM⟩).1
          change Collinear (Process.toZ (f (spineSlot (0 : Fin (M + 1))))) (Process.toZ (f (midSlot ⟨0, h0LtM⟩))) (Process.toZ (f (spineSlot j1))) at hT0
          rw [hf0] at hT0
          have hvNe : v ≠ f (spineSlot j1) := fun h => by
            have := congrArg Fin.val (hInj (hf0.trans h)); dsimp [spineSlot, j1] at this; omega
          have hvOn : v ∈ primLinePts v w_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
          exact mem_primLinePts_of_collinear_two hvNe hvOn hfOnL (collinear_symm_123 hT0).2.1
        refine Finset.mem_biUnion.mpr ⟨(f (spineSlot j1), f (midSlot ⟨0, h0LtM⟩)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h2Op, hfOnL⟩, hReg (spineSlot j1) (by simp [ConResIdx.isPinnedSlot, r, spineSlot, j1]; omega)⟩,
            h1St, Finset.mem_inter.mpr ⟨h1OnL, hReg (midSlot ⟨0, h0LtM⟩) (by simp [ConResIdx.isPinnedSlot, r, midSlot]; omega)⟩⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ pr ∈ Trip, ((F.filter fun f => f (spineSlot j1) = pr.1 ∧ f (midSlot ⟨0, h0LtM⟩) = pr.2).card : ℝ) ≤
        C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) pr.1 z T_suf) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) pr.1 z T_suf) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf T_suf.region i := fun pr hpr => by
      let r' : ConResIdx n p.R0 M_dir m_micro D₀ (M - 1) := .tier0 pr.1 z T_suf
      have h1NP : pr.1 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hpr).2.1).1).1
      have hInjS : Set.InjOn sufMap ((F.filter fun f => f (spineSlot j1) = pr.1 ∧ f (midSlot ⟨0, h0LtM⟩) = pr.2) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hA := Finset.mem_filter.mp hf₁; have hB := Finset.mem_filter.mp hf₂
        have hf01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA.1).1).2.2.1.2.1
        have hf02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB.1).1).2.2.1.2.1
        funext i
        by_cases h0 : i.1 = 0
        · have hi : i = spineSlot (0 : Fin (M + 1)) := Fin.ext h0; rw [hi, hf01, hf02]
        · by_cases h1 : i.1 = 1
          · have hi : i = midSlot (⟨0, h0LtM⟩ : Fin M) := Fin.ext h1; rw [hi, hA.2.2, hB.2.2]
          · have hS := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩
            dsimp only [sufMap] at hS
            have hIdx : (⟨i.1 - 2 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = i := Fin.ext (by dsimp; omega)
            rwa [hIdx] at hS
      have hSubS : (F.filter fun f => f (spineSlot j1) = pr.1 ∧ f (midSlot ⟨0, h0LtM⟩) = pr.2).image sufMap ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun g =>
            ∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P_suf i (g i) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hf2, _⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, _, hfz⟩, hReg, hR0, hTrip, hDist⟩
        have hPrNeZ : pr.1 ≠ z := fun h => by
          have := congrArg Fin.val (hInj ((hf2.trans h).trans hfz.symm))
          dsimp [spineSlot, j1] at this; omega
        have hSpSuf : ∀ (j : Fin ((M - 1) + 1)),
            sufMap f (spineSlot j) = f (spineSlot ⟨j.1 + 1, by have := j.2; omega⟩) :=
          fun j => congrArg f (Fin.ext (by dsimp [spineSlot]; omega))
        have hMidSuf : ∀ (j : Fin (M - 1)),
            sufMap f (midSlot j) = f (midSlot ⟨j.1 + 1, by have := j.2; omega⟩) :=
          fun j => congrArg f (Fin.ext (by dsimp [midSlot]; omega))
        dsimp only [r', ConResIdx.pathLen, ConResIdx.template, ConResIdx.isPinnedSlot]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [sufMap] at this; omega),
          ⟨hPrNeZ, by convert hf2 using 2 <;> exact Fin.ext rfl,
            by convert hfz using 2 <;> exact Fin.ext (by dsimp [sufMap, spineSlot] <;> omega)⟩,
          fun i hi => by
            have hiLt : i.1 < 2 * (M - 1) + 1 := i.2
            exact hReg (⟨i.1 + 2, by omega⟩ : Fin (2 * M + 1)) (by
              dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, r, Fin.val_mk] at hi ⊢; omega),
          fun i₁ i₂ hne _ => by
            have h1 : i₁.1 < 2 * (M - 1) + 1 := i₁.2
            have h2 : i₂.1 < 2 * (M - 1) + 1 := i₂.2
            exact hR0 (⟨i₁.1 + 2, by omega⟩ : Fin (2 * M + 1)) (⟨i₂.1 + 2, by omega⟩ : Fin (2 * M + 1))
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, r, Fin.val_mk]; omega),
          fun j => by
            change Collinear (Process.toZ (sufMap f (spineSlot (m := M - 1) j.castSucc))) (Process.toZ (sufMap f (midSlot (m := M - 1) j))) (Process.toZ (sufMap f (spineSlot (m := M - 1) j.succ))) ∧ RB2 < bdyLineHeight (sufMap f (spineSlot (m := M - 1) j.castSucc), sufMap f (spineSlot (m := M - 1) j.succ))
            rw [hSpSuf j.castSucc, hMidSuf j, hSpSuf j.succ]
            have hjLt : j.1 < M - 1 := j.2
            simpa only [spineSlot, midSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Nat.add_assoc] using
              hTrip (⟨j.1 + 1, by omega⟩ : Fin M),
          fun j₁ j₂ hne => by
            change ¬ Collinear (Process.toZ (sufMap f (spineSlot (m := M - 1) j₁.castSucc))) (Process.toZ (sufMap f (spineSlot (m := M - 1) j₁.succ))) (Process.toZ (sufMap f (spineSlot (m := M - 1) j₂.castSucc))) ∨ ¬ Collinear (Process.toZ (sufMap f (spineSlot (m := M - 1) j₁.castSucc))) (Process.toZ (sufMap f (spineSlot (m := M - 1) j₁.succ))) (Process.toZ (sufMap f (spineSlot (m := M - 1) j₂.succ)))
            rw [hSpSuf j₁.castSucc, hSpSuf j₁.succ, hSpSuf j₂.castSucc, hSpSuf j₂.succ]
            have h1 : j₁.1 < M - 1 := j₁.2
            have h2 : j₂.1 < M - 1 := j₂.2
            simpa only [spineSlot, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Nat.add_assoc] using
              hDist (⟨j₁.1 + 1, by omega⟩ : Fin M) (⟨j₂.1 + 1, by omega⟩ : Fin M)
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩
        have hiLt : i.1 < 2 * (M - 1) + 1 := i.2
        have hA := hfAct (⟨i.1 + 2, by omega⟩ : Fin (2 * M + 1)) (by
          have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * (M - 1)) := mem_conFreeSlots_tier0_empty.mp hi
          dsimp only [r]; rw [mem_conFreeSlots_tier0_empty]; simp only [Fin.val_mk]; omega)
        have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1 + 2, by have := i.2; omega⟩ : Fin (2 * M + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
            refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hEqJ : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
            rwa [hEqJ]
        unfold IsSlotActiveAt at hA ⊢; dsimp only [sufMap]
        by_cases hP : ∃ j ∈ P_suf, i = midSlot j
        · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
        · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm (by omega) (by omega)
        hCcon hConPrev r' ⟨h1NP, hz⟩ P_suf (fun i hi hNP => by
          have hiLt : i.1 < 2 * (M - 1) + 1 := i.2
          refine hLive (⟨i.1 + 2, by omega⟩ : Fin (2 * M + 1)) (by
            have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * (M - 1)) := mem_conFreeSlots_tier0_empty.mp hi
            rw [mem_conFreeSlots_tier0_empty]; simp only [Fin.val_mk]; omega) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this
          refine hNP ⟨⟨j.1 - 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hEqJ : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
          rwa [hEqJ])
      have hCardLe := (Finset.card_image_of_injOn hInjS).symm.le.trans (Finset.card_le_card hSubS)
      have hFl0' : 0 ≤ conResGeoFloor r' := by unfold r' conResGeoFloor; positivity
      refine le_trans (le_trans (Nat.cast_le.mpr hCardLe) hU) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCprevMono hFl0')
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hFloorEq : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) v z T_suf) =
        conResGeoFloor r := by
      dsimp only [r, conResGeoFloor]; rw [show M - 2 = (M - 1 - 2) + 1 by omega, pow_succ]; ring
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) *
        (if pl0 then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) *
        (∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) v z T_suf) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf T_suf.region i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
      let fS : Fin (2 * (M - 1) + 1) → Fin (2 * M + 1) := fun i => ⟨i.1 + 2, by have := i.2; omega⟩
      have hES : (∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf T_suf.region i) =
          ∏ i ∈ (conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅).image fS,
            slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
        dsimp only [ConResIdx.pathLen]
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fS] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P_suf, i = midSlot j) ↔ (∃ j ∈ P_old, fS i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1 + 1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by dsimp [fS, midSlot]; omega)⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [fS, midSlot] at this
            refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            have hEqJ : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
            rwa [hEqJ]
        unfold slotWtAt; dsimp only [T_suf, fS]
        by_cases hP : ∃ j ∈ P_suf, i = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hU : conFreeSlots r ∅ = {spineSlot j1, midSlot ⟨0, h0LtM⟩} ∪
          (conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅).image fS := by
        ext i; dsimp only [r]
        rw [mem_conFreeSlots_tier0_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, not_or]
        constructor
        · intro ⟨hi0, hiL⟩
          by_cases h1 : i.1 = 1
          · exact Or.inl (Or.inr (Fin.ext (by dsimp [midSlot]; omega)))
          · by_cases h2 : i.1 = 2
            · exact Or.inl (Or.inl (Fin.ext (by dsimp [spineSlot, j1]; omega)))
            · have hiLt : i.1 < 2 * M + 1 := i.isLt
              exact Or.inr ⟨⟨i.1 - 2, by omega⟩, mem_conFreeSlots_tier0_empty.mpr (by dsimp; omega), Fin.ext (by dsimp [fS]; omega)⟩
        · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
          · dsimp [spineSlot, j1]; omega
          · dsimp [midSlot]; omega
          · have hx' : ¬ (x.1 = 0 ∨ x.1 = 2 * (M - 1)) := mem_conFreeSlots_tier0_empty.mp hx
            dsimp [fS]; omega
      have hDisjU : Disjoint ({spineSlot j1, midSlot ⟨0, h0LtM⟩} : Finset (Fin (2 * M + 1)))
          ((conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅).image fS) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
        rcases Finset.mem_image.mp hi2 with ⟨x, hx, hEq⟩
        have hx0 : x.1 ≠ 0 := by
          have hx' := mem_conFreeSlots_tier0_empty.mp hx
          rw [not_or] at hx'; exact hx'.1
        rcases Finset.mem_insert.mp hi1 with rfl | hM
        · have := congrArg Fin.val hEq; dsimp [fS, spineSlot, j1] at this; omega
        · have := Finset.mem_singleton.mp hM; subst this; have := congrArg Fin.val hEq; dsimp [fS, midSlot] at this; omega
      have hNe12 : (spineSlot j1 : Fin (2 * M + 1)) ≠ midSlot ⟨0, h0LtM⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot, j1] at this; omega
      have hW2 : concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) =
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region (spineSlot j1) :=
        (slotWtAt_spineSlot _ _ _ _ _ _ _ _ _ _).symm
      have hW1 : (if pl0 then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) =
          slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region (midSlot ⟨0, h0LtM⟩) := by
        rw [slotWtAt_midSlot]; dsimp only [pl0, reg1]; simp
      dsimp only [ConResIdx.pathLen, r] at hU ⊢
      rw [hU]
      simp only [Finset.prod_union hDisjU, Finset.prod_pair hNe12, ← hES, ← hW2, ← hW1] <;> rfl
    let fiberBound : ℝ := C_prev * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) v z T_suf) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf T_suf.region i
    have hRHS0 : 0 ≤ fiberBound := by
      have hFl0' : 0 ≤ conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) v z T_suf) := by
        unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hFl0') (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hSum : (F.card : ℝ) ≤ (Trip.card : ℝ) * fiberBound := by
      refine le_trans hPart ?_
      calc _ ≤ ∑ _pr ∈ Trip, fiberBound := Finset.sum_le_sum fun pr hpr => hFib pr hpr
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hTripBd hRHS0)) (le_of_eq ?_)
    dsimp only [fiberBound]
    calc _ = (4096 * C_prev) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) v z T_suf)) *
            (concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg2) *
              (if pl0 then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg1)) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier0 (M := M - 1) v z T_suf) ∅,
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_suf T_suf.region i) := by ring
      _ = _ := by rw [hFloorEq, hProdEq]
  · -- If `bdyLineHeight (v, w_dir) ≤ RB2`, then `F` is EMPTY (since `f 2 ∈ primLinePts v w_dir` contradicts `RB2 < bdyLineHeight (v, f 2)`)!
    have hEmp : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfOnL⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, ⟨_, hf0, _⟩, _, _, hTrip, _⟩
      have hGt := (hTrip (⟨0, by omega⟩ : Fin M)).2
      change RB2 < bdyLineHeight (f (spineSlot (0 : Fin (M + 1))), f (spineSlot j1)) at hGt
      rw [hf0] at hGt
      have hvNe : v ≠ f (spineSlot j1) := fun h => by
        have := congrArg Fin.val (hInj (hf0.trans h)); dsimp [spineSlot, j1] at this; omega
      have hEqH := bdyLineHeight_eq_of_collinear_ne hvw hvNe (Finset.mem_filter.mp hfOnL).2
      omega
    change (F.card : ℝ) ≤ _
    rw [hEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) (by positivity)) hFl0)
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)

set_option maxHeartbeats 1200000 in
/-- Helper: symmetric `tier1` right-endpoint (`z`) collinear peel using `card_triple_fixedHighLine_le`
    + `hConPrev` on `tier1 L₁ x_{M-2}` at `M - 1` (ZERO `n^{+0.005 ε₀}` factor!)! -/
private lemma card_conRes_tier1Right_collinear_peel_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n)
    (hL1Live : (st.placed ∩ bdyLinePts L₁).card < 2) (hz : z ∉ st.placed)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 1))
    (P_old : Finset (Fin (M - 1)))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (w_dir : Fin n × Fin n) (hzw : z ≠ w_dir) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M - 1) ⟨M - 2, by have := p.Maux_ge_60; omega⟩) ∈ primLinePts z w_dir).card : ℝ) ≤
      (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
  intro hn p D C_prev r
  classical
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  have hM2Eq : M - 1 - 1 = M - 2 := by omega
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hFl0 : 0 ≤ conResGeoFloor r := by unfold r conResGeoFloor; positivity
  let jM2 : Fin ((M - 1) + 1) := ⟨M - 2, by omega⟩
  let F : Finset (Fin (2 * (M - 1) + 1) → Fin n × Fin n) := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot jM2) ∈ primLinePts z w_dir
  by_cases hHigh : RB2 < bdyLineHeight (z, w_dir)
  · have hCprevMono : (2 : ℝ) ^ (D * (2 * (M - 1) + 1)) * C_con * (600 * (24 : ℝ) ^ (M - 1) + 1) ≤ C_prev := by
      dsimp only [C_prev]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))) hCcon)
        (by have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) (Nat.sub_le M 1); linarith) (by positivity) (by positivity)
    have hM2Lt : M - 2 < M - 1 := by omega
    let plL : Bool := decide ((⟨M - 2, hM2Lt⟩ : Fin (M - 1)) ∈ P_old)
    let regS := T.region (spineSlot jM2)
    let regM := T.region (midSlot ⟨M - 2, hM2Lt⟩)
    let Trip := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ∈ st.openSet ∩ primLinePts z w_dir ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regS ∧
      (if plL then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
      pr.2 ∈ primLinePts z w_dir ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regM
    have hLiveS : paperRefinedCellIsLive p.R0 (band3RegionResCell regS) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell regS) :=
      hLive (spineSlot jM2) (by rw [mem_conFreeSlots_tier1_empty]; dsimp [spineSlot, jM2]; omega)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot, jM2] at this; omega)
    have hLiveM : plL = false → paperRefinedCellIsLive p.R0 (band3RegionResCell regM) ∧
        k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell regM) := fun hF =>
      hLive (midSlot ⟨M - 2, hM2Lt⟩) (by rw [mem_conFreeSlots_tier1_empty]; dsimp [midSlot]; omega)
        (by
          rintro ⟨j, hj, hEq⟩
          have hVal : 2 * (M - 2) + 1 = 2 * j.1 + 1 := congrArg Fin.val hEq
          have hjE : j = ⟨M - 2, hM2Lt⟩ := Fin.ext (by change j.1 = M - 2; omega)
          rw [hjE] at hj
          simp [plL, hj] at hF)
    have hTripBd := card_triple_fixedHighLine_le (by omega) hRB2 hRB2LeR hRLeN hm hmRB2LeN hInv hHS
      hQSlLo hMomMicro hMomBdy hzw hHigh plL regS regM hLiveS hLiveM
    dsimp only at hTripBd
    let T_pre : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (M - 1 - 1) :=
      { midPlaced := fun j => T.midPlaced ⟨j.1, by have := j.2; omega⟩
        region := fun i => T.region ⟨i.1, by have := i.2; omega⟩
        sig := fun i => T.sig ⟨i.1, by have := i.2; omega⟩ }
    let P_pre : Finset (Fin (M - 1 - 1)) := Finset.univ.filter fun j => (⟨j.1, by have := j.2; omega⟩ : Fin (M - 1)) ∈ P_old
    let preMap : (Fin (2 * (M - 1) + 1) → Fin n × Fin n) → (Fin (2 * (M - 1 - 1) + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by have := i.2; omega⟩
    have hPart : (F.card : ℝ) ≤ ∑ pr ∈ Trip, ((F.filter fun f => f (spineSlot jM2) = pr.1 ∧ f (midSlot ⟨M - 2, hM2Lt⟩) = pr.2).card : ℝ) := by
      have hSub : F ⊆ Trip.biUnion fun pr => F.filter fun f => f (spineSlot jM2) = pr.1 ∧ f (midSlot ⟨M - 2, hM2Lt⟩) = pr.2 := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfOnL⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, _, hTrip, _⟩
        have hSOp : f (spineSlot jM2) ∈ st.openSet :=
          (isSlotActiveAt_spineSlot st P_old jM2 _).mp (hfAct _ (by dsimp only [r]; rw [mem_conFreeSlots_tier1_empty]; dsimp [spineSlot, jM2]; omega))
        have hMSt : if plL then f (midSlot ⟨M - 2, hM2Lt⟩) ∈ st.placed else f (midSlot ⟨M - 2, hM2Lt⟩) ∈ st.openSet := by
          have hA := (isSlotActiveAt_midSlot st P_old ⟨M - 2, hM2Lt⟩ _).mp (hfAct _ (by dsimp only [r]; rw [mem_conFreeSlots_tier1_empty]; dsimp [midSlot]; omega))
          by_cases hP : (⟨M - 2, hM2Lt⟩ : Fin (M - 1)) ∈ P_old <;> simp [plL, hP] at hA ⊢ <;> exact hA
        have hMOnL : f (midSlot ⟨M - 2, hM2Lt⟩) ∈ primLinePts z w_dir := by
          have hTL := (hTrip ⟨M - 2, hM2Lt⟩).1
          have hfZ : f (spineSlot (Fin.last (M - 1))) = z := hBdy.2.2.1
          have hSuf : (⟨M - 2, hM2Lt⟩ : Fin (M - 1)).succ = Fin.last (M - 1) := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
          change Collinear (Process.toZ (f (spineSlot jM2))) (Process.toZ (f (midSlot ⟨M - 2, hM2Lt⟩))) (Process.toZ (f (spineSlot (⟨M - 2, hM2Lt⟩ : Fin (M - 1)).succ))) at hTL
          rw [hSuf, hfZ] at hTL
          have hzNe : z ≠ f (spineSlot jM2) := fun h => by
            have := congrArg Fin.val (hInj (hfZ.trans h)); dsimp [spineSlot, jM2] at this; omega
          have hzOn : z ∈ primLinePts z w_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
          exact mem_primLinePts_of_collinear_two hzNe hzOn hfOnL (collinear_symm_123 hTL).2.2.2.2
        refine Finset.mem_biUnion.mpr ⟨(f (spineSlot jM2), f (midSlot ⟨M - 2, hM2Lt⟩)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hSOp, hfOnL⟩, hReg (spineSlot jM2) (by simp [ConResIdx.isPinnedSlot, r, spineSlot, jM2]; omega)⟩,
            hMSt, Finset.mem_inter.mpr ⟨hMOnL, hReg (midSlot ⟨M - 2, hM2Lt⟩) (by simp [ConResIdx.isPinnedSlot, r, midSlot]; omega)⟩⟩,
          Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hFib : ∀ pr ∈ Trip, ((F.filter fun f => f (spineSlot jM2) = pr.1 ∧ f (midSlot ⟨M - 2, hM2Lt⟩) = pr.2).card : ℝ) ≤
        C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ pr.1 T_pre) *
          ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ pr.1 T_pre) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_pre T_pre.region i := fun pr hpr => by
      let r' : ConResIdx n p.R0 M_dir m_micro D₀ (M - 1) := .tier1 L₁ pr.1 T_pre
      have h1NP : pr.1 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hpr).2.1).1).1
      have hInjP : Set.InjOn preMap ((F.filter fun f => f (spineSlot jM2) = pr.1 ∧ f (midSlot ⟨M - 2, hM2Lt⟩) = pr.2) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hA := Finset.mem_filter.mp hf₁; have hB := Finset.mem_filter.mp hf₂
        have hfZ1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA.1).1).2.2.1.2.2.1
        have hfZ2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB.1).1).2.2.1.2.2.1
        funext i
        by_cases hLt : i.1 < 2 * (M - 1 - 1) + 1
        · have := congrFun hEq ⟨i.1, hLt⟩; simpa [preMap] using this
        · by_cases hM1 : i.1 = 2 * (M - 2) + 1
          · have hi : i = midSlot ⟨M - 2, hM2Lt⟩ := Fin.ext (by dsimp [midSlot]; omega); rw [hi, hA.2.2, hB.2.2]
          · have hi : i = spineSlot (Fin.last (M - 1)) := Fin.ext (by dsimp [spineSlot]; have := i.2; omega); rw [hi, hfZ1, hfZ2]
      have hSubP : (F.filter fun f => f (spineSlot jM2) = pr.1 ∧ f (midSlot ⟨M - 2, hM2Lt⟩) = pr.2).image preMap ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r').filter fun g =>
            ∀ i ∈ conFreeSlots r' ∅, IsSlotActiveAt st P_pre i (g i) := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hfS, _⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
        dsimp only [r', ConResIdx.pathLen, ConResIdx.template, ConResIdx.isPinnedSlot]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp [preMap] at this; omega),
          ⟨hBdy.1, hBdy.2.1, by convert hfS using 2; dsimp [preMap, spineSlot, jM2]; exact Fin.ext (by dsimp; omega),
           fun j => hBdy.2.2.2 ⟨j.1, by have := j.2; omega⟩⟩,
          fun i _ => by
            have hiLt : i.1 < 2 * (M - 1 - 1) + 1 := i.2
            exact hReg (⟨i.1, by omega⟩ : Fin (2 * (M - 1) + 1)) (by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, r, Fin.val_mk]; omega),
          fun i₁ i₂ hne _ => by
            have h1 : i₁.1 < 2 * (M - 1 - 1) + 1 := i₁.2
            have h2 : i₂.1 < 2 * (M - 1 - 1) + 1 := i₂.2
            exact hR0 (⟨i₁.1, by omega⟩ : Fin (2 * (M - 1) + 1)) (⟨i₂.1, by omega⟩ : Fin (2 * (M - 1) + 1))
              (fun h => hne (Fin.ext (congrArg (fun i : Fin (2 * (M - 1) + 1) => i.1) h)))
              (by dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, r, Fin.val_mk]; omega),
          fun j => by
            have hjLt : j.1 < M - 1 - 1 := j.2
            exact hTrip (⟨j.1, by omega⟩ : Fin (M - 1)),
          fun j₁ j₂ hne => by
            have h1 : j₁.1 < M - 1 - 1 := j₁.2
            have h2 : j₂.1 < M - 1 - 1 := j₂.2
            exact hDist (⟨j₁.1, by omega⟩ : Fin (M - 1)) (⟨j₂.1, by omega⟩ : Fin (M - 1))
              (fun h => hne (Fin.ext (congrArg (fun j : Fin (M - 1) => j.1) h)))⟩, fun i hi => ?_⟩
        have hiLt : i.1 < 2 * (M - 1 - 1) + 1 := i.2
        have hA := hfAct (⟨i.1, by omega⟩ : Fin (2 * (M - 1) + 1)) (by
          dsimp only [r]; rw [mem_conFreeSlots_tier1_empty]; simp only [Fin.val_mk]; omega)
        have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * (M - 1) + 1)) = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2
            exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        unfold IsSlotActiveAt at hA ⊢; dsimp only [preMap]
        by_cases hP : ∃ j ∈ P_pre, i = midSlot j
        · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
        · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
      have hU := card_conRes_unpinned_le_of_conTierBound hn8 hRB2 hRB2LeR hRLeN hm (by omega) (by omega)
        hCcon hConPrev r' ⟨hL1Live, h1NP⟩ P_pre (fun i _ hNP => by
          have hiLt : i.1 < 2 * (M - 1 - 1) + 1 := i.2
          refine hLive (⟨i.1, by omega⟩ : Fin (2 * (M - 1) + 1)) (by
            rw [mem_conFreeSlots_tier1_empty]; simp only [Fin.val_mk]; omega) ?_
          rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [midSlot] at this; have := i.2
          exact hNP ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩)
      have hCardLe := (Finset.card_image_of_injOn hInjP).symm.le.trans (Finset.card_le_card hSubP)
      have hFl0' : 0 ≤ conResGeoFloor r' := by unfold r' conResGeoFloor; positivity
      refine le_trans (le_trans (Nat.cast_le.mpr hCardLe) hU) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCprevMono hFl0')
        (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hFloorEq : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ z T_pre) =
        conResGeoFloor r := by
      dsimp only [r, conResGeoFloor]; rw [show M - 3 = (M - 1 - 3) + 1 by omega, pow_succ]; ring
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell regS) *
        (if plL then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regM)) *
        (∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ z T_pre) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_pre T_pre.region i) =
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      let fP : Fin (2 * (M - 1 - 1) + 1) → Fin (2 * (M - 1) + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
      have hEP : (∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_pre T_pre.region i) =
          ∏ i ∈ (conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅).image fP,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
        dsimp only [ConResIdx.pathLen]
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fP] at this; omega))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIff : (∃ j ∈ P_pre, i = midSlot j) ↔ (∃ j ∈ P_old, fP i = midSlot j) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
          · rintro ⟨j, hj, hEq⟩; have := congrArg Fin.val hEq; dsimp [fP, midSlot] at this; have := i.2
            exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        unfold slotWtAt; dsimp only [T_pre, fP]
        by_cases hP : ∃ j ∈ P_pre, i = midSlot j
        · rw [if_pos hP, if_pos (hIff.mp hP)]
        · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
      have hU : conFreeSlots r ∅ = {spineSlot jM2, midSlot ⟨M - 2, hM2Lt⟩} ∪
          (conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅).image fP := by
        ext i; dsimp only [r]
        rw [mem_conFreeSlots_tier1_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro hiL
          by_cases h1 : i.1 = 2 * (M - 2)
          · exact Or.inl (Or.inl (Fin.ext (by dsimp [spineSlot, jM2]; omega)))
          · by_cases h2 : i.1 = 2 * (M - 2) + 1
            · exact Or.inl (Or.inr (Fin.ext (by dsimp [midSlot]; omega)))
            · have hiLt : i.1 < 2 * (M - 1) + 1 := i.isLt
              exact Or.inr ⟨⟨i.1, by omega⟩, mem_conFreeSlots_tier1_empty.mpr (by dsimp; omega), Fin.ext rfl⟩
        · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
          · dsimp [spineSlot, jM2]; omega
          · dsimp [midSlot]; omega
          · dsimp [fP]; have := x.2; omega
      have hDisjU : Disjoint ({spineSlot jM2, midSlot ⟨M - 2, hM2Lt⟩} : Finset (Fin (2 * (M - 1) + 1)))
          ((conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅).image fP) := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
        rcases Finset.mem_image.mp hi2 with ⟨x, hx, hEq⟩
        have hxL : x.1 ≠ 2 * (M - 1 - 1) := mem_conFreeSlots_tier1_empty.mp hx
        rcases Finset.mem_insert.mp hi1 with rfl | hM
        · have := congrArg Fin.val hEq; dsimp [fP, spineSlot, jM2] at this; have := x.2; omega
        · have := Finset.mem_singleton.mp hM; subst this; have := congrArg Fin.val hEq; dsimp [fP, midSlot] at this; have := x.2; omega
      have hNe12 : (spineSlot jM2 : Fin (2 * (M - 1) + 1)) ≠ midSlot ⟨M - 2, hM2Lt⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp [spineSlot, midSlot, jM2] at this; omega
      have hWS : concreteQSlCell hn M_dir RB2 k (band3RegionResCell regS) =
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (spineSlot jM2) :=
        (slotWtAt_spineSlot _ _ _ _ _ _ _ _ _ _).symm
      have hWM : (if plL then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regM)) =
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region (midSlot ⟨M - 2, hM2Lt⟩) := by
        rw [slotWtAt_midSlot]; dsimp only [plL, regM]; simp
      dsimp only [ConResIdx.pathLen, r] at hU ⊢
      rw [hU]
      simp only [Finset.prod_union hDisjU, Finset.prod_pair hNe12, ← hEP, ← hWS, ← hWM] <;> rfl
    let fiberBound : ℝ := C_prev * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ z T_pre) *
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_pre T_pre.region i
    have hRHS0 : 0 ≤ fiberBound := by
      have hFl0' : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ z T_pre) := by
        unfold conResGeoFloor; positivity
      exact mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) hFl0') (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hSum : (F.card : ℝ) ≤ (Trip.card : ℝ) * fiberBound := by
      refine le_trans hPart ?_
      calc _ ≤ ∑ _pr ∈ Trip, fiberBound := Finset.sum_le_sum fun pr hpr => hFib pr hpr
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (le_trans hSum (mul_le_mul_of_nonneg_right hTripBd hRHS0)) (le_of_eq ?_)
    dsimp only [fiberBound]
    calc _ = (4096 * C_prev) * (1 / (RB2 : ℝ)) *
            (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) (R0 := p.R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M - 1) L₁ z T_pre)) *
            (concreteQSlCell hn M_dir RB2 k (band3RegionResCell regS) *
              (if plL then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regM)) *
              ∏ i ∈ conFreeSlots (ConResIdx.tier1 (M := M - 1) L₁ z T_pre) ∅,
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1 - 1) P_pre T_pre.region i) := by ring
      _ = _ := by rw [hFloorEq, hProdEq]
  · have hEmp : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfOnL⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, _, _, hTrip, _⟩
      have hGt := (hTrip (⟨M - 2, by omega⟩ : Fin (M - 1))).2
      have hfZ : f (spineSlot (Fin.last (M - 1))) = z := hBdy.2.2.1
      have hSuf : (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = Fin.last (M - 1) := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
      change RB2 < bdyLineHeight (f (spineSlot jM2), f (spineSlot (⟨M - 2, by omega⟩ : Fin (M - 1)).succ)) at hGt
      rw [hSuf, hfZ, bdyLineHeight_symm] at hGt
      have hzNe : z ≠ f (spineSlot jM2) := fun h => by
        have := congrArg Fin.val (hInj (hfZ.trans h)); dsimp [spineSlot, jM2] at this; omega
      have hEqH := bdyLineHeight_eq_of_collinear_ne hzw hzNe (Finset.mem_filter.mp hfOnL).2
      omega
    change (F.card : ℝ) ≤ _
    rw [hEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_prev]; positivity) (by positivity)) hFl0)
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)

end

section

attribute [local implicit_reducible] StkResIdx.pathLen ConResIdx.pathLen

private lemma mem_conFreeSlots_empty {n R0 M_dir m_micro D₀ M : ℕ}
    {r : ConResIdx n R0 M_dir m_micro D₀ M} {i : Fin (2 * r.pathLen + 1)} :
    i ∈ conFreeSlots r ∅ ↔ ¬ r.isPinnedSlot i := by
  unfold conFreeSlots
  simp [Finset.mem_filter]

private lemma mem_segFreeSlots_empty {m : ℕ} {i : Fin (2 * m + 1)} :
    i ∈ segFreeSlots (∅ : Finset (Fin m)) ↔ i.1 ≠ 0 ∧ i.1 ≠ 2 * m := by
  unfold segFreeSlots
  simp [Finset.mem_filter]

set_option maxHeartbeats 1200000 in
/-- Helper 0 for `card_conBase_lineOrBlock_pin_le`: lift ANY per-endpoint `(a, b)` segment bound
    to the full 3-tier `ConResIdx` sum (`tier0`, `tier1`, `tier2`). -/
private lemma card_conRes_sumEndpoints_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_tri saveOut : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSaveOut0 : 0 ≤ saveOut)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (G : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n))
    (hGSub : G ⊆ (conResGeo (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter
      (fun f => ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)))
    (hPerAB : ∀ (a b : Fin n × Fin n), a ∉ st.placed → b ∉ st.placed →
      ((G.filter fun f => f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b).card : ℝ) ≤
        (C_tri * (max 64 C_stk1) ^ (r.pathLen - 1)) * saveOut *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.pathLen / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)),
            slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i) :
    (G.card : ℝ) ≤
      (4096 * C_tri * (max 64 C_stk1) ^ M) * saveOut * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅,
          slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  classical
  let hn : 0 < n := by omega
  let p := certScheduleBaseActual
  let C_w : ℝ := max 64 C_stk1
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) :=
      le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := le_trans zero_le_one hLogGe1
  have hTau1 : (1 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := one_le_tauMax_of_pos (by nlinarith)
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCw0 : 0 ≤ C_w := le_trans zero_le_one hCwGe1
  by_cases hGE : G = ∅
  · rw [hGE, Finset.card_empty, Nat.cast_zero]
    have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
    have hW0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
      Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hW0
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGE
  cases r with
  | tier0 v z T =>
    have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by unfold conResGeoFloor; positivity
    have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
        slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
    have hCwPow : C_w ^ (M - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hEq : G = G.filter fun f =>
        f (spineSlot (m := M) (0 : Fin (M + 1))) = v ∧ f (spineSlot (m := M) (Fin.last M)) = z := by
      ext f; simp only [Finset.mem_filter]
      constructor
      · intro hf; exact ⟨hf, (Finset.mem_filter.mp (Finset.mem_filter.mp (hGSub hf)).1).2.2.1.2⟩
      · exact fun h => h.1
    have hP : ((G.filter fun f =>
          f (spineSlot (m := M) (0 : Fin (M + 1))) = v ∧ f (spineSlot (m := M) (Fin.last M)) = z).card : ℝ) ≤
        (C_tri * C_w ^ (M - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin M)), slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
      hPerAB v z hBdyLive.1 hBdyLive.2
    have hSegEq : segFreeSlots (∅ : Finset (Fin M)) = conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅ := by
      ext i; rw [mem_segFreeSlots_empty, mem_conFreeSlots_tier0_empty, not_or]
    rw [hSegEq] at hP
    have hFlCmp : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) ≤
        conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by
      have hSimpl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2) =
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by
        have hPow : M = (M - 2) + 2 := by omega
        conv_lhs => rw [hPow, pow_add]
        rw [div_eq_iff (pow_ne_zero 2 hnPos.ne')]
        ring
      rw [hSimpl]; dsimp only [conResGeoFloor]
      have hP0 : 0 ≤ ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) := by positivity
      have hEqR : 500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) =
          (500 * (tauMax (4 * n ^ 2) : ℝ)) *
            (((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2)) := by ring
      rw [hEqR]; nlinarith
    calc (G.card : ℝ)
        = ((G.filter fun f =>
            f (spineSlot (m := M) (0 : Fin (M + 1))) = v ∧ f (spineSlot (m := M) (Fin.last M)) = z).card : ℝ) := by
            rw [← hEq]
      _ ≤ (C_tri * C_w ^ (M - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ M / ((n : ℝ) ^ 2)) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := hP
      _ ≤ (C_tri * C_w ^ (M - 1)) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
            refine mul_le_mul_of_nonneg_right ?_ hWProd0
            exact mul_le_mul_of_nonneg_left hFlCmp (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0)
      _ ≤ (C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSaveOut0) hFl0) hWProd0
            exact mul_le_mul_of_nonneg_left hCwPow hCtri
      _ ≤ (4096 * C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
            have hNN : 0 ≤ (C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0) hFl0) hWProd0
            linarith
  | tier1 L₁ z T =>
    have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) := by unfold conResGeoFloor; positivity
    have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
        slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
    have hCwPow : C_w ^ (M - 1 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hPerAB' : ∀ a b : Fin n × Fin n, a ∉ st.placed → b ∉ st.placed →
        ((G.filter fun f =>
          f (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))) = a ∧
          f (spineSlot (m := M - 1) (Fin.last (M - 1))) = b).card : ℝ) ≤
        (C_tri * C_w ^ (M - 1 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))),
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := hPerAB
    let s0 : Fin (2 * (M - 1) + 1) := spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hGSub hf₀)).1).2.2.1.1
    let A₁ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region s0)
    have hs0Free : s0 ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ := by
      rw [mem_conFreeSlots_tier1_empty]; simp only [s0, spineSlot, Fin.val_zero]; omega
    have hL0 := hLive s0 hs0Free (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [s0, spineSlot, midSlot, Fin.val_zero] at this; omega)
    have hA1Card : (A₁.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) :=
      open_bdyLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hVal1 (T.region s0) hL0.1 hL0.2
    have hSubA : G ⊆ A₁.biUnion fun a => G.filter fun f =>
        f s0 = a ∧ f (spineSlot (m := M - 1) (Fin.last (M - 1))) = z := by
      intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
      have h0Op : f s0 ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct s0 hs0Free)
      have h0R := hReg s0 (by simp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, s0, spineSlot, Fin.val_zero]; omega)
      exact Finset.mem_biUnion.mpr ⟨f s0, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.1⟩, h0R⟩,
        Finset.mem_filter.mpr ⟨hf, rfl, hBdy.2.2.1⟩⟩
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
      have hIns : conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅ =
          insert s0 (segFreeSlots (∅ : Finset (Fin (M - 1)))) := by
        ext i; rw [mem_conFreeSlots_tier1_empty, Finset.mem_insert, mem_segFreeSlots_empty]
        constructor
        · intro h
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext (by simp only [s0, spineSlot, Fin.val_zero]; exact h0))
          · exact Or.inr ⟨h0, h⟩
        · rintro (rfl | ⟨_, hL⟩)
          · simp only [s0, spineSlot, Fin.val_zero]; omega
          · exact hL
      have hNM : s0 ∉ segFreeSlots (∅ : Finset (Fin (M - 1))) := by
        rw [mem_segFreeSlots_empty]; simp only [s0, spineSlot, Fin.val_zero]; omega
      dsimp only [ConResIdx.pathLen, ConResIdx.template] at hIns ⊢
      rw [hIns]
      simp only [Finset.prod_insert hNM, s0, slotWtAt_spineSlot] <;> rfl
    have hFlCmp : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) ≤
        conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) := by
      have hSimpl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2) =
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3) := by
        rw [show M - 1 = (M - 3) + 2 by omega, pow_add, div_eq_iff (pow_ne_zero 2 hnPos.ne')]; ring
      rw [hSimpl]; dsimp only [conResGeoFloor]
      have hP0 : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3) := by positivity
      have hEqL : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
          (((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) =
          192 * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by ring
      have hEqR : (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * 500 * (tauMax (4 * n ^ 2) : ℝ) *
          (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3) =
          (1000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 3)) := by ring
      rw [hEqL, hEqR]; nlinarith
    have hSum : (G.card : ℝ) ≤ (A₁.card : ℝ) * ((C_tri * C_w ^ (M - 1 - 1)) * saveOut *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by
      have hU : (G.card : ℝ) ≤ ∑ a ∈ A₁, ((G.filter fun f =>
          f s0 = a ∧ f (spineSlot (m := M - 1) (Fin.last (M - 1))) = z).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
      calc (G.card : ℝ)
          ≤ ∑ a ∈ A₁, ((G.filter fun f =>
              f s0 = a ∧ f (spineSlot (m := M - 1) (Fin.last (M - 1))) = z).card : ℝ) := hU
        _ ≤ ∑ _a ∈ A₁, ((C_tri * C_w ^ (M - 1 - 1)) * saveOut *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))),
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) :=
            Finset.sum_le_sum fun a ha => hPerAB' a z
              (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1) hBdyLive.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hRHS0 : 0 ≤ (C_tri * C_w ^ (M - 1 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hStep := le_trans hSum (mul_le_mul_of_nonneg_right hA1Card hRHS0)
    have hRe : 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
        ((C_tri * C_w ^ (M - 1 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) =
        (C_tri * C_w ^ (M - 1 - 1)) * saveOut *
        (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2))) *
        (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 1))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i) := by ring
    rw [hRe, hProdEq] at hStep
    calc (G.card : ℝ)
        ≤ (C_tri * C_w ^ (M - 1 - 1)) * saveOut *
            (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 1) / ((n : ℝ) ^ 2))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := hStep
      _ ≤ (C_tri * C_w ^ (M - 1 - 1)) * saveOut * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
            refine mul_le_mul_of_nonneg_right ?_ hWProd0
            exact mul_le_mul_of_nonneg_left hFlCmp (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0)
      _ ≤ (C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSaveOut0) hFl0) hWProd0
            exact mul_le_mul_of_nonneg_left hCwPow hCtri
      _ ≤ (4096 * C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i := by
            have hNN : 0 ≤ (C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0) hFl0) hWProd0
            linarith
  | tier2 L₁ L₂ T =>
    have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
    have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
        slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
      Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
    have hCwPow : C_w ^ (M - 2 - 1) ≤ C_w ^ M := pow_le_pow_right₀ hCwGe1 (by omega)
    have hPerAB' : ∀ a b : Fin n × Fin n, a ∉ st.placed → b ∉ st.placed →
        ((G.filter fun f =>
          f (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) = a ∧
          f (spineSlot (m := M - 2) (Fin.last (M - 2))) = b).card : ℝ) ≤
        (C_tri * C_w ^ (M - 2 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))),
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := hPerAB
    let s0 : Fin (2 * (M - 2) + 1) := spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))
    let sL : Fin (2 * (M - 2) + 1) := spineSlot (m := M - 2) (Fin.last (M - 2))
    have hVal1 : IsValidBdyLine RB2 R_bdy L₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hGSub hf₀)).1).2.2.1.1
    have hVal2 : IsValidBdyLine RB2 R_bdy L₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hGSub hf₀)).1).2.2.1.2.1
    let A₁ := st.openSet ∩ bdyLinePts L₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region s0)
    let A₂ := st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T.region sL)
    have hs0Free : s0 ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ :=
      mem_conFreeSlots_tier2_empty
    have hsLFree : sL ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ :=
      mem_conFreeSlots_tier2_empty
    have hL0 := hLive s0 hs0Free (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [s0, spineSlot, midSlot] at this; omega)
    have hLL := hLive sL hsLFree (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [sL, spineSlot, midSlot] at this; omega)
    have hA1Card : (A₁.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) :=
      open_bdyLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hVal1 (T.region s0) hL0.1 hL0.2
    have hA2Card : (A₂.card : ℝ) ≤ 192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region sL)) :=
      open_bdyLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo hMomMicro hMomBdy
        hVal2 (T.region sL) hLL.1 hLL.2
    have hSubA : G ⊆ (A₁ ×ˢ A₂).biUnion fun ab => G.filter fun f => f s0 = ab.1 ∧ f sL = ab.2 := by
      intro f hf; rcases Finset.mem_filter.mp (hGSub hf) with ⟨hfG, hfAct⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨_, hBdy, hReg, _, _, _⟩
      have h0Op : f s0 ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct s0 hs0Free)
      have hLOp : f sL ∈ st.openSet := (isSlotActiveAt_spineSlot st P_old _ _).mp (hfAct sL hsLFree)
      exact Finset.mem_biUnion.mpr ⟨(f s0, f sL),
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0Op, hBdy.2.2.1⟩, hReg s0 not_false⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hLOp, hBdy.2.2.2.1⟩, hReg sL not_false⟩⟩,
        Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩⟩
    have hProdEq : concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region sL)) *
        (∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
        ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
      have hIns : conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅ =
          insert s0 (insert sL (segFreeSlots (∅ : Finset (Fin (M - 2))))) := by
        ext i; rw [Finset.mem_insert, Finset.mem_insert, mem_segFreeSlots_empty]
        constructor
        · intro _
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext (by dsimp [s0, spineSlot]; exact h0))
          · by_cases hL : i.1 = 2 * (M - 2)
            · exact Or.inr (Or.inl (Fin.ext (by dsimp [sL, spineSlot, Fin.val_last]; exact hL)))
            · exact Or.inr (Or.inr ⟨h0, hL⟩)
        · intro _; exact mem_conFreeSlots_tier2_empty
      have hNM1 : sL ∉ segFreeSlots (∅ : Finset (Fin (M - 2))) := by
        rw [mem_segFreeSlots_empty]; dsimp [sL, spineSlot, Fin.val_last]; omega
      have hNM0 : s0 ∉ insert sL (segFreeSlots (∅ : Finset (Fin (M - 2)))) := by
        rw [Finset.mem_insert, mem_segFreeSlots_empty]; rintro (hEq | ⟨h0, _⟩)
        · have := congrArg Fin.val hEq; simp only [s0, sL, spineSlot, Fin.val_zero, Fin.val_last] at this; omega
        · simp only [s0, spineSlot, Fin.val_zero] at h0; omega
      dsimp only [ConResIdx.pathLen, ConResIdx.template] at hIns ⊢
      rw [hIns]
      simp only [Finset.prod_insert hNM0, Finset.prod_insert hNM1, s0, sL, slotWtAt_spineSlot]
      ring
    have hFlCmp : (192 * 192) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) ≤
        64 * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by
      have hSimpl : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2) =
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4) := by
        rw [show M - 2 = (M - 4) + 2 by omega, pow_add, div_eq_iff (pow_ne_zero 2 hnPos.ne')]; ring
      rw [hSimpl]; dsimp only [conResGeoFloor]
      have hP0 : 0 ≤ ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
          ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4) := by positivity
      have hEqL : (192 * 192) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
          (((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) =
          36864 * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by ring
      have hEqR : 64 * ((2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
          500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) =
          (64000 * (tauMax (4 * n ^ 2) : ℝ)) * (((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 4)) := by field_simp; ring
      rw [hEqL, hEqR]; nlinarith
    have hSum : (G.card : ℝ) ≤ ((A₁.card : ℝ) * (A₂.card : ℝ)) * ((C_tri * C_w ^ (M - 2 - 1)) * saveOut *
        (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
      have hU : (G.card : ℝ) ≤ ∑ ab ∈ A₁ ×ˢ A₂, ((G.filter fun f => f s0 = ab.1 ∧ f sL = ab.2).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSubA) Finset.card_biUnion_le
      calc (G.card : ℝ)
          ≤ ∑ ab ∈ A₁ ×ˢ A₂, ((G.filter fun f => f s0 = ab.1 ∧ f sL = ab.2).card : ℝ) := hU
        _ ≤ ∑ _ab ∈ A₁ ×ˢ A₂, ((C_tri * C_w ^ (M - 2 - 1)) * saveOut *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
              ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))),
                slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) :=
            Finset.sum_le_sum fun ab hab => by
              rcases Finset.mem_product.mp hab with ⟨ha1, ha2⟩
              exact hPerAB' ab.1 ab.2
                (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha1).1).1)
                (Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_inter.mp ha2).1).1)
        _ = ((A₁ ×ˢ A₂).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [Finset.card_product, Nat.cast_mul]
    have hProdA : (A₁.card : ℝ) * (A₂.card : ℝ) ≤
        (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0))) *
        (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region sL))) :=
      mul_le_mul hA1Card hA2Card (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le)
    have hRHS0 : 0 ≤ (C_tri * C_w ^ (M - 2 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le)
    have hStep := le_trans hSum (mul_le_mul_of_nonneg_right hProdA hRHS0)
    have hRe : (192 * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0))) *
        (192 * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region sL))) *
        ((C_tri * C_w ^ (M - 2 - 1)) * saveOut * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2)) *
        ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) =
        (C_tri * C_w ^ (M - 2 - 1)) * saveOut *
        ((192 * 192) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))) *
        (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region s0)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (T.region sL)) *
          ∏ i ∈ segFreeSlots (∅ : Finset (Fin (M - 2))), slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by ring
    rw [hRe, hProdEq] at hStep
    calc (G.card : ℝ)
        ≤ (C_tri * C_w ^ (M - 2 - 1)) * saveOut *
            ((192 * 192) * ((n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
              (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (M - 2) / ((n : ℝ) ^ 2))) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := hStep
      _ ≤ (C_tri * C_w ^ (M - 2 - 1)) * saveOut * (64 * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
            refine mul_le_mul_of_nonneg_right ?_ hWProd0
            exact mul_le_mul_of_nonneg_left hFlCmp (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0)
      _ = 64 * ((C_tri * C_w ^ (M - 2 - 1)) * saveOut * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by ring
      _ ≤ 64 * ((C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSaveOut0) hFl0) hWProd0
            exact mul_le_mul_of_nonneg_left hCwPow hCtri
      _ ≤ (4096 * C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) *
            ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
              slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
            have hNN : 0 ≤ (C_tri * C_w ^ M) * saveOut * conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) *
                ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCtri (by positivity)) hSaveOut0) hFl0) hWProd0
            linarith

set_option maxHeartbeats 1200000 in
/-- Helper 1 for `card_conBase_lineOrBlock_pin_le`: left-half interior slot with non-collinearity at `spineSlot ((iS - 1) / 2)`. -/
private lemma card_conRes_leftNC_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_tri saveNC saveOut : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSaveNC0 : 0 ≤ saveNC) (hSaveOut0 : 0 ≤ saveOut)
    (hSaveNCLe : saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ saveOut)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (E_pin : Finset (Fin n × Fin n))
    (colPred : (Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (badAnchor : Fin n × Fin n → Prop)
    (hTripleNC : ∀ (x₀ : Fin n × Fin n), ¬ badAnchor x₀ → ∀ (plOther : Bool)
      (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) →
      let hn : 0 < n := by omega
      let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
      let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (x₀, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
          (pr.1 ∈ E_pin ∧ ¬ colPred x₀ pr.1) ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther)
    (iS : Fin (2 * r.pathLen + 1)) (hi0 : iS.1 ≠ 0) (hiL : iS.1 ≠ 2 * r.pathLen)
    (hiLeft : (iS.1 - 1) / 2 + certScheduleBaseActual.Lblk < r.pathLen)
    (hiOp : ¬ (∃ j ∈ P_old, iS = midSlot j)) :
    let jS : Fin r.pathLen := ⟨(iS.1 - 1) / 2, by have := iS.2; omega⟩
    (((conResGeo (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot jS.castSucc)) (f iS) ∧
        (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))).card : ℝ) ≤
      (4096 * C_tri * (max 64 C_stk1) ^ M) * saveOut * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅,
          slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro jS
  let hn : 0 < n := by omega
  let p := certScheduleBaseActual
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine card_conRes_sumEndpoints_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCstk1 hCtri hSaveOut0
    hDisj hHS hQSlLo hMomMicro hMomBdy r hBdyLive P_old hLive _
    (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩)
    (fun a b ha _ => ?_)
  have hSub : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot jS.castSucc)) (f iS) ∧
        (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))).filter fun f =>
          f (spineSlot (0 : Fin (r.pathLen + 1))) = a ∧ f (spineSlot (Fin.last r.pathLen)) = b) ⊆
      (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ r.pathLen a b r.template.region).filter fun f =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        (∀ i j : Fin (2 * r.pathLen + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * r.pathLen) → ¬ (i.1 = 2 * r.pathLen ∧ j.1 = 0) →
          p.R0 < bdyLineHeight (f i, f j)) ∧
        (f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot jS.castSucc)) (f iS)) ∧
        ¬ badAnchor (f (spineSlot jS.castSucc)) := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfa, hfb⟩
    rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, hfE, hfNC, hfAnc⟩
    rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInj, _, hReg, hR0, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hInj, hfa, hfb,
      fun i hi0' hiL' => hReg i (by cases r <;> dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0' hiL' ⊢ <;> first | exact not_false | omega),
      hTrip, hDist⟩, fun i hi => hfAct i (by
        rcases mem_segFreeSlots_empty.mp hi with ⟨hi0', hiL'⟩
        rw [mem_conFreeSlots_empty]
        cases r <;> dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0' hiL' ⊢ <;> first | exact not_false | omega),
      fun i j hne h01 h02 => hR0 i j hne (by
        rintro ⟨h1, h2⟩
        cases r with
        | tier0 _ _ _ =>
          dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at h1 h2 h01 h02
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hne (Fin.ext (by omega))
          · exact h01 ⟨h1, h2⟩
          · exact h02 ⟨h1, h2⟩
          · exact hne (Fin.ext (by omega))
        | tier1 _ _ _ =>
          dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at h1 h2
          exact hne (Fin.ext (by omega))
        | tier2 _ _ _ =>
          exact h1),
      ⟨hfE, hfNC⟩, hfAnc jS.castSucc⟩
  have hPathBounds : p.Maux - 2 ≤ r.pathLen ∧ r.pathLen ≤ p.Mstk := by
    have hMLo' : p.Maux + 1 ≤ M := hMLo
    have hMHi' : M ≤ p.Mstk := hMHi
    cases r <;> dsimp only [ConResIdx.pathLen] <;> omega
  have hSeg := card_geoSeg_left_pred_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCtri hSaveNC0
    hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hPathBounds.1 hPathBounds.2 a b ha P_old r.template.region
    iS hi0 hiL hiLeft hiOp (fun i hi hNP => hLive i (by
      rcases mem_segFreeSlots_empty.mp hi with ⟨hi0', hiL'⟩
      rw [mem_conFreeSlots_empty]
      cases r <;> dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi0' hiL' ⊢ <;> first | exact not_false | omega) hNP)
    (fun x₀ p1 => p1 ∈ E_pin ∧ ¬ colPred x₀ p1) badAnchor
    (fun x₀ hx₀ plOther regPin regOther hLP hLO => by
      have h := hTripleNC x₀ hx₀ plOther regPin regOther hLP hLO
      dsimp only at h
      exact le_of_eq_of_le (congrArg (fun s : Finset ((Fin n × Fin n) × (Fin n × Fin n)) => (s.card : ℝ))
        (by ext pr; simp only [Finset.mem_filter])) h)
  dsimp only at hSeg
  exact le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub))
      (le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext f; simp only [Finset.mem_filter]; rfl)) hSeg))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveNCLe (by positivity)) (by positivity))
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))

set_option maxHeartbeats 1200000 in
/-- Helper 2 for `card_conBase_lineOrBlock_pin_le`: right-half interior slot with non-collinearity at `spineSlot ⟨iS.1 / 2 + 1, _⟩` (via reversal). -/
private lemma card_conRes_rightNC_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_tri saveNC saveOut : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCtri : 0 ≤ C_tri) (hSaveNC0 : 0 ≤ saveNC) (hSaveOut0 : 0 ≤ saveOut)
    (hSaveNCLe : saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ saveOut)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (E_pin : Finset (Fin n × Fin n))
    (colPred : (Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (badAnchor : Fin n × Fin n → Prop)
    (hTripleNC : ∀ (x₀ : Fin n × Fin n), ¬ badAnchor x₀ → ∀ (plOther : Bool)
      (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) →
      let hn : 0 < n := by omega
      let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
      let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (x₀, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
          (pr.1 ∈ E_pin ∧ ¬ colPred x₀ pr.1) ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther)
    (iS : Fin (2 * r.pathLen + 1)) (hi0 : iS.1 ≠ 0) (hiL : iS.1 ≠ 2 * r.pathLen)
    (hiRight : (iS.rev.1 - 1) / 2 + certScheduleBaseActual.Lblk < r.pathLen)
    (hiOp : ¬ (∃ j ∈ P_old, iS = midSlot j)) :
    let kR : Fin (r.pathLen + 1) := ⟨iS.1 / 2 + 1, by have := iS.2; omega⟩
    (((conResGeo (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot kR)) (f iS) ∧
        (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))).card : ℝ) ≤
      (4096 * C_tri * (max 64 C_stk1) ^ M) * saveOut * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅,
          slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro kR
  let hn : 0 < n := by omega
  let p := certScheduleBaseActual
  have hLogGe0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine card_conRes_sumEndpoints_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCstk1 hCtri hSaveOut0
    hDisj hHS hQSlLo hMomMicro hMomBdy r hBdyLive P_old hLive _
    (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩)
    (fun a b _ hb => ?_)
  let m := r.pathLen
  let revMap : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m + 1) → Fin n × Fin n) := fun f i => f i.rev
  let P_rev : Finset (Fin m) := Finset.univ.filter fun j => j.rev ∈ P_old
  let reg_rev : Fin (2 * m + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region i.rev
  let jSRev : Fin m := ⟨(iS.rev.1 - 1) / 2, by have := iS.rev.2; omega⟩
  have hRevAnchor : (spineSlot jSRev.castSucc).rev = spineSlot kR := by
    apply Fin.ext; simp only [Fin.val_rev, spineSlot, Fin.val_castSucc, jSRev, kR]
    have := iS.2; omega
  have hRevMid : ∀ j : Fin m, (midSlot j).rev = midSlot j.rev := fun j =>
    Fin.ext (by simp [Fin.val_rev, midSlot]; have := j.2; omega)
  have hRevSpCS : ∀ j : Fin m, (spineSlot j.castSucc).rev = spineSlot j.rev.succ := fun j =>
    Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have hRevSpSu : ∀ j : Fin m, (spineSlot j.succ).rev = spineSlot j.rev.castSucc := fun j =>
    Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have hRevNotPin : ∀ i : Fin (2 * m + 1), i.1 ≠ 0 → i.1 ≠ 2 * m → ¬ r.isPinnedSlot i.rev := fun i hi0' hiL' => by
    have hi2 : i.1 < 2 * r.pathLen + 1 := i.2
    have hi0'' : i.1 ≠ 0 := hi0'
    have hiL'' : i.1 ≠ 2 * r.pathLen := hiL'
    have hiRev : i.rev.1 = 2 * r.pathLen - i.1 := by
      have hm2 : i.1 < 2 * m + 1 := i.2
      simp only [Fin.val_rev]
      dsimp only [m] at hm2 ⊢
      omega
    cases r with
    | tier0 _ _ _ =>
      dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi2 hiL'' hiRev ⊢
      omega
    | tier1 _ _ _ =>
      dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at hi2 hiL'' hiRev ⊢
      omega
    | tier2 _ _ _ => exact not_false
  have hInjR : Set.InjOn revMap ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot kR)) (f iS) ∧
        (∀ j : Fin (m + 1), ¬ badAnchor (f (spineSlot j)))).filter fun f =>
          f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b) : Set _) := by
    intro f₁ _ f₂ _ hEq; funext i; have := congrFun hEq i.rev; simpa [revMap, Fin.rev_rev] using this
  have hSubR : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot kR)) (f iS) ∧
        (∀ j : Fin (m + 1), ¬ badAnchor (f (spineSlot j)))).filter fun f =>
          f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b).image revMap) ⊆
      (geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m b a reg_rev).filter fun g =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m)), IsSlotActiveAt st P_rev i (g i)) ∧
        (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
          p.R0 < bdyLineHeight (g i, g j)) ∧
        (g iS.rev ∈ E_pin ∧ ¬ colPred (g (spineSlot jSRev.castSucc)) (g iS.rev)) ∧
        ¬ badAnchor (g (spineSlot jSRev.castSucc)) := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfa, hfb⟩
    rcases Finset.mem_filter.mp hfG with ⟨hfGeo, hfAct, hfE, hfNC, hfAnc⟩
    rcases (Finset.mem_filter.mp hfGeo).2 with ⟨hInj, _, hReg, hR0, hTrip, hDist⟩
    have h0Rev : (spineSlot (0 : Fin (m + 1))).rev = spineSlot (Fin.last m) := Fin.ext (by simp [Fin.val_rev, spineSlot])
    have hLRev : (spineSlot (Fin.last m)).rev = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simp [Fin.val_rev, spineSlot])
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i₁ i₂ hEq => Fin.rev_injective (hInj hEq),
      by simpa [revMap, h0Rev] using hfb,
      by simpa [revMap, hLRev] using hfa,
      fun i hi0' hiL' => hReg i.rev (hRevNotPin i hi0' hiL'),
      fun j => by
        have hT := hTrip j.rev
        refine ⟨?_, ?_⟩
        · simpa only [revMap, hRevSpCS, hRevMid, hRevSpSu] using (collinear_symm_123 hT.1).2.2.1
        · simpa only [revMap, hRevSpCS, hRevSpSu, bdyLineHeight_symm] using hT.2,
      fun j₁ j₂ hne => by
        have hD := hDist j₁.rev j₂.rev (fun h => hne (Fin.rev_injective h))
        rcases hD with hD1 | hD2
        · exact Or.inr (fun h => hD1 (by
            have h' : Collinear (Process.toZ (f (spineSlot j₁.rev.succ))) (Process.toZ (f (spineSlot j₁.rev.castSucc))) (Process.toZ (f (spineSlot j₂.rev.castSucc))) := by
              simpa only [revMap, hRevSpCS, hRevSpSu] using h
            exact (collinear_symm_123 h').1))
        · exact Or.inl (fun h => hD2 (by
            have h' : Collinear (Process.toZ (f (spineSlot j₁.rev.succ))) (Process.toZ (f (spineSlot j₁.rev.castSucc))) (Process.toZ (f (spineSlot j₂.rev.succ))) := by
              simpa only [revMap, hRevSpCS, hRevSpSu] using h
            exact (collinear_symm_123 h').1))⟩,
      fun i hi => ?_, fun i j hne h01 h02 => ?_, ?_, ?_⟩
    · rcases mem_segFreeSlots_empty.mp hi with ⟨hi0', hiL'⟩
      have hA := hfAct i.rev (mem_conFreeSlots_empty.mpr (hRevNotPin i hi0' hiL'))
      have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
        · rintro ⟨j, hj, hEq⟩; refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, ?_⟩
          apply Fin.rev_injective; simpa [hRevMid] using hEq
      unfold IsSlotActiveAt at hA ⊢; dsimp only [revMap]
      by_cases hP : ∃ j ∈ P_rev, i = midSlot j
      · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
      · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
    · exact hR0 i.rev j.rev (fun h => hne (Fin.rev_injective h)) (by
        rintro ⟨h1, h2⟩
        have hi2 : i.1 < 2 * r.pathLen + 1 := i.2
        have hj2 : j.1 < 2 * r.pathLen + 1 := j.2
        have h01' : ¬ (i.1 = 0 ∧ j.1 = 2 * r.pathLen) := h01
        have h02' : ¬ (i.1 = 2 * r.pathLen ∧ j.1 = 0) := h02
        cases r with
        | tier0 _ _ _ =>
          dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at h1 h2 hi2 hj2 h01' h02'
          simp only [Fin.val_rev] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hne (Fin.ext (by omega))
          · exact h02' ⟨by omega, by omega⟩
          · exact h01' ⟨by omega, by omega⟩
          · exact hne (Fin.ext (by omega))
        | tier1 _ _ _ =>
          dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen] at h1 h2 hi2 hj2
          simp only [Fin.val_rev] at h1 h2
          exact hne (Fin.ext (by omega))
        | tier2 _ _ _ => exact h1)
    · simpa only [revMap, Fin.rev_rev, hRevAnchor] using ⟨hfE, hfNC⟩
    · simpa only [revMap, hRevAnchor] using hfAnc kR
  have hPathBounds : p.Maux - 2 ≤ m ∧ m ≤ p.Mstk := by
    have hMLo' : p.Maux + 1 ≤ M := hMLo
    have hMHi' : M ≤ p.Mstk := hMHi
    cases r <;> dsimp only [m, ConResIdx.pathLen] <;> omega
  have hiRev0 : iS.rev.1 ≠ 0 := by simp [Fin.val_rev]; have := iS.2; omega
  have hiRevL : iS.rev.1 ≠ 2 * m := by simp [Fin.val_rev]; have := iS.2; omega
  have hiRevOp : ¬ (∃ j ∈ P_rev, iS.rev = midSlot j) := by
    rintro ⟨j, hj, hEq⟩
    exact hiOp ⟨j.rev, (Finset.mem_filter.mp hj).2, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
  have hSeg := card_geoSeg_left_pred_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCtri hSaveNC0
    hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hPathBounds.1 hPathBounds.2 b a hb P_rev reg_rev
    iS.rev hiRev0 hiRevL hiRight hiRevOp (fun i hi hNP => by
      rcases mem_segFreeSlots_empty.mp hi with ⟨hi0', hiL'⟩
      refine hLive i.rev (mem_conFreeSlots_empty.mpr (hRevNotPin i hi0' hiL')) ?_
      rintro ⟨j, hj, hEq⟩
      exact hNP ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩,
        Fin.rev_injective (by simpa [hRevMid] using hEq)⟩)
    (fun x₀ p1 => p1 ∈ E_pin ∧ ¬ colPred x₀ p1) badAnchor
    (fun x₀ hx₀ plOther regPin regOther hLP hLO => by
      have h := hTripleNC x₀ hx₀ plOther regPin regOther hLP hLO
      dsimp only at h
      exact le_of_eq_of_le (congrArg (fun s : Finset ((Fin n × Fin n) × (Fin n × Fin n)) => (s.card : ℝ))
        (by ext pr; simp only [Finset.mem_filter])) h)
  dsimp only at hSeg
  have hProdRev : (∏ i ∈ segFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_rev reg_rev i) =
      ∏ i ∈ segFreeSlots (∅ : Finset (Fin m)), slotWtAt hn M_dir RB2 k m_micro D₀ m P_old r.template.region i := by
    refine Finset.prod_bij (fun i _ => i.rev)
      (fun i hi => by rcases mem_segFreeSlots_empty.mp hi with ⟨h0, hL⟩; exact mem_segFreeSlots_empty.mpr ⟨by simp [Fin.val_rev]; have := i.2; omega, by simp [Fin.val_rev]; have := i.2; omega⟩)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun i hi => ⟨i.rev, by rcases mem_segFreeSlots_empty.mp hi with ⟨h0, hL⟩; exact mem_segFreeSlots_empty.mpr ⟨by simp [Fin.val_rev]; have := i.2; omega, by simp [Fin.val_rev]; have := i.2; omega⟩, Fin.rev_rev i⟩)
      (fun i _ => ?_)
    have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
      · rintro ⟨j, hj, hEq⟩; exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
    unfold slotWtAt; dsimp only [reg_rev]
    by_cases hP : ∃ j ∈ P_rev, i = midSlot j
    · rw [if_pos hP, if_pos (hIff.mp hP)]
    · rw [if_neg hP, if_neg (mt hIff.mpr hP)]
  rw [hProdRev] at hSeg
  have hCardLe : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iS ∈ E_pin ∧ ¬ colPred (f (spineSlot kR)) (f iS) ∧
        (∀ j : Fin (m + 1), ¬ badAnchor (f (spineSlot j)))).filter fun f =>
          f (spineSlot (0 : Fin (m + 1))) = a ∧ f (spineSlot (Fin.last m)) = b).card) ≤
      ((geoSegResFamily hn p.R0 M_dir RB2 hm D₀ m b a reg_rev).filter fun g =>
        (∀ i ∈ segFreeSlots (∅ : Finset (Fin m)), IsSlotActiveAt st P_rev i (g i)) ∧
        (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (i.1 = 0 ∧ j.1 = 2 * m) → ¬ (i.1 = 2 * m ∧ j.1 = 0) →
          p.R0 < bdyLineHeight (g i, g j)) ∧
        (g iS.rev ∈ E_pin ∧ ¬ colPred (g (spineSlot jSRev.castSucc)) (g iS.rev)) ∧
        ¬ badAnchor (g (spineSlot jSRev.castSucc))).card := by
    rw [← Finset.card_image_of_injOn hInjR]; exact Finset.card_le_card hSubR
  exact le_trans (le_trans (Nat.cast_le.mpr hCardLe)
      (le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext g; simp only [Finset.mem_filter]; rfl)) hSeg))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveNCLe (by positivity)) (by positivity))
      (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))

set_option maxHeartbeats 1200000 in
/-- Helper 3 for `card_conBase_lineOrBlock_pin_le`: boundary-right peel for `tier2 L₁ L₂ T` (via reversal + `card_conRes_bdyLeft_peel_le`). -/
private lemma card_conRes_bdyRight_peel_tier2_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_con C_bdy saveBdy saveOut : ℝ}
    (hCcon : 0 ≤ C_con) (hCbdy : 0 ≤ C_bdy) (hSaveBdy0 : 0 ≤ saveBdy) (hSaveBdyLe : saveBdy ≤ saveOut)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ (M - 2))
    (hL1Live : (st.placed ∩ bdyLinePts L₁).card < 2) (hL2Live : (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin (M - 2)))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (E_pin : Finset (Fin n × Fin n))
    (hBdyPinL2 : IsValidBdyLine RB2 R_bdy L₂ →
      ∀ reg₀ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀,
        (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₀) ∧
          k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₀)) →
        ((st.openSet ∩ bdyLinePts L₂ ∩ band3RegionResPts (by omega) certScheduleBaseActual.R0 M_dir hm D₀ reg₀ ∩ E_pin).card : ℝ) ≤
          C_bdy * saveBdy * ((n : ℝ) / ((bdyLineHeight L₂ : ℝ) + 1)) *
            concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell reg₀)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M - 2) (Fin.last (M - 2))) ∈ E_pin).card : ℝ) ≤
      (2 * C_prev * C_bdy) * saveOut * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i := by
  intro hn p D C_prev r
  let m := M - 2
  let T_rev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ m :=
    { midPlaced := fun j => T.midPlaced j.rev
      region := fun i => T.region i.rev
      sig := fun i => T.sig i.rev }
  let rRev : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₂ L₁ T_rev
  let P_rev : Finset (Fin m) := Finset.univ.filter fun j => j.rev ∈ P_old
  let revMap : (Fin (2 * m + 1) → Fin n × Fin n) → (Fin (2 * m + 1) → Fin n × Fin n) := fun f i => f i.rev
  have hRevMid : ∀ j : Fin m, (midSlot j).rev = midSlot j.rev := fun j => Fin.ext (by simp [Fin.val_rev, midSlot]; have := j.2; omega)
  have hRevSpCS : ∀ j : Fin m, (spineSlot j.castSucc).rev = spineSlot j.rev.succ := fun j => Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have hRevSpSu : ∀ j : Fin m, (spineSlot j.succ).rev = spineSlot j.rev.castSucc := fun j => Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have h0Rev : (spineSlot (0 : Fin (m + 1))).rev = spineSlot (Fin.last m) := Fin.ext (by simp [Fin.val_rev, spineSlot])
  have hLRev : (spineSlot (Fin.last m)).rev = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simp [Fin.val_rev, spineSlot])
  dsimp only [m] at hRevMid hRevSpCS hRevSpSu h0Rev hLRev
  have hInjR : Function.Injective revMap := fun f₁ f₂ hEq => by funext i; have := congrFun hEq i.rev; simpa [revMap, Fin.rev_rev] using this
  have hSubR : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := m) (Fin.last m)) ∈ E_pin).image revMap) ⊆
      (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rRev).filter fun g =>
        (∀ i ∈ conFreeSlots rRev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
        g (spineSlot (m := m) (0 : Fin (m + 1))) ∈ E_pin := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
    dsimp only [rRev, ConResIdx.pathLen, ConResIdx.template, ConResIdx.isPinnedSlot]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i₁ i₂ hEq => Fin.rev_injective (hInj hEq),
      ⟨hBdy.2.1, hBdy.1, by simpa [revMap, h0Rev] using hBdy.2.2.2.1, by simpa [revMap, hLRev] using hBdy.2.2.1,
       fun j =>
         have hDj := hBdy.2.2.2.2 j.rev
         ⟨fun ⟨h1, h2⟩ => hDj.2 ⟨by simpa only [revMap, hRevSpSu] using h2, by simpa only [revMap, hRevSpCS] using h1⟩,
          fun ⟨h1, h2⟩ => hDj.1 ⟨by simpa only [revMap, hRevSpSu] using h2, by simpa only [revMap, hRevSpCS] using h1⟩⟩⟩,
      fun i _ => hReg i.rev not_false,
      fun i₁ i₂ hne _ => hR0 i₁.rev i₂.rev (fun h => hne (Fin.rev_injective h)) (fun h => h.1),
      fun j => ⟨by simpa only [revMap, hRevSpCS, hRevMid, hRevSpSu] using (collinear_symm_123 (hTrip j.rev).1).2.2.1,
        by simpa only [revMap, hRevSpCS, hRevSpSu, bdyLineHeight_symm] using (hTrip j.rev).2⟩,
      fun j₁ j₂ hne => by
        rcases hDist j₁.rev j₂.rev (fun h => hne (Fin.rev_injective h)) with hD1 | hD2
        · exact Or.inr fun h => hD1 (collinear_symm_123 (by simpa only [revMap, hRevSpCS, hRevSpSu] using h)).1
        · exact Or.inl fun h => hD2 (collinear_symm_123 (by simpa only [revMap, hRevSpCS, hRevSpSu] using h)).1⟩,
      fun i _ => ?_, by simpa [revMap, h0Rev] using hfE⟩
    have hA := hfAct i.rev mem_conFreeSlots_tier2_empty
    have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
      · rintro ⟨j, hj, hEq⟩; exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
    unfold IsSlotActiveAt at hA ⊢; dsimp only [revMap]
    by_cases hP : ∃ j ∈ P_rev, i = midSlot j
    · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
    · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
  have hLL := hLive (spineSlot (m := m) (Fin.last m)) mem_conFreeSlots_tier2_empty
    (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
  have hP := card_conRes_bdyLeft_peel_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi hCcon hCbdy hSaveBdy0
    hDisj hConPrev rRev (fun _ _ _ h => by dsimp only [rRev] at h; cases h) ⟨hL2Live, hL1Live⟩ P_rev (fun i _ hNP => by
      refine hLive i.rev mem_conFreeSlots_tier2_empty ?_
      rintro ⟨j, hj, hEq⟩
      exact hNP ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩)
    E_pin (fun L hVal hMatch => by
      have hEqL : L = L₂ := hMatch
      subst hEqL
      dsimp only [rRev, T_rev, ConResIdx.template, ConResIdx.pathLen]
      rw [h0Rev]
      exact hBdyPinL2 hVal (T.region (spineSlot (m := M - 2) (Fin.last (M - 2)))) hLL)
  have hFlEq : conResGeoFloor rRev = conResGeoFloor r := by
    dsimp only [rRev, r, conResGeoFloor]; ring
  have hProdRev : (∏ i ∈ conFreeSlots rRev ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m P_rev T_rev.region i) =
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old T.region i := by
    refine Finset.prod_bij (fun i _ => i.rev)
      (fun _ _ => mem_conFreeSlots_tier2_empty)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun i _ => ⟨i.rev, mem_conFreeSlots_tier2_empty, Fin.rev_rev i⟩)
      (fun i _ => ?_)
    have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
      · rintro ⟨j, hj, hEq⟩; exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
    unfold slotWtAt; dsimp only [T_rev]
    by_cases hP' : ∃ j ∈ P_rev, i = midSlot j
    · rw [if_pos hP', if_pos (hIff.mp hP')]
    · rw [if_neg hP', if_neg (mt hIff.mpr hP')]
  have hRhsEq :
      (2 * C_prev * C_bdy) * saveBdy * conResGeoFloor rRev *
        (∏ i ∈ conFreeSlots rRev ∅, slotWtAt hn M_dir RB2 k m_micro D₀ rRev.pathLen P_rev rRev.template.region i) =
      (2 * C_prev * C_bdy) * saveBdy * conResGeoFloor r *
        (∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old T.region i) := by
    rw [hFlEq]
    congr 1
  have hP' : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rRev).filter fun g =>
        (∀ i ∈ conFreeSlots rRev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
        g (spineSlot (m := m) (0 : Fin (m + 1))) ∈ E_pin).card : ℝ) ≤
      (2 * C_prev * C_bdy) * saveBdy * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old T.region i :=
    (le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext g; simp only [Finset.mem_filter]; rfl)) hP).trans_eq hRhsEq
  have hCardLe : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := m) (Fin.last m)) ∈ E_pin).card) ≤
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rRev).filter fun g =>
        (∀ i ∈ conFreeSlots rRev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
        g (spineSlot (m := m) (0 : Fin (m + 1))) ∈ E_pin).card := by
    rw [← Finset.card_image_of_injective _ hInjR]; exact Finset.card_le_card hSubR
  have hFl0 : 0 ≤ conResGeoFloor r := by unfold r conResGeoFloor; positivity
  have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ m P_old T.region i :=
    Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
  exact le_trans (le_trans (Nat.cast_le.mpr hCardLe) hP')
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveBdyLe (by dsimp [C_prev]; positivity)) hFl0) hWProd0)

set_option maxHeartbeats 1200000 in
/-- Helper 4 for `card_conBase_lineOrBlock_pin_le`: collinear fixed-right-endpoint peel for `tier0 v z T` (via reversal + `card_conRes_tier0Left_collinear_peel_le`). -/
private lemma card_conRes_tier0Right_collinear_peel_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (v z : Fin n × Fin n) (hv : v ∉ st.placed) (hz : z ∉ st.placed)
    (T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (P_old : Finset (Fin M))
    (hLive : ∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (T.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (T.region i)))
    (w_dir : Fin n × Fin n) (hzw : z ≠ w_dir) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let r : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M) ⟨M - 1, by have := certScheduleBaseActual.Maux_ge_60; omega⟩) ∈ primLinePts z w_dir).card : ℝ) ≤
      (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
  intro hn p D C_prev r
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  let j1 : Fin (M + 1) := ⟨1, by omega⟩
  let jM1 : Fin (M + 1) := ⟨M - 1, by omega⟩
  let T_rev : Band3PathTemplateRes p.R0 M_dir m_micro D₀ M :=
    { midPlaced := fun j => T.midPlaced j.rev
      region := fun i => T.region i.rev
      sig := fun i => T.sig i.rev }
  let rRev : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 z v T_rev
  let P_rev : Finset (Fin M) := Finset.univ.filter fun j => j.rev ∈ P_old
  let revMap : (Fin (2 * M + 1) → Fin n × Fin n) → (Fin (2 * M + 1) → Fin n × Fin n) := fun f i => f i.rev
  have hRevMid : ∀ j : Fin M, (midSlot j).rev = midSlot j.rev := fun j => Fin.ext (by simp [Fin.val_rev, midSlot]; have := j.2; omega)
  have hRevSpCS : ∀ j : Fin M, (spineSlot j.castSucc).rev = spineSlot j.rev.succ := fun j => Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have hRevSpSu : ∀ j : Fin M, (spineSlot j.succ).rev = spineSlot j.rev.castSucc := fun j => Fin.ext (by simp [Fin.val_rev, spineSlot]; have := j.2; omega)
  have h0Rev : (spineSlot (0 : Fin (M + 1))).rev = spineSlot (Fin.last M) := Fin.ext (by simp [Fin.val_rev, spineSlot])
  have hLRev : (spineSlot (Fin.last M)).rev = spineSlot (0 : Fin (M + 1)) := Fin.ext (by simp [Fin.val_rev, spineSlot])
  have h1Rev : (spineSlot (m := M) j1).rev = spineSlot (m := M) jM1 :=
    Fin.ext (by simp [Fin.val_rev, spineSlot, j1, jM1]; omega)
  have hRevFree : ∀ i : Fin (2 * M + 1), i ∈ conFreeSlots rRev ∅ → i.rev ∈ conFreeSlots r ∅ := fun i hi => by
    have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * M) := mem_conFreeSlots_tier0_empty.mp hi
    have hi2 : i.1 < 2 * M + 1 := i.2
    dsimp only [r]; rw [mem_conFreeSlots_tier0_empty]; simp only [Fin.val_rev]; omega
  have hInjR : Function.Injective revMap := fun f₁ f₂ hEq => by funext i; have := congrFun hEq i.rev; simpa [revMap, Fin.rev_rev] using this
  have hSubR : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M) jM1) ∈ primLinePts z w_dir).image revMap) ⊆
      (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rRev).filter fun g =>
        (∀ i ∈ conFreeSlots rRev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
        g (spineSlot (m := M) j1) ∈ primLinePts z w_dir := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfOnL⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, hReg, hR0, hTrip, hDist⟩
    dsimp only [rRev, ConResIdx.pathLen, ConResIdx.template, ConResIdx.isPinnedSlot]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i₁ i₂ hEq => Fin.rev_injective (hInj hEq),
      ⟨hBdy.1.symm, by simpa [revMap, h0Rev] using hBdy.2.2, by simpa [revMap, hLRev] using hBdy.2.1⟩,
      fun i hi => hReg i.rev (by have hi2 : i.1 < 2 * M + 1 := i.2; dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rRev, r] at hi ⊢; simp only [Fin.val_rev]; omega),
      fun i₁ i₂ hne hP => hR0 i₁.rev i₂.rev (fun h => hne (Fin.rev_injective h)) (by
        rintro ⟨h1, h2⟩; apply hP
        have hi1 : i₁.1 < 2 * M + 1 := i₁.2
        have hi2 : i₂.1 < 2 * M + 1 := i₂.2
        dsimp only [ConResIdx.isPinnedSlot, ConResIdx.pathLen, rRev, r] at h1 h2 ⊢
        simp only [Fin.val_rev] at h1 h2; omega),
      fun j => ⟨by simpa only [revMap, hRevSpCS, hRevMid, hRevSpSu] using (collinear_symm_123 (hTrip j.rev).1).2.2.1,
        by simpa only [revMap, hRevSpCS, hRevSpSu, bdyLineHeight_symm] using (hTrip j.rev).2⟩,
      fun j₁ j₂ hne => by
        rcases hDist j₁.rev j₂.rev (fun h => hne (Fin.rev_injective h)) with hD1 | hD2
        · exact Or.inr fun h => hD1 (collinear_symm_123 (by simpa only [revMap, hRevSpCS, hRevSpSu] using h)).1
        · exact Or.inl fun h => hD2 (collinear_symm_123 (by simpa only [revMap, hRevSpCS, hRevSpSu] using h)).1⟩,
      fun i hi => ?_, by simpa [revMap, h1Rev] using hfOnL⟩
    have hA := hfAct i.rev (hRevFree i hi)
    have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
      · rintro ⟨j, hj, hEq⟩; exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
    unfold IsSlotActiveAt at hA ⊢; dsimp only [revMap]
    by_cases hP : ∃ j ∈ P_rev, i = midSlot j
    · rw [if_pos hP]; rw [if_pos (hIff.mp hP)] at hA; exact hA
    · rw [if_neg hP]; rw [if_neg (mt hIff.mpr hP)] at hA; exact hA
  have hP := card_conRes_tier0Left_collinear_peel_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCcon
    hInv hDisj hHS hConPrev hQSlLo hMomMicro hMomBdy z v hz hv T_rev P_rev (fun i hi hNP => by
      refine hLive i.rev (hRevFree i hi) ?_
      rintro ⟨j, hj, hEq⟩
      exact hNP ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩) w_dir hzw
  dsimp only at hP
  have hProdRev : (∏ i ∈ conFreeSlots rRev ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_rev T_rev.region i) =
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i := by
    refine Finset.prod_bij (fun i _ => i.rev)
      (fun i hi => hRevFree i hi)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun i hi => ⟨i.rev, by
        have hi' : ¬ (i.1 = 0 ∨ i.1 = 2 * M) := mem_conFreeSlots_tier0_empty.mp hi
        have hi2 : i.1 < 2 * M + 1 := i.2
        dsimp only [rRev]; rw [mem_conFreeSlots_tier0_empty]; simp only [Fin.val_rev]; omega, Fin.rev_rev i⟩)
      (fun i _ => ?_)
    have hIff : (∃ j ∈ P_rev, i = midSlot j) ↔ (∃ j ∈ P_old, i.rev = midSlot j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.rev, (Finset.mem_filter.mp hj).2, hRevMid j⟩
      · rintro ⟨j, hj, hEq⟩; exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, Fin.rev_injective (by simpa [hRevMid] using hEq)⟩
    unfold slotWtAt; dsimp only [T_rev]
    by_cases hP' : ∃ j ∈ P_rev, i = midSlot j
    · rw [if_pos hP', if_pos (hIff.mp hP')]
    · rw [if_neg hP', if_neg (mt hIff.mpr hP')]
  rw [show conResGeoFloor rRev = conResGeoFloor r from rfl, hProdRev] at hP
  have hCardLe : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f (spineSlot (m := M) jM1) ∈ primLinePts z w_dir).card) ≤
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ rRev).filter fun g =>
        (∀ i ∈ conFreeSlots rRev ∅, IsSlotActiveAt st P_rev i (g i)) ∧
        g (spineSlot (m := M) j1) ∈ primLinePts z w_dir).card := by
    rw [← Finset.card_image_of_injective _ hInjR]; exact Finset.card_le_card hSubR
  exact le_trans (Nat.cast_le.mpr hCardLe)
    (le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext g; simp only [Finset.mem_filter, rRev, j1]; rfl)) hP)

set_option maxHeartbeats 2000000 in
/-- **UNIFIED 3-TIER `ConResIdx` PREDICATE PINNING ENGINE (`card_conBase_lineOrBlock_pin_le`)**:
    Handles BOTH `D3^{ext}` (`E_pin = geometricBlocked st.placed w₁ \ {w₁}`) AND `D4`
    (`E_pin = primLinePts w₁ w₂`) in ONE clean theorem at `M_aux + 1 ≤ M ≤ M_stk`:
    - Uses `card_conRes_bdyLeft_peel_le` (and reversed `tier2` right peel) for boundary endpoints;
    - Uses `card_conRes_tier0Left_collinear_peel_le` (and reversed `tier0` / `card_conRes_tier1Right_collinear_peel_le`)
      for collinear fixed-endpoint triples;
    - Uses `card_geoSeg_left_pred_pin_le` (direct on left half, reversed on right half, shifting collinear
      interior spine vertices to their adjacent non-collinear triple via `hDist`!) for ALL interior cases! -/
private theorem card_conBase_lineOrBlock_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con C_tri C_bdy saveNC saveBdy saveOut : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hCtri : 0 ≤ C_tri) (hCbdy : 0 ≤ C_bdy)
    (hSaveNC0 : 0 ≤ saveNC) (hSaveBdy0 : 0 ≤ saveBdy) (hSaveOut0 : 0 ≤ saveOut)
    (hSaveNCLe : saveNC * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ saveOut)
    (hSaveBdyLe : saveBdy ≤ saveOut)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (E_pin : Finset (Fin n × Fin n))
    (wRefOf : Fin n × Fin n → Fin n × Fin n)
    (colPred : (Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (badAnchor : Fin n × Fin n → Prop)
    (hColAnc : ∀ a b : Fin n × Fin n, a ≠ b → ¬ badAnchor a →
      b ∈ E_pin → colPred a b → a ∈ E_pin)
    (hColNonCol : ∀ d a b : Fin n × Fin n, a ≠ b → a ≠ d →
      ¬ badAnchor d → ¬ badAnchor a →
      b ∈ E_pin → colPred a b → ¬ Collinear (Process.toZ d) (Process.toZ a) (Process.toZ b) →
      ¬ colPred d a)
    (hColFixed : ∀ v x : Fin n × Fin n, v ≠ x → ¬ badAnchor v → x ∈ E_pin → colPred v x →
      v ≠ wRefOf v ∧ x ∈ primLinePts v (wRefOf v))
    (hSaveColLe : ∀ v x : Fin n × Fin n, v ≠ x → ¬ badAnchor v → x ∈ E_pin → colPred v x →
      RB2 < bdyLineHeight (v, wRefOf v) → 1 / (RB2 : ℝ) ≤ saveOut)
    (hTripleNC : ∀ (x₀ : Fin n × Fin n), ¬ badAnchor x₀ → ∀ (plOther : Bool)
      (regPin regOther : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀),
      (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regPin) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regPin)) →
      (plOther = false →
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell regOther) ∧
        k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell regOther)) →
      let hn : 0 < n := by omega
      let wPin : ℝ := concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin)
      let wOther : ℝ := if plOther then 1 / (n : ℝ) else concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther)
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
          Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
          RB2 < bdyLineHeight (x₀, pr.1) ∧
          pr.1 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
          (pr.1 ∈ E_pin ∧ ¬ colPred x₀ pr.1) ∧
          (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
          pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther).card : ℝ)) ≤
        C_tri * saveNC * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * wPin * wOther)
    (hBdyPin : ∀ L : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L →
      (match r with | .tier0 _ _ _ => False | .tier1 L₁ _ _ => L = L₁ | .tier2 L₁ L₂ _ => L = L₁ ∨ L = L₂) →
      ∀ reg₀ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀,
        (paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell reg₀) ∧
          k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell reg₀)) →
        ((st.openSet ∩ bdyLinePts L ∩ band3RegionResPts (by omega) certScheduleBaseActual.R0 M_dir hm D₀ reg₀ ∩ E_pin).card : ℝ) ≤
          C_bdy * saveBdy * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
            concreteQSlCell (by omega : 0 < n) M_dir RB2 k (band3RegionResCell reg₀)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ E_pin ∧ (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))).card : ℝ) ≤
      (16384 * (C_prev * (C_bdy + 1) + C_tri * C_w ^ M)) * saveOut * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev
  have hM60 : 60 ≤ M := le_trans p.Maux_ge_60 (Nat.le_of_succ_le hMLo)
  have hM4L : 4 * (p.Lblk + 1) + 6 ≤ M := by
    have hM := p.Maux_ge_Kpin_blocks
    have hK : 4 ≤ p.Kpin := by
      have h1 := p.Kpin_sub_two_ge_twelve_div_eps0
      have h2 : (12 : ℝ) < 12 / p.eps0 := by rw [lt_div_iff₀ p.heps0_pos]; linarith [p.heps0_lt1]
      have h3 : 2 ≤ p.Kpin - 2 := by exact_mod_cast (by linarith : (2 : ℝ) ≤ ((p.Kpin - 2 : ℕ) : ℝ))
      omega
    have hMaux : 4 * (p.Lblk + 1) + 6 ≤ p.Maux :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p.Lblk + 1) hK) 6) hM
    have hMLo' : p.Maux + 1 ≤ M := hMLo
    omega
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCprev0 : 0 ≤ C_prev := by dsimp only [C_prev]; positivity
  have hCLeBdy : 2 * C_prev * C_bdy ≤ 16384 * (C_prev * (C_bdy + 1) + C_tri * C_w ^ M) := by
    have : 0 ≤ C_tri * C_w ^ M := mul_nonneg hCtri (pow_nonneg hCw0 M)
    nlinarith
  have hCLeHalf : 4096 * C_tri * C_w ^ M + (4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M) ≤
      16384 * (C_prev * (C_bdy + 1) + C_tri * C_w ^ M) := by
    have : 0 ≤ C_tri * C_w ^ M := mul_nonneg hCtri (pow_nonneg hCw0 M)
    nlinarith
  by_cases hi0 : iStar.1 = 0
  · cases r with
    | tier0 v z T =>
      exfalso; exact (mem_conFreeSlots_tier0_empty.mp hiFree) (Or.inl hi0)
    | tier1 L₁ z T =>
      have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
            (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ∈ E_pin ∧ (∀ j : Fin ((M - 1) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
            (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))) ∈ E_pin := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, _⟩
        have hEqI : iStar = spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1)) := Fin.ext (by dsimp [spineSlot]; exact hi0)
        exact Finset.mem_filter.mpr ⟨hfG, hfAct, hEqI ▸ hfE⟩
      have hL0 := hLive (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1)))
        (by rw [mem_conFreeSlots_tier1_empty]; simp only [spineSlot, Fin.val_zero]; omega)
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [spineSlot, midSlot, Fin.val_zero] at this; omega)
      have hP := card_conRes_bdyLeft_peel_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi hCcon hCbdy hSaveBdy0
        hDisj hConPrev (ConResIdx.tier1 (n := n) (M := M) L₁ z T) (fun _ _ _ h => by cases h) hBdyLive P_old hLive E_pin
        (fun L hVal hMatch => hBdyPin L hVal hMatch _ hL0)
      dsimp only at hP
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) := by unfold conResGeoFloor; positivity
      have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
        Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
      have hPSave := le_trans hP (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSaveBdyLe (by positivity)) hFl0) hW0)
      have hB := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hPSave
      dsimp only [ConResIdx.pathLen, ConResIdx.template]
      exact hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLeBdy hSaveOut0) hFl0) hW0)
    | tier2 L₁ L₂ T =>
      have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
            (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ∈ E_pin ∧ (∀ j : Fin ((M - 2) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
            (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) ∈ E_pin := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, _⟩
        have hEqI : iStar = spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1)) := Fin.ext (by dsimp [spineSlot]; exact hi0)
        exact Finset.mem_filter.mpr ⟨hfG, hfAct, hEqI ▸ hfE⟩
      have hL0 := hLive (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) mem_conFreeSlots_tier2_empty
        (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
      have hP := card_conRes_bdyLeft_peel_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi hCcon hCbdy hSaveBdy0
        hDisj hConPrev (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) (fun _ _ _ h => by cases h) hBdyLive P_old hLive E_pin
        (fun L hVal hMatch => hBdyPin L hVal (Or.inl hMatch) _ hL0)
      dsimp only at hP
      have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
      have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
          slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
        Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
      have hPSave := le_trans hP (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSaveBdyLe (by positivity)) hFl0) hW0)
      have hB := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hPSave
      dsimp only [ConResIdx.pathLen, ConResIdx.template]
      exact hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLeBdy hSaveOut0) hFl0) hW0)
  · by_cases hiL : iStar.1 = 2 * r.pathLen
    · cases r with
      | tier0 v z T =>
        exfalso; exact (mem_conFreeSlots_tier0_empty.mp hiFree) (Or.inr hiL)
      | tier1 L₁ z T =>
        exfalso; exact (mem_conFreeSlots_tier1_empty.mp hiFree) hiL
      | tier2 L₁ L₂ T =>
        have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
              (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
              f iStar ∈ E_pin ∧ (∀ j : Fin ((M - 2) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
              (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
              f (spineSlot (m := M - 2) (Fin.last (M - 2))) ∈ E_pin := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, _⟩
          have hEqI : iStar = spineSlot (m := M - 2) (Fin.last (M - 2)) := Fin.ext (by dsimp [spineSlot, Fin.val_last]; exact hiL)
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, hEqI ▸ hfE⟩
        have hP := card_conRes_bdyRight_peel_tier2_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi
          hCcon hCbdy hSaveBdy0 hSaveBdyLe hDisj hConPrev L₁ L₂ T hBdyLive.1 hBdyLive.2 P_old hLive E_pin
          (fun hVal reg₀ hRegL => hBdyPin L₂ hVal (Or.inr rfl) reg₀ hRegL)
        dsimp only at hP
        have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
        have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
            slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
          Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
        have hB := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP
        dsimp only [ConResIdx.pathLen, ConResIdx.template]
        exact hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLeBdy hSaveOut0) hFl0) hW0)
    · by_cases hiLeft : (iStar.1 - 1) / 2 + p.Lblk < r.pathLen
      · -- LEFT HALF interior slot!
        let F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ∈ E_pin ∧ (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))
        let jS : Fin r.pathLen := ⟨(iStar.1 - 1) / 2, by have := iStar.2; omega⟩
        let F_nc := F.filter fun f => ¬ colPred (f (spineSlot jS.castSucc)) (f iStar)
        let F_col := F.filter fun f => colPred (f (spineSlot jS.castSucc)) (f iStar)
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
        have hRHSBase : 0 ≤ saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          mul_nonneg (mul_nonneg hSaveOut0 hFl0) hWProd0
        have hSplit : (F.card : ℝ) ≤ (F_nc.card : ℝ) + (F_col.card : ℝ) := by
          have hU : F ⊆ F_nc ∪ F_col := fun f hf => by
            by_cases hc : colPred (f (spineSlot jS.castSucc)) (f iStar)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hc⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hc⟩)
          exact_mod_cast le_trans (Finset.card_le_card hU) (Finset.card_union_le _ _)
        have hNCBd : (F_nc.card : ℝ) ≤ (4096 * C_tri * C_w ^ M) * saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          have hL := card_conRes_leftNC_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
            hCstk1 hCtri hSaveNC0 hSaveOut0 hSaveNCLe hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
            r hBdyLive P_old hLive E_pin colPred badAnchor hTripleNC iStar hi0 hiL hiLeft hiOpen
          dsimp only at hL
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hL
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfNC⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, hfE, hfNC, hfAnc⟩
        have hColBd : (F_col.card : ℝ) ≤ (4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M) *
            saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          by_cases hj0 : jS.1 = 0
          · have hSp0 : spineSlot jS.castSucc = spineSlot (0 : Fin (r.pathLen + 1)) := Fin.ext (by simp [spineSlot, hj0])
            have hiLe2 : iStar.1 = 1 ∨ iStar.1 = 2 := by dsimp [jS] at hj0; omega
            have hSub0 : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iStar ∈ E_pin ∧ colPred (f (spineSlot (0 : Fin (r.pathLen + 1)))) (f iStar) ∧
                (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j))) := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfCol⟩
              rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
              exact Finset.mem_filter.mpr ⟨hfG, hfAct, hfE, hSp0 ▸ hfCol, hfAnc⟩
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub0)) ?_
            clear hSub0 hSp0 hj0 jS F_nc F_col F hSplit hNCBd hFl0 hWProd0 hRHSBase
            cases r with
            | tier0 v z T =>
              let F0 := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (n := n) v z T)).filter fun f =>
                (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M) (0 : Fin (M + 1)))) (f iStar) ∧
                (∀ j : Fin (M + 1), ¬ badAnchor (f (spineSlot j)))
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              by_cases hColE : F0 = ∅
              · change (F0.card : ℝ) ≤ _; rw [hColE, Finset.card_empty, Nat.cast_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hW0
              obtain ⟨f₁, hf₁⟩ := Finset.nonempty_iff_ne_empty.mpr hColE
              rcases Finset.mem_filter.mp hf₁ with ⟨hf₁G, _, hf₁E, hCol1, hf₁Anc⟩
              have hInj1 := (Finset.mem_filter.mp hf₁G).2.1
              have hvEq1 : f₁ (spineSlot (m := M) (0 : Fin (M + 1))) = v := (Finset.mem_filter.mp hf₁G).2.2.1.2.1
              have hNeI1 : v ≠ f₁ iStar := fun h => hi0 (by
                have := congrArg Fin.val (hInj1 (hvEq1.trans h)); dsimp [spineSlot] at this; omega)
              have hNotBadV : ¬ badAnchor v := hvEq1 ▸ hf₁Anc 0
              have hvw : v ≠ wRefOf v := (hColFixed v (f₁ iStar) hNeI1 hNotBadV hf₁E (hvEq1 ▸ hCol1)).1
              let j1 : Fin (M + 1) := ⟨1, by omega⟩
              have hSub : F0 ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (n := n) v z T)).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                  f (spineSlot (m := M) j1) ∈ primLinePts v (wRefOf v) := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, _, _, hTrip, _⟩
                have hNeI : v ≠ f iStar := fun h => hi0 (by
                  have := congrArg Fin.val (hInj (hBdy.2.1.trans h)); dsimp [spineSlot] at this; omega)
                have hOnI : f iStar ∈ primLinePts v (wRefOf v) :=
                  (hColFixed v (f iStar) hNeI hNotBadV hfE (hBdy.2.1 ▸ hfCol)).2
                have hOn1 : f (spineSlot (m := M) j1) ∈ primLinePts v (wRefOf v) := by
                  let i0M : Fin M := ⟨0, by omega⟩
                  rcases hiLe2 with h1 | h2
                  · have hEqM : iStar = midSlot i0M := Fin.ext (by dsimp [midSlot, i0M]; exact h1)
                    have hT0 := (hTrip ⟨0, by dsimp only [ConResIdx.pathLen]; omega⟩).1
                    have hS0 : f (spineSlot (m := M) i0M.castSucc) = v := hBdy.2.1
                    have hS1 : i0M.succ = j1 := Fin.ext rfl
                    rw [hS0, hS1, ← hEqM] at hT0
                    have hvOn : v ∈ primLinePts v (wRefOf v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
                    exact mem_primLinePts_of_collinear_two hNeI hvOn hOnI hT0
                  · have hEqS : iStar = spineSlot (m := M) j1 := Fin.ext (by dsimp [spineSlot, j1]; exact h2)
                    exact hEqS ▸ hOnI
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hOn1⟩
              have hRB2LtW : RB2 < bdyLineHeight (v, wRefOf v) := by
                let i0M : Fin M := ⟨0, by omega⟩
                have hOn1 := (Finset.mem_filter.mp (hSub hf₁)).2.2
                have hGt := ((Finset.mem_filter.mp hf₁G).2.2.2.2.2.1 ⟨0, by dsimp only [ConResIdx.pathLen]; omega⟩).2
                have hS0 : f₁ (spineSlot (m := M) i0M.castSucc) = v := hvEq1
                have hS1 : i0M.succ = j1 := Fin.ext rfl
                rw [hS0, hS1] at hGt
                have hvNe1 : v ≠ f₁ (spineSlot (m := M) j1) := fun h => by
                  have := congrArg Fin.val (hInj1 (hvEq1.trans h)); dsimp [spineSlot, j1] at this; omega
                have hEqH := bdyLineHeight_eq_of_collinear_ne hvw hvNe1 (Finset.mem_filter.mp hOn1).2
                omega
              have hInvLe : 1 / (RB2 : ℝ) ≤ saveOut :=
                hSaveColLe v (f₁ iStar) hNeI1 hNotBadV hf₁E (hvEq1 ▸ hCol1) hRB2LtW
              have hP := card_conRes_tier0Left_collinear_peel_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCcon
                hInv hDisj hHS hConPrev hQSlLo hMomMicro hMomBdy v z hBdyLive.1 hBdyLive.2 T P_old hLive (wRefOf v) hvw
              dsimp only at hP
              have hPSave : (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i ≤
                  (4096 * C_prev) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLe (by positivity)) hFl0) hW0
              have hB := le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP) hPSave
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              change (F0.card : ℝ) ≤ _
              refine le_trans hB ?_
              have hCoef : 4096 * C_prev ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
            | tier1 L₁ z T =>
              have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1)))) (f iStar) ∧
                    (∀ j : Fin ((M - 1) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
                  (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))) ∈ E_pin := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, hfAnc⟩
                have hInj := (Finset.mem_filter.mp hfG).2.1
                have hNe : f (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1))) ≠ f iStar := fun h => hi0 (by
                  have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hColAnc _ _ hNe (hfAnc 0) hfE hfCol⟩
              have hL0 := hLive (spineSlot (m := M - 1) (0 : Fin ((M - 1) + 1)))
                (by rw [mem_conFreeSlots_tier1_empty]; simp only [spineSlot, Fin.val_zero]; omega)
                (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [spineSlot, midSlot, Fin.val_zero] at this; omega)
              have hP := card_conRes_bdyLeft_peel_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi hCcon hCbdy hSaveBdy0
                hDisj hConPrev (ConResIdx.tier1 (n := n) (M := M) L₁ z T) (fun _ _ _ h => by cases h) hBdyLive P_old hLive E_pin
                (fun L hVal hMatch => hBdyPin L hVal hMatch _ hL0)
              dsimp only at hP
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              have hPSave := le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveBdyLe (by positivity)) hFl0) hW0)
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              refine le_trans hPSave ?_
              have hCoef : 2 * C_prev * C_bdy ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
            | tier2 L₁ L₂ T =>
              have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1)))) (f iStar) ∧
                    (∀ j : Fin ((M - 2) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
                  (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) ∈ E_pin := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, hfAnc⟩
                have hInj := (Finset.mem_filter.mp hfG).2.1
                have hNe : f (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) ≠ f iStar := fun h => hi0 (by
                  have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hColAnc _ _ hNe (hfAnc 0) hfE hfCol⟩
              have hL0 := hLive (spineSlot (m := M - 2) (0 : Fin ((M - 2) + 1))) mem_conFreeSlots_tier2_empty
                (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [spineSlot, midSlot] at this; omega)
              have hP := card_conRes_bdyLeft_peel_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi hCcon hCbdy hSaveBdy0
                hDisj hConPrev (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) (fun _ _ _ h => by cases h) hBdyLive P_old hLive E_pin
                (fun L hVal hMatch => hBdyPin L hVal (Or.inl hMatch) _ hL0)
              dsimp only at hP
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              have hPSave := le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSaveBdyLe (by positivity)) hFl0) hW0)
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              refine le_trans hPSave ?_
              have hCoef : 2 * C_prev * C_bdy ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
          · -- Interior left-half collinear shift: `jS.1 > 0` → shift to `iPrev := spineSlot jS.castSucc`!
            let jPrev : Fin r.pathLen := ⟨jS.1 - 1, by omega⟩
            let iPrev : Fin (2 * r.pathLen + 1) := spineSlot jS.castSucc
            have hiP0 : iPrev.1 ≠ 0 := by simp [iPrev, spineSlot]; omega
            have hiPL : iPrev.1 ≠ 2 * r.pathLen := by simp [iPrev, spineSlot]; have := jS.2; omega
            have hiPLeft : (iPrev.1 - 1) / 2 + p.Lblk < r.pathLen := by simp [iPrev, spineSlot]; dsimp [jS] at hiLeft ⊢; omega
            have hiPOp : ¬ (∃ j ∈ P_old, iPrev = midSlot j) := by
              rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iPrev, spineSlot, midSlot] at this; omega
            have hjPEq : (⟨(iPrev.1 - 1) / 2, by have := iPrev.2; omega⟩ : Fin r.pathLen) = jPrev :=
              Fin.ext (by simp [iPrev, spineSlot, jPrev]; omega)
            have hSub : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iPrev ∈ E_pin ∧ ¬ colPred (f (spineSlot jPrev.castSucc)) (f iPrev) ∧
                (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j))) := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfCol⟩
              rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
              have hab : f iPrev ≠ f iStar := fun h => by
                have := congrArg Fin.val (hInj h); dsimp [iPrev, spineSlot, jS] at this; omega
              have had : f iPrev ≠ f (spineSlot jPrev.castSucc) := fun h => by
                have := congrArg Fin.val (hInj h); dsimp [iPrev, spineSlot, jPrev] at this; omega
              have haE : f iPrev ∈ E_pin := hColAnc _ _ hab (hfAnc jS.castSucc) hfE hfCol
              have hPrevSucc : jPrev.succ = jS.castSucc := Fin.ext (by dsimp [jPrev]; omega)
              have hNeJP : jPrev ≠ jS := fun h => by have := congrArg Fin.val h; dsimp [jPrev] at this; omega
              have hNotColDAE : ¬ Collinear (Process.toZ (f (spineSlot jPrev.castSucc))) (Process.toZ (f iPrev)) (Process.toZ (f (spineSlot jS.succ))) := by
                rcases hDist jPrev jS hNeJP with h1 | h2
                · exfalso; apply h1; rw [hPrevSucc]; unfold Collinear; ring
                · simpa [hPrevSucc, iPrev] using h2
              have hNotColDAB : ¬ Collinear (Process.toZ (f (spineSlot jPrev.castSucc))) (Process.toZ (f iPrev)) (Process.toZ (f iStar)) := by
                have hiCases : iStar = midSlot jS ∨ iStar = spineSlot jS.succ := by
                  by_cases hOdd : iStar.1 % 2 = 1
                  · exact Or.inl (Fin.ext (by simp [midSlot, jS]; omega))
                  · exact Or.inr (Fin.ext (by simp [spineSlot, jS]; omega))
                rcases hiCases with hEqI | hEqI
                · intro hColDAB
                  rw [hEqI] at hColDAB
                  apply hNotColDAE
                  have hT := (hTrip jS).1
                  have hAE : f iPrev ≠ f (midSlot jS) := hEqI ▸ hab
                  exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hAE (toZ_injective h))
                    (collinear_symm_123 hColDAB).2.2.2.1 hT)).1
                · rw [hEqI]; exact hNotColDAE
              exact Finset.mem_filter.mpr ⟨hfG, hfAct, haE,
                hColNonCol _ _ _ hab had (hfAnc jPrev.castSucc) (hfAnc jS.castSucc) hfE hfCol hNotColDAB, hfAnc⟩
            have hP := card_conRes_leftNC_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
              hCstk1 hCtri hSaveNC0 hSaveOut0 hSaveNCLe hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
              r hBdyLive P_old hLive E_pin colPred badAnchor hTripleNC iPrev hiP0 hiPL hiPLeft hiPOp
            dsimp only at hP
            rw [hjPEq] at hP
            have hNN : 0 ≤ (4096 * C_prev + 2 * C_prev * C_bdy) * saveOut * conResGeoFloor r *
                ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hWProd0
            have := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP; linarith
        have := mul_le_mul_of_nonneg_right hCLeHalf hRHSBase
        change (F.card : ℝ) ≤ _; linarith
      · -- RIGHT HALF interior slot!
        let F := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ∈ E_pin ∧ (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j)))
        have hmGe : 4 * (p.Lblk + 1) + 4 ≤ r.pathLen := by cases r <;> dsimp only [ConResIdx.pathLen] <;> omega
        have hiRight : (iStar.rev.1 - 1) / 2 + p.Lblk < r.pathLen := by
          simp only [Fin.val_rev]; have := iStar.2; omega
        let jR : Fin r.pathLen := ⟨iStar.1 / 2, by have := iStar.2; omega⟩
        have hkREq : (⟨iStar.1 / 2 + 1, by have := iStar.2; omega⟩ : Fin (r.pathLen + 1)) = jR.succ := Fin.ext rfl
        let F_nc := F.filter fun f => ¬ colPred (f (spineSlot jR.succ)) (f iStar)
        let F_col := F.filter fun f => colPred (f (spineSlot jR.succ)) (f iStar)
        have hFl0 : 0 ≤ conResGeoFloor r := by cases r <;> unfold conResGeoFloor <;> positivity
        have hWProd0 : 0 ≤ ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
        have hRHSBase : 0 ≤ saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
          mul_nonneg (mul_nonneg hSaveOut0 hFl0) hWProd0
        have hSplit : (F.card : ℝ) ≤ (F_nc.card : ℝ) + (F_col.card : ℝ) := by
          have hU : F ⊆ F_nc ∪ F_col := fun f hf => by
            by_cases hc : colPred (f (spineSlot jR.succ)) (f iStar)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hc⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hc⟩)
          exact_mod_cast le_trans (Finset.card_le_card hU) (Finset.card_union_le _ _)
        have hNCBd : (F_nc.card : ℝ) ≤ (4096 * C_tri * C_w ^ M) * saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          have hR := card_conRes_rightNC_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
            hCstk1 hCtri hSaveNC0 hSaveOut0 hSaveNCLe hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
            r hBdyLive P_old hLive E_pin colPred badAnchor hTripleNC iStar hi0 hiL hiRight hiOpen
          dsimp only at hR
          rw [hkREq] at hR
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hR
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfNC⟩
          rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
          exact Finset.mem_filter.mpr ⟨hfG, hfAct, hfE, hfNC, hfAnc⟩
        have hColBd : (F_col.card : ℝ) ≤ (4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M) *
            saveOut * conResGeoFloor r *
            ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
          by_cases hjLast : jR.1 = r.pathLen - 1
          · have hSpLast : spineSlot jR.succ = spineSlot (Fin.last r.pathLen) := Fin.ext (by simp [spineSlot, hjLast]; omega)
            have hiEnd : iStar.1 = 2 * (r.pathLen - 1) ∨ iStar.1 = 2 * (r.pathLen - 1) + 1 := by
              dsimp [jR] at hjLast; have := iStar.2; omega
            have hSubLast : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iStar ∈ E_pin ∧ colPred (f (spineSlot (Fin.last r.pathLen))) (f iStar) ∧
                (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j))) := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfCol⟩
              rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
              exact Finset.mem_filter.mpr ⟨hfG, hfAct, hfE, hSpLast ▸ hfCol, hfAnc⟩
            refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubLast)) ?_
            clear hSubLast hSpLast hjLast jR hkREq F_nc F_col F hSplit hNCBd hiRight hmGe hFl0 hWProd0 hRHSBase
            cases r with
            | tier0 v z T =>
              let FL := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (n := n) v z T)).filter fun f =>
                (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M) (Fin.last M))) (f iStar) ∧
                (∀ j : Fin (M + 1), ¬ badAnchor (f (spineSlot j)))
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier0 (n := n) v z T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              by_cases hColE : FL = ∅
              · change (FL.card : ℝ) ≤ _; rw [hColE, Finset.card_empty, Nat.cast_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hW0
              obtain ⟨f₁, hf₁⟩ := Finset.nonempty_iff_ne_empty.mpr hColE
              rcases Finset.mem_filter.mp hf₁ with ⟨hf₁G, _, hf₁E, hCol1, hf₁Anc⟩
              have hInj1 := (Finset.mem_filter.mp hf₁G).2.1
              have hzEq1 : f₁ (spineSlot (m := M) (Fin.last M)) = z := (Finset.mem_filter.mp hf₁G).2.2.1.2.2
              have hNeI1 : z ≠ f₁ iStar := fun h => hiL (by
                have := congrArg Fin.val (hInj1 (hzEq1.trans h)); dsimp [spineSlot, Fin.val_last, ConResIdx.pathLen] at this ⊢; omega)
              have hNotBadZ : ¬ badAnchor z := hzEq1 ▸ hf₁Anc (Fin.last M)
              have hzw : z ≠ wRefOf z := (hColFixed z (f₁ iStar) hNeI1 hNotBadZ hf₁E (hzEq1 ▸ hCol1)).1
              let jM1 : Fin (M + 1) := ⟨M - 1, by omega⟩
              have hSub : FL ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (n := n) v z T)).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                  f (spineSlot (m := M) jM1) ∈ primLinePts z (wRefOf z) := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, _, _, hTrip, _⟩
                have hNeI : z ≠ f iStar := fun h => hiL (by
                  have := congrArg Fin.val (hInj (hBdy.2.2.trans h)); dsimp [spineSlot, Fin.val_last, ConResIdx.pathLen] at this ⊢; omega)
                have hOnI : f iStar ∈ primLinePts z (wRefOf z) :=
                  (hColFixed z (f iStar) hNeI hNotBadZ hfE (hBdy.2.2 ▸ hfCol)).2
                have hOnM1 : f (spineSlot (m := M) jM1) ∈ primLinePts z (wRefOf z) := by
                  dsimp only [ConResIdx.pathLen] at hiEnd
                  rcases hiEnd with hE | hO
                  · have hEqS : iStar = spineSlot (m := M) jM1 := Fin.ext (by dsimp [spineSlot, jM1]; exact hE)
                    exact hEqS ▸ hOnI
                  · have hEqM : iStar = midSlot (⟨M - 1, by omega⟩ : Fin M) := Fin.ext (by dsimp [midSlot]; exact hO)
                    have hT := (hTrip ⟨M - 1, by omega⟩).1
                    have hCs : (⟨M - 1, by omega⟩ : Fin M).castSucc = jM1 := Fin.ext rfl
                    have hSu : (⟨M - 1, by omega⟩ : Fin M).succ = Fin.last M := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
                    rw [hCs, hSu, hBdy.2.2, ← hEqM] at hT
                    have hzOn : z ∈ primLinePts z (wRefOf z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
                    exact mem_primLinePts_of_collinear_two hNeI hzOn hOnI (collinear_symm_123 hT).2.2.1
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hOnM1⟩
              have hRB2LtW : RB2 < bdyLineHeight (z, wRefOf z) := by
                have hOnM1 := (Finset.mem_filter.mp (hSub hf₁)).2.2
                have hGt := ((Finset.mem_filter.mp hf₁G).2.2.2.2.2.1 ⟨M - 1, by dsimp only [ConResIdx.pathLen]; omega⟩).2
                have hCs : (⟨M - 1, by omega⟩ : Fin M).castSucc = jM1 := Fin.ext rfl
                have hSu : (⟨M - 1, by omega⟩ : Fin M).succ = Fin.last M := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
                rw [hCs, hSu, hzEq1, bdyLineHeight_symm] at hGt
                have hzNe1 : z ≠ f₁ (spineSlot (m := M) jM1) := fun h => by
                  have := congrArg Fin.val (hInj1 (hzEq1.trans h)); dsimp [spineSlot, jM1, Fin.val_last] at this; omega
                have hEqH := bdyLineHeight_eq_of_collinear_ne hzw hzNe1 (Finset.mem_filter.mp hOnM1).2
                omega
              have hInvLe : 1 / (RB2 : ℝ) ≤ saveOut :=
                hSaveColLe z (f₁ iStar) hNeI1 hNotBadZ hf₁E (hzEq1 ▸ hCol1) hRB2LtW
              have hP := card_conRes_tier0Right_collinear_peel_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCcon
                hInv hDisj hHS hConPrev hQSlLo hMomMicro hMomBdy v z hBdyLive.1 hBdyLive.2 T P_old hLive (wRefOf z) hzw
              dsimp only at hP
              have hPSave : (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i ≤
                  (4096 * C_prev) * saveOut * conResGeoFloor (ConResIdx.tier0 (n := n) v z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier0 (n := n) v z T) ∅, slotWtAt hn M_dir RB2 k m_micro D₀ M P_old T.region i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLe (by positivity)) hFl0) hW0
              have hB := le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP) hPSave
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              change (FL.card : ℝ) ≤ _
              refine le_trans hB ?_
              have hCoef : 4096 * C_prev ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
            | tier1 L₁ z T =>
              let FL := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
                (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M - 1) (Fin.last (M - 1)))) (f iStar) ∧
                (∀ j : Fin ((M - 1) + 1), ¬ badAnchor (f (spineSlot j)))
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              by_cases hColE : FL = ∅
              · change (FL.card : ℝ) ≤ _; rw [hColE, Finset.card_empty, Nat.cast_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hW0
              obtain ⟨f₁, hf₁⟩ := Finset.nonempty_iff_ne_empty.mpr hColE
              rcases Finset.mem_filter.mp hf₁ with ⟨hf₁G, _, hf₁E, hCol1, hf₁Anc⟩
              have hInj1 := (Finset.mem_filter.mp hf₁G).2.1
              have hzEq1 : f₁ (spineSlot (m := M - 1) (Fin.last (M - 1))) = z := (Finset.mem_filter.mp hf₁G).2.2.1.2.2.1
              have hNeI1 : z ≠ f₁ iStar := fun h => hiL (by
                have := congrArg Fin.val (hInj1 (hzEq1.trans h)); dsimp [spineSlot, Fin.val_last, ConResIdx.pathLen] at this ⊢; omega)
              have hNotBadZ : ¬ badAnchor z := hzEq1 ▸ hf₁Anc (Fin.last (M - 1))
              have hzw : z ≠ wRefOf z := (hColFixed z (f₁ iStar) hNeI1 hNotBadZ hf₁E (hzEq1 ▸ hCol1)).1
              let jM2 : Fin ((M - 1) + 1) := ⟨M - 2, by omega⟩
              have hSub : FL ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 (n := n) (M := M) L₁ z T)).filter fun f =>
                  (∀ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                  f (spineSlot (m := M - 1) jM2) ∈ primLinePts z (wRefOf z) := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, _⟩
                rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hBdy, _, _, hTrip, _⟩
                have hNeI : z ≠ f iStar := fun h => hiL (by
                  have := congrArg Fin.val (hInj (hBdy.2.2.1.trans h)); dsimp [spineSlot, Fin.val_last, ConResIdx.pathLen] at this ⊢; omega)
                have hOnI : f iStar ∈ primLinePts z (wRefOf z) :=
                  (hColFixed z (f iStar) hNeI hNotBadZ hfE (hBdy.2.2.1 ▸ hfCol)).2
                have hOnM2 : f (spineSlot (m := M - 1) jM2) ∈ primLinePts z (wRefOf z) := by
                  have hiEnd' : iStar.1 = 2 * (M - 2) ∨ iStar.1 = 2 * (M - 2) + 1 := by
                    dsimp only [ConResIdx.pathLen] at hiEnd; omega
                  rcases hiEnd' with hE | hO
                  · have hEqS : iStar = spineSlot (m := M - 1) jM2 := Fin.ext (by dsimp [spineSlot, jM2]; exact hE)
                    exact hEqS ▸ hOnI
                  · have hEqM : iStar = midSlot (⟨M - 2, by omega⟩ : Fin (M - 1)) := Fin.ext (by dsimp [midSlot]; exact hO)
                    have hT := (hTrip ⟨M - 2, by omega⟩).1
                    have hCs : (⟨M - 2, by omega⟩ : Fin (M - 1)).castSucc = jM2 := Fin.ext rfl
                    have hSu : (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = Fin.last (M - 1) := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
                    rw [hCs, hSu, hBdy.2.2.1, ← hEqM] at hT
                    have hzOn : z ∈ primLinePts z (wRefOf z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
                    exact mem_primLinePts_of_collinear_two hNeI hzOn hOnI (collinear_symm_123 hT).2.2.1
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hOnM2⟩
              have hRB2LtW : RB2 < bdyLineHeight (z, wRefOf z) := by
                have hOnM2 := (Finset.mem_filter.mp (hSub hf₁)).2.2
                have hGt := ((Finset.mem_filter.mp hf₁G).2.2.2.2.2.1 ⟨M - 2, by dsimp only [ConResIdx.pathLen]; omega⟩).2
                have hCs : (⟨M - 2, by omega⟩ : Fin (M - 1)).castSucc = jM2 := Fin.ext rfl
                have hSu : (⟨M - 2, by omega⟩ : Fin (M - 1)).succ = Fin.last (M - 1) := Fin.ext (by simp [Fin.succ, Fin.val_last]; omega)
                rw [hCs, hSu, hzEq1, bdyLineHeight_symm] at hGt
                have hzNe1 : z ≠ f₁ (spineSlot (m := M - 1) jM2) := fun h => by
                  have := congrArg Fin.val (hInj1 (hzEq1.trans h)); dsimp [spineSlot, jM2, Fin.val_last] at this; omega
                have hEqH := bdyLineHeight_eq_of_collinear_ne hzw hzNe1 (Finset.mem_filter.mp hOnM2).2
                omega
              have hInvLe : 1 / (RB2 : ℝ) ≤ saveOut :=
                hSaveColLe z (f₁ iStar) hNeI1 hNotBadZ hf₁E (hzEq1 ▸ hCol1) hRB2LtW
              have hP := card_conRes_tier1Right_collinear_peel_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi hCcon
                hInv hDisj hHS hConPrev hQSlLo hMomMicro hMomBdy L₁ z hBdyLive.1 hBdyLive.2 T P_old hLive (wRefOf z) hzw
              dsimp only at hP
              have hPSave : (4096 * C_prev) * (1 / (RB2 : ℝ)) * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
                    slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i ≤
                  (4096 * C_prev) * saveOut * conResGeoFloor (ConResIdx.tier1 (n := n) (M := M) L₁ z T) *
                  ∏ i ∈ conFreeSlots (ConResIdx.tier1 (n := n) (M := M) L₁ z T) ∅,
                    slotWtAt hn M_dir RB2 k m_micro D₀ (M - 1) P_old T.region i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLe (by positivity)) hFl0) hW0
              have hB := le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP) hPSave
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              change (FL.card : ℝ) ≤ _
              refine le_trans hB ?_
              have hCoef : 4096 * C_prev ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
            | tier2 L₁ L₂ T =>
              have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f iStar ∈ E_pin ∧ colPred (f (spineSlot (m := M - 2) (Fin.last (M - 2)))) (f iStar) ∧
                    (∀ j : Fin ((M - 2) + 1), ¬ badAnchor (f (spineSlot j)))) ⊆
                  (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T)).filter fun f =>
                    (∀ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅, IsSlotActiveAt st P_old i (f i)) ∧
                    f (spineSlot (m := M - 2) (Fin.last (M - 2))) ∈ E_pin := by
                intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hfE, hfCol, hfAnc⟩
                have hInj := (Finset.mem_filter.mp hfG).2.1
                have hNe : f (spineSlot (m := M - 2) (Fin.last (M - 2))) ≠ f iStar := fun h => hiL (by
                  have := congrArg Fin.val (hInj h); dsimp [spineSlot, Fin.val_last, ConResIdx.pathLen] at this ⊢; omega)
                exact Finset.mem_filter.mpr ⟨hfG, hfAct, hColAnc _ _ hNe (hfAnc (Fin.last (M - 2))) hfE hfCol⟩
              have hP := card_conRes_bdyRight_peel_tier2_le hn8 hRB2 hRB2LeR hRLeN hm hMLo hMHi
                hCcon hCbdy hSaveBdy0 hSaveBdyLe hDisj hConPrev L₁ L₂ T hBdyLive.1 hBdyLive.2 P_old hLive E_pin
                (fun hVal reg₀ hRegL => hBdyPin L₂ hVal (Or.inr rfl) reg₀ hRegL)
              dsimp only at hP
              have hFl0 : 0 ≤ conResGeoFloor (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) := by unfold conResGeoFloor; positivity
              have hW0 : 0 ≤ ∏ i ∈ conFreeSlots (ConResIdx.tier2 (n := n) (M := M) L₁ L₂ T) ∅,
                  slotWtAt hn M_dir RB2 k m_micro D₀ (M - 2) P_old T.region i :=
                Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le
              have hB := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP
              dsimp only [ConResIdx.pathLen, ConResIdx.template]
              refine le_trans hB ?_
              have hCoef : 2 * C_prev * C_bdy ≤
                  4096 * C_prev + 2 * C_prev * C_bdy + 4096 * C_tri * C_w ^ M :=
                le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCoef hSaveOut0) hFl0) hW0
          · -- Interior right-half collinear shift: `jR.1 < r.pathLen - 1` → shift to `iNext := spineSlot jR.succ`!
            let jNext : Fin r.pathLen := ⟨jR.1 + 1, by have := jR.2; omega⟩
            let iNext : Fin (2 * r.pathLen + 1) := spineSlot jR.succ
            have hiN0 : iNext.1 ≠ 0 := by simp [iNext, spineSlot]
            have hiNL : iNext.1 ≠ 2 * r.pathLen := by simp [iNext, spineSlot]; have := jR.2; omega
            have hiNRight : (iNext.rev.1 - 1) / 2 + p.Lblk < r.pathLen := by
              simp only [Fin.val_rev, iNext, spineSlot, Fin.val_succ, jR]
              simp only [Fin.val_rev] at hiRight; have := iStar.2; omega
            have hiNOp : ¬ (∃ j ∈ P_old, iNext = midSlot j) := by
              rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; dsimp [iNext, spineSlot, midSlot] at this; omega
            have hkNEq : (⟨iNext.1 / 2 + 1, by have := iNext.2; omega⟩ : Fin (r.pathLen + 1)) = jNext.succ :=
              Fin.ext (by simp [iNext, spineSlot, jNext])
            have hSub : F_col ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
                f iNext ∈ E_pin ∧ ¬ colPred (f (spineSlot jNext.succ)) (f iNext) ∧
                (∀ j : Fin (r.pathLen + 1), ¬ badAnchor (f (spineSlot j))) := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfCol⟩
              rcases Finset.mem_filter.mp hfF with ⟨hfG, hfAct, hfE, hfAnc⟩
              rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, hDist⟩
              have hab : f iNext ≠ f iStar := fun h => by
                have := congrArg Fin.val (hInj h); dsimp [iNext, spineSlot, jR] at this; omega
              have had : f iNext ≠ f (spineSlot jNext.succ) := fun h => by
                have := congrArg Fin.val (hInj h); dsimp [iNext, spineSlot, jNext] at this; omega
              have haE : f iNext ∈ E_pin := hColAnc _ _ hab (hfAnc jR.succ) hfE hfCol
              have hNextCS : jNext.castSucc = jR.succ := Fin.ext rfl
              have hNeJN : jR ≠ jNext := fun h => by have := congrArg Fin.val h; dsimp [jNext] at this; omega
              have hNotColDAE : ¬ Collinear (Process.toZ (f (spineSlot jNext.succ))) (Process.toZ (f iNext)) (Process.toZ (f (spineSlot jR.castSucc))) := by
                rcases hDist jR jNext hNeJN with h1 | h2
                · exfalso; apply h1; rw [hNextCS]; unfold Collinear; ring
                · intro hCol; apply h2; exact (collinear_symm_123 hCol).2.2.1
              have hNotColDAB : ¬ Collinear (Process.toZ (f (spineSlot jNext.succ))) (Process.toZ (f iNext)) (Process.toZ (f iStar)) := by
                have hiCases : iStar = spineSlot jR.castSucc ∨ iStar = midSlot jR := by
                  by_cases hEv : iStar.1 % 2 = 0
                  · exact Or.inl (Fin.ext (by simp [spineSlot, jR]; omega))
                  · exact Or.inr (Fin.ext (by simp [midSlot, jR]; omega))
                rcases hiCases with hEqI | hEqI
                · rw [hEqI]; exact hNotColDAE
                · intro hColDAB
                  rw [hEqI] at hColDAB
                  apply hNotColDAE
                  have hT := (hTrip jR).1
                  have hAE : f iNext ≠ f (midSlot jR) := hEqI ▸ hab
                  exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hAE (toZ_injective h))
                    (collinear_symm_123 hColDAB).2.2.2.1 (collinear_symm_123 hT).2.2.1)).1
              exact Finset.mem_filter.mpr ⟨hfG, hfAct, haE,
                hColNonCol _ _ _ hab had (hfAnc jNext.succ) (hfAnc jR.succ) hfE hfCol hNotColDAB, hfAnc⟩
            have hP := card_conRes_rightNC_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
              hCstk1 hCtri hSaveNC0 hSaveOut0 hSaveNCLe hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy
              r hBdyLive P_old hLive E_pin colPred badAnchor hTripleNC iNext hiN0 hiNL hiNRight hiNOp
            dsimp only at hP
            rw [hkNEq] at hP
            have hNN : 0 ≤ (4096 * C_prev + 2 * C_prev * C_bdy) * saveOut * conResGeoFloor r *
                ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i :=
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hSaveOut0) hFl0) hWProd0
            have := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hP; linarith
        have := mul_le_mul_of_nonneg_right hCLeHalf hRHSBase
        change (F.card : ℝ) ≤ _; linarith

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2048 in
/-- **MASTER 3-TIER `ConResIdx` `D3^{ext}` GEOMETRIC-BLOCKING PINNING (`card_conBase_geomBlocked_pin_le`)**:
    Clean corollary of `card_conBase_lineOrBlock_pin_le` for `E_pin = (geometricBlocked st.placed w₁).erase w₁`! -/
theorem card_conBase_geomBlocked_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hkN : k ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k (pref (Fin.last k)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last k)).openSet (pref (Fin.last k)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k (pref (Fin.last k)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k (pref (Fin.last k)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k (pref (Fin.last k)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨k, Nat.lt_succ_of_le hkN⟩ pref)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k (pref (Fin.last k)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last k)).placed ∧ z ∉ (pref (Fin.last k)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last k)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last k)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last k)).placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ : Fin n × Fin n) (hw1NotPl : w₁ ∉ (pref (Fin.last k)).placed)
    (hw1NotBdy : match r with
      | .tier0 v z _ => w₁ ≠ v ∧ w₁ ≠ z
      | .tier1 L₁ z _ => (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧ w₁ ≠ z
      | .tier2 L₁ L₂ _ =>
          (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₁ ∧ w₁ ∈ bdyLinePts L₁)) ∧
          (∀ u ∈ (pref (Fin.last k)).placed, ¬ (u ∈ bdyLinePts L₂ ∧ w₁ ∈ bdyLinePts L₂))) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let st := pref (Fin.last k)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let C_tot : ℝ := 16384 * (C_prev * (C_bdy + 1) + C_gbT * C_w ^ M)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
        (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)).card : ℝ) ≤
      C_tot * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p st D K_ref C_w C_gbT C_bdy C_prev C_tot
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hSaveNC : ((RB2 : ℝ) * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc _ ≤ ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0)) *
              ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) := by
            have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
            have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_pos_of_pos hnPos (-(955 / 1000 : ℝ) * certEps0)).le (Real.rpow_pos_of_pos hnPos ((5 / 1000 : ℝ) * certEps0)).le)
            linarith
      _ = (n : ℝ) ^ (-(57 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      _ = 1 := Real.rpow_zero _
  have hSaveBdy : (RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc (RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) * (RB2 : ℝ)
        ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) *
            (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) := by
          have h1 := mul_le_mul hRB2Bound hRB2Bound hRB2Pos.le (by positivity)
          have h2 := mul_le_mul h1 hLogRB2 (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) (by positivity)
          have := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hnPos (-(755 / 1000 : ℝ) * certEps0)).le
          linarith
      _ = (n : ℝ) ^ (-(365 / 1000 : ℝ) * certEps0) := by
          rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      _ = 1 := Real.rpow_zero _
  have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ≠ w₁ ∧ f iStar ∈ geometricBlocked st.placed w₁ ∧
        (∀ j : Fin (r.pathLen + 1), f (spineSlot j) ≠ w₁)) ⊆
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ (geometricBlocked st.placed w₁).erase w₁ ∧
        (∀ j : Fin (r.pathLen + 1), ¬ (f (spineSlot j) = w₁))) := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hNe, hGB, hfSp⟩
    exact Finset.mem_filter.mpr ⟨hfG, hfAct, Finset.mem_erase.mpr ⟨hNe, hGB⟩, hfSp⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) ?_
  have hCbdyNN : 0 ≤ C_bdy := by
    dsimp only [C_bdy]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hSave0 : 0 ≤ (RB2 : ℝ) * Real.log (n : ℝ) * ((n : ℝ) ^ (-(755 / 1000 : ℝ) * certEps0)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn1)) (Real.rpow_nonneg hnPos.le _)
  have hMain := card_conBase_lineOrBlock_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
    hCstk1 hCcon (C_tri := C_gbT) (C_bdy := C_bdy)
    (by dsimp only [C_gbT]; exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    hCbdyNN
    (by positivity) (by positivity) (by positivity) hSaveNC hSaveBdy hInv hDisj hHS hStk1 hPreExt hConPrev
    hQSlLo hMomMicro hMomBdy r hBdyLive P_old iStar hiFree hiOpen hLive
    ((geometricBlocked st.placed w₁).erase w₁) (fun _ => w₁)
    (fun x y => Collinear (Process.toZ x) (Process.toZ w₁) (Process.toZ y)) (fun x => x = w₁)
    (fun a b _ ha hbE hCol => by
      rcases Finset.mem_erase.mp hbE with ⟨hbw, hbGB⟩
      rcases (Finset.mem_filter.mp hbGB).2 with rfl | ⟨u, huPl, hColU⟩
      · exact (hbw rfl).elim
      · refine Finset.mem_erase.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr ⟨u, huPl, ?_⟩⟩⟩
        exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hbw (toZ_injective h).symm)
          (collinear_symm_123 hColU).2.2.2.1 (collinear_symm_123 hCol).2.2.2.1)).1)
    (fun d a b _ _ _ ha hbE hColAB hNotColDAB hColDA => by
      apply hNotColDAB
      exact (collinear_symm_123 (collinear_trans_of_ne (fun h => ha (toZ_injective h))
        (collinear_symm_123 hColDA).2.2.1 hColAB)).1)
    (fun v x _ hv _ hCol => ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hCol⟩⟩)
    (fun _ _ _ _ _ _ _ => le_rfl)
    (fun x₀ hx₀ plOther regPin regOther hLP hLO => by
      have hSubT : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ∈ (geometricBlocked st.placed w₁).erase w₁ ∧ ¬ Collinear (Process.toZ x₀) (Process.toZ w₁) (Process.toZ pr.1)) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w₁ ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            ¬ Collinear (Process.toZ x₀) (Process.toZ w₁) (Process.toZ pr.1) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w₁ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
        intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hInP, ⟨hEr, hNC⟩, h7, h8⟩
        rcases Finset.mem_erase.mp hEr with ⟨h1w, h1GB⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h1w, h4, hNC, h5,
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hInP).1, h1GB⟩, (Finset.mem_inter.mp hInP).2⟩, h7, h8⟩
      exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext pr; simp only [Finset.mem_filter]; rfl))
        (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubT))
          (card_triple_geomBlocked_noncol_le (by omega) hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hkN hInv hHS hPreExt hNotHaz
            hQSlLo hMomMicro hMomBdy x₀ w₁ hx₀ hw1NotPl plOther regPin regOther hLP hLO)))
    (fun L hVal hMatch reg₀ hL0 => by
      have hNoPlOnL : ∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L ∧ w₁ ∈ bdyLinePts L) := by
        cases r with
        | tier0 _ _ _ => exact hMatch.elim
        | tier1 L₁ _ _ => subst hMatch; exact hw1NotBdy.1
        | tier2 L₁ L₂ _ => rcases hMatch with rfl | rfl; exact hw1NotBdy.1; exact hw1NotBdy.2
      by_cases hwOnL : Collinear (Process.toZ L.1) (Process.toZ L.2) (Process.toZ w₁)
      · have hwMem : w₁ ∈ bdyLinePts L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwOnL⟩
        have hEmp : st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀ ∩ ((geometricBlocked st.placed w₁).erase w₁) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          have hxL : x ∈ bdyLinePts L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
          rcases Finset.mem_erase.mp (Finset.mem_inter.mp hx).2 with ⟨hxw, hxGB⟩
          rcases (Finset.mem_filter.mp hxGB).2 with rfl | ⟨u, huPl, hColU⟩
          · exact hxw rfl
          · have huL : u ∈ bdyLinePts L :=
              mem_primLinePts_of_collinear_two hxw.symm hwMem hxL (collinear_symm_123 hColU).2.2.2.1
            exact hNoPlOnL u huPl ⟨huL, hwMem⟩
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have hQPos : 0 < concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := Real.exp_pos _
        exact mul_nonneg (mul_nonneg (mul_nonneg hCbdyNN hSave0)
          (div_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hQPos.le
      · have hSubB : st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀ ∩ ((geometricBlocked st.placed w₁).erase w₁) ⊆
            (st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀).filter fun x =>
              x ≠ w₁ ∧ x ∈ geometricBlocked st.placed w₁ := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨h1, Finset.mem_erase.mp h2⟩
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubB))
          (card_bdy_geomBlocked_pin_le (by omega) hR0 hRB2 hRB2LeR hRLeN hRbdyHi hm hkN hDisj
            hPreExt hNotHaz hQSlLo L hVal w₁ hw1NotPl hwOnL reg₀ hL0))
  dsimp only [C_tot, C_prev, C_bdy, C_gbT, C_w, st, p]
  exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext f; simp only [Finset.mem_filter]; rfl)) hMain

/-- **MASTER 3-TIER `ConResIdx` `D4` FIXED-LINE PINNING (`card_conBase_anyLine_pin_le`)**:
    Clean corollary of `card_conBase_lineOrBlock_pin_le` for `E_pin = primLinePts w₁ w₂` (`w₁ ≠ w₂`)
    with `¬ (w₁ ∈ bdyLinePts L ∧ w₂ ∈ bdyLinePts L)` on every boundary line `L` of `r` (otherwise `r` is retired)! -/
theorem card_conBase_anyLine_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂)
    (hwNotBdy : match r with
      | .tier0 _ _ _ => True
      | .tier1 L₁ _ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁)
      | .tier2 L₁ L₂ _ => ¬ (w₁ ∈ bdyLinePts L₁ ∧ w₂ ∈ bdyLinePts L₁) ∧ ¬ (w₁ ∈ bdyLinePts L₂ ∧ w₂ ∈ bdyLinePts L₂)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let C_tot : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ M)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ primLinePts w₁ w₂).card : ℝ) ≤
      C_tot * (1 / (RB2 : ℝ)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev C_tot
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hSaveNC : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos]
    calc _ ≤ ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) * (n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) *
              (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) :=
            mul_le_mul_of_nonneg_left hRB2Bound (by positivity)
      _ = (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
      _ = 1 := Real.rpow_zero _
  have hMain := card_conBase_lineOrBlock_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
    hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity) (by positivity) (by positivity) hSaveNC le_rfl hInv hDisj hHS hStk1 hPreExt hConPrev
    hQSlLo hMomMicro hMomBdy r hBdyLive P_old iStar hiFree hiOpen hLive
    (primLinePts w₁ w₂) (fun v => if v = w₁ then w₂ else w₁)
    (fun x _ => Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x)) (fun _ => False)
    (fun a _ _ _ _ hCol => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hCol⟩)
    (fun d a b _ _ _ _ hbE hColA hNotColDAB hColD => by
      apply hNotColDAB
      have hColB : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ b) := (Finset.mem_filter.mp hbE).2
      have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
      have hAD := collinear_trans_of_ne h12 hColA hColD
      have hAB := collinear_trans_of_ne h12 hColA hColB
      by_cases hw1a : w₁ = a
      · subst hw1a; exact (collinear_symm_123 (collinear_trans_of_ne h12 hColD hColB)).1
      · exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hw1a (toZ_injective h).symm)
          (collinear_symm_123 hAD).1 (collinear_symm_123 hAB).1)).1)
    (fun v x _ _ hxE hColV => by
      have hColX : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x) := (Finset.mem_filter.mp hxE).2
      have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
      split_ifs with hv1
      · subst hv1; exact ⟨hw12, hxE⟩
      · refine ⟨hv1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
        exact (collinear_symm_123 (collinear_trans_of_ne h12 hColV hColX)).1)
    (fun _ _ _ _ _ _ _ => le_rfl)
    (fun x₀ _ plOther regPin regOther hLP hLO => by
      by_cases hCol : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)
      · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ∈ primLinePts w₁ w₂ ∧ ¬ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
          exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.1.2 hCol
        dsimp only
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have hQPin : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) := (Real.exp_pos _).le
        have hQOth : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := (Real.exp_pos _).le
        split_ifs <;> positivity
      · have hSubT : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ∈ primLinePts w₁ w₂ ∧ ¬ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
          intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hInP, ⟨hOn, _⟩, h7, h8⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hInP).1, hOn⟩, (Finset.mem_inter.mp hInP).2⟩, h7, h8⟩
        exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext pr; simp only [Finset.mem_filter]; rfl))
          (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubT))
            (card_triple_anyLine_noncol_le (by omega) hRB2 hm hPreExt hQSlLo x₀ w₁ w₂ hw12 hCol plOther regPin regOther hLP hLO)))
    (fun L hVal hMatch reg₀ hL0 => by
      have hDiffL : ¬ (w₁ ∈ bdyLinePts L ∧ w₂ ∈ bdyLinePts L) := by
        cases r with
        | tier0 _ _ _ => exact hMatch.elim
        | tier1 L₁ _ _ => subst hMatch; exact hwNotBdy
        | tier2 L₁ L₂ _ => rcases hMatch with rfl | rfl; exact hwNotBdy.1; exact hwNotBdy.2
      have hCard1 : (st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀ ∩ primLinePts w₁ w₂).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        by_contra hxy
        have hxL : x ∈ bdyLinePts L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
        have hyL : y ∈ bdyLinePts L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).2
        have hxW : x ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp hx).2
        have hyW : y ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp hy).2
        have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
        have hCol1 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ w₁) := by
          have hA := (Finset.mem_filter.mp hxW).2; have hB := (Finset.mem_filter.mp hyW).2
          exact (collinear_symm_123 (collinear_trans_of_ne h12 hA hB)).2.2.2.1
        have hCol2 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ w₂) := by
          have hA := (collinear_symm_123 (Finset.mem_filter.mp hxW).2).1
          have hB := (collinear_symm_123 (Finset.mem_filter.mp hyW).2).1
          exact (collinear_symm_123 (collinear_trans_of_ne h12.symm hA hB)).2.2.2.1
        exact hDiffL ⟨mem_primLinePts_of_collinear_two hxy hxL hyL hCol1, mem_primLinePts_of_collinear_two hxy hxL hyL hCol2⟩
      have hQ := hQSlLo _ hL0.1 hL0.2
      have hHL1 : 1 ≤ bdyLineHeight L := le_trans hRB2 hVal.2.1.le
      have hHLLe : (bdyLineHeight L : ℝ) + 1 ≤ 2 * (R_bdy : ℝ) := by
        have := hVal.2.2; exact_mod_cast (by omega : bdyLineHeight L + 1 ≤ 2 * R_bdy)
      have hDenLe : (RB2 : ℝ) * ((bdyLineHeight L : ℝ) + 1) ≤ 2 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
        calc (RB2 : ℝ) * ((bdyLineHeight L : ℝ) + 1)
            ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) :=
              mul_le_mul hRB2Bound (le_trans hHLLe (mul_le_mul_of_nonneg_left hRbdyHi (by norm_num))) (by positivity) (by positivity)
          _ = 2 * (n : ℝ) ^ ((39 / 100 : ℝ) * certEps0) := by
              rw [show (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) =
                2 * ((n : ℝ) ^ ((19 / 100 : ℝ) * certEps0) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) by ring, ← Real.rpow_add hnPos]
              congr 2; ring
          _ ≤ 2 * (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)) (by norm_num)
          _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) := by
              rw [← Real.rpow_add hnPos]; congr 2; ring
          _ = 2 * (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
              rw [Real.rpow_one, mul_assoc]
          _ ≤ 2 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) :=
              mul_le_mul_of_nonneg_left hQ (by positivity)
      have hOneLe : (1 : ℝ) ≤ 2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
        have hDenPos : (0 : ℝ) < (RB2 : ℝ) * ((bdyLineHeight L : ℝ) + 1) := by positivity
        rw [show 2 * (1 / (RB2 : ℝ)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) =
          (2 * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) / ((RB2 : ℝ) * ((bdyLineHeight L : ℝ) + 1)) by
            field_simp [hRB2Pos.ne', (show ((bdyLineHeight L : ℝ) + 1) ≠ 0 by positivity)],
          le_div_iff₀ hDenPos, one_mul]
        exact hDenLe
      exact le_trans (by exact_mod_cast hCard1) hOneLe)
  dsimp only [C_tot, C_prev, C_w, D, p]
  dsimp only at hMain
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hMain
  exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ))
    (by ext f; simp only [Finset.mem_filter, not_false_eq_true, implies_true, and_true])) hMain

/-- **SHARP LOW-SLOPE LINE PINNING FOR `StkResIdx` (`bdyLineHeight (w₁, w₂) ≤ RB2`)**:
    Saves **`m_micro² * n^{-0.955 * certEps0}`** (beats `8 * RB2` summation in `D4` `w₁ ∈ A, w₂ ∉ A`,
    AND handles Band-1 lines AND exact-point spine-slot pinning for `D1`/`D2`/`D5`!)! -/
theorem card_stkBase_lowLine_pin_le {n M_dir RB2 R_bdy m_micro D₀ M_stk k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hRoot : r.root ∉ st.placed)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hi0 : iStar.1 ≠ 0)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂) (hLow : bdyLineHeight (w₁, w₂) ≤ RB2) :
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ primLinePts w₁ w₂).card : ℝ) ≤
      (3 * C_w ^ (r.pathLen - 1)) * ((m_micro : ℝ) ^ 2 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))) *
        stkResGeoFloor certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk r *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
          slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn C_w
  have hMain := card_stkBase_pred_pin_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    (C_tri := 3) (save := (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
    (by norm_num : (0 : ℝ) ≤ 3) (by positivity) hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
    r hRoot P_old iStar hi0 hiOpen hLive (primLinePts w₁ w₂) (fun _ => False)
    (fun a _ plOther regPin regOther hLP hLO => by
      by_cases hCol : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ a)
      · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ a) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.1) ∧
            pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ regOther) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
          rcases (Finset.mem_filter.mp hpr).2 with ⟨h1a, _, _, _, hGt, hInP, _, _⟩
          have h1On : pr.1 ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hInP).1).2
          have haOn : a ∈ primLinePts w₁ w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hCol⟩
          have hEqH := bdyLineHeight_eq_of_two_on_primLinePts hw12 h1a.symm haOn h1On
          omega
        dsimp only
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have hQPin : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) := (Real.exp_pos _).le
        have hQOth : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := (Real.exp_pos _).le
        split_ifs <;> positivity
      · exact card_triple_anyLine_noncol_le hn3 hRB2 hm hPreExt hQSlLo a w₁ w₂ hw12 hCol plOther regPin regOther hLP hLO)
  exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ))
    (by ext f; simp only [Finset.mem_filter, not_false_eq_true, and_true])) hMain

/-- **SHARP LOW-SLOPE LINE PINNING FOR `ConResIdx` (`bdyLineHeight (w₁, w₂) ≤ RB2`)**:
    Saves **`n^{-0.76 * certEps0}`** (ZERO `hwNotBdy` needed because every boundary line has height `> RB2`!
    Beats `8 * RB2` summation in `D4` `w₁ ∈ A, w₂ ∉ A`, AND handles Band-1 lines AND exact-point spine-slot pinning!)! -/
theorem card_conBase_lowLine_pin_le {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux + 1 ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant k st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 k st)
    (hConPrev : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ (M - 1) hm C_con k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2)
    (P_old : Finset (Fin r.pathLen))
    (iStar : Fin (2 * r.pathLen + 1)) (hiFree : iStar ∈ conFreeSlots r ∅)
    (hiOpen : ¬ (∃ j ∈ P_old, iStar = midSlot j))
    (hLive : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (w₁ w₂ : Fin n × Fin n) (hw12 : w₁ ≠ w₂) (hLow : bdyLineHeight (w₁, w₂) ≤ RB2) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let C_prev : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let C_tot : ℝ := 16384 * (C_prev * 3 + 3 * C_w ^ M)
    (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
        f iStar ∈ primLinePts w₁ w₂).card : ℝ) ≤
      C_tot * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * conResGeoFloor r *
        ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 k m_micro D₀ r.pathLen P_old r.template.region i := by
  intro hn p D C_w C_prev C_tot
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hSaveNC : ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ ((5 / 1000 : ℝ) * certEps0)) ≤
      (n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0) := by
    rw [← Real.rpow_add hnPos]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold certEps0; norm_num)
  have hMain := card_conBase_lineOrBlock_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMLo hMHi
    hCstk1 hCcon (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity) (by positivity) (by positivity) hSaveNC le_rfl hInv hDisj hHS hStk1 hPreExt hConPrev
    hQSlLo hMomMicro hMomBdy r hBdyLive P_old iStar hiFree hiOpen hLive
    (primLinePts w₁ w₂) (fun v => if v = w₁ then w₂ else w₁)
    (fun x _ => Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x)) (fun _ => False)
    (fun a _ _ _ _ hCol => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hCol⟩)
    (fun d a b _ _ _ _ hbE hColA hNotColDAB hColD => by
      apply hNotColDAB
      have hColB : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ b) := (Finset.mem_filter.mp hbE).2
      have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
      have hAD := collinear_trans_of_ne h12 hColA hColD
      have hAB := collinear_trans_of_ne h12 hColA hColB
      by_cases hw1a : w₁ = a
      · subst hw1a; exact (collinear_symm_123 (collinear_trans_of_ne h12 hColD hColB)).1
      · exact (collinear_symm_123 (collinear_trans_of_ne (fun h => hw1a (toZ_injective h).symm)
          (collinear_symm_123 hAD).1 (collinear_symm_123 hAB).1)).1)
    (fun v x _ _ hxE hColV => by
      have hColX : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x) := (Finset.mem_filter.mp hxE).2
      have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
      split_ifs with hv1
      · subst hv1; exact ⟨hw12, hxE⟩
      · refine ⟨hv1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
        exact (collinear_symm_123 (collinear_trans_of_ne h12 hColV hColX)).1)
    (fun v _ _ _ _ hColV hGt => by
      exfalso
      have hvOn : v ∈ primLinePts w₁ w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hColV⟩
      split_ifs at hGt with hv1
      · subst hv1; omega
      · have hw1On : w₁ ∈ primLinePts w₁ w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Collinear; ring⟩
        have hEq := bdyLineHeight_eq_of_two_on_primLinePts hw12 hv1 hvOn hw1On
        omega)
    (fun x₀ _ plOther regPin regOther hLP hLO => by
      by_cases hCol : Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)
      · have hEmp : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ∈ primLinePts w₁ w₂ ∧ ¬ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro pr hpr
          exact (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.1.2 hCol
        dsimp only
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have hQPin : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regPin) := (Real.exp_pos _).le
        have hQOth : 0 ≤ concreteQSlCell hn M_dir RB2 k (band3RegionResCell regOther) := (Real.exp_pos _).le
        split_ifs <;> positivity
      · have hSubT : ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (pr.1 ∈ primLinePts w₁ w₂ ∧ ¬ Collinear (Process.toZ w₁) (Process.toZ w₂) (Process.toZ x₀)) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther) ⊆
          (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ x₀ ∧ pr.2 ≠ x₀ ∧ pr.1 ≠ pr.2 ∧
            Collinear (Process.toZ x₀) (Process.toZ pr.1) (Process.toZ pr.2) ∧
            RB2 < bdyLineHeight (x₀, pr.1) ∧
            pr.1 ∈ st.openSet ∩ primLinePts w₁ w₂ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ regPin ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ regOther := by
          intro pr hpr; rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2, h3, h4, h5, hInP, ⟨hOn, _⟩, h7, h8⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hInP).1, hOn⟩, (Finset.mem_inter.mp hInP).2⟩, h7, h8⟩
        exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext pr; simp only [Finset.mem_filter]; rfl))
          (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubT))
            (card_triple_anyLine_noncol_le (by omega) hRB2 hm hPreExt hQSlLo x₀ w₁ w₂ hw12 hCol plOther regPin regOther hLP hLO)))
    (fun L hVal _ reg₀ hL0 => by
      have hDiffL : ¬ (w₁ ∈ bdyLinePts L ∧ w₂ ∈ bdyLinePts L) := by
        rintro ⟨h1L, h2L⟩
        have hEqH := bdyLineHeight_eq_of_two_on_primLinePts hVal.1 hw12 h1L h2L
        simp only [Prod.mk.eta] at hEqH
        have := hVal.2.1; omega
      have hCard1 : (st.openSet ∩ bdyLinePts L ∩ band3RegionResPts hn p.R0 M_dir hm D₀ reg₀ ∩ primLinePts w₁ w₂).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        by_contra hxy
        have hxL : x ∈ bdyLinePts L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
        have hyL : y ∈ bdyLinePts L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).2
        have hxW : x ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp hx).2
        have hyW : y ∈ primLinePts w₁ w₂ := (Finset.mem_inter.mp hy).2
        have h12 : Process.toZ w₁ ≠ Process.toZ w₂ := fun h => hw12 (toZ_injective h)
        have hCol1 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ w₁) := by
          have hA := (Finset.mem_filter.mp hxW).2; have hB := (Finset.mem_filter.mp hyW).2
          exact (collinear_symm_123 (collinear_trans_of_ne h12 hA hB)).2.2.2.1
        have hCol2 : Collinear (Process.toZ x) (Process.toZ y) (Process.toZ w₂) := by
          have hA := (collinear_symm_123 (Finset.mem_filter.mp hxW).2).1
          have hB := (collinear_symm_123 (Finset.mem_filter.mp hyW).2).1
          exact (collinear_symm_123 (collinear_trans_of_ne h12.symm hA hB)).2.2.2.1
        exact hDiffL ⟨mem_primLinePts_of_collinear_two hxy hxL hyL hCol1, mem_primLinePts_of_collinear_two hxy hxL hyL hCol2⟩
      have hQ := hQSlLo _ hL0.1 hL0.2
      have hHL1 : 1 ≤ bdyLineHeight L := le_trans hRB2 hVal.2.1.le
      have hHLLe : (bdyLineHeight L : ℝ) + 1 ≤ 2 * (R_bdy : ℝ) := by
        have := hVal.2.2; exact_mod_cast (by omega : bdyLineHeight L + 1 ≤ 2 * R_bdy)
      have hDenLe : ((bdyLineHeight L : ℝ) + 1) ≤ 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * (n : ℝ) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
        calc ((bdyLineHeight L : ℝ) + 1)
            ≤ 2 * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) := le_trans hHLLe (mul_le_mul_of_nonneg_left hRbdyHi (by norm_num))
          _ = 2 * (((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))) := by
              rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 2; ring
          _ = 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by
              rw [Real.rpow_one]; ring
          _ ≤ 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) :=
              mul_le_mul_of_nonneg_left hQ (by positivity)
      have hOneLe : (1 : ℝ) ≤ 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) := by
        rw [show 2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * ((n : ℝ) / ((bdyLineHeight L : ℝ) + 1)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀) =
          (2 * ((n : ℝ) ^ (-(76 / 100 : ℝ) * certEps0)) * (n : ℝ) * concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₀)) /
            ((bdyLineHeight L : ℝ) + 1) by ring,
          le_div_iff₀ (by positivity), one_mul]
        exact hDenLe
      exact le_trans (by exact_mod_cast hCard1) hOneLe)
  dsimp only [C_tot, C_prev, C_w, D, p]
  dsimp only at hMain
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hMain
  exact le_of_eq_of_le (congrArg (fun s : Finset _ => (s.card : ℝ))
    (by ext f; simp only [Finset.mem_filter, not_false_eq_true, implies_true, and_true])) hMain

end

/-! ### 4. Window-Coupling Envelopes, Early/Late `gV` Scaling & Extra-Coordinate Partial Derivatives -/

/-- **ZERO-CALCULUS QUADRATIC BAND-1 APPROXIMATION (`beta1Of_approx_load`)**:
    For every `0 ≤ Λ ≤ 1 / 4`:
    `Λ - 5 * Λ² ≤ beta1Of (band1ParamOfLoad Λ) ≤ Λ` AND
    `1 - 4 * Λ² ≤ betaTotOf (band1ParamOfLoad Λ) ≤ 1`! -/
theorem beta1Of_approx_load {Λ : ℝ} (h0 : 0 ≤ Λ) (h4 : Λ ≤ 1 / 4) :
    Λ - 5 * Λ ^ 2 ≤ beta1Of (band1ParamOfLoad Λ) ∧
    beta1Of (band1ParamOfLoad Λ) ≤ Λ ∧
    1 - 4 * Λ ^ 2 ≤ betaTotOf (band1ParamOfLoad Λ) ∧
    betaTotOf (band1ParamOfLoad Λ) ≤ 1 := by
  rcases band1ParamOfLoad_spec h0 (by linarith : Λ < 2) with ⟨hu0, hCapEq⟩
  set u := band1ParamOfLoad Λ
  unfold band1Cap at hCapEq
  unfold beta1Of betaTotOf
  have hExpPos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h1pLe : (1 + u) * Real.exp (-u) ≤ 1 := by
    have h1 := Real.add_one_le_exp u
    have hM := mul_le_mul_of_nonneg_right h1 hExpPos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM
    linarith
  have hBetaLeLam : u * Real.exp (-u) ≤ Λ := by linarith [hCapEq, h1pLe]
  -- Upper bound `u ≤ (4 / 3) * Λ`: from `(2 + u) * exp (-u) = 2 - Λ` and `exp (-u) ≤ 1 / (1 + u)`:
  have hExpInv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have h2mLam : 2 - Λ ≤ (2 + u) / (1 + u) := by
    calc 2 - Λ = (2 + u) * Real.exp (-u) := by linarith [hCapEq]
      _ ≤ (2 + u) * (1 / (1 + u)) := mul_le_mul_of_nonneg_left hExpInv (by linarith)
      _ = (2 + u) / (1 + u) := by ring
  have huLe : u ≤ (4 / 3 : ℝ) * Λ := by
    have hMul := (le_div_iff₀ (show (0 : ℝ) < 1 + u by linarith)).mp h2mLam
    have h1m : (1 - Λ) * u ≤ Λ := by nlinarith
    have h34 : (3 / 4 : ℝ) * u ≤ Λ := by nlinarith
    linarith
  -- Lower bound `(1 + u) * exp (-u) ≥ (1 + u) * (1 - u) = 1 - u^2`:
  have hExpGe : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hProdGe : 1 - u ^ 2 ≤ (1 + u) * Real.exp (-u) := by
    have := mul_le_mul_of_nonneg_left hExpGe (show (0 : ℝ) ≤ 1 + u by linarith)
    nlinarith
  have huSqLe : u ^ 2 ≤ (16 / 9 : ℝ) * Λ ^ 2 := by nlinarith
  -- `Λ - u * exp (-u) = 2 * (1 - (1 + u) * exp (-u)) ≤ 2 * u^2 ≤ (32 / 9) * Λ^2 ≤ 5 * Λ^2`!
  refine ⟨?_, hBetaLeLam, ?_, h1pLe⟩
  · have hEq : Λ - u * Real.exp (-u) = 2 * (1 - (1 + u) * Real.exp (-u)) := by linarith [hCapEq]
    nlinarith
  · nlinarith

set_option maxRecDepth 2048 in
/-- **VIRTUAL BAND-1 ENVELOPE FOR `k₀ > 0` (OR UPPER-ONLY WINDOWS, `early_band1_virt_env_k0_pos`)**:
    Sets `pVirtLo ≡ 0`, `pVirtDel t l := min 1 (max 0 (spec.targetRate (k₀ + t.1) l))`, valid
    unconditionally on EVERY state `st`! -/
theorem early_band1_virt_env_k0_pos {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (k₀ m₁ : ℕ) :
    let pVirtLo : Fin m₁ → L_idx → ℝ := fun _ _ => 0
    let pVirtDel : Fin m₁ → L_idx → ℝ := fun t l => min 1 (max 0 (spec.targetRate (k₀ + t.1) l))
    (∀ t l, 0 ≤ pVirtLo t l ∧ pVirtLo t l ≤ 1) ∧
    (∀ t l, 0 ≤ pVirtDel t l ∧ pVirtDel t l ≤ 1) ∧
    (∀ (t : Fin m₁) (l : L_idx) (st : FullProcessState n L_idx),
      (st.lineState l).1 < 2 →
      pVirtLo t l ≤ pVirtOfState spec (k₀ + t.1) st l ∧
      pVirtOfState spec (k₀ + t.1) st l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) := by
  intro pVirtLo pVirtDel
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun t l => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    fun t l st hl => ?_⟩
  have hB := pVirtOfState_bounds spec (k₀ + t.1) st l
  refine ⟨hB.1, ?_⟩
  have hSimp : 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) = pVirtDel t l := by dsimp [pVirtLo]; ring
  rw [hSimp]
  unfold pVirtOfState; rw [if_pos hl]
  set r := spec.targetRate (k₀ + t.1) l
  set h := realHitProb (spec.A_cur (k₀ + t.1)) (spec.pCell (k₀ + t.1))
    (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
  have hhB := realHitProb_bounds (spec.A_cur (k₀ + t.1)) (spec.pCell (k₀ + t.1))
    (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le
  unfold virtualHitProb
  split_ifs with hh1
  · exact le_min zero_le_one (le_max_left _ _)
  · refine le_min (min_le_left _ _) ?_
    by_cases hr1 : 1 ≤ r
    · exact le_trans (min_le_left _ _) (le_trans hr1 (le_max_right _ _))
    · push Not at hr1
      refine le_trans (min_le_right _ _) (max_le (le_max_left _ _) ?_)
      have hDen : 0 < 1 - h := by linarith [lt_of_le_of_ne hhB.2 hh1]
      refine le_trans ?_ (le_max_right 0 r)
      rw [div_le_iff₀ hDen]; nlinarith [hhB.1, hr1]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- **TIGHT TWO-SIDED VIRTUAL BAND-1 ENVELOPE AT `k₀ = 0` (`early_band1_virt_env_k0_zero`)**:
    On `st₀ = initFullState` (`openSet = Finset.univ`), given `SeqGridGoodDens` with retention
    `1 - ε_win / 8` and `¬ ruleExtBand1LineEarlyLower p.R0 γ`, proves:
    1. Deterministic `(pVirtLo, pVirtDel)` satisfy `[0, 1]` and the exact `hVirtEnv` sandwich;
    2. For every `t < m₁` and `l`, `h0 t l + pVirtLo t l ∈ [(1 - ε_win / 4) * r, r]`;
    3. Summing over `t : Fin m₁` for `l = band1LineOfPtDir d v` (`v ∈ cellPts c`) matches
       `concreteBeta1Cell M_dir n m₁ c d` to within `1 ± 2 ε_win` and bounds `∑ pVirtDel` by
       `O(ε_win + 1/n + n^{-(3/4) γ}) * concreteBeta1Cell`! -/
theorem early_band1_virt_env_k0_zero
    {n M_dir RB2 m₁ : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hm₁N : m₁ ≤ Nat.floor (certMass * (n : ℝ)))
    {γ ε_win : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε_win) (hε16 : ε_win ≤ 1 / 16)
    (hAreaAll : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir,
      (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ 1 / 4)
    (hLineLeTgt : ∀ t : Fin m₁, ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) ≤ spec.targetRate t.1 l ∧
      spec.targetRate t.1 l ≤ 1 / 2) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st₀ := initFullState n (PaperBand1LineIdx n p.R0)
    let h0 : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l =>
      realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l)
    let pVirtLo : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l =>
      min 1 (max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l))
    let pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ := fun t l =>
      min 1 (2 * ((ε_win / 4) * h0 t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) +
        4 * spec.targetRate t.1 l * h0 t l))
    (∀ t l, 0 ≤ pVirtLo t l ∧ pVirtLo t l ≤ 1) ∧
    (∀ t l, 0 ≤ pVirtDel t l ∧ pVirtDel t l ≤ 1) ∧
    (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0) (st : FullProcessState n (PaperBand1LineIdx n p.R0)),
      (st.lineState l).1 < 2 →
      SeqGridGoodDens spec st₀ 0 (1 - ε_win / 8) t.1 st →
      (((spec.linePts l \ st.openSet).card : ℝ) ≤ (n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) →
      pVirtLo t l ≤ pVirtOfState spec t.1 st l ∧
      pVirtOfState spec t.1 st l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)) ∧
    (∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0),
      (1 - ε_win / 4) * spec.targetRate t.1 l ≤ h0 t l + pVirtLo t l ∧
      h0 t l + pVirtLo t l ≤ spec.targetRate t.1 l + (ε_win / 4) * spec.targetRate t.1 l ∧
      pVirtDel t l ≤ (ε_win / 2 + 8 * spec.targetRate t.1 l) * spec.targetRate t.1 l +
        640000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) ∧
    (∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0) (v : Fin n × Fin n),
      v ∈ paperRefinedCellPts hn p.R0 M_dir c →
      band1CumLoadStep M_dir n m₁ d.1 (c.band1Band d) ≤ 1 / 4 →
      5 * band1CumLoadStep M_dir n m₁ d.1 (c.band1Band d) ≤ ε_win / 2 →
      let l := band1LineOfPtDir d v
      (1 - ε_win) * concreteBeta1Cell M_dir n m₁ c d ≤ ∑ t : Fin m₁, (h0 t l + pVirtLo t l) ∧
      (∑ t : Fin m₁, (h0 t l + pVirtLo t l)) ≤ (1 + 2 * ε_win) * concreteBeta1Cell M_dir n m₁ c d ∧
      (∑ t : Fin m₁, pVirtDel t l) ≤
        (2 * ε_win + 32 * certMaxStageRate / (n : ℝ) +
          640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ)) *
          concreteBeta1Cell M_dir n m₁ c d) := by
  intro p spec st₀ h0 pVirtLo pVirtDel
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hh0NN : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0), 0 ≤ h0 t l := fun t l =>
    (realHitProb_bounds (spec.A_cur t.1) (spec.pCell t.1) (fun c => spec.cellPts c) (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le).1
  have hrNN : ∀ (t : Fin m₁) (l : PaperBand1LineIdx n p.R0), 0 ≤ spec.targetRate t.1 l := fun t l => le_trans (hh0NN t l) (hLineLeTgt t l).1
  refine ⟨fun t l => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    fun t l => ⟨le_min zero_le_one (by have := hh0NN t l; have := hrNN t l; positivity), min_le_left _ _⟩,
    ?_, ?_, ?_⟩
  · -- Part 1: exact `hVirtEnv` sandwich on `st`!
    intro t l st hl hGood hLost
    set r := spec.targetRate t.1 l
    set h := realHitProb (spec.A_cur t.1) (spec.pCell t.1) (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l)
    have hh0Pos := hh0NN t l
    have hrLeHalf : r ≤ 1 / 2 := (hLineLeTgt t l).2
    have hh0LeR : h0 t l ≤ r := (hLineLeTgt t l).1
    have hRealUp : h ≤ (1 + ε_win / 4) * h0 t l := by
      unfold h h0 realHitProb
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hGD := hGood.2.2 c (by rwa [Nat.zero_add])
      have hOpen0Eq : st₀.openSet ∩ spec.cellPts c = spec.cellPts c := by
        dsimp [st₀, initFullState]; exact Finset.univ_inter _
      rw [hOpen0Eq] at hGD
      have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hGD.1)
      have hCNe : (spec.cellPts c).card ≠ 0 := fun h0c => by
        have hSub : st.openSet ∩ spec.cellPts c ⊆ spec.cellPts c := Finset.inter_subset_right
        exact hGD.1 (Nat.eq_zero_of_le_zero ((Finset.card_le_card hSub).trans_eq h0c))
      have hCPos : (0 : ℝ) < ((spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
      rw [if_neg hGD.1, if_neg hCNe]
      have hNumLe : ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) ≤ ((spec.linePts l ∩ spec.cellPts c).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl Finset.inter_subset_right)
      have hRecip : 1 / ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤ (1 + ε_win / 4) / ((spec.cellPts c).card : ℝ) := by
        rw [div_le_div_iff₀ hVPos hCPos]
        have hMul : (1 : ℝ) ≤ (1 + ε_win / 4) * (1 - ε_win / 8) := by nlinarith
        have hM2 := mul_le_mul_of_nonneg_left hGD.2 (show (0 : ℝ) ≤ 1 + ε_win / 4 by linarith)
        nlinarith
      have hFrac : ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤
          (1 + ε_win / 4) * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) / ((spec.cellPts c).card : ℝ)) := by
        calc _ = ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) * (1 / ((st.openSet ∩ spec.cellPts c).card : ℝ)) := by ring
          _ ≤ ((spec.linePts l ∩ spec.cellPts c).card : ℝ) * ((1 + ε_win / 4) / ((spec.cellPts c).card : ℝ)) :=
              mul_le_mul hNumLe hRecip (by positivity) (Nat.cast_nonneg _)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left hFrac (spec.hp0 t.1 c hc)
      linarith
    have hRealLo : h0 t l - h ≤ 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) := by
      have hCellPCell : ∀ c ∈ spec.A_cur t.1, (spec.cellPts c).card ≠ 0 →
          spec.pCell t.1 c / ((spec.cellPts c).card : ℝ) ≤ 320000 / ((n : ℝ) ^ 2) := fun c hc hCNe => by
        have hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir :=
          (paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) (lt_of_lt_of_le t.2 hm₁N) hc).1
        have hArea := hAreaAll c hcFin hCNe
        have hCPos : (0 : ℝ) < ((spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
        have hPCell : spec.pCell t.1 c =
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n t.1) c * polyArea p.R0 M_dir c :=
          unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n t.1) hc
        have hVel : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n t.1) c ≤ 160000 := stage_cell_velocity_le _ c
        have hAreaDiv : polyArea p.R0 M_dir c / ((spec.cellPts c).card : ℝ) ≤ 2 / ((n : ℝ) ^ 2) := by
          have hUp : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((spec.cellPts c).card : ℝ) ≤ 2 := by
            change polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 2
            linarith [(abs_le.mp hArea.2).2]
          rw [div_le_div_iff₀ hCPos (sq_pos_of_pos hnPos)]
          have := (div_le_iff₀ hCPos).mp hUp; linarith
        calc spec.pCell t.1 c / ((spec.cellPts c).card : ℝ)
            = unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n t.1) c * (polyArea p.R0 M_dir c / ((spec.cellPts c).card : ℝ)) := by
              rw [hPCell]; ring
          _ ≤ 160000 * (2 / ((n : ℝ) ^ 2)) := mul_le_mul hVel hAreaDiv (div_nonneg hArea.1.le hCPos.le) (by norm_num)
          _ = 320000 / ((n : ℝ) ^ 2) := by ring
      have hDiffTerm : ∀ c ∈ spec.A_cur t.1,
          (if (spec.cellPts c).card = 0 then 0
           else spec.pCell t.1 c * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) / ((spec.cellPts c).card : ℝ))) -
          (if (st.openSet ∩ spec.cellPts c).card = 0 then 0
           else spec.pCell t.1 c * (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ))) ≤
          (320000 / ((n : ℝ) ^ 2)) * ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ)) := fun c hc => by
        have hGD := hGood.2.2 c (by rwa [Nat.zero_add])
        have hOpen0Eq : st₀.openSet ∩ spec.cellPts c = spec.cellPts c := by dsimp [st₀, initFullState]; exact Finset.univ_inter _
        rw [hOpen0Eq] at hGD
        have hVPos : (0 : ℝ) < ((st.openSet ∩ spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hGD.1)
        have hCNe : (spec.cellPts c).card ≠ 0 := fun h0c => by
          have hSub : st.openSet ∩ spec.cellPts c ⊆ spec.cellPts c := Finset.inter_subset_right
          exact hGD.1 (Nat.eq_zero_of_le_zero ((Finset.card_le_card hSub).trans_eq h0c))
        have hCPos : (0 : ℝ) < ((spec.cellPts c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
        rw [if_neg hCNe, if_neg hGD.1]
        have hDenLe : ((st.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((spec.cellPts c).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hSubFrac : (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((spec.cellPts c).card : ℝ)) ≤
            (((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hVPos hDenLe
        have hCardDiff : ((spec.linePts l ∩ spec.cellPts c).card : ℝ) - ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) =
            ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ)) := by
          have hSubI : spec.linePts l ∩ (st.openSet ∩ spec.cellPts c) ⊆ spec.linePts l ∩ spec.cellPts c :=
            Finset.inter_subset_inter Finset.Subset.rfl Finset.inter_subset_right
          have hEqS : (spec.linePts l ∩ spec.cellPts c) \ (spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)) =
              (spec.linePts l \ st.openSet) ∩ spec.cellPts c := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          have hN := Finset.card_sdiff_of_subset hSubI
          rw [hEqS] at hN
          have hLeN := Finset.card_le_card hSubI
          have hCast : (((spec.linePts l ∩ spec.cellPts c).card - (spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℕ) : ℝ) =
              ((spec.linePts l ∩ spec.cellPts c).card : ℝ) - ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) :=
            Nat.cast_sub hLeN
          rw [← hCast, ← hN]
        calc _ ≤ spec.pCell t.1 c * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) / ((spec.cellPts c).card : ℝ) -
                ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((spec.cellPts c).card : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hSubFrac (spec.hp0 t.1 c hc); linarith
          _ = (spec.pCell t.1 c / ((spec.cellPts c).card : ℝ)) *
                ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ)) := by
              rw [← sub_div, hCardDiff]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hCellPCell c hc hCNe) (Nat.cast_nonneg _)
      have hDisjCells : Set.PairwiseDisjoint (spec.A_cur t.1 : Set (PaperRefinedCell p.R0))
          (fun c => (spec.linePts l \ st.openSet) ∩ spec.cellPts c) := fun c₁ _ c₂ _ hne =>
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hne (by
            have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
            exact h1.symm.trans h2)
      have hSumCard : (∑ c ∈ spec.A_cur t.1, ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ))) ≤
          ((spec.linePts l \ st.openSet).card : ℝ) := by
        have hCard : (∑ c ∈ spec.A_cur t.1, ((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card) ≤
            (spec.linePts l \ st.openSet).card := by
          rw [← Finset.card_biUnion hDisjCells]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => Finset.inter_subset_left)
        exact_mod_cast hCard
      unfold h0 h realHitProb
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ c ∈ spec.A_cur t.1, ((320000 / ((n : ℝ) ^ 2)) * ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ))) :=
            Finset.sum_le_sum hDiffTerm
        _ = (320000 / ((n : ℝ) ^ 2)) * ∑ c ∈ spec.A_cur t.1, ((((spec.linePts l \ st.openSet) ∩ spec.cellPts c).card : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (320000 / ((n : ℝ) ^ 2)) * ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) :=
            mul_le_mul_of_nonneg_left (le_trans hSumCard hLost) (by positivity)
        _ = 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) := by
            rw [show (320000 / ((n : ℝ) ^ 2)) * ((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) =
              320000 * (((n : ℝ) ^ (1 - (3 / 4 : ℝ) * γ)) / ((n : ℝ) ^ (2 : ℝ))) by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
              ← Real.rpow_sub hnPos]; congr 2; ring
    have hhNN : 0 ≤ h := (realHitProb_bounds (spec.A_cur t.1) (spec.pCell t.1)
      (fun c => st.openSet ∩ spec.cellPts c) (spec.linePts l) (spec.hp0 _) (spec.hpSum _).le).1
    have hhLe34 : h ≤ 3 / 4 := by nlinarith
    have h1mhGe : (1 / 4 : ℝ) ≤ 1 - h := by linarith
    have h1mhGeThird : (1 / 3 : ℝ) ≤ 1 - h := by nlinarith
    have hPVEq : pVirtOfState spec t.1 st l = max 0 ((r - h) / (1 - h)) := by
      unfold pVirtOfState; rw [if_pos hl]; unfold virtualHitProb; rw [if_neg (by linarith)]
      apply min_eq_right
      apply max_le zero_le_one
      rw [div_le_one (by linarith)]
      linarith
    rw [hPVEq]
    constructor
    · -- Lower bound: `pVirtLo t l ≤ max 0 ((r - h) / (1 - h))`
      refine le_trans (min_le_right _ _) (max_le (le_max_left _ _) ?_)
      by_cases hrh : r - (1 + ε_win / 4) * h0 t l ≤ 0
      · exact le_trans hrh (le_max_left _ _)
      · push Not at hrh
        refine le_trans ?_ (le_max_right 0 _)
        have hSub : r - (1 + ε_win / 4) * h0 t l ≤ r - h := by linarith
        have hLeDiv : r - h ≤ (r - h) / (1 - h) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        linarith
    · -- Upper bound: `max 0 ((r - h) / (1 - h)) ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l)`!
      by_cases hD1 : 1 ≤ 2 * ((ε_win / 4) * h0 t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) + 4 * r * h0 t l)
      · have hEq1 : pVirtDel t l = 1 := min_eq_left hD1
        rw [hEq1, sub_self, mul_zero, sub_zero]
        exact max_le zero_le_one (by rw [div_le_one (by linarith)]; linarith)
      · push Not at hD1
        have hDelEq : pVirtDel t l = 2 * ((ε_win / 4) * h0 t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) + 4 * r * h0 t l) :=
          min_eq_right hD1.le
        have hpLoLeHalf : pVirtLo t l ≤ 1 / 2 := by
          refine le_trans (min_le_right _ _) (max_le (by norm_num) (by nlinarith))
        have hOneSub : pVirtLo t l + (1 / 2 : ℝ) * pVirtDel t l ≤ 1 - (1 - pVirtLo t l) * (1 - pVirtDel t l) := by
          have hD0 : 0 ≤ pVirtDel t l := le_min zero_le_one (by have := hrNN t l; positivity)
          nlinarith
        refine le_trans ?_ hOneSub
        rw [hDelEq]
        have hpLoGe : max 0 (r - (1 + ε_win / 4) * h0 t l) ≤ pVirtLo t l := by
          dsimp only [pVirtLo]; apply le_min _ le_rfl; exact max_le zero_le_one (by nlinarith)
        apply max_le
        · have : 0 ≤ pVirtLo t l := le_min zero_le_one (le_max_left _ _)
          have : 0 ≤ (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) := Real.rpow_nonneg hnPos.le _
          nlinarith
        · have hSplit : (r - h) / (1 - h) = (r - h) + ((r - h) * h) / (1 - h) := by
            field_simp [(show 1 - h ≠ 0 by linarith)] <;> ring
          have hExtra : ((r - h) * h) / (1 - h) ≤ 4 * r * h0 t l := by
            rw [div_le_iff₀ (by linarith)]
            have h1 : (r - h) * h ≤ r * h := by nlinarith
            have h2 : r * h ≤ r * ((1 + ε_win / 4) * h0 t l) := mul_le_mul_of_nonneg_left hRealUp (hrNN t l)
            have h3 : (1 + ε_win / 4) ≤ 4 * (1 - h) := by nlinarith
            have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hrNN t l) hh0Pos)
            nlinarith
          have hMainDiff : r - h ≤ pVirtLo t l + (ε_win / 4) * h0 t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) := by
            have hMax := le_trans (le_max_right 0 (r - (1 + ε_win / 4) * h0 t l)) hpLoGe
            linarith
          linarith [hSplit, hExtra, hMainDiff]
  · -- Part 2: pointwise `h0 + pVirtLo` and `pVirtDel` bounds!
    intro t l
    have hh0Pos := hh0NN t l; have hh0LeR := (hLineLeTgt t l).1; have hrLeHalf := (hLineLeTgt t l).2
    have hpLoEq : pVirtLo t l = max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l) :=
      min_eq_right (max_le zero_le_one (by nlinarith))
    refine ⟨?_, ?_, ?_⟩
    · rw [hpLoEq]; have := le_max_right (0 : ℝ) (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l); nlinarith
    · rw [hpLoEq]; by_cases hPos : 0 ≤ spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l
      · rw [max_eq_right hPos]; nlinarith
      · rw [max_eq_left (not_le.mp hPos).le]; nlinarith
    · refine le_trans (min_le_right _ _) ?_; nlinarith
  · -- Part 3: summed window comparison to `concreteBeta1Cell M_dir n m₁ c d`!
    intro c d v hv hΛCap hΛSmall l
    have hBandEq : Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ) = c.band1Band d := by
      have hvC : paperRefinedCellOfPt hn p.R0 M_dir v = c := (Finset.mem_filter.mp hv).2
      rw [← hvC]; rfl
    have hTgtEq : ∀ t : Fin m₁,
        spec.targetRate t.1 l =
          band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) /
            (band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) * (n : ℝ)) := fun t => by
      change concreteTargetRateGen _ _ _ M_dir n p.R0 t.1 l = _
      unfold concreteTargetRateGen band1BlockTargetRateGen band1TildeLambda band1BetaTotStep
      rw [hBandEq]; rfl
    set Λ := band1CumLoadStep M_dir n m₁ d.1 (c.band1Band d)
    have hΛ0 : 0 ≤ Λ := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hΛEqSum : Λ = ∑ t : Fin m₁, band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) / (n : ℝ) := by
      dsimp only [Λ]; unfold band1CumLoadStep band1CumLoadStepGen band1TildeLambda
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hBetaApprox := beta1Of_approx_load hΛ0 hΛCap
    have hB1Lo : (1 - ε_win / 2) * Λ ≤ concreteBeta1Cell M_dir n m₁ c d := by
      change (1 - ε_win / 2) * Λ ≤ beta1Of (band1ParamOfLoad Λ); nlinarith [hBetaApprox.1]
    have hB1Hi : concreteBeta1Cell M_dir n m₁ c d ≤ Λ := hBetaApprox.2.1
    have hSumTgtBounds : Λ ≤ ∑ t : Fin m₁, spec.targetRate t.1 l ∧
        (∑ t : Fin m₁, spec.targetRate t.1 l) ≤ (1 + ε_win / 2) * Λ := by
      rw [hΛEqSum]
      constructor
      · refine Finset.sum_le_sum fun t _ => ?_
        rw [hTgtEq t]
        have hBPos : 0 < band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := betaTotOf_band1ParamOfLoad_pos _
        have hBLe1 : band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) ≤ 1 := betaTotOf_band1ParamOfLoad_le_one _
        have hTilPos : 0 ≤ band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) :=
          (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n t.1) d.1 (c.band1Band d)).le
        rw [div_le_div_iff₀ hnPos (mul_pos hBPos hnPos)]
        nlinarith [mul_nonneg hTilPos hnPos.le]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [hTgtEq t]
        have hΛtLe : band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d) ≤ Λ := by
          unfold Λ band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono t.2.le)
            fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
        have hBtGe : 1 - 4 * Λ ^ 2 ≤ band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := by
          have hA := (beta1Of_approx_load (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (le_trans hΛtLe hΛCap)).2.2.1
          change 1 - 4 * (band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d)) ^ 2 ≤ band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) at hA
          have hΛt0 : 0 ≤ band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d) :=
            band1CumLoadStepGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n t.1 d.1 (c.band1Band d)
          nlinarith [hA, hΛtLe, hΛt0]
        have hBtGe2 : 1 / (1 + ε_win / 2) ≤ band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hBPos : 0 < band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := betaTotOf_band1ParamOfLoad_pos _
        have hTilPos := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n t.1) d.1 (c.band1Band d)).le
        calc band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) /
                (band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) * (n : ℝ))
            ≤ band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) /
                ((1 / (1 + ε_win / 2)) * (n : ℝ)) :=
              div_le_div_of_nonneg_left hTilPos (by positivity) (mul_le_mul_of_nonneg_right hBtGe2 hnPos.le)
          _ = (1 + ε_win / 2) * (band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) / (n : ℝ)) := by
              field_simp [hnPos.ne', (show (1 + ε_win / 2 : ℝ) ≠ 0 by linarith)]
    have hSumLo : (1 - ε_win / 4) * ∑ t : Fin m₁, spec.targetRate t.1 l ≤ ∑ t : Fin m₁, (h0 t l + pVirtLo t l) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
      have hh0LeR := (hLineLeTgt t l).1; have hh0Pos := hh0NN t l; have hrLeHalf := (hLineLeTgt t l).2
      have hpLoEq : pVirtLo t l = max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l) :=
        min_eq_right (max_le zero_le_one (by nlinarith))
      rw [hpLoEq]; have := le_max_right (0 : ℝ) (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l); nlinarith
    have hSumHi : ∑ t : Fin m₁, (h0 t l + pVirtLo t l) ≤ (1 + ε_win / 4) * ∑ t : Fin m₁, spec.targetRate t.1 l := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
      have hh0LeR := (hLineLeTgt t l).1; have hh0Pos := hh0NN t l; have hrLeHalf := (hLineLeTgt t l).2
      have hpLoEq : pVirtLo t l = max 0 (spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l) :=
        min_eq_right (max_le zero_le_one (by nlinarith))
      rw [hpLoEq]; by_cases hPos : 0 ≤ spec.targetRate t.1 l - (1 + ε_win / 4) * h0 t l
      · rw [max_eq_right hPos]; nlinarith
      · rw [max_eq_left (not_le.mp hPos).le]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (1 - ε_win) * concreteBeta1Cell M_dir n m₁ c d ≤ (1 - ε_win / 4) * Λ := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hSumTgtBounds.1 (show (0 : ℝ) ≤ 1 - ε_win / 4 by linarith)]
    · have h1 : (1 + ε_win / 4) * ((1 + ε_win / 2) * Λ) ≤ (1 + 2 * ε_win) * concreteBeta1Cell M_dir n m₁ c d := by
        nlinarith [hB1Lo]
      have h2 := mul_le_mul_of_nonneg_left hSumTgtBounds.2 (show (0 : ℝ) ≤ 1 + ε_win / 4 by linarith)
      linarith
    · -- Sum of `pVirtDel`:
      have hTgtMax : ∀ t : Fin m₁, spec.targetRate t.1 l ≤ 2 * certMaxStageRate / (n : ℝ) := fun t => by
        rw [hTgtEq t]
        have hTilLe := band1TildeLambda_le_certMaxStageRate M_dir (certStageOfStep n t.1) d.1 (c.band1Band d)
        have hΛtLe : band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d) ≤ 1 / 4 := le_trans (by
          unfold band1CumLoadStep band1CumLoadStepGen
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono t.2.le)
            fun j _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)) hΛCap
        have hBtGe : (1 / 2 : ℝ) ≤ band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) := by
          have hA := (beta1Of_approx_load (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) hΛtLe).2.2.1
          change 1 - 4 * (band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d)) ^ 2 ≤ band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) at hA
          have hΛt0 : 0 ≤ band1CumLoadStep M_dir n t.1 d.1 (c.band1Band d) :=
            band1CumLoadStepGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n t.1 d.1 (c.band1Band d)
          nlinarith [hA, hΛtLe, hΛt0]
        calc band1TildeLambda M_dir (certStageOfStep n t.1) d.1 (c.band1Band d) /
                (band1BetaTotStep M_dir n t.1 d.1 (c.band1Band d) * (n : ℝ))
            ≤ certMaxStageRate / ((1 / 2 : ℝ) * (n : ℝ)) :=
              div_le_div₀ certMaxStageRate_pos.le hTilLe (by positivity) (mul_le_mul_of_nonneg_right hBtGe hnPos.le)
          _ = 2 * certMaxStageRate / (n : ℝ) := by ring
      have hΛLoM : ((1 / 100 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ)) ≤ Λ := by
        rw [hΛEqSum]
        calc _ = ∑ _t : Fin m₁, ((1 / 100 : ℝ) * certEpsDir) / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun t _ =>
              div_le_div_of_nonneg_right (band1TildeLambdaGen_ge_slack _ _ _ _ _ _) hnPos.le
      have hB1LoM : ((1 / 200 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ)) ≤ concreteBeta1Cell M_dir n m₁ c d := by
        have : (1 / 2 : ℝ) * Λ ≤ concreteBeta1Cell M_dir n m₁ c d := by nlinarith [hB1Lo]
        nlinarith
      have hLamLe2B1 : Λ ≤ 2 * concreteBeta1Cell M_dir n m₁ c d := by nlinarith [hB1Lo]
      have hSumTgtLe2B1 : ∑ t : Fin m₁, spec.targetRate t.1 l ≤ 2 * concreteBeta1Cell M_dir n m₁ c d := by
        nlinarith [hSumTgtBounds.2, hB1Lo]
      calc ∑ t : Fin m₁, pVirtDel t l
          ≤ ∑ t : Fin m₁, ((ε_win / 2 + 8 * (2 * certMaxStageRate / (n : ℝ))) * spec.targetRate t.1 l +
              640000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hD := min_le_right (1 : ℝ) (2 * ((ε_win / 4) * h0 t l + 320000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)) +
              4 * spec.targetRate t.1 l * h0 t l))
            have hT := hTgtMax t; have hH := (hLineLeTgt t l).1; have hr0 := hrNN t l
            nlinarith
        _ = (ε_win / 2 + 16 * certMaxStageRate / (n : ℝ)) * (∑ t : Fin m₁, spec.targetRate t.1 l) +
              (m₁ : ℝ) * (640000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (ε_win / 2 + 16 * certMaxStageRate / (n : ℝ)) * (2 * concreteBeta1Cell M_dir n m₁ c d) +
              640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ) * concreteBeta1Cell M_dir n m₁ c d := by
            have hCoeffNN : 0 ≤ ε_win / 2 + 16 * certMaxStageRate / (n : ℝ) := by
              have := certMaxStageRate_pos; positivity
            have hA := mul_le_mul_of_nonneg_left hSumTgtLe2B1 hCoeffNN
            have hPowSplit : (m₁ : ℝ) * ((n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) =
                ((m₁ : ℝ) / (n : ℝ)) * ((n : ℝ) ^ (-(3 / 4 : ℝ) * γ)) := by
              rw [show -(1 + (3 / 4 : ℝ) * γ) = -(3 / 4 : ℝ) * γ - 1 by ring, Real.rpow_sub hnPos, Real.rpow_one]; ring
            have hB : (m₁ : ℝ) * (640000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) ≤
                640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ) * concreteBeta1Cell M_dir n m₁ c d := by
              rw [show (m₁ : ℝ) * (640000 * (n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ))) =
                640000 * ((m₁ : ℝ) * ((n : ℝ) ^ (-(1 + (3 / 4 : ℝ) * γ)))) by ring, hPowSplit]
              have hMDiv : ((m₁ : ℝ) / (n : ℝ)) ≤ (200 / certEpsDir) * concreteBeta1Cell M_dir n m₁ c d := by
                have := mul_le_mul_of_nonneg_left hB1LoM (show (0 : ℝ) ≤ 200 / certEpsDir by positivity)
                have hCancel : (200 / certEpsDir) * (((1 / 200 : ℝ) * certEpsDir) * ((m₁ : ℝ) / (n : ℝ))) =
                    (m₁ : ℝ) / (n : ℝ) := by field_simp [hEpsPos.ne']
                linarith
              have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMDiv (by norm_num : (0 : ℝ) ≤ 640000))
                (Real.rpow_nonneg hnPos.le (-(3 / 4 : ℝ) * γ))
              linarith
            exact add_le_add hA hB
        _ ≤ _ := by
            have hB0 : 0 ≤ concreteBeta1Cell M_dir n m₁ c d :=
              le_trans (by positivity) hB1LoM
            have hLHS : (ε_win / 2 + 16 * certMaxStageRate / (n : ℝ)) * (2 * concreteBeta1Cell M_dir n m₁ c d) +
                640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ) * concreteBeta1Cell M_dir n m₁ c d =
                (ε_win + 32 * certMaxStageRate / (n : ℝ) +
                  640000 * (200 / certEpsDir) * (n : ℝ) ^ (-(3 / 4 : ℝ) * γ)) *
                  concreteBeta1Cell M_dir n m₁ c d := by ring
            rw [hLHS]
            exact mul_le_mul_of_nonneg_right (by linarith) hB0

/-- Concrete deterministic Step-(4) thinning upper envelope `pThinHi` (independent of `st`!). -/
noncomputable def concretePThinHi (C0 uMax eta1 : ℝ) (n m₁ : ℕ) : Fin m₁ → (Fin n × Fin n) → ℝ :=
  fun _ _ => min 1 ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)))

set_option maxRecDepth 2048 in
/-- **CONCRETE THINNING ENVELOPE (`concrete_thin_env`)**:
    `concretePThinHi` lies in `[0, 1]`, dominates `pThinOfState` at every step `k₀ + t.1 ≤ N` and
    every state `st`, and sums over `Fin m₁` to `≤ (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (m₁ / n) * ln n`! -/
theorem concrete_thin_env {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 k₀ m₁ : ℕ)
    (hEnd : k₀ + m₁ ≤ Nat.floor (certMass * (n : ℝ)))
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let pThinHi := concretePThinHi C0 uMax eta1 n m₁
    (∀ t v, 0 ≤ pThinHi t v ∧ pThinHi t v ≤ 1) ∧
    (∀ (t : Fin m₁) (v : Fin n × Fin n) (st : FullProcessState n (PaperBand1LineIdx n R0)),
      pThinOfState spec (k₀ + t.1) st v ≤ pThinHi t v) ∧
    (∀ v : Fin n × Fin n,
      (∑ t : Fin m₁, pThinHi t v) ≤
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (((m₁ : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) := by
  intro hn spec pThinHi
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hK0 : 0 ≤ 20 * C0 * uMax * eta1 + certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; positivity
  refine ⟨fun t v => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩, fun t v st => ?_, fun v => ?_⟩
  · unfold pThinOfState
    split_ifs with hv
    · refine min_le_min le_rfl (max_le (by positivity) ?_)
      have hB20 : 0 ≤ band2DelProb spec (k₀ + t.1) st v :=
        (realHitProb_bounds _ _ _ _ (spec.hp0 _) (spec.hpSum _).le).1
      have hHLow0 : 0 ≤ spec.hLowMax (k₀ + t.1) := by
        change 0 ≤ concreteHLowMax C0 uMax eta1 n (k₀ + t.1); unfold concreteHLowMax; positivity
      have hMaxLe : max 0 (spec.hLowMax (k₀ + t.1) - band2DelProb spec (k₀ + t.1) st v) ≤ spec.hLowMax (k₀ + t.1) :=
        max_le hHLow0 (by linarith)
      have hPSub : concretePSub hn R0 M_dir RB2 (k₀ + t.1) v ≤
          certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
        concretePSub_le_const hn3 R0 M_dir RB2 (by have := t.2; omega) v
      change _ + concretePSub hn R0 M_dir RB2 (k₀ + t.1) v ≤
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
      have hEqH : spec.hLowMax (k₀ + t.1) = 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        change concreteHLowMax C0 uMax eta1 n (k₀ + t.1) = _; unfold concreteHLowMax; ring
      have hAddEq : 20 * C0 * uMax * eta1 * (Real.log (n : ℝ) / (n : ℝ)) + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
          (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      have hAdd := add_le_add hMaxLe hPSub
      exact hAdd.trans_eq (congrArg (fun x : ℝ => x + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) hEqH |>.trans hAddEq)
    · exact le_min zero_le_one (by positivity)
  · calc ∑ t : Fin m₁, pThinHi t v
        ≤ ∑ _t : Fin m₁, ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) :=
          Finset.sum_le_sum fun t _ => min_le_right _ _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option maxRecDepth 2048 in
/-- **WINDOW STABILITY OF `concreteQSlCell` (`concreteQSlCell_window_ratio`)**:
    For every `k₀ ≤ k ≤ k₀ + m ≤ N`, `concreteQSlCell k ≤ concreteQSlCell k₀`, and whenever
    `m * B ≤ 1 / 2`, `(1 / 2) * concreteQSlCell k₀ ≤ concreteQSlCell k`! -/
theorem concreteQSlCell_window_ratio {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 k₀ m : ℕ)
    (hEnd : k₀ + m ≤ Nat.floor (certMass * (n : ℝ)))
    (c : PaperRefinedCell certScheduleBaseActual.R0)
    (hSmall : (m : ℝ) * ((20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
        certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 2) :
    let hn : 0 < n := by omega
    ∀ k, k₀ ≤ k → k ≤ k₀ + m →
      (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c ∧
      concreteQSlCell hn M_dir RB2 k c ≤ concreteQSlCell hn M_dir RB2 k₀ c := by
  intro hn k hk0 hkm
  let p := certScheduleBaseActual
  have hMono : concreteQSlCell hn M_dir RB2 k c ≤ concreteQSlCell hn M_dir RB2 k₀ c := by
    unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
    apply Real.exp_le_exp.mpr
    have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSumLe : (∑ j ∈ Finset.range k₀, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
          concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn p.R0 M_dir RB2 j c x) ≤
        ∑ j ∈ Finset.range k, ∫ x in (0 : ℝ)..(1 / (n : ℝ)),
          concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (certStageOfStep n) hn p.R0 M_dir RB2 j c x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk0) fun j _ _ =>
        intervalIntegral.integral_nonneg (by positivity) fun x hx =>
          concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ _ _ _ _ _ _ hx.1
    have hKLe : 20 * p.C0 * p.uMax * p.eta1 * ((k₀ : ℝ) / (n : ℝ)) ≤
        20 * p.C0 * p.uMax * p.eta1 * ((k : ℝ) / (n : ℝ)) := by
      have := p.C0_pos; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have := p.eta1_pos
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk0) hnPos.le) (by positivity)
    nlinarith
  have hLo : (1 / 2 : ℝ) * concreteQSlCell hn M_dir RB2 k₀ c ≤ concreteQSlCell hn M_dir RB2 k c := by
    have hW := concreteQSlHat_window_lower hn3 p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k₀ (k - k₀) (by omega) c
    rw [show k₀ + (k - k₀) = k by omega] at hW
    have hB0 : 0 ≤ (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
        (Real.log (n : ℝ) / (n : ℝ)) := by
      have := p.C0_pos; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have := p.eta1_pos
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      unfold certAlphaDiscDerivMax certAlphaDiscStepLip; positivity
    have hSub : ((k - k₀ : ℕ) : ℝ) *
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k - k₀ ≤ m)) hB0) hSmall
    have hExpGe : (1 / 2 : ℝ) ≤ Real.exp (-(((k - k₀ : ℕ) : ℝ) *
        ((20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip / (2 * (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ))))) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    exact le_trans (mul_le_mul_of_nonneg_right hExpGe (Real.exp_pos _).le) hW
  exact ⟨hLo, hMono⟩

private abbrev seqGridGoodDensConclusion (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) : Prop :=
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let δ : ℝ := γ / 2
    ∃ (cOpen : ℝ) (N_gd : ℕ), 0 < cOpen ∧ 100 ≤ N_gd ∧
      ∀ n ≥ N_gd, ∀ (hn : 0 < n) (RB2 k₀ m₁ : ℕ),
        let N := Nat.floor (certMass * (n : ℝ))
        let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        let A_win := (Finset.range m₁).biUnion fun t => spec.A_cur (k₀ + t)
        let ε_win : ℝ := (n : ℝ) ^ (-δ)
        (m₁ : ℝ) ≤ (n : ℝ) ^ (1 - γ) → (hkEnd : k₀ + m₁ ≤ N) →
        (∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
          ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
            (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c) →
        0 < ε_win ∧ ε_win ≤ 1 / 16 ∧
        (∀ (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨k₀, Nat.lt_succ_of_le (by omega)⟩ pref₀ →
          let st₀ := pref₀ (Fin.last k₀)
          (∀ c ∈ A_win, (cOpen / 2) * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤
              ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ∧
            (st₀.openSet ∩ spec.cellPts c).Nonempty)) ∧
        (∀ (pref₀ : Fin (k₀ + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
          (R_rej mFull : ℕ) (hmLe : m₁ ≤ mFull)
          (hAWin : ∀ t : Fin m₁, spec.A_cur (k₀ + t.1) ⊆ A_win)
          (hFNe : ∀ c ∈ A_win, ((pref₀ (Fin.last k₀)).openSet ∩ spec.cellPts c).Nonempty)
          (L_lo L_mid : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℕ)
          (p_c : {c : PaperRefinedCell p.R0 // c ∈ A_win} → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
          (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n p.R0 → ℝ)
          (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
          (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
          (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ) (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
          (s : SeqGridSample spec (pref₀ (Fin.last k₀)) R_rej k₀ m₁ mFull A_win L_lo L_mid),
          0 < (seqGridProbSpace spec (pref₀ (Fin.last k₀)) R_rej k₀ m₁ mFull A_win hAWin hFNe L_lo L_mid
            p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1).prob s →
          (∀ t : Fin m₁,
            let prefT : Fin (k₀ + t.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0) :=
              fun i => if hi : i.1 ≤ k₀ then pref₀ ⟨i.1, Nat.lt_succ_of_le hi⟩
                else (s.ω_seq ⟨i.1 - k₀, Nat.lt_succ_of_le (le_trans (by have := i.2; have := t.2; omega) hmLe)⟩).st
            ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩ prefT ∧
            ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨k₀ + t.1, Nat.lt_succ_of_le (by have := t.2; omega)⟩ prefT) →
          ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨k₀, Nat.lt_succ_of_le (by omega)⟩ pref₀ →
          0 < prefixFiberProb (markovPathSpace (fullThreeBandKernel spec)
            (initFullState n (PaperBand1LineIdx n p.R0)) N)
            ⟨k₀, Nat.lt_succ_of_le (by omega)⟩ pref₀ →
          (∀ (j : Fin (N + 1)) (hj : j.1 ≤ k₀),
            ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j
              (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ i.2).trans hj)⟩)) →
          SeqGridGoodDensAll hmLe (1 - ε_win / 8) s)

set_option Elab.async false in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2048 in
/-- **ACTIVE-WINDOW RETENTION & `SeqGridGoodDensAll` DISCHARGE (`seqGrid_goodDens_of_not_gloFull`)**:
    Given `¬ ruleGloCore` and `¬ ruleGloEgloQ` across `[k₀, k₀ + m₁ - 1]` (with `m₁ ≤ n^{1 - γ}`,
    `γ = p.eta1 / (16 * q.Mfac)`, `δ = γ / 2`, `ε_win = n^{-δ}`), proves BOTH:
    1. Every cell `c ∈ A_win := (Finset.range m₁).biUnion (fun t => spec.A_cur (k₀ + t))` is
       nonempty at `st₀` with `|(st₀.openSet ∩ cellPts c).card| ≥ (cOpen / 2) * n^{1 + 0.96 ε₀}`, AND
    2. Every positive-probability `SeqGridSample` with a positive-probability Markov prefix avoiding `ruleGloCore` through `k₀`,
       whose glued path avoids `ruleGloCore` and
       `ruleGloEgloQ` on `[k₀, k₀ + m₁ - 1]` satisfies `SeqGridGoodDensAll hmLe (1 - ε_win / 8) s`! -/
theorem seqGrid_goodDens_of_not_gloFull
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams) :
    seqGridGoodDensConclusion M_dir q := by
  unfold seqGridGoodDensConclusion
  intro p γ δ
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hMfacGe1 : (1 : ℝ) ≤ (q.Mfac : ℝ) := by
    have hPos : 0 < q.Mfac := by exact_mod_cast q.Mfac_pos
    exact Nat.cast_le.mpr (show 1 ≤ q.Mfac from hPos)
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hδPos : 0 < δ := by dsimp [δ]; linarith
  have hδLtγ : δ < γ := by dsimp [δ]; linarith
  have hδLtσ : δ < p.eta1 / 8 := by
    dsimp [δ, γ]
    have : (16 * (q.Mfac : ℝ)) ≥ 16 := by linarith
    have : p.eta1 / (16 * (q.Mfac : ℝ)) / 2 ≤ p.eta1 / 32 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  -- Uniform positive minimum `polyArea` across all positive-area cells in `paperRefinedCellFinset`:
  let posCells := (paperRefinedCellFinset p.R0 M_dir).filter fun c => 0 < polyArea p.R0 M_dir c
  have hPosAreaMin : ∃ c_area : ℝ, 0 < c_area ∧ ∀ c ∈ posCells, c_area ≤ polyArea p.R0 M_dir c := by
    by_cases hNE : posCells.Nonempty
    · obtain ⟨cStar, hcStar, hMin⟩ := Finset.exists_min_image posCells (fun c => polyArea p.R0 M_dir c) hNE
      exact ⟨polyArea p.R0 M_dir cStar, (Finset.mem_filter.mp hcStar).2, hMin⟩
    · exact ⟨1, zero_lt_one, fun c hc => (hNE ⟨c, hc⟩).elim⟩
  let c_area := Classical.choose hPosAreaMin
  have hcAreaPos := (Classical.choose_spec hPosAreaMin).1
  have hcAreaMin := (Classical.choose_spec hPosAreaMin).2
  let cOpen : ℝ := (c_area / 2) * c_beta
  have hcOpenPos : 0 < cOpen := by positivity
  have hAreaEx := exists_N_areaAcc (R0 := p.R0) hM (ε_area := 1 / 2) (by norm_num)
  let N_area := Classical.choose hAreaEx
  have hAreaAll := Classical.choose_spec hAreaEx
  have hNeEx := exists_N_pos_area_cell_nonempty p.R0 M_dir hM
  let N_ne := Classical.choose hNeEx
  have hPosNE := (Classical.choose_spec hNeEx).2
  have hBcapEx := exists_frozenWindow_band1_loadCap (R₀ := p.R0) hM hDiv80k hMSize
    (fun d hd x y => (certM400_all_directions_pure d hd x y).1)
  let N_bcap := Classical.choose hBcapEx
  have hBcap := (Classical.choose_spec hBcapEx).2
  have hFWEx := exists_concreteQRef_frozenWindow_openBounds p.R0 M_dir
    p.C0_pos.le ((zero_le_one : (0 : ℝ) ≤ 1).trans p.huMax_ge1) p.eta1_pos.le hcOpenPos
    (zero_le_one : (0 : ℝ) ≤ 1) hδPos hδLtγ hδLtσ (b := (96 / 100 : ℝ) * certEps0)
  let N_fw := Classical.choose hFWEx
  have hNfw100 := (Classical.choose_spec hFWEx).1
  have hFW := (Classical.choose_spec hFWEx).2
  -- `nonEmptySq.card * egloScaleB ≤ 3 * |cellPts c|` + `c_beta ≤ ∏ betaTot`:
  have hCalEx := exists_N_gloCore_calibration_gen p rfl le_rfl hM hDiv80k hMSize q
  let N_cal := Classical.choose hCalEx
  have hNcal3 := (Classical.choose_spec hCalEx).1
  have hCal := (Classical.choose_spec hCalEx).2
  -- `egloCQ p q n = C_s * (Real.log n)^25`, crushed by `(n : ℝ) ^ (-(1/40) * p.eta1)`!
  have hCQPoly : ∃ N_cq : ℕ, 3 ≤ N_cq ∧ ∀ n ≥ N_cq,
      (3 * egloCQ p q n / c_beta) * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) ≤ (n : ℝ) ^ (-(p.eta1 / 8)) := by
    let C_s : ℝ := 3 * (Nat.ceil (4 * q.Cstate / p.c0) : ℝ) / c_beta
    have hCsPos : 0 < C_s + 1 := by dsimp only [C_s]; positivity
    have hExpPos : 0 < (1 / 40 : ℝ) * p.eta1 := by positivity
    have hEv := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 1000 : ℝ) * p.eta1 by positivity)).bound
      (show 0 < (C_s + 1)⁻¹ ^ ((1 : ℝ) / 25) by positivity))
    obtain ⟨M_r, hMr⟩ := Filter.eventually_atTop.mp hEv
    refine ⟨max 3 (Nat.ceil M_r + 1), le_max_left _ _, fun n hnGe => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnGe
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hMrLe : M_r ≤ (n : ℝ) := le_trans (Nat.le_ceil M_r) (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnGe)))
    have hB := hMr (n : ℝ) hMrLe
    simp only [Real.norm_eq_abs, abs_of_nonneg hLog0, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hB
    have hLogPow : (Real.log (n : ℝ)) ^ (25 : ℕ) ≤ ((C_s + 1)⁻¹) * (n : ℝ) ^ ((1 / 40 : ℝ) * p.eta1) := by
      have hPow := pow_le_pow_left₀ hLog0 hB 25
      rw [mul_pow, ← Real.rpow_natCast ((C_s + 1)⁻¹ ^ ((1 : ℝ) / 25)) 25, ← Real.rpow_mul (by positivity),
          show ((1 : ℝ) / 25) * (25 : ℕ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 1000 : ℝ) * p.eta1)) 25, ← Real.rpow_mul hnPos.le,
          show ((1 / 1000 : ℝ) * p.eta1) * (25 : ℕ) = (1 / 40 : ℝ) * p.eta1 by ring] at hPow
      exact hPow
    have hCQEq : 3 * egloCQ p q n / c_beta = C_s * (Real.log (n : ℝ)) ^ (25 : ℕ) := by
      dsimp only [C_s]; unfold egloCQ egloCS egloCR
      have hSq : (egloL n) ^ 2 = Real.log (n : ℝ) := egloL_sq_eq_log (by omega)
      have h10 : (egloL n) ^ 10 = (Real.log (n : ℝ)) ^ (5 : ℕ) := by
        rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul, hSq]
      have h40 : (egloL n) ^ 40 = (Real.log (n : ℝ)) ^ (20 : ℕ) := by
        rw [show (40 : ℕ) = 2 * 20 by decide, pow_mul, hSq]
      rw [h10, h40]; ring
    have hCsLe : C_s * (Real.log (n : ℝ)) ^ (25 : ℕ) ≤ (n : ℝ) ^ ((1 / 40 : ℝ) * p.eta1) := by
      have hCs0 : 0 ≤ C_s := by dsimp only [C_s]; positivity
      calc C_s * (Real.log (n : ℝ)) ^ (25 : ℕ)
          ≤ (C_s + 1) * (((C_s + 1)⁻¹) * (n : ℝ) ^ ((1 / 40 : ℝ) * p.eta1)) :=
            mul_le_mul (by linarith) hLogPow (by positivity) hCsPos.le
        _ = (n : ℝ) ^ ((1 / 40 : ℝ) * p.eta1) := by field_simp [hCsPos.ne']
    calc (3 * egloCQ p q n / c_beta) * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1))
        = (C_s * (Real.log (n : ℝ)) ^ (25 : ℕ)) * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := by rw [hCQEq]
      _ ≤ (n : ℝ) ^ ((1 / 40 : ℝ) * p.eta1) * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) :=
          mul_le_mul_of_nonneg_right hCsLe (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (-(p.eta1 / 8)) := by rw [← Real.rpow_add hnPos]; congr 1; ring
  let N_cq := Classical.choose hCQPoly
  have hCQ := (Classical.choose_spec hCQPoly).2
  have hEpsEx := exists_N_const_mul_log_pow_le_rpow (C := 16) (δ := δ) hδPos 0
  let N_eps := Classical.choose hEpsEx
  have hEpsBound := (Classical.choose_spec hEpsEx).2
  let N_gd := max (max (max N_area N_ne) (max N_bcap N_fw))
    (max (max N_cal N_cq) (max (Nat.ceil (2 / cOpen) + 1) N_eps))
  refine ⟨cOpen, N_gd, hcOpenPos, le_trans hNfw100 (le_trans (le_max_right N_bcap N_fw) (le_trans (le_max_right _ _) (le_max_left _ _))),
    fun n hnGe hn => ?_⟩
  intro RB2 k₀ m₁ N spec A_win ε_win hm₁Le hEnd hQSlLo
  have hnArea : N_area ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |> fun h => le_trans h hnGe
  have hnNe : N_ne ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |> fun h => le_trans h hnGe
  have hnBcap : N_bcap ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |> fun h => le_trans h hnGe
  have hnFW : N_fw ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |> fun h => le_trans h hnGe
  have hnCal : N_cal ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |> fun h => le_trans h hnGe
  have hnCQ : N_cq ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |> fun h => le_trans h hnGe
  have hRightN : max (Nat.ceil (2 / cOpen) + 1) N_eps ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hnGe)
  have hnQ2 : Nat.ceil (2 / cOpen) + 1 ≤ n := (le_max_left _ _).trans hRightN
  have hnEps : N_eps ≤ n := (le_max_right _ _).trans hRightN
  have hn100 : 100 ≤ n := le_trans hNfw100 hnFW
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hScaleCal, hBetaCal, _⟩ := hCal n hnCal hn
  -- Helper: for any cell `c` with `hcFin`, `hcLive`, `0 < polyArea c`, `k ≤ exitTick c`, `k ≤ N`, `¬ ruleGloEgloQ`:
  -- (a) `cOpen * n^{1 + 0.96 ε₀} ≤ concreteQRef k c`, AND
  -- (b) `| |st.openSet ∩ cellPts c| - concreteQRef k c | ≤ n^{-p.eta1 / 8} * concreteQRef k c`!
  have hTrackOfNotQ : ∀ (k : ℕ) (hkN : k ≤ N)
      (prefK : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) ⟨k, Nat.lt_succ_of_le hkN⟩ prefK →
      ∀ (c : PaperRefinedCell p.R0), c ∈ paperRefinedCellFinset p.R0 M_dir →
        paperRefinedCellIsLive p.R0 c → 0 < polyArea p.R0 M_dir c → k ≤ paperRefinedCellExitTick n p.R0 c →
        cOpen * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c ∧
        |(((prefK (Fin.last k)).openSet ∩ spec.cellPts c).card : ℝ) -
            concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c| ≤
          (1 * (n : ℝ) ^ (-(p.eta1 / 8))) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
    intro k hkN prefK hNotQ c hcFin hcLive hAreaPos hkEx
    have hCNe : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 :=
      hPosNE n hnNe hn c hcFin hAreaPos
    have hCPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
    have hArea := hAreaAll n hnArea hn c hcFin hCNe
    have hCellGe : (c_area / 2) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
      have hMin := hcAreaMin c (Finset.mem_filter.mpr ⟨hcFin, hAreaPos⟩)
      have hUp : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 3 / 2 := by
        linarith [(abs_le.mp hArea.2).2]
      have hMul := (div_le_iff₀ hCPos).mp hUp
      nlinarith
    have hBetaGe : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) := by
      dsimp only [c_beta, D]
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
      unfold band1BetaTotStep band1BetaTotStepGen
      exact betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBcap n hnBcap k hkN d (c.band1Band d))
    have hQSl := hQSlLo c hcLive k hkEx
    have hQRefGe : cOpen * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen
      have hPow : ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hnPos]; congr 1; ring
      calc cOpen * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)
          = ((c_area / 2) * ((n : ℝ) ^ 2)) * (c_beta * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) := by
            dsimp only [cOpen]; rw [← hPow]; ring
        _ ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
              ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)) *
                concreteQSlCell hn M_dir RB2 k c) :=
            mul_le_mul hCellGe (mul_le_mul hBetaGe hQSl (Real.rpow_nonneg hnPos.le _) (hcBetaPos.le.trans hBetaGe))
              (mul_nonneg hcBetaPos.le (Real.rpow_nonneg hnPos.le _)) hCPos.le
        _ = _ := by unfold concreteQSlCell band1BetaTotStep; ring
    have hDiff := not_ruleGloEgloQ_implies_macro_open_diff p hn M_dir RB2 (egloCQ p q n)
      ⟨k, Nat.lt_succ_of_le hkN⟩ prefK hNotQ c hcFin hcLive hkEx
    have hSc := hScaleCal c hcFin hAreaPos
    have hkFloor : k ≤ Nat.floor (p.T * (n : ℝ)) := by
      simpa only [N, p, certScheduleBaseActual_T] using hkN
    have hEClock := (egloEClock_bounds p (k := k) (by omega : 1 < n) le_rfl hkFloor).2.1
    have hEPow : (egloEClock p n k) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := by
      calc (egloEClock p n k) ^ ((6 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (egloEClock_pos p n k).le hEClock (by norm_num)
        _ = (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
    have hQRefGe2 : c_beta * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * concreteQSlCell hn M_dir RB2 k c ≤
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
      have hSl0 : 0 ≤ concreteQSlCell hn M_dir RB2 k c := (Real.exp_pos _).le
      calc c_beta * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * concreteQSlCell hn M_dir RB2 k c
          = ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * c_beta * concreteQSlCell hn M_dir RB2 k c := by ring
        _ ≤ _ := by
          have hMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBetaGe hCPos.le) hSl0
          exact hMul.trans_eq (by unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlCell band1BetaTotStep; ring)
    have hCQBound := hCQ n hnCQ
    refine ⟨hQRefGe, ?_⟩
    have hErr : egloCQ p q n * (egloEClock p n k) ^ ((6 : ℝ) / 5) *
        ((((Finset.univ : Finset (Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n))).filter fun ij =>
            (microSubCellPts hn p.R0 M_dir (egloMicroGridM_pos p n) ⟨c, ij.1, ij.2⟩).Nonempty).card : ℝ) *
          egloScaleB n (egloMicroGridM p n)) * concreteQSlCell hn M_dir RB2 k c ≤
        (1 * (n : ℝ) ^ (-(p.eta1 / 8))) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
      have h1 : egloCQ p q n * (egloEClock p n k) ^ ((6 : ℝ) / 5) *
          ((((Finset.univ : Finset (Fin (egloMicroGridM p n) × Fin (egloMicroGridM p n))).filter fun ij =>
              (microSubCellPts hn p.R0 M_dir (egloMicroGridM_pos p n) ⟨c, ij.1, ij.2⟩).Nonempty).card : ℝ) *
            egloScaleB n (egloMicroGridM p n)) * concreteQSlCell hn M_dir RB2 k c ≤
          (3 * egloCQ p q n / c_beta * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1))) *
            (c_beta * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * concreteQSlCell hn M_dir RB2 k c) := by
        have hCQPos : 0 < egloCQ p q n := egloCQ_pos p q (by omega)
        have hPow0 : 0 ≤ (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) := Real.rpow_nonneg hnPos.le _
        have hM1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hEPow hCQPos.le)
          hSc (mul_nonneg (Nat.cast_nonneg _) (egloScaleB_pos n (egloMicroGridM p n)).le)
          (mul_nonneg hCQPos.le hPow0)) (show 0 ≤ concreteQSlCell hn M_dir RB2 k c from (Real.exp_pos _).le)
        have hEqR : (3 * egloCQ p q n / c_beta * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1))) *
            (c_beta * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * concreteQSlCell hn M_dir RB2 k c) =
            egloCQ p q n * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1)) *
            (3 * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ)) * concreteQSlCell hn M_dir RB2 k c := by
          field_simp [hcBetaPos.ne'] <;> ring
        rw [hEqR]; exact hM1
      have h2 : (3 * egloCQ p q n / c_beta * (n : ℝ) ^ (-((3 / 20 : ℝ) * p.eta1))) *
          (c_beta * ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) * concreteQSlCell hn M_dir RB2 k c) ≤
          (1 * (n : ℝ) ^ (-(p.eta1 / 8))) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
        rw [one_mul]
        exact mul_le_mul hCQBound hQRefGe2
          (mul_nonneg (mul_nonneg hcBetaPos.le hCPos.le) (Real.exp_pos _).le) (Real.rpow_nonneg hnPos.le _)
      exact le_trans h1 h2
    have hCellPts : spec.cellPts c = paperRefinedCellPts hn p.R0 M_dir c := rfl
    rw [hCellPts]
    exact hDiff.trans hErr
  -- First two conclusions (`0 < ε_win ≤ 1/16`):
  have hEpsPos : 0 < ε_win := Real.rpow_pos_of_pos hnPos _
  have hEps16 : ε_win ≤ 1 / 16 := by
    have hPow := hEpsBound n hnEps
    simp only [pow_zero, mul_one] at hPow
    dsimp only [ε_win]
    rw [Real.rpow_neg hnPos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hPow
  refine ⟨hEpsPos, hEps16, ?_, ?_⟩
  · -- Part A: initial open-set lower bound & nonemptiness for every `c ∈ A_win`!
    intro pref₀ hNotQ0 st₀ c hcA
    rcases Finset.mem_biUnion.mp hcA with ⟨t, htR, hcT⟩
    have htLt : t < m₁ := Finset.mem_range.mp htR
    have hProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) (by omega : k₀ + t < N) hcT
    have hT0 := hTrackOfNotQ k₀ (by omega) pref₀ hNotQ0 c hProp.1 hProp.2.2.1 hProp.2.1 (by have := hProp.2.2.2; omega)
    have hOut := hFW n hnFW hn RB2 k₀ 0 (by positivity) (by omega) c (fun _ => (st₀.openSet ∩ spec.cellPts c).card)
      hT0.1 (fun j hj => by have : j = 0 := Nat.le_zero.mp hj; subst this; simpa only [Nat.add_zero] using hT0.2)
      (fun j hj d => hBcap n hnBcap j (by omega) d (c.band1Band d))
    have hPosCard : 0 < (st₀.openSet ∩ spec.cellPts c).card :=
      Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hOut.2.2.1)
    exact ⟨hOut.2.2.1, Finset.card_pos.mp hPosCard⟩
  · -- Part B: `SeqGridGoodDensAll hmLe (1 - ε_win / 8) s` on every good sample `s`!
    intro pref₀ R_rej mFull hmLe hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
      s hPos hNotGloT hNotQ0 hPrefixPos hEarlierCore
    rcases seqGridProbSpace_prob_pos_steps hmLe hPos with ⟨hInit, hSteps⟩
    have hSub : ∀ j (hj : j ≤ m₁), (s.ω_seq ⟨j, Nat.lt_succ_of_le (le_trans hj hmLe)⟩).st.openSet ⊆ (pref₀ (Fin.last k₀)).openSet := by
      intro j; induction j with
      | zero =>
        intro _
        change (s.ω_seq 0).st.openSet ⊆ _
        rw [hInit]
        exact Finset.Subset.refl _
      | succ j ih =>
        intro hj; have hjm : j < m₁ := Nat.lt_of_succ_le hj
        exact (seqRejGivenKernel_openSet_subset (hSteps ⟨j, hjm⟩)).trans (ih hjm.le)
    let prefAt (t : Fin m₁) : Fin (k₀ + t.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0) :=
      fun i => if hi : i.1 ≤ k₀ then pref₀ ⟨i.1, Nat.lt_succ_of_le hi⟩
        else (s.ω_seq ⟨i.1 - k₀, Nat.lt_succ_of_le (le_trans (by have := i.2; have := t.2; omega) hmLe)⟩).st
    have hPrefAtLast (t : Fin m₁) : prefAt t (Fin.last _) =
        (s.ω_seq ⟨t.1, Nat.lt_succ_of_le (t.2.le.trans hmLe)⟩).st := by
      dsimp only [prefAt, Fin.val_last]
      by_cases ht0 : t.1 = 0
      · rw [dif_pos (by omega)]
        have h0 : (⟨t.1, Nat.lt_succ_of_le (t.2.le.trans hmLe)⟩ : Fin (mFull + 1)) = 0 := Fin.ext ht0
        rw [h0, hInit]
        exact congrArg pref₀ (Fin.ext (by simp only [Fin.val_last, Fin.val_mk]; omega))
      · rw [dif_neg (by omega)]
        exact congrArg (fun i => (s.ω_seq i).st) (Fin.ext (by simp only [Fin.val_mk]; omega))
    have hQRefGe2 : ∀ k < N, ∀ c ∈ spec.A_cur k, 2 ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := fun k hk c hc => by
      have hProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) hk hc
      have hCNe : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := hPosNE n hnNe hn c hProp.1 hProp.2.1
      have hCPos : (0 : ℝ) < ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCNe)
      have hArea := hAreaAll n hnArea hn c hProp.1 hCNe
      have hCellGe : (c_area / 2) * ((n : ℝ) ^ 2) ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) := by
        have hMin := hcAreaMin c (Finset.mem_filter.mpr ⟨hProp.1, hProp.2.1⟩)
        have hUp : polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) ≤ 3 / 2 := by
          linarith [(abs_le.mp hArea.2).2]
        have := (div_le_iff₀ hCPos).mp hUp; nlinarith
      have hBetaGe : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) := by
        dsimp only [c_beta, D]; rw [← Finset.card_univ, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
        unfold band1BetaTotStep band1BetaTotStepGen
        exact betaTotOf_band1ParamOfLoad_ge_of_cap (band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _) (hBcap n hnBcap k hk.le d (c.band1Band d))
      have hQSl := hQSlLo c hProp.2.2.1 k hProp.2.2.2
      have hPow : ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hnPos]; congr 1; ring
      have hQRefGe : cOpen * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) ≤ concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c := by
        unfold concreteQRef concreteQRefGen concreteQHatGen
        calc cOpen * (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)
            = ((c_area / 2) * ((n : ℝ) ^ 2)) * (c_beta * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) := by dsimp [cOpen]; rw [← hPow]; ring
          _ ≤ ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) *
                ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)) * concreteQSlCell hn M_dir RB2 k c) :=
              mul_le_mul hCellGe (mul_le_mul hBetaGe hQSl (Real.rpow_nonneg hnPos.le _) (hcBetaPos.le.trans hBetaGe))
                 (mul_nonneg hcBetaPos.le (Real.rpow_nonneg hnPos.le _)) hCPos.le
          _ = _ := by unfold concreteQSlCell band1BetaTotStep; ring
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by unfold certEps0; norm_num)
      have hCeil : Nat.ceil (2 / cOpen) ≤ n := (Nat.le_succ _).trans hnQ2
      have h2 : 2 / cOpen ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hCeil)
      have h3 : (2 : ℝ) ≤ cOpen * (n : ℝ) := by
        have := (div_le_iff₀ hcOpenPos).mp h2; linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hcOpenPos.le]
    have hInitNotAb : (pref₀ (Fin.last k₀)).aborted = false := by
      have hPrefWeight : 0 < (markovPathSpace (fullThreeBandKernel spec)
          (initFullState n (PaperBand1LineIdx n p.R0)) k₀).prob pref₀ := by
        rw [prefixFiberProb_markovPathSpace_eq] at hPrefixPos
        exact hPrefixPos
      apply fullThreeBandKernel_noAbort_of_I_emptyActive spec pref₀ hPrefWeight
      have hNeverEmpty : ¬ ∃ j : Fin k₀, ∃ c ∈ spec.A_cur j.1,
          ((pref₀ j.castSucc).openSet ∩ spec.cellPts c).card = 0 := by
        rintro ⟨j, c, hc, hEmpty⟩
        have hJ : j.1 < N := by have := j.2; omega
        let jFin : Fin (N + 1) := ⟨j.1, Nat.lt_succ_of_le hJ.le⟩
        let prefJ : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0) :=
          fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ i.2).trans j.2.le)⟩
        have hCoreJ : ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jFin prefJ :=
          hEarlierCore jFin j.2.le
        have hOpenJ := not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
          hQRefGe2 jFin prefJ hCoreJ
        apply hOpenJ
        refine ⟨hJ, c, hc, ?_⟩
        have hLast : prefJ (Fin.last j.1) = pref₀ j.castSucc := congrArg pref₀ (Fin.ext rfl)
        rw [hLast, hEmpty, Nat.cast_zero]
        norm_num [concreteEmptyThresh]
      unfold I_emptyActive
      rw [dif_neg hNeverEmpty]
      exact Nat.lt_succ_self _
    have hNonempty (t : Fin m₁) : ∀ c ∈ spec.A_cur (k₀ + t.1),
        (((s.ω_seq ⟨t.1, Nat.lt_succ_of_le (t.2.le.trans hmLe)⟩).st.openSet ∩ spec.cellPts c).card ≠ 0) := by
      have hkLt : k₀ + t.1 < N := by have := t.2; omega
      have hNotEmpty := not_ruleGloOpenLower_of_not_gloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
        hQRefGe2 ⟨k₀ + t.1, Nat.lt_succ_of_le hkLt.le⟩ (prefAt t) (hNotGloT t).1
      intro c hc hEmpty
      apply hNotEmpty
      refine ⟨hkLt, c, hc, ?_⟩
      rw [hPrefAtLast t, hEmpty, Nat.cast_zero]
      norm_num [concreteEmptyThresh]
    have hNotAborted : ∀ j (hj : j ≤ m₁), (s.ω_seq ⟨j, Nat.lt_succ_of_le (hj.trans hmLe)⟩).st.aborted = false := by
      intro j
      induction j with
      | zero =>
        intro _
        change (s.ω_seq 0).st.aborted = false
        rw [hInit]
        exact hInitNotAb
      | succ j ih =>
        intro hj
        have hjm : j < m₁ := Nat.lt_of_succ_le hj
        exact seqRejGivenKernel_not_aborted_of_active_nonempty (ih hjm.le) (hNonempty ⟨j, hjm⟩) (hSteps ⟨j, hjm⟩)
    intro t
    have hAbort := hNotAborted t.1 t.2.le
    exact ⟨hAbort, hSub t.1 t.2.le, fun c hc => by
      have hProp := paperRefinedCell_active_properties (R0 := p.R0) (M_dir := M_dir) (by have := t.2; omega : k₀ + t.1 < N) hc
      have hT0 := hTrackOfNotQ k₀ (by omega) pref₀ hNotQ0 c hProp.1 hProp.2.2.1 hProp.2.1 (by have := hProp.2.2.2; omega)
      have hTrackJ : ∀ (j : ℕ) (hj : j ≤ t.1),
          |(((s.ω_seq ⟨j, Nat.lt_succ_of_le (le_trans (le_trans hj t.2.le) hmLe)⟩).st.openSet ∩ spec.cellPts c).card : ℝ) -
              concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (k₀ + j) c| ≤
            (1 * (n : ℝ) ^ (-(p.eta1 / 8))) * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 (k₀ + j) c := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp only [Nat.add_zero]
          change |(((s.ω_seq 0).st.openSet ∩ spec.cellPts c).card : ℝ) - _| ≤ _
          simpa only [hInit, initSeqRejState] using hT0.2
        · let t' : Fin m₁ := ⟨j, lt_of_le_of_lt hj t.2⟩
          have hNotQJ := (hNotGloT t').2
          have hTJ := hTrackOfNotQ (k₀ + j) (by have := t.2; omega) (prefAt t') hNotQJ c
            hProp.1 hProp.2.2.1 hProp.2.1 (by have := hProp.2.2.2; omega)
          have hEqSt : prefAt t' (Fin.last (k₀ + j)) =
              (s.ω_seq ⟨j, Nat.lt_succ_of_le ((hj.trans t.2.le).trans hmLe)⟩).st := hPrefAtLast t'
          rw [hEqSt] at hTJ
          exact hTJ.2
      have htLe : (t.1 : ℝ) ≤ (n : ℝ) ^ (1 - γ) := le_trans (Nat.cast_le.mpr t.2.le) hm₁Le
      have hCount := hFW n hnFW hn RB2 k₀ t.1 htLe (by have := t.2; omega) c
        (fun j => if h : j ≤ t.1 then ((s.ω_seq ⟨j, Nat.lt_succ_of_le (le_trans (le_trans h t.2.le) hmLe)⟩).st.openSet ∩ spec.cellPts c).card else 0)
        hT0.1 (fun j hj => by simpa only [dif_pos hj] using hTrackJ j hj)
        (fun j hj d => hBcap n hnBcap j (by have := t.2; omega) d (c.band1Band d))
      have hRes := hCount.2.2.2 t.1 le_rfl
      have hZero : (⟨0, Nat.lt_succ_of_le ((Nat.zero_le t.1).trans (t.2.le.trans hmLe))⟩ : Fin (mFull + 1)) = 0 := Fin.ext rfl
      simpa only [dif_pos le_rfl, dif_pos (Nat.zero_le t.1), hZero, hInit, initSeqRejState, ε_win] using hRes⟩

set_option maxHeartbeats 1600000 in
/-- **UNIFIED EARLY-WINDOW RATIO & UNIVERSAL LATE+EARLY INVERSE-PRODUCT BOUND (`abstract_gv_early_and_late_bounds`)**:
    Works verbatim for BOTH `StkResIdx` and `ConResIdx`! Given `k₀ < k_act ≤ k₀ + m_hi ≤ N` with
    `k_act - k₀ ≥ n^{1 - 0.30 p.eta1}`, `gV(k_act) ≤ 1 / egloL n`, and `c_step_g / egloL n ≤ gV(k)` on `(k₀, k_act]`:
    Letting `k₁ := k₀ + ⌊(k_act - k₀) / (egloL n)^4⌋`, proves:
    1. `k₀ < k₁ ∧ k₁ ≤ k_act` and `(n : ℝ)^{1 - 0.31 p.eta1} ≤ k₁ - k₀`;
    2. Early-window bound: for EVERY `k ∈ (k₀, k₁]`,
       `P_fac(k₁) ≤ (C_rat / (egloL n)^4) * P_fac(k_act)` AND
       `P_fac(k₁) ≤ (C_rat / (100 * c_step_g * (egloL n)^4)) * gV(k)`;
    3. Universal joint inverse-product bound: for EVERY `k ∈ [k₁, k_act]` and ANY subsets
       `P_sub ⊆ P`, `S1_sub ⊆ S1`,
       `(∏ i ∈ P_sub, 1 / ρ_i(k)) * (∏ e ∈ S1_sub, 1 / β_{1,e}(k)) ≤ (2 * C_rat) ^ q.Mfac * (egloL n)^(7 * q.Mfac) * n^{p.eta1 / 4}`! -/
theorem abstract_gv_early_and_late_bounds
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams) :
    let p := certScheduleBaseActual
    let c_step_g : ℝ := (2 * Real.exp q.K1) ^ (-(q.Mfac : ℤ))
    let C_rat : ℝ := max 1 (certMaxStageRate / certBeta1LoConst)
    ∃ N_el : ℕ, 8 ≤ N_el ∧ ∀ n ≥ N_el, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_hi : ℕ := Nat.floor ((n : ℝ) ^ (1 - p.eta1 / (16 * (q.Mfac : ℝ))))
      ∀ {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
        (P : Finset ι₁) (cellP : ι₁ → PaperRefinedCell p.R0)
        (S1 : Finset ι₂) (cellS : ι₂ → PaperRefinedCell p.R0) (dirS : ι₂ → PaperBand1DirIdx p.R0)
        (c_pre : ℝ),
        1 ≤ P.card + S1.card → P.card + S1.card ≤ q.Mfac → 1 ≤ c_pre →
        (∀ i ∈ P, paperRefinedCellIsLive p.R0 (cellP i)) →
        (∀ i ∈ P, ∀ j₁ : Fin 10000, (cellP i).phase1Slice = some j₁ → (cellP i).coarseCell.2.1 < 150) →
        let k₀ : ℕ := P.sup fun i => paperRefinedCellEntryTick n p.R0 (cellP i)
        let P_fac : ℕ → ℝ := fun k =>
          (∏ i ∈ P, concreteRhoCell n k (cellP i)) *
          (∏ e ∈ S1, concreteBeta1Cell M_dir n k (cellS e) (dirS e))
        let gV : ℕ → ℝ := fun k =>
          c_pre * egloEClock p n k * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) *
            (∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k (cellP i)) *
              (1 + 1 / concreteRhoCell n k (cellP i))) *
            (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k (cellS e) (dirS e)) *
              (1 + 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)))
        ∀ (k_act : ℕ),
          m_hi + 2 ≤ n / certMassDen →
          k₀ < k_act → k_act ≤ k₀ + m_hi → k_act ≤ N →
          (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) ≤ ((k_act - k₀ : ℕ) : ℝ) →
          gV k_act ≤ 1 / egloL n →
          (∀ k, k₀ < k → k ≤ k_act → c_step_g / egloL n ≤ gV k ∧ P_fac k ≤ (1 / 100 : ℝ) * gV k) →
          let k₁ : ℕ := k₀ + Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
          k₀ < k₁ ∧ k₁ ≤ k_act ∧
          (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((k₁ - k₀ : ℕ) : ℝ) ∧
          (∀ k, k₀ < k → k ≤ k₁ →
            P_fac k₁ ≤ (C_rat ^ q.Mfac / (egloL n) ^ 4) * P_fac k_act ∧
            P_fac k₁ ≤ (C_rat ^ q.Mfac / (100 * c_step_g * (egloL n) ^ 4)) * gV k) ∧
          (∀ k, k₁ ≤ k → k ≤ k_act →
            (∀ i ∈ P, 0 < concreteRhoCell n k (cellP i)) ∧
            (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ∧
            ∀ (P_sub : Finset ι₁) (S1_sub : Finset ι₂), P_sub ⊆ P → S1_sub ⊆ S1 →
              (∏ i ∈ P_sub, 1 / concreteRhoCell n k (cellP i)) *
              (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ≤
                (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) := by
  intro p c_step_g C_rat
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hCratGe1 : (1 : ℝ) ≤ C_rat := le_max_left _ _
  have hCrat0 : 0 < C_rat := lt_of_lt_of_le zero_lt_one hCratGe1
  have hCstepPos : 0 < c_step_g := by dsimp only [c_step_g]; positivity
  -- Need: `(Real.log n)^2 ≤ (1/2) * n^{(1/100) * p.eta1}`, `2 ≤ (n : ℝ)^(1 - 0.31 * p.eta1)`,
  -- `2 * certMassDen ≤ n`, `(10594 : ℝ) * certMaxStageRate ≤ (3/100) * certEpsDir * n`:
  have hLogEv := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 200 : ℝ) * p.eta1 by positivity)).bound
    (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num))
  obtain ⟨M_l, hMl⟩ := Filter.eventually_atTop.mp hLogEv
  have hPow2Ev := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - (31 / 100 : ℝ) * p.eta1 by
    have := p.eta1_lt_one_div_seven; linarith)).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (2 : ℝ))
  obtain ⟨N_p2, hNp2⟩ := Filter.eventually_atTop.mp hPow2Ev
  let N_sn := Nat.ceil (((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir)) + 1
  let N_el := max (max 8 (2 * certMassDen)) (max (max (Nat.ceil M_l + 1) N_p2) N_sn)
  refine ⟨N_el, le_trans (le_max_left _ _) (le_max_left _ _), fun n hnGe hn => ?_⟩
  intro N m_hi ι₁ ι₂ _ _ P cellP S1 cellS dirS c_pre
    hCard1 hCardLe hcPre1 hLiveP hConsP k₀ P_fac gV k_act hmGap hk0Lt hkActLe hkActN hkActGap hgVAct hAllK k₁
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnDen : 2 * certMassDen ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnMl : Nat.ceil M_l + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hnGe
  have hnP2 : N_p2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hnGe
  have hnSn : N_sn ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hLPos : 0 < egloL n := lt_of_lt_of_le zero_lt_one hLGe1
  have hL4Eq : (egloL n) ^ 4 = (Real.log (n : ℝ)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, egloL_sq_eq_log (by omega)]
  have hL4Le : 2 * (egloL n) ^ 4 ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * p.eta1) := by
    have hB := hMl (n : ℝ) (le_trans (Nat.le_ceil M_l) (by exact_mod_cast (by omega : Nat.ceil M_l ≤ n)))
    simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)),
      abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hB
    have hSq := pow_le_pow_left₀ (by linarith) hB 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 200 : ℝ) * p.eta1)) 2, ← Real.rpow_mul hnPos.le,
        show ((1 / 200 : ℝ) * p.eta1) * (2 : ℕ) = (1 / 100 : ℝ) * p.eta1 by ring] at hSq
    have hLogSq0 : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    rw [hL4Eq]; nlinarith [hSq]
  have hPow2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) := hNp2 n hnP2
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) := by
    have hDenPos : (0 : ℝ) < (3 / 100 : ℝ) * certEpsDir := by unfold certEpsDir; norm_num
    have h1 : ((10594 : ℝ) * certMaxStageRate) / ((3 / 100 : ℝ) * certEpsDir) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
    have := (div_le_iff₀ hDenPos).mp h1; linarith
  -- Part 1: `k₁` bounds!
  have hQuotGe : 2 * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hLPos 4)]
    calc 2 * (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (egloL n) ^ 4
        = (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (2 * (egloL n) ^ 4) := by ring
      _ ≤ (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) * (n : ℝ) ^ ((1 / 100 : ℝ) * p.eta1) :=
          mul_le_mul_of_nonneg_left hL4Le (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (1 - (30 / 100 : ℝ) * p.eta1) := by rw [← Real.rpow_add hnPos]; congr 1; ring
      _ ≤ ((k_act - k₀ : ℕ) : ℝ) := hkActGap
  have hFloorGe : (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4) : ℕ) : ℝ) := by
    have hSub := Nat.sub_one_lt_floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)
    linarith
  have hk1Sub : k₁ - k₀ = Nat.floor (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4) := Nat.add_sub_cancel_left _ _
  have hk0Lt1 : k₀ < k₁ := by
    have hPos : (0 : ℝ) < ((k₁ - k₀ : ℕ) : ℝ) := by rw [hk1Sub]; linarith
    have : 0 < k₁ - k₀ := Nat.cast_pos.mp hPos; omega
  have hk1LeAct : k₁ ≤ k_act := by
    have hFlLe : ((k₁ - k₀ : ℕ) : ℝ) ≤ ((k_act - k₀ : ℕ) : ℝ) := by
      rw [hk1Sub]
      refine le_trans (Nat.floor_le (by positivity)) ?_
      exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hLGe1)
    have : k₁ - k₀ ≤ k_act - k₀ := Nat.cast_le.mp hFlLe; omega
  have hk1Gap : (n : ℝ) ^ (1 - (31 / 100 : ℝ) * p.eta1) ≤ ((k₁ - k₀ : ℕ) : ℝ) := by rw [hk1Sub]; exact hFloorGe
  have hk1RatioHi : ((k₁ - k₀ : ℕ) : ℝ) / ((k_act - k₀ : ℕ) : ℝ) ≤ 1 / (egloL n) ^ 4 := by
    rw [hk1Sub, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k_act - k₀)) (pow_pos hLPos 4)]
    have hFl := Nat.floor_le (show 0 ≤ ((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4 by positivity)
    have := (le_div_iff₀ (pow_pos hLPos 4)).mp hFl; linarith
  have hk1RatioLo : ∀ k, k₁ ≤ k → k ≤ k_act → ((k_act - k₀ : ℕ) : ℝ) / ((k - k₀ : ℕ) : ℝ) ≤ 2 * (egloL n) ^ 4 := by
    intro k hk1Le hkLe
    have hSub : ((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4 - 1 ≤ ((k₁ - k₀ : ℕ) : ℝ) := by
      rw [hk1Sub]; exact (Nat.sub_one_lt_floor _).le
    have hHalf : (1 / 2 : ℝ) * (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4) ≤ ((k - k₀ : ℕ) : ℝ) := by
      have hkGe : ((k₁ - k₀ : ℕ) : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hkPos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hkPos]
    have := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2 * (egloL n) ^ 4 by positivity)
    have hEq : 2 * (egloL n) ^ 4 * ((1 / 2 : ℝ) * (((k_act - k₀ : ℕ) : ℝ) / (egloL n) ^ 4)) = ((k_act - k₀ : ℕ) : ℝ) := by
      field_simp [(pow_pos hLPos 4).ne'] <;> ring
    linarith
  -- Per-factor exact comparisons on `[k₁, k_act]`!
  have hRhoRatio : ∀ i ∈ P, ∀ k, k₁ ≤ k → k ≤ k_act →
      0 < concreteRhoCell n k (cellP i) ∧
      concreteRhoCell n k (cellP i) ≤ concreteRhoCell n k_act (cellP i) ∧
      concreteRhoCell n k_act (cellP i) ≤ (2 * (egloL n) ^ 4) * concreteRhoCell n k (cellP i) := by
    intro i hi k hk1Le hkLe
    have hEntLe : paperRefinedCellEntryTick n p.R0 (cellP i) ≤ k₀ :=
      Finset.le_sup (f := fun j => paperRefinedCellEntryTick n p.R0 (cellP j)) hi
    have hMono := concreteRhoCell_mono (n := n) (cellP i) hkLe
    by_cases hEq : paperRefinedCellEntryTick n p.R0 (cellP i) = k₀
    · have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (cellP i) (hLiveP i hi)
      have hLinK := concreteRhoCell_eq_linear_in_stage (le_trans hkLe hkActN) (hLiveP i hi) (hConsP i hi) (by omega) (by omega)
      have hLinA := concreteRhoCell_eq_linear_in_stage hkActN (hLiveP i hi) (hConsP i hi) (by omega) (by omega)
      have hVel := (unifiedStageCellVel_bounds_of_live (hLiveP i hi) (hConsP i hi)).1
      rw [hLinK, hLinA, hEq]
      have hkPos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨mul_pos (div_pos hkPos hnPos) (by linarith), ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnPos.le) (by linarith)
      · have hRat := (div_le_iff₀ hkPos).mp (hk1RatioLo k hk1Le hkLe)
        have h1 : (((k_act - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ (2 * (egloL n) ^ 4) * (((k - k₀ : ℕ) : ℝ) / (n : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hRat hnPos.le
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (paperRefinedCellStage (cellP i) (hLiveP i hi)) (cellP i) by linarith)
        linarith
    · have hLt : paperRefinedCellEntryTick n p.R0 (cellP i) < k₀ := lt_of_le_of_ne hEntLe hEq
      obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup P ⟨i, hi⟩ (fun j => paperRefinedCellEntryTick n p.R0 (cellP j))
      have hFroz := concreteRhoCell_frozen_of_lt_entryTick hnDen (hLiveP i hi) (hLiveP iStar hiStar) (hConsP i hi) (hSup ▸ hLt)
      have hPosK : 0 < concreteRhoCell n k (cellP i) := lt_of_lt_of_le (by unfold certMassDen; positivity) (hFroz.2 k (by rw [← hSup]; omega) (le_trans hkLe hkActN))
      have hConst : concreteRhoCell n k_act (cellP i) = concreteRhoCell n k (cellP i) := by
        unfold concreteRhoCell unifiedStepCellDensityGen; congr 1
        symm; refine Finset.sum_subset (Finset.range_mono hkLe) fun j hjAct hNotK => ?_
        have hjGe : paperRefinedCellExitTick n p.R0 (cellP i) ≤ j := by
          have : k ≤ j := not_lt.mp (fun h => hNotK (Finset.mem_range.mpr h))
          have hExLe := hFroz.1
          omega
        exact unifiedStageCellVel_eq_zero_of_ge_exitTick (hLiveP i hi) (hConsP i hi) hjGe (lt_of_lt_of_le (Finset.mem_range.mp hjAct) hkActN)
      refine ⟨hPosK, hMono, ?_⟩
      rw [hConst]; exact le_mul_of_one_le_left hPosK.le (by have := one_le_pow₀ hLGe1 (n := 4); linarith)
  have hBetaRatio : ∀ e ∈ S1, ∀ k, k₁ ≤ k → k ≤ k_act →
      0 < concreteBeta1Cell M_dir n k (cellS e) (dirS e) ∧
      concreteBeta1Cell M_dir n k (cellS e) (dirS e) ≤ C_rat * concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) ∧
      concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) ≤ (2 * C_rat * (egloL n) ^ 4) * concreteBeta1Cell M_dir n k (cellS e) (dirS e) := by
    intro e _ k hk1Le hkLe
    have hBk := concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize (le_trans hkLe hkActN) (cellS e) (dirS e)
    have hBa := concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkActN (cellS e) (dirS e)
    have hPosK : 0 < concreteBeta1Cell M_dir n k (cellS e) (dirS e) :=
      lt_of_lt_of_le (mul_pos certBeta1LoConst_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < k)) hnPos)) hBk.1
    have hCratDiv : certMaxStageRate / certBeta1LoConst ≤ C_rat := le_max_right _ _
    have hMaxLe : certMaxStageRate ≤ C_rat * certBeta1LoConst := (div_le_iff₀ certBeta1LoConst_pos).mp hCratDiv
    have hKaLeK : (k_act : ℝ) ≤ (2 * (egloL n) ^ 4) * (k : ℝ) := by
      have hkPos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hRat := (div_le_iff₀ hkPos).mp (hk1RatioLo k hk1Le hkLe)
      have hSubA : ((k_act - k₀ : ℕ) : ℝ) = (k_act : ℝ) - (k₀ : ℝ) := Nat.cast_sub hk0Lt.le
      have hSubK : ((k - k₀ : ℕ) : ℝ) = (k : ℝ) - (k₀ : ℝ) := Nat.cast_sub (by omega)
      rw [hSubA, hSubK] at hRat
      have hGe1 : (1 : ℝ) ≤ 2 * (egloL n) ^ 4 := by have := one_le_pow₀ hLGe1 (n := 4); linarith
      nlinarith
    have hB1Lo0 : 0 ≤ certBeta1LoConst := certBeta1LoConst_pos.le
    refine ⟨hPosK, ?_, ?_⟩
    · calc concreteBeta1Cell M_dir n k (cellS e) (dirS e)
          ≤ certMaxStageRate * ((k : ℝ) / (n : ℝ)) := hBk.2.1
        _ ≤ (C_rat * certBeta1LoConst) * ((k_act : ℝ) / (n : ℝ)) :=
            mul_le_mul hMaxLe (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkLe) hnPos.le) (by positivity) (by positivity)
        _ = C_rat * (certBeta1LoConst * ((k_act : ℝ) / (n : ℝ))) := by ring
        _ ≤ C_rat * concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) := mul_le_mul_of_nonneg_left hBa.1 hCrat0.le
    · calc concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)
          ≤ certMaxStageRate * ((k_act : ℝ) / (n : ℝ)) := hBa.2.1
        _ ≤ (C_rat * certBeta1LoConst) * (((2 * (egloL n) ^ 4) * (k : ℝ)) / (n : ℝ)) :=
            mul_le_mul hMaxLe (div_le_div_of_nonneg_right hKaLeK hnPos.le) (by positivity) (by positivity)
        _ = (2 * C_rat * (egloL n) ^ 4) * (certBeta1LoConst * ((k : ℝ) / (n : ℝ))) := by ring
        _ ≤ (2 * C_rat * (egloL n) ^ 4) * concreteBeta1Cell M_dir n k (cellS e) (dirS e) :=
            mul_le_mul_of_nonneg_left hBk.1 (by positivity)
  -- Part 2: Early-window ratio `P_fac k₁ ≤ (C_rat ^ q.Mfac / (egloL n)^4) * P_fac k_act`!
  have hEarlyRatio : P_fac k₁ ≤ (C_rat ^ q.Mfac / (egloL n) ^ 4) * P_fac k_act := by
    have hPProd : (∏ i ∈ P, concreteRhoCell n k₁ (cellP i)) ≤ ∏ i ∈ P, concreteRhoCell n k_act (cellP i) :=
      Finset.prod_le_prod₀ (fun i hi => (hRhoRatio i hi k₁ le_rfl hk1LeAct).1.le) fun i hi => (hRhoRatio i hi k₁ le_rfl hk1LeAct).2.1
    have hSProd : (∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (cellS e) (dirS e)) ≤
        C_rat ^ S1.card * ∏ e ∈ S1, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun e he => (hBetaRatio e he k₁ le_rfl hk1LeAct).1.le) fun e he => (hBetaRatio e he k₁ le_rfl hk1LeAct).2.1
    have hCratPow : C_rat ^ S1.card ≤ C_rat ^ q.Mfac := pow_le_pow_right₀ hCratGe1 (by omega)
    by_cases hPNE : P.Nonempty
    · obtain ⟨iStar, hiStar, hSup⟩ := Finset.exists_mem_eq_sup P hPNE (fun j => paperRefinedCellEntryTick n p.R0 (cellP j))
      have hEqStar : paperRefinedCellEntryTick n p.R0 (cellP iStar) = k₀ := hSup.symm
      have hGapI := paperRefinedCellEntryTick_add_gap_le_exitTick (n := n) (cellP iStar) (hLiveP iStar hiStar)
      have hLin1 := concreteRhoCell_eq_linear_in_stage (le_trans hk1LeAct hkActN) (hLiveP iStar hiStar) (hConsP iStar hiStar) (by omega) (by omega)
      have hLinA := concreteRhoCell_eq_linear_in_stage hkActN (hLiveP iStar hiStar) (hConsP iStar hiStar) (by omega) (by omega)
      have hStarRatio : concreteRhoCell n k₁ (cellP iStar) ≤ (1 / (egloL n) ^ 4) * concreteRhoCell n k_act (cellP iStar) := by
        rw [hLin1, hLinA, hEqStar]
        have hVel0 : 0 ≤ unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
            (paperRefinedCellStage (cellP iStar) (hLiveP iStar hiStar)) (cellP iStar) :=
          le_trans (by norm_num) (unifiedStageCellVel_bounds_of_live (hLiveP iStar hiStar) (hConsP iStar hiStar)).1
        have hK1Le : ((k₁ - k₀ : ℕ) : ℝ) ≤ (1 / (egloL n) ^ 4) * ((k_act - k₀ : ℕ) : ℝ) := by
          have := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k_act - k₀))).mp hk1RatioHi; linarith
        have h1 : (((k₁ - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ (1 / (egloL n) ^ 4) * (((k_act - k₀ : ℕ) : ℝ) / (n : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hK1Le hnPos.le
        have := mul_le_mul_of_nonneg_right h1 hVel0; linarith
      have hPProdSharp : (∏ i ∈ P, concreteRhoCell n k₁ (cellP i)) ≤
          (1 / (egloL n) ^ 4) * ∏ i ∈ P, concreteRhoCell n k_act (cellP i) := by
        rw [← Finset.mul_prod_erase P _ hiStar, ← Finset.mul_prod_erase P _ hiStar, ← mul_assoc]
        exact mul_le_mul hStarRatio
          (Finset.prod_le_prod₀ (fun i hi => (hRhoRatio i (Finset.mem_of_mem_erase hi) k₁ le_rfl hk1LeAct).1.le)
            fun i hi => (hRhoRatio i (Finset.mem_of_mem_erase hi) k₁ le_rfl hk1LeAct).2.1)
          (Finset.prod_nonneg fun i hi => (hRhoRatio i (Finset.mem_of_mem_erase hi) k₁ le_rfl hk1LeAct).1.le)
          (by have := (hRhoRatio iStar hiStar k_act hk1LeAct le_rfl).1.le; positivity)
      have hSProdM : (∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (cellS e) (dirS e)) ≤
          C_rat ^ q.Mfac * ∏ e ∈ S1, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) :=
        le_trans hSProd (mul_le_mul_of_nonneg_right hCratPow
          (Finset.prod_nonneg fun e he => (hBetaRatio e he k_act hk1LeAct le_rfl).1.le))
      dsimp only [P_fac]
      calc (∏ i ∈ P, concreteRhoCell n k₁ (cellP i)) * (∏ e ∈ S1, concreteBeta1Cell M_dir n k₁ (cellS e) (dirS e))
          ≤ ((1 / (egloL n) ^ 4) * ∏ i ∈ P, concreteRhoCell n k_act (cellP i)) *
            (C_rat ^ q.Mfac * ∏ e ∈ S1, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) :=
            mul_le_mul hPProdSharp hSProdM
              (Finset.prod_nonneg fun e he => (hBetaRatio e he k₁ le_rfl hk1LeAct).1.le)
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi => (hRhoRatio i hi k_act hk1LeAct le_rfl).1.le))
        _ = (C_rat ^ q.Mfac / (egloL n) ^ 4) *
            ((∏ i ∈ P, concreteRhoCell n k_act (cellP i)) * (∏ e ∈ S1, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) := by ring
    · -- `P = ∅`, so `k₀ = 0` and `S1.Nonempty`!
      rw [Finset.not_nonempty_iff_eq_empty] at hPNE
      have hk0Zero : k₀ = 0 := by dsimp [k₀]; rw [hPNE]; simp
      have hS1NE : S1.Nonempty := Finset.card_pos.mp (by rw [hPNE, Finset.card_empty] at hCard1; omega)
      obtain ⟨eStar, heStar⟩ := hS1NE
      have hB1 := concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize (le_trans hk1LeAct hkActN) (cellS eStar) (dirS eStar)
      have hBA := concreteBeta1Cell_bounds hn hM hDiv80k hMSize hnSize hkActN (cellS eStar) (dirS eStar)
      have hMaxLe : certMaxStageRate ≤ C_rat * certBeta1LoConst :=
        (div_le_iff₀ certBeta1LoConst_pos).mp (le_max_right _ _)
      have hk1LeActDiv : (k₁ : ℝ) ≤ (1 / (egloL n) ^ 4) * (k_act : ℝ) := by
        have := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k_act - k₀))).mp hk1RatioHi
        rw [hk0Zero, Nat.sub_zero, Nat.sub_zero] at this; linarith
      have hEStarRatio : concreteBeta1Cell M_dir n k₁ (cellS eStar) (dirS eStar) ≤
          (C_rat / (egloL n) ^ 4) * concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) := by
        have hB1Lo0 : 0 ≤ certBeta1LoConst := certBeta1LoConst_pos.le
        calc concreteBeta1Cell M_dir n k₁ (cellS eStar) (dirS eStar)
            ≤ certMaxStageRate * ((k₁ : ℝ) / (n : ℝ)) := hB1.2.1
          _ ≤ (C_rat * certBeta1LoConst) * (((1 / (egloL n) ^ 4) * (k_act : ℝ)) / (n : ℝ)) :=
              mul_le_mul hMaxLe (div_le_div_of_nonneg_right hk1LeActDiv hnPos.le) (by positivity) (by positivity)
          _ = (C_rat / (egloL n) ^ 4) * (certBeta1LoConst * ((k_act : ℝ) / (n : ℝ))) := by ring
          _ ≤ (C_rat / (egloL n) ^ 4) * concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) :=
              mul_le_mul_of_nonneg_left hBA.1 (by positivity)
      have hEraseProd : (∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k₁ (cellS e) (dirS e)) ≤
          C_rat ^ (S1.erase eStar).card * ∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun e he => (hBetaRatio e (Finset.mem_of_mem_erase he) k₁ le_rfl hk1LeAct).1.le)
          fun e he => (hBetaRatio e (Finset.mem_of_mem_erase he) k₁ le_rfl hk1LeAct).2.1
      have hS1CardEq : (S1.erase eStar).card + 1 = S1.card := Finset.card_erase_add_one heStar
      dsimp only [P_fac]; rw [hPNE, Finset.prod_empty, one_mul, Finset.prod_empty, one_mul]
      rw [← Finset.mul_prod_erase S1 _ heStar, ← Finset.mul_prod_erase S1 _ heStar]
      calc concreteBeta1Cell M_dir n k₁ (cellS eStar) (dirS eStar) *
              (∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k₁ (cellS e) (dirS e))
          ≤ ((C_rat / (egloL n) ^ 4) * concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar)) *
            (C_rat ^ (S1.erase eStar).card * ∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) :=
            mul_le_mul hEStarRatio hEraseProd
              (Finset.prod_nonneg fun e he => (hBetaRatio e (Finset.mem_of_mem_erase he) k₁ le_rfl hk1LeAct).1.le)
              (mul_nonneg (by positivity) (hBetaRatio eStar heStar k_act hk1LeAct le_rfl).1.le)
        _ = (C_rat ^ ((S1.erase eStar).card + 1) / (egloL n) ^ 4) *
            (concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) *
              ∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by rw [pow_succ]; ring
        _ ≤ (C_rat ^ q.Mfac / (egloL n) ^ 4) *
            (concreteBeta1Cell M_dir n k_act (cellS eStar) (dirS eStar) *
              ∏ e ∈ S1.erase eStar, concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
            rw [hS1CardEq]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCratPow (pow_nonneg hLPos.le 4))
              (mul_nonneg (hBetaRatio eStar heStar k_act hk1LeAct le_rfl).1.le
                (Finset.prod_nonneg fun e he => (hBetaRatio e (Finset.mem_of_mem_erase he) k_act hk1LeAct le_rfl).1.le))
  -- Part 3: Universal joint inverse product bound for ALL `k ∈ [k₁, k_act]`!
  have hInvProd : ∀ k, k₁ ≤ k → k ≤ k_act →
      (∀ i ∈ P, 0 < concreteRhoCell n k (cellP i)) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ∧
      ∀ (P_sub : Finset ι₁) (S1_sub : Finset ι₂), P_sub ⊆ P → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k (cellP i)) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ≤
          (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
    intro k hk1Le hkLe
    refine ⟨fun i hi => (hRhoRatio i hi k hk1Le hkLe).1, fun e he => (hBetaRatio e he k hk1Le hkLe).1,
      fun P_sub S1_sub hPSub hS1Sub => ?_⟩
    -- Extract `(∏_{i ∈ P} (1 + 1/ρ(k_act))) * (∏_{e ∈ S1} (1 + 1/β₁(k_act))) ≤ (egloL n)^{3 * q.Mfac} * n^{p.eta1 / 4}` from `hgVAct`!
    have hAmpGe1 : (∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
        (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) ≤
        (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
      have hEClockLo := (egloEClock_bounds p (k := k_act) (by omega : 1 < n) le_rfl (by dsimp only [N] at hkActN; rw [certScheduleBaseActual_T]; exact hkActN)).1
      have hK2NN : 0 ≤ q.K2 := by
        unfold ScheduleBase.DEMParams.K2
        have := q.Mfac_pos; have := q.Cstate_pos; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have := p.Cdir_pos; positivity
      have hExpK2Ge1 : (1 : ℝ) ≤ Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) :=
        Real.one_le_exp (mul_nonneg hK2NN (by positivity))
      have hLocP : (∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) ≤
          ∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
            (1 + 1 / concreteRhoCell n k_act (cellP i)) :=
        Finset.prod_le_prod₀ (fun i hi => by have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; positivity) fun i hi =>
          le_mul_of_one_le_left (by have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; positivity)
            (localAmp_bounds q.K1_pos.le (by linarith) (hRhoRatio i hi k_act hk1LeAct le_rfl).1.le).1
      have hLocS : (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) ≤
          ∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
            (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) :=
        Finset.prod_le_prod₀ (fun e he => by have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; positivity) fun e he =>
          le_mul_of_one_le_left (by have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; positivity)
            (localAmp_bounds q.K1_pos.le (by linarith) (hBetaRatio e he k_act hk1LeAct le_rfl).1.le).1
      have hPreGe : (n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤
          c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ))) := by
        have h1 : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ c_pre * egloEClock p n k_act :=
          le_trans hEClockLo (le_mul_of_one_le_left (egloEClock_pos _ _ _).le hcPre1)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLPos.le (-(3 * (q.Mfac : ℝ))))
        exact le_mul_of_one_le_right (by have := (zero_le_one : (0 : ℝ) ≤ 1).trans hcPre1; have := (egloEClock_pos p n k_act).le; positivity) hExpK2Ge1 |> le_trans h2
      have hProdLe : ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
          ((∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
           (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))) ≤ 1 := by
        have hL1 : 1 / egloL n ≤ 1 := div_le_one_of_le₀ hLGe1 hLPos.le
        have hM := mul_le_mul hPreGe (mul_le_mul hLocP hLocS
          (Finset.prod_nonneg fun e he => by have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; positivity)
          (Finset.prod_nonneg fun i hi => by
            have hRi := (hRhoRatio i hi k_act hk1LeAct le_rfl).1
            have hLA := (localAmp_bounds q.K1_pos.le (lt_of_lt_of_le zero_lt_one hLogGe1) hRi.le).1
            exact mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hLA) (by positivity)))
          (mul_nonneg (Finset.prod_nonneg fun i hi => by have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; positivity)
            (Finset.prod_nonneg fun e he => by have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; positivity))
          (by have := (zero_le_one : (0 : ℝ) ≤ 1).trans hcPre1; have := (egloEClock_pos p n k_act).le; positivity)
        have hEqG : gV k_act =
            (c_pre * egloEClock p n k_act * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * ((k_act : ℝ) / (n : ℝ)))) *
            ((∏ i ∈ P, localAmp q.K1 (Real.log (n : ℝ)) (concreteRhoCell n k_act (cellP i)) *
              (1 + 1 / concreteRhoCell n k_act (cellP i))) *
             (∏ e ∈ S1, localAmp q.K1 (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) *
              (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))) := by dsimp [gV]; ring
        linarith
      have hInvEq : ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
          ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) = 1 := by
        rw [show (egloL n) ^ (3 * q.Mfac) = (egloL n) ^ ((3 * (q.Mfac : ℝ))) by
              rw [show (3 * (q.Mfac : ℝ)) = ((3 * q.Mfac : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
            show ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
              ((egloL n) ^ (3 * (q.Mfac : ℝ)) * (n : ℝ) ^ (p.eta1 / 4)) =
              ((n : ℝ) ^ (-(p.eta1 / 4)) * (n : ℝ) ^ (p.eta1 / 4)) *
              ((egloL n) ^ (-(3 * (q.Mfac : ℝ))) * (egloL n) ^ (3 * (q.Mfac : ℝ))) by ring,
            ← Real.rpow_add hnPos, ← Real.rpow_add hLPos, neg_add_cancel, neg_add_cancel, Real.rpow_zero, Real.rpow_zero, mul_one]
      have hMulPos : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by positivity
      have := mul_le_mul_of_nonneg_right hProdLe hMulPos.le
      calc (∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
              (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))
          = (((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
              ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4))) *
              ((∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
               (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))) := by rw [hInvEq, one_mul]
        _ = ((n : ℝ) ^ (-(p.eta1 / 4)) * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) *
              ((∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
               (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))) *
              ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) := by ring
        _ ≤ 1 * ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) := this
        _ = _ := one_mul _
    have hPSubLe : (∏ i ∈ P_sub, 1 / concreteRhoCell n k (cellP i)) ≤
        (2 * C_rat * (egloL n) ^ 4) ^ P_sub.card * ∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i)) := by
      have h1 : (∏ i ∈ P_sub, 1 / concreteRhoCell n k (cellP i)) ≤
          ∏ i ∈ P_sub, (2 * C_rat * (egloL n) ^ 4) * (1 + 1 / concreteRhoCell n k_act (cellP i)) :=
        Finset.prod_le_prod₀ (fun i hi => by have := (hRhoRatio i (hPSub hi) k hk1Le hkLe).1; positivity) fun i hi => by
          have hR := hRhoRatio i (hPSub hi) k hk1Le hkLe
          have hA := (hRhoRatio i (hPSub hi) k_act hk1LeAct le_rfl).1
          have hInv : 1 / concreteRhoCell n k (cellP i) ≤ (2 * (egloL n) ^ 4) * (1 / concreteRhoCell n k_act (cellP i)) := by
            rw [mul_one_div, div_le_div_iff₀ hR.1 hA]; linarith [hR.2.2]
          have hC : 2 * (egloL n) ^ 4 ≤ 2 * C_rat * (egloL n) ^ 4 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCratGe1 (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg hLPos.le 4)
            linarith
          calc 1 / concreteRhoCell n k (cellP i)
              ≤ (2 * (egloL n) ^ 4) * (1 / concreteRhoCell n k_act (cellP i)) := hInv
            _ ≤ (2 * C_rat * (egloL n) ^ 4) * (1 + 1 / concreteRhoCell n k_act (cellP i)) :=
                mul_le_mul hC (by linarith) (by positivity) (by positivity)
      rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
      have hSubP : (∏ i ∈ P_sub, (1 + 1 / concreteRhoCell n k_act (cellP i))) ≤
          ∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i)) :=
        real_prod_le_prod_of_subset_of_one_le_aux hPSub
          (fun i hi => by have := (hRhoRatio i (hPSub hi) k_act hk1LeAct le_rfl).1; positivity)
          fun i hi _ => by
          have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; linarith [one_div_pos.mpr this]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hSubP (by positivity))
    have hS1SubLe : (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ≤
        (2 * C_rat * (egloL n) ^ 4) ^ S1_sub.card * ∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
      have h1 : (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e)) ≤
          ∏ e ∈ S1_sub, (2 * C_rat * (egloL n) ^ 4) * (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) :=
        Finset.prod_le_prod₀ (fun e he => by have := (hBetaRatio e (hS1Sub he) k hk1Le hkLe).1; positivity) fun e he => by
          have hB := hBetaRatio e (hS1Sub he) k hk1Le hkLe
          have hA := (hBetaRatio e (hS1Sub he) k_act hk1LeAct le_rfl).1
          have hInv : 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e) ≤
              (2 * C_rat * (egloL n) ^ 4) * (1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) := by
            rw [mul_one_div, div_le_div_iff₀ hB.1 hA]; linarith [hB.2.2]
          exact le_trans hInv (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
      have hSubS : (∏ e ∈ S1_sub, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) ≤
          ∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)) :=
        real_prod_le_prod_of_subset_of_one_le_aux hS1Sub
          (fun e he => by have := (hBetaRatio e (hS1Sub he) k_act hk1LeAct le_rfl).1; positivity)
          fun e he _ => by
          have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; linarith [one_div_pos.mpr this]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hSubS (by positivity))
    have hCardSub : P_sub.card + S1_sub.card ≤ q.Mfac :=
      le_trans (Nat.add_le_add (Finset.card_le_card hPSub) (Finset.card_le_card hS1Sub)) hCardLe
    have hBaseGe1 : (1 : ℝ) ≤ 2 * C_rat * (egloL n) ^ 4 := by
      have := one_le_pow₀ hLGe1 (n := 4); nlinarith
    calc (∏ i ∈ P_sub, 1 / concreteRhoCell n k (cellP i)) *
            (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (cellS e) (dirS e))
        ≤ ((2 * C_rat * (egloL n) ^ 4) ^ P_sub.card * ∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
          ((2 * C_rat * (egloL n) ^ 4) ^ S1_sub.card * ∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e))) :=
          mul_le_mul hPSubLe hS1SubLe
            (Finset.prod_nonneg fun e he => by have := (hBetaRatio e (hS1Sub he) k hk1Le hkLe).1; positivity)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi => by have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; positivity))
      _ = (2 * C_rat * (egloL n) ^ 4) ^ (P_sub.card + S1_sub.card) *
          ((∏ i ∈ P, (1 + 1 / concreteRhoCell n k_act (cellP i))) *
           (∏ e ∈ S1, (1 + 1 / concreteBeta1Cell M_dir n k_act (cellS e) (dirS e)))) := by rw [pow_add]; ring
      _ ≤ (2 * C_rat * (egloL n) ^ 4) ^ q.Mfac * ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
          mul_le_mul (pow_le_pow_right₀ hBaseGe1 hCardSub) hAmpGe1
            (mul_nonneg (Finset.prod_nonneg fun i hi => by have := (hRhoRatio i hi k_act hk1LeAct le_rfl).1; positivity)
              (Finset.prod_nonneg fun e he => by have := (hBetaRatio e he k_act hk1LeAct le_rfl).1; positivity))
            (by positivity)
      _ = (2 * C_rat) ^ q.Mfac * (egloL n) ^ (7 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
          rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc ((egloL n) ^ (4 * q.Mfac)), ← pow_add,
              show 4 * q.Mfac + 3 * q.Mfac = 7 * q.Mfac by omega]; ring
  exact ⟨hk0Lt1, hk1LeAct, hk1Gap, fun k hk0 hkLe => ⟨hEarlyRatio, by
    have hA := (hAllK k_act hk0Lt le_rfl).2
    have hK := (hAllK k hk0 (le_trans hkLe hk1LeAct)).1
    have h1 : P_fac k_act ≤ (1 / (100 * egloL n)) := by
      have hMul : (1 / 100 : ℝ) * gV k_act ≤ (1 / 100 : ℝ) * (1 / egloL n) := mul_le_mul_of_nonneg_left hgVAct (by norm_num)
      have hEq : (1 / 100 : ℝ) * (1 / egloL n) = 1 / (100 * egloL n) := by ring
      linarith
    have h2 : 1 / egloL n ≤ gV k / c_step_g := (le_div_iff₀ hCstepPos).mpr (by rw [one_div_mul_eq_div]; exact hK)
    calc P_fac k₁ ≤ (C_rat ^ q.Mfac / (egloL n) ^ 4) * P_fac k_act := hEarlyRatio
      _ ≤ (C_rat ^ q.Mfac / (egloL n) ^ 4) * (1 / (100 * egloL n)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C_rat ^ q.Mfac / (100 * (egloL n) ^ 4)) * (1 / egloL n) := by ring
      _ ≤ (C_rat ^ q.Mfac / (100 * (egloL n) ^ 4)) * (gV k / c_step_g) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (C_rat ^ q.Mfac / (100 * c_step_g * (egloL n) ^ 4)) * gV k := by ring⟩, hInvProd⟩

set_option maxRecDepth 2048 in
/-- **GENERIC SINGLE-EXTRA-COORDINATE `partialExpect` SPLIT (`partialExpect_singleExtra_split_bound`)**:
    When every monomial edge has the form `insert (extraCoord a) (baseEdge a)` with `extraCoord a ∉ baseEdge a`,
    splits any `A` cleanly into TWO exact pieces:
    - `extraCoord a ∈ A`: `extraCoord a = x` is fixed (`x ∈ A`) and `A.erase x ⊆ baseEdge a`!
    - `extraCoord a ∉ A`: `A ⊆ baseEdge a` and `extraCoord a` contributes its exact factor `p (extraCoord a)`! -/
theorem partialExpect_singleExtra_split_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (wt : ι → ℝ) (hwt : ∀ a ∈ I, 0 ≤ wt a)
    (baseEdge : ι → Finset α) (extraCoord : ι → α)
    (hDisjExtra : ∀ a ∈ I, extraCoord a ∉ baseEdge a)
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (A : Finset α) {B_in B_out : ℝ}
    (hIn : ∀ x ∈ A,
      (∑ a ∈ I.filter (fun a => extraCoord a = x ∧ A.erase x ⊆ baseEdge a),
        wt a * ∏ i ∈ baseEdge a \ A.erase x, p i) ≤ B_in)
    (hOut : (∑ a ∈ I.filter (fun a => extraCoord a ∉ A ∧ A ⊆ baseEdge a),
        wt a * p (extraCoord a) * ∏ i ∈ baseEdge a \ A, p i) ≤ B_out) :
    (∑ a ∈ I.filter (fun a => A ⊆ insert (extraCoord a) (baseEdge a)),
      wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i) ≤
      (A.card : ℝ) * B_in + B_out := by
  set S := I.filter fun a => A ⊆ insert (extraCoord a) (baseEdge a)
  set S_in := S.filter fun a => extraCoord a ∈ A
  set S_out := S.filter fun a => extraCoord a ∉ A
  have hPart : S = S_in ∪ S_out := by
    ext a; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hDisj : Disjoint S_in S_out :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hPart, Finset.sum_union hDisj]
  have hB1 : (∑ a ∈ S_in, wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i) ≤ (A.card : ℝ) * B_in := by
    have hSub : S_in ⊆ A.biUnion fun x => I.filter fun a => extraCoord a = x ∧ A.erase x ⊆ baseEdge a := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, hxA⟩
      rcases Finset.mem_filter.mp haS with ⟨haI, hASub⟩
      refine Finset.mem_biUnion.mpr ⟨extraCoord a, hxA, Finset.mem_filter.mpr ⟨haI, rfl, fun y hy => ?_⟩⟩
      rcases Finset.mem_erase.mp hy with ⟨hne, hyA⟩
      exact (Finset.mem_insert.mp (hASub hyA)).resolve_left hne
    have hSum1 : (∑ a ∈ S_in, wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i) ≤
        ∑ x ∈ A, ∑ a ∈ I.filter (fun a => extraCoord a = x ∧ A.erase x ⊆ baseEdge a),
          wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun a ha _ => by
        rcases Finset.mem_biUnion.mp ha with ⟨_, _, haF⟩
        exact mul_nonneg (hwt a (Finset.mem_filter.mp haF).1) (Finset.prod_nonneg fun i _ => hp0 i)) ?_
      exact Finset.sum_biUnion_le fun a ha => by
        rcases Finset.mem_biUnion.mp ha with ⟨_, _, haF⟩
        exact mul_nonneg (hwt a (Finset.mem_filter.mp haF).1) (Finset.prod_nonneg fun i _ => hp0 i)
    calc (∑ a ∈ S_in, wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i)
        ≤ ∑ x ∈ A, ∑ a ∈ I.filter (fun a => extraCoord a = x ∧ A.erase x ⊆ baseEdge a),
            wt a * ∏ i ∈ baseEdge a \ A.erase x, p i := by
          refine le_trans hSum1 (Finset.sum_le_sum fun x hx => le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
          rcases Finset.mem_filter.mp ha with ⟨haI, hEqX, _⟩
          have hNM : x ∉ baseEdge a := hEqX ▸ hDisjExtra a haI
          have hEqS : insert (extraCoord a) (baseEdge a) \ A = baseEdge a \ A.erase x := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hEqX]
            constructor
            · rintro ⟨rfl | hiB, hiNA⟩
              · exact (hiNA hx).elim
              · exact ⟨hiB, fun h => hiNA h.2⟩
            · rintro ⟨hiB, hiNA⟩
              refine ⟨Or.inr hiB, fun hiA => hiNA ⟨fun h => hNM (h ▸ hiB), hiA⟩⟩
          rw [hEqS]
      _ ≤ ∑ _x ∈ A, B_in := Finset.sum_le_sum fun x hx => hIn x hx
      _ = (A.card : ℝ) * B_in := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB2 : (∑ a ∈ S_out, wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i) ≤ B_out := by
    have hEqSOut : S_out = I.filter (fun a => extraCoord a ∉ A ∧ A ⊆ baseEdge a) := by
      ext a; simp only [S_out, S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨haI, hASub⟩, hxNA⟩
        refine ⟨haI, hxNA, fun y hy => ?_⟩
        exact (Finset.mem_insert.mp (hASub hy)).resolve_left (fun h => hxNA (h ▸ hy))
      · rintro ⟨haI, hxNA, hASub⟩
        exact ⟨⟨haI, fun y hy => Finset.mem_insert_of_mem (hASub hy)⟩, hxNA⟩
    rw [hEqSOut]
    have hEqSum : (∑ a ∈ I.filter (fun a => extraCoord a ∉ A ∧ A ⊆ baseEdge a),
          wt a * ∏ i ∈ insert (extraCoord a) (baseEdge a) \ A, p i) =
        ∑ a ∈ I.filter (fun a => extraCoord a ∉ A ∧ A ⊆ baseEdge a),
          wt a * p (extraCoord a) * ∏ i ∈ baseEdge a \ A, p i := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_filter.mp ha with ⟨haI, hxNA, _⟩
      have hEqSet : insert (extraCoord a) (baseEdge a) \ A = insert (extraCoord a) (baseEdge a \ A) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hiB, hiNA⟩; exact Or.inl rfl; exact Or.inr ⟨hiB, hiNA⟩
        · rintro (rfl | ⟨hiB, hiNA⟩); exact ⟨Or.inl rfl, hxNA⟩; exact ⟨Or.inr hiB, hiNA⟩
      have hNM : extraCoord a ∉ baseEdge a \ A := fun h => hDisjExtra a haI (Finset.mem_sdiff.mp h).1
      rw [hEqSet, Finset.prod_insert hNM]; ring
    rw [hEqSum]; exact hOut
  linarith

/-- **GENERIC DOUBLE-EXTRA-COORDINATE `partialExpect` SPLIT (`partialExpect_doubleExtra_split_bound`)**:
    When every monomial edge has the form `insert (extra1 a) (insert (extra2 a) (baseEdge a))` with
    `extra1 a ≠ extra2 a`, `extra1 a ∉ baseEdge a`, `extra2 a ∉ baseEdge a`, splits any `A` cleanly
    into FOUR exact pieces:
    - Both `extra1 a, extra2 a ∈ A` (`A.card * A.card * B_both`);
    - `extra1 a ∈ A, extra2 a ∉ A` (`A.card * B_one1`);
    - `extra1 a ∉ A, extra2 a ∈ A` (`A.card * B_one2`);
    - Neither in `A` (`B_none`, with exact factor `p (extra1 a) * p (extra2 a)`!)! -/
theorem partialExpect_doubleExtra_split_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (wt : ι → ℝ) (hwt : ∀ a ∈ I, 0 ≤ wt a)
    (baseEdge : ι → Finset α) (extra1 extra2 : ι → α)
    (hNeExtra : ∀ a ∈ I, extra1 a ≠ extra2 a)
    (hDisj1 : ∀ a ∈ I, extra1 a ∉ baseEdge a)
    (hDisj2 : ∀ a ∈ I, extra2 a ∉ baseEdge a)
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (A : Finset α) {B_both B_one1 B_one2 B_none : ℝ} (hBboth0 : 0 ≤ B_both)
    (hBoth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (∑ a ∈ I.filter (fun a => extra1 a = x ∧ extra2 a = y ∧ (A.erase x).erase y ⊆ baseEdge a),
        wt a * ∏ i ∈ baseEdge a \ ((A.erase x).erase y), p i) ≤ B_both)
    (hOne1 : ∀ x ∈ A,
      (∑ a ∈ I.filter (fun a => extra1 a = x ∧ extra2 a ∉ A ∧ A.erase x ⊆ baseEdge a),
        wt a * p (extra2 a) * ∏ i ∈ baseEdge a \ A.erase x, p i) ≤ B_one1)
    (hOne2 : ∀ y ∈ A,
      (∑ a ∈ I.filter (fun a => extra1 a ∉ A ∧ extra2 a = y ∧ A.erase y ⊆ baseEdge a),
        wt a * p (extra1 a) * ∏ i ∈ baseEdge a \ A.erase y, p i) ≤ B_one2)
    (hNone : (∑ a ∈ I.filter (fun a => extra1 a ∉ A ∧ extra2 a ∉ A ∧ A ⊆ baseEdge a),
        wt a * p (extra1 a) * p (extra2 a) * ∏ i ∈ baseEdge a \ A, p i) ≤ B_none) :
    (∑ a ∈ I.filter (fun a => A ⊆ insert (extra1 a) (insert (extra2 a) (baseEdge a))),
      wt a * ∏ i ∈ insert (extra1 a) (insert (extra2 a) (baseEdge a)) \ A, p i) ≤
      ((A.card : ℝ) ^ 2) * B_both + (A.card : ℝ) * B_one1 + (A.card : ℝ) * B_one2 + B_none := by
  have hOuter := partialExpect_singleExtra_split_bound I wt hwt
    (fun a => insert (extra2 a) (baseEdge a)) extra1
    (fun a ha => by simp [hNeExtra a ha, hDisj1 a ha])
    p hp0 A
    (B_in := (A.card : ℝ) * B_both + B_one1)
    (B_out := (A.card : ℝ) * B_one2 + B_none)
    (fun x hx => by
      have hInner := partialExpect_singleExtra_split_bound
        (I.filter fun a => extra1 a = x) wt (fun a ha => hwt a (Finset.mem_filter.mp ha).1)
        baseEdge extra2 (fun a ha => hDisj2 a (Finset.mem_filter.mp ha).1)
        p hp0 (A.erase x) (B_in := B_both) (B_out := B_one1)
        (fun y hy => by
          rcases Finset.mem_erase.mp hy with ⟨hyx, hyA⟩
          have hEqF : (I.filter fun a => extra1 a = x).filter (fun a => extra2 a = y ∧ (A.erase x).erase y ⊆ baseEdge a) =
              I.filter (fun a => extra1 a = x ∧ extra2 a = y ∧ (A.erase x).erase y ⊆ baseEdge a) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [hEqF]; exact hBoth x hx y hyA hyx.symm)
        (by
          have hEqF : (I.filter fun a => extra1 a = x).filter (fun a => extra2 a ∉ A.erase x ∧ A.erase x ⊆ baseEdge a) =
              I.filter (fun a => extra1 a = x ∧ extra2 a ∉ A ∧ A.erase x ⊆ baseEdge a) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨haI, h1⟩, h2, h3⟩
              exact ⟨haI, h1, fun hA2 => h2 ⟨fun hEq => hNeExtra a haI (h1.trans hEq.symm), hA2⟩, h3⟩
            · rintro ⟨haI, h1, h2, h3⟩
              exact ⟨⟨haI, h1⟩, fun h => h2 h.2, h3⟩
          rw [hEqF]; exact hOne1 x hx)
      have hEq1 : I.filter (fun a => extra1 a = x ∧ A.erase x ⊆ insert (extra2 a) (baseEdge a)) =
          (I.filter fun a => extra1 a = x).filter (fun a => A.erase x ⊆ insert (extra2 a) (baseEdge a)) := by
        ext a; simp only [Finset.mem_filter]; tauto
      rw [hEq1]
      have hCardLe : ((A.erase x).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      linarith [mul_le_mul_of_nonneg_right hCardLe hBboth0])
    (by
      have hInner := partialExpect_singleExtra_split_bound
        (I.filter fun a => extra1 a ∉ A) (fun a => wt a * p (extra1 a))
        (fun a ha => mul_nonneg (hwt a (Finset.mem_filter.mp ha).1) (hp0 _))
        baseEdge extra2 (fun a ha => hDisj2 a (Finset.mem_filter.mp ha).1)
        p hp0 A (B_in := B_one2) (B_out := B_none)
        (fun y hy => by
          have hEqF : (I.filter fun a => extra1 a ∉ A).filter (fun a => extra2 a = y ∧ A.erase y ⊆ baseEdge a) =
              I.filter (fun a => extra1 a ∉ A ∧ extra2 a = y ∧ A.erase y ⊆ baseEdge a) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [hEqF]; exact hOne2 y hy)
        (by
          have hEqF : (I.filter fun a => extra1 a ∉ A).filter (fun a => extra2 a ∉ A ∧ A ⊆ baseEdge a) =
              I.filter (fun a => extra1 a ∉ A ∧ extra2 a ∉ A ∧ A ⊆ baseEdge a) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [hEqF]; exact hNone)
      have hEq2 : I.filter (fun a => extra1 a ∉ A ∧ A ⊆ insert (extra2 a) (baseEdge a)) =
          (I.filter fun a => extra1 a ∉ A).filter (fun a => A ⊆ insert (extra2 a) (baseEdge a)) := by
        ext a; simp only [Finset.mem_filter]; tauto
      rw [hEq2]; exact hInner)
  have hEqR : (A.card : ℝ) * ((A.card : ℝ) * B_both + B_one1) + ((A.card : ℝ) * B_one2 + B_none) =
      ((A.card : ℝ) ^ 2) * B_both + (A.card : ℝ) * B_one1 + (A.card : ℝ) * B_one2 + B_none := by ring
  linarith

end NoThreeInLine.Closure

