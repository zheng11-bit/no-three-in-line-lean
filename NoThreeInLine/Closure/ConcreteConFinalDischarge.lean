import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConDrift
import NoThreeInLine.Closure.ConcreteGloFinalDischarge
import NoThreeInLine.Closure.ConcreteExtFinalDischarge
import NoThreeInLine.Closure.ConcreteCriticalFreedman

/-!
# Complete Actual `I_con` (`E_con^+` + `E_con`) First-Failure Tail Discharge (`ConcreteConFinalDischarge`)

Closes the COMPLETE boundary-configuration ensemble (`E_con^+` across `M ∈ [p.Maux, p.Mstk - 1]` and
two-sided `E_con` at `M = p.Mstk`) across ALL three regimes (`[0, k₀]`, activation window `(k₀, k_act]`,
and post-activation `(k_act, N]`) directly on `concretePaperSpecFull`, with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Zero-Probability Prefix Guard (`ruleZeroProbPrefix`)**:
   - Guards `stopped_criticalWindow_trunc_freedman_single` against zero-probability trajectories without
     altering `prefixStop` on ANY positive-probability trajectory (`0 < μ.prob ω`).
2. **Complete `ruleConFullActual` Stopping Rule**:
   - Combines `ruleConUpWinActual`, `ruleConUpPostActual`, `ruleConResWinActual`, and `ruleConResPostActual`
     via `or4FailureRule`.
3. **Deterministic Extractions (`conTrackAt_of_not_conFullActual`, `conTierBoundAt_all_of_not_conFullActual`)**:
   - Extracts unified `ConTrackAt` (both one-sided for `M < p.Mstk` and two-sided for `M = p.Mstk`),
     `ConTierBoundAt` across ALL `M' ∈ [p.Maux, p.Mstk]` with `C_con := 330000 ^ p.Mstk + 2`, and
     exact initial condition `Z(k_act) ≤ -W_crit(k_act)` from `¬ ruleConFullActual`.
4. **Master Post-Activation Freedman Engine & Complete `I_con` First-Failure Tail**:
   - Discharges `ruleConUpWinActual` and `ruleConResWinActual` via `ConcreteConSeqDischarge` at `C_g := conCg q`,
     and discharges `ruleConUpPostActual` and `ruleConResPostActual` via `stopped_criticalWindow_trunc_freedman_single`
     + `condExp_conResPostZProc_le_zero` + `conResPostZProc_jump_cap_on_good` + `conResPostZProc_quadVar_step_le`
     + `probOf_exists_prefixStop_bad_le`, exporting `conFullActualTailBound`, `conFullActualTailBound_tendsto_zero`,
     and `concretePaperSpecFull_conFullActual_tail_discharged`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma finProb_condExp_sub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => X ω' - Y ω') ω = μ.condExp ℱ k X ω - μ.condExp ℱ k Y ω := by
  have hEq : (fun ω' : Ω => X ω' - Y ω') = (fun ω' : Ω => X ω' + (-1 : ℝ) * Y ω') := by
    funext ω'; ring
  rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring

private lemma cf_mem_filter_mp_any {α : Type*} {s : Finset α} {p : α → Prop}
    (inst : DecidablePred p) {a : α} (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a := by
  letI := inst
  exact Finset.mem_filter.mp h

/-! ### 1. Zero-Probability Prefix Guard & Markov Positive-Probability Helpers -/

/-- Prefix-adapted guard rule that fires iff the prefix fiber has probability `0`. -/
noncomputable def ruleZeroProbPrefix {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S)) : FailureRule S N :=
  fun k pref => prefixFiberProb μ k pref = 0

/-- Every positive-probability trajectory has strictly positive prefix fiber probability at all ticks. -/
lemma prefixFiberProb_pos_of_prob_pos {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    {ω : Fin (N + 1) → S} (hPos : 0 < μ.prob ω) (k : Fin (N + 1)) :
    0 < prefixFiberProb μ k (pathPrefix ω k) := by
  unfold prefixFiberProb prefixFiber
  have hMem : ω ∈ Finset.univ.filter (fun ω' : Fin (N + 1) → S => pathPrefix ω' k = pathPrefix ω k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩
  have hLe := Finset.single_le_sum (f := fun ω' => μ.prob ω') (fun ω' _ => μ.prob_nonneg ω') hMem
  exact lt_of_lt_of_le hPos hLe

lemma firstFailure_le_succ {N : ℕ} (bad : Fin (N + 1) → Prop) :
    firstFailure bad ≤ N + 1 := by
  unfold firstFailure
  dsimp only
  split_ifs with h
  · exact Nat.le_of_lt ((Finset.univ.filter bad).min' h).2
  · exact le_rfl

/-- Adding `ruleZeroProbPrefix μ` leaves `prefixStop` unchanged on every positive-probability trajectory. -/
lemma prefixStop_or_zeroProbPrefix_eq_of_prob_pos {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S))
    (rStop : FailureRule S N)
    {ω : Fin (N + 1) → S} (hPos : 0 < μ.prob ω) :
    prefixStop (orFailureRule rStop (ruleZeroProbPrefix μ)) ω = prefixStop rStop ω := by
  rw [prefixStop_orFailureRule]
  have hGtN : N + 1 = prefixStop (ruleZeroProbPrefix μ) ω := by
    have hGe : N + 1 ≤ prefixStop (ruleZeroProbPrefix μ) ω := by
      by_contra hLt
      push Not at hLt
      have hLeN : prefixStop (ruleZeroProbPrefix μ) ω ≤ N := Nat.lt_succ_iff.mp hLt
      let tFin : Fin (N + 1) := ⟨prefixStop (ruleZeroProbPrefix μ) ω, Nat.lt_succ_of_le hLeN⟩
      have hFire : ruleZeroProbPrefix μ tFin (pathPrefix ω tFin) :=
        ((firstFailure_eq_iff (fun k => ruleZeroProbPrefix μ k (pathPrefix ω k)) tFin).mp rfl).1
      exact (prefixFiberProb_pos_of_prob_pos μ hPos tFin).ne' hFire
    have hLe : prefixStop (ruleZeroProbPrefix μ) ω ≤ N + 1 := firstFailure_le_succ _
    omega
  rw [← hGtN]
  exact min_eq_left (firstFailure_le_succ _)

/-- Zero-probability trajectories do not affect `FinProbSpace.probOf`. -/
lemma probOf_congr_of_prob_pos {Ω : Type*} [Fintype Ω] (μ : FinProbSpace Ω)
    {P Q : Ω → Prop} (hEq : ∀ ω, 0 < μ.prob ω → (P ω ↔ Q ω)) :
    μ.probOf P = μ.probOf Q := by
  unfold FinProbSpace.probOf
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : 0 < μ.prob ω
  · simp only [hEq ω hP]
  · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
    simp [h0]

/-- Strictly before `prefixStop (orFailureRule rStop (ruleZeroProbPrefix μ)) ω`, there exists a
    positive-probability trajectory agreeing with `ω` through tick `j`. -/
lemma exists_prob_pos_prefix_eq_of_lt_stop {S : Type*} [Fintype S] {N : ℕ}
    (μ : FinProbSpace (Fin (N + 1) → S)) (rStop : FailureRule S N)
    {j : ℕ} (hj : j ≤ N) {ω : Fin (N + 1) → S}
    (hLt : j < prefixStop (orFailureRule rStop (ruleZeroProbPrefix μ)) ω) :
    0 < prefixFiberProb μ ⟨j, Nat.lt_succ_of_le hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩) ∧
    ∃ ω' : Fin (N + 1) → S,
      pathPrefix ω' ⟨j, Nat.lt_succ_of_le hj⟩ = pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩ ∧
      0 < μ.prob ω' := by
  have hNotFire := not_rule_of_lt_prefixStop (orFailureRule rStop (ruleZeroProbPrefix μ)) ω hLt
    ⟨j, Nat.lt_succ_of_le hj⟩ le_rfl
  have hNe0 : prefixFiberProb μ ⟨j, Nat.lt_succ_of_le hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩) ≠ 0 :=
    fun h0 => hNotFire (Or.inr h0)
  have hNN : 0 ≤ prefixFiberProb μ ⟨j, Nat.lt_succ_of_le hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩) := by
    unfold prefixFiberProb; exact Finset.sum_nonneg fun _ _ => μ.prob_nonneg _
  have hPos : 0 < prefixFiberProb μ ⟨j, Nat.lt_succ_of_le hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩) :=
    lt_of_le_of_ne hNN hNe0.symm
  refine ⟨hPos, ?_⟩
  by_contra hNone
  push Not at hNone
  have hZero : prefixFiberProb μ ⟨j, Nat.lt_succ_of_le hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj⟩) = 0 := by
    unfold prefixFiberProb prefixFiber
    exact Finset.sum_eq_zero fun ω' hω' =>
      le_antisymm (hNone ω' (Finset.mem_filter.mp hω').2) (μ.prob_nonneg ω')
  exact hPos.ne' hZero

/-- On `markovPathSpace K s₀ N`, positive prefix fiber at `j` plus positive one-step transition at `j`
    produces a positive-probability trajectory agreeing through `j + 1`! -/
lemma exists_prob_pos_next_of_prefix_and_trans_pos {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N j : ℕ} (hj : j < N)
    {ω : Fin (N + 1) → S}
    (hFibJ : 0 < prefixFiberProb (markovPathSpace K s₀ N) ⟨j, Nat.lt_succ_of_le hj.le⟩
      (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hTransPos : 0 < K.trans j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)) :
    ∃ ω' : Fin (N + 1) → S,
      pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ = pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩ ∧
      0 < (markovPathSpace K s₀ N).prob ω' := by
  let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
  let j1Fin : Fin (N + 1) := ⟨j + 1, Nat.succ_lt_succ hj⟩
  have hWtJ : 0 < pathWeight K s₀ j (pathPrefix ω jFin) := by
    rwa [← prefixFiberProb_markovPathSpace_eq K s₀ jFin (pathPrefix ω jFin)]
  have hWtJ1Eq : pathWeight K s₀ (j + 1) (pathPrefix ω j1Fin) =
      pathWeight K s₀ j (pathPrefix ω jFin) * K.trans j (ω jFin) (ω j1Fin) := by
    unfold pathWeight
    rw [Fin.prod_univ_castSucc]
    have h0 : pathPrefix ω j1Fin 0 = pathPrefix ω jFin 0 := rfl
    rw [h0]
    have hProd : (∏ i : Fin j, K.trans (i.castSucc : ℕ) (pathPrefix ω j1Fin i.castSucc.castSucc) (pathPrefix ω j1Fin i.castSucc.succ)) =
        ∏ i : Fin j, K.trans i.1 (pathPrefix ω jFin i.castSucc) (pathPrefix ω jFin i.succ) := by
      refine Finset.prod_congr rfl fun i _ => rfl
    have hLast1 : pathPrefix ω j1Fin (Fin.last j).castSucc = ω jFin := rfl
    have hLast2 : pathPrefix ω j1Fin (Fin.last j).succ = ω j1Fin := rfl
    rw [hProd, hLast1, hLast2, Fin.val_last, mul_assoc]
  have hFibJ1 : 0 < prefixFiberProb (markovPathSpace K s₀ N) j1Fin (pathPrefix ω j1Fin) := by
    rw [prefixFiberProb_markovPathSpace_eq, hWtJ1Eq]
    exact mul_pos hWtJ hTransPos
  by_contra hNone
  push Not at hNone
  have hZero : prefixFiberProb (markovPathSpace K s₀ N) j1Fin (pathPrefix ω j1Fin) = 0 := by
    unfold prefixFiberProb prefixFiber
    exact Finset.sum_eq_zero fun ω' hω' =>
      le_antisymm (hNone ω' (cf_mem_filter_mp_any _ hω').2) ((markovPathSpace K s₀ N).prob_nonneg ω')
  exact hFibJ1.ne' hZero

/-- `pathFiltration` agrees at `j` iff `pathPrefix` agrees at `j`. -/
lemma pathFiltration_hist_eq_of_pathPrefix_eq {S : Type*} {N j : ℕ} (hj : j ≤ N)
    {ω₁ ω₂ : Fin (N + 1) → S}
    (hEq : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_le hj⟩) :
    (pathFiltration S N).hist j ω₁ = (pathFiltration S N).hist j ω₂ := by
  unfold pathFiltration
  funext i
  have h := congrFun hEq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right (min_le_left j N) 1)⟩
  simpa [pathPrefix, hj] using h

/-- Exact transfer of `condExp` across two trajectories sharing the same prefix through `j`. -/
lemma condExp_eq_of_pathPrefix_eq {S : Type*} [Fintype S] {N j : ℕ} (hj : j ≤ N)
    (μ : FinProbSpace (Fin (N + 1) → S)) (f : (Fin (N + 1) → S) → ℝ)
    {ω₁ ω₂ : Fin (N + 1) → S}
    (hEq : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj⟩ = pathPrefix ω₂ ⟨j, Nat.lt_succ_of_le hj⟩) :
    μ.condExp (pathFiltration S N) j f ω₁ = μ.condExp (pathFiltration S N) j f ω₂ := by
  have hHist := pathFiltration_hist_eq_of_pathPrefix_eq hj hEq
  unfold FinProbSpace.condExp FinProbSpace.fiberProb
  simp only [hHist]

/-- Every positive-probability trajectory on `markovPathSpace` has positive one-step transition at every `j < N`. -/
lemma markovPathSpace_trans_pos_of_prob_pos {S : Type*} [Fintype S] [DecidableEq S]
    (K : MarkovKernel S) (s₀ : S) {N j : ℕ} (hj : j < N)
    {ω : Fin (N + 1) → S} (hPos : 0 < (markovPathSpace K s₀ N).prob ω) :
    0 < K.trans j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
  by_contra hLe
  have h0 : K.trans j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 :=
    le_antisymm (not_lt.mp hLe) (K.nonneg j _ _)
  have hProd0 : (∏ i : Fin N, K.trans i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
  have hP0 : (markovPathSpace K s₀ N).prob ω = 0 := by
    change pathWeight K s₀ N ω = 0; unfold pathWeight; rw [hProd0, mul_zero]
  exact hPos.ne' hP0

/-! ### 2. Complete Post-Activation & Master `E_con^+` / `E_con` Stopping Rules -/

/-- **POST-ACTIVATION `E_con^+` STOPPING RULE (`ruleConUpPostActual`)**:
    Fires at tick `k ≤ N` iff some auxiliary boundary index `u : EconPlusResIdx`
    (`M ∈ [p.Maux, p.Mstk - 1]`) with live placed slots has `k_act < k` and `0 ≤ Z_{u, true}(k)`. -/
noncomputable def ruleConUpPostActual {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  fun k pref =>
    ∃ u : EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk,
      (∀ i ∈ u.2.template.placedSlots,
        paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))) ∧
      conResKAct (N := N) q u.2 < k.1 ∧
      0 ≤ conResPostZProc q hn M_dir RB2 R_bdy hm D₀ u.2 true k pref

/-- **POST-ACTIVATION `E_con` STOPPING RULE (`ruleConResPostActual`)**:
    Fires at tick `k ≤ N` iff some boundary index `r : ConResIdx ... M` with `3 * p.Maux + 4 ≤ r.pathLen`,
    live placed slots, and sign `sgn ∈ {true, false}` has `k_act < k` and `0 ≤ Z_{r, sgn}(k)`. -/
noncomputable def ruleConResPostActual {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) (M : ℕ := certScheduleBaseActual.Mstk) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  fun k pref =>
    ∃ r : ConResIdx n p.R0 M_dir m_micro D₀ M,
      ∃ sgn : Bool,
        3 * p.Maux + 4 ≤ r.pathLen ∧
        (∀ i ∈ r.template.placedSlots,
          paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) ∧
        conResKAct (N := N) q r < k.1 ∧
        0 ≤ conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn k pref

/-- **COMPLETE ACTUAL `I_con` STOPPING RULE (`ruleConFullActual`)**:
    Combines `E_con^+` activation-window & post-activation rules with TWO-SIDED `E_con` rules at BOTH
    `M = p.Mstk` (all tiers) and `M = p.Mstk - 1` (`3 * p.Maux + 4 ≤ r.pathLen`, i.e., `tier0` & `tier1`)! -/
noncomputable def ruleConFullActual {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  or4FailureRule
    (ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (ruleConUpPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q)
    (orFailureRule
      (ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q certScheduleBaseActual.Mstk)
      (ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (certScheduleBaseActual.Mstk - 1)))
    (orFailureRule
      (ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q certScheduleBaseActual.Mstk)
      (ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q (certScheduleBaseActual.Mstk - 1)))

/-! ### 3. Deterministic Extractions from `¬ ruleConFullActual` (`ConTrackAt`, `ConTierBoundAt`, `hInit`) -/

/-- Exact extraction of post-activation `conResBarrierExact` upper/two-sided tracking along a
    positive-probability trajectory whenever `¬ ruleConUpPostActual` / `¬ ruleConResPostActual` holds! -/
lemma conResPost_barrier_of_not_post {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn3 : 3 ≤ n) (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (sgn : Bool)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkActLt : conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < k.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotRet : ¬ conResRetired r k.1 (ω k))
    (hNotZ : (∀ i ∈ r.template.placedSlots,
        paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) →
      ¬ (0 ≤ conResPostZProc q (by omega : 0 < n) M_dir RB2 R_bdy hm D₀ r sgn k (pathPrefix ω k))) :
    let hn : 0 < n := by omega
    let diff := conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1
    (if sgn then diff else -diff) ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
  intro hn diff
  have hBNN : 0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
    have hVS0 := (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k.1).le
    have hFV0 : 0 ≤ conResFV n k.1 := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
    have hB0 : ∀ c d, 0 ≤ band1Beta0Step M_dir n k.1 c d := fun _ _ => (Real.exp_pos _).le
    have hB1 : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (d : PaperBand1DirIdx certScheduleBaseActual.R0),
        0 ≤ concreteBeta1Cell M_dir n k.1 c d := fun _ _ => by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    have hVSEx0 : 0 ≤ conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k.1 := by
      unfold conResVScaleExact conResVScaleFull conBeta0Prod
      exact mul_nonneg (mul_nonneg (mul_nonneg hVS0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg (n := n) _ _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB1 _ _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB0 _ _)
    have hW0 : 0 ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
      unfold conResWCrit conResPostGVVScaleExact conBeta0Prod
      exact mul_nonneg conBeta0Inv_pos.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
        (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg (concreteRhoCell_nonneg (n := n) k.1 (band3RegionResCell (r.template.region i))) zero_le_one)))
        (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le
          (add_nonneg (hB1 (band3RegionResCell (r.template.region i)) d) zero_le_one))) hVS0)
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB0 _ _))
    unfold conResBarrierExact
    exact add_nonneg (mul_nonneg hFV0 hVSEx0) (mul_nonneg (by norm_num) hW0)
  by_cases hPlLive : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))
  · have hAllNotRet : ∀ m : Fin (k.1 + 1), ¬ conResRetired r m.1 (pathPrefix ω k m) := fun m hRetM => by
      have hRetK : conResRetired r k.1 (ω k) :=
        conResRetired_mono hn r ω hProb
          (j₁ := ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt_succ k.2))⟩)
          (j₂ := k)
          (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ m.2))
          (Nat.le_of_lt_succ m.2)
          hRetM
      exact hNotRet hRetK
    have hZEq := (conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn).2.1
      k (pathPrefix ω k) hkActLt.le hAllNotRet
    have hZLt : conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn k (pathPrefix ω k) < 0 :=
      not_le.mp (hNotZ hPlLive)
    rw [hZEq] at hZLt
    have hLast : pathPrefix ω k (Fin.last k.1) = ω k := by unfold pathPrefix; congr 1
    rw [hLast] at hZLt
    unfold conResPostRawG at hZLt
    dsimp only [diff] at hZLt ⊢
    linarith
  · push Not at hPlLive
    rcases hPlLive with ⟨i₀, hi0Mem, hNotL⟩
    rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ M r i₀ hi0Mem hNotL ω hProb k with ⟨hR0, hV0⟩
    have hDiff0 : diff = 0 := by dsimp [diff]; rw [hR0, hV0, sub_self]
    rw [hDiff0]; cases sgn <;> simp [hBNN]

set_option maxHeartbeats 1600000 in
/-- Exact extraction of `ConTrackAt` across ALL `M ∈ [p.Maux, p.Mstk]` (one-sided upper for `M < p.Mstk`,
    two-sided for `M = p.Mstk`) directly from `¬ ruleConFullActual` on any positive-probability trajectory! -/
theorem conTrackAt_of_not_conFullActual (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotFull : ¬ ruleConFullActual (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ hm q k (pathPrefix ω k)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    (∀ M', p.Maux ≤ M' → M' < p.Mstk →
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M' hm false k.1 (ω k)) ∧
    ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ p.Mstk hm true k.1 (ω k) ∧
    ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ p.Mstk hm false k.1 (ω k) ∧
    ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true k.1 (ω k) := by
  intro p hn
  let N := Nat.floor (certMass * (n : ℝ))
  have hNotUpWin : ¬ ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inl h)
  have hNotUpPost : ¬ ruleConUpPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inr (Or.inl h))
  have hNotResWinTop : ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inr (Or.inr (Or.inl (Or.inl h))))
  have hNotResWinSub : ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (p.Mstk - 1) k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inr (Or.inr (Or.inl (Or.inr h))))
  have hNotResPostTop : ¬ ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hNotResPostSub : ¬ ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q (p.Mstk - 1) k (pathPrefix ω k) :=
    fun h => hNotFull (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hPtK : pathPrefix ω k (Fin.last k.1) = ω k := by unfold pathPrefix; congr 1
  have hFV0 : 0 ≤ conResFV n k.1 := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
  have hVScEx0 : ∀ {M : ℕ} (r : ConResIdx n p.R0 M_dir m_micro D₀ M),
      0 ≤ conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k.1 := fun r =>
    le_trans (conResVRef_le_vScaleExact hn3 M_dir RB2 R_bdy hm D₀ r k.1).1
      (conResVRef_le_vScaleExact hn3 M_dir RB2 R_bdy hm D₀ r k.1).2
  have hAux : ∀ M', p.Maux ≤ M' → M' < p.Mstk →
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M' hm false k.1 (ω k) := fun M' hMLo hMHi r _ hNotRet => by
    change conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1
    have hCmp := conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hMHi.le (Nat.le_of_lt_succ k.2) r
    have hBNN : 0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
      unfold conResBarrierExact; linarith [mul_nonneg hFV0 (hVScEx0 r), hCmp.1]
    by_cases hGeoNE : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty
    · by_cases hLivePl : ∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
      · by_cases hkLe0 : k.1 ≤ conResK0 r
        · have hEq := conRes_eq_vRef_of_le_k0 hn M_dir RB2 R_bdy hm D₀ M' le_rfl r
            (fun i hi => conResGeo_nonempty_phase1_consistent hn hm r hGeoNE i (r.not_isPinnedSlot_of_mem_placedSlots hi))
            ω hProb k hkLe0
          rw [hEq, sub_self]; exact hBNN
        · push Not at hkLe0
          by_cases hkLeAct : k.1 ≤ conResKAct (N := N) q r
          · have hCard1 : 1 ≤ r.template.placedSlots.card + r.freeState1Count := by
              by_contra h0; push Not at h0
              have hPl0 : r.template.placedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
              have hk0Z : conResK0 r = 0 := by unfold conResK0; rw [hPl0]; simp
              have hkAct0 : conResKAct (N := N) q r = 0 := by unfold conResKAct; rw [if_pos ⟨hk0Z, by omega, by omega⟩]
              omega
            obtain ⟨d, hdLt, rfl⟩ : ∃ d < p.Mstk - p.Maux, M' = p.Maux + d := ⟨M' - p.Maux, by omega, by omega⟩
            let dM : Fin (p.Mstk - p.Maux) := ⟨d, hdLt⟩
            have hWin : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) -
                conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 ≤
                (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
              by_contra hGt; push Not at hGt
              exact hNotUpWin ⟨⟨(⟨dM, r⟩, k), ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, hkLeAct⟩, rfl,
                by unfold conUpWinRetired; dsimp only; rwa [hPtK],
                by unfold conUpWinVPref conUpWinVRef conUpWinTol conUpWinK1; dsimp only; rw [hPtK]; exact hGt⟩
            unfold conResBarrierExact; linarith [mul_nonneg hFV0 (hVScEx0 r), hCmp.1, hCmp.2.1, hWin]
          · obtain ⟨d, hdLt, rfl⟩ : ∃ d < p.Mstk - p.Maux, M' = p.Maux + d := ⟨M' - p.Maux, by omega, by omega⟩
            let dM : Fin (p.Mstk - p.Maux) := ⟨d, hdLt⟩
            have hNotZ : (∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
                ¬ (0 ≤ conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r true k (pathPrefix ω k)) := fun hL hGe =>
              hNotUpPost ⟨⟨dM, r⟩, hL, not_le.mp hkLeAct, hGe⟩
            simpa only [↓reduceIte] using
              conResPost_barrier_of_not_post hn3 hm q r true k (not_le.mp hkLeAct) ω hProb hNotRet hNotZ
      · push Not at hLivePl; rcases hLivePl with ⟨i₀, hi0Mem, hNotL⟩
        rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ M' r i₀ hi0Mem hNotL ω hProb k with ⟨hR0, hV0⟩
        rw [hR0, hV0, sub_self]; exact hBNN
    · rw [Finset.not_nonempty_iff_eq_empty] at hGeoNE
      have hR0 : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω k) = 0 := by
        unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0; rw [hGeoNE]; simp
      have hV0 : conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 = 0 := by unfold conResVRef; rw [hGeoNE]; simp
      rw [hR0, hV0, sub_self]; exact hBNN
  have hTwoSided : ∀ (M : ℕ), M ≤ p.Mstk →
      ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q M k (pathPrefix ω k) →
      ¬ ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q M k (pathPrefix ω k) →
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M hm true k.1 (ω k) := fun M hMHi hNW hNP r hLenImpl hNotRet => by
    have hrLen : 3 * p.Maux + 4 ≤ r.pathLen := hLenImpl rfl
    change |conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1
    have hCmp := conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hMHi (Nat.le_of_lt_succ k.2) r
    have hBNN : 0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
      unfold conResBarrierExact; linarith [mul_nonneg hFV0 (hVScEx0 r), hCmp.1]
    by_cases hGeoNE : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty
    · by_cases hLivePl : ∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
      · by_cases hkLe0 : k.1 ≤ conResK0 r
        · have hEq := conRes_eq_vRef_of_le_k0 hn M_dir RB2 R_bdy hm D₀ M le_rfl r
            (fun i hi => conResGeo_nonempty_phase1_consistent hn hm r hGeoNE i (r.not_isPinnedSlot_of_mem_placedSlots hi))
            ω hProb k hkLe0
          rw [hEq, sub_self, abs_zero]; exact hBNN
        · push Not at hkLe0
          by_cases hkLeAct : k.1 ≤ conResKAct (N := N) q r
          · have hCard1 : 1 ≤ r.template.placedSlots.card + r.freeState1Count := by
              by_contra h0; push Not at h0
              have hPl0 : r.template.placedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
              have hk0Z : conResK0 r = 0 := by unfold conResK0; rw [hPl0]; simp
              have hkAct0 : conResKAct (N := N) q r = 0 := by unfold conResKAct; rw [if_pos ⟨hk0Z, by omega, by omega⟩]
              omega
            have hWin : |conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω k) -
                conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
                (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1 := by
              by_contra hGt; push Not at hGt
              exact hNW ⟨⟨(r, k), hrLen, ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, hkLeAct⟩, rfl,
                by unfold conResWinRetired; dsimp only; rwa [hPtK],
                by unfold conResWinVPref conResWinVRef conResWinTol conResWinK1; dsimp only; rw [hPtK]; exact hGt⟩
            unfold conResBarrierExact; linarith [mul_nonneg hFV0 (hVScEx0 r), hCmp.1, hCmp.2.1, hWin]
          · have hUp := conResPost_barrier_of_not_post hn3 hm q r true k (not_le.mp hkLeAct) ω hProb hNotRet
              (fun hL hGe => hNP ⟨r, true, hrLen, hL, not_le.mp hkLeAct, hGe⟩)
            have hLo := conResPost_barrier_of_not_post hn3 hm q r false k (not_le.mp hkLeAct) ω hProb hNotRet
              (fun hL hGe => hNP ⟨r, false, hrLen, hL, not_le.mp hkLeAct, hGe⟩)
            simp only [↓reduceIte, Bool.false_eq_true] at hUp hLo
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      · push Not at hLivePl; rcases hLivePl with ⟨i₀, hi0Mem, hNotL⟩
        rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ M r i₀ hi0Mem hNotL ω hProb k with ⟨hR0, hV0⟩
        rw [hR0, hV0, sub_self, abs_zero]; exact hBNN
    · rw [Finset.not_nonempty_iff_eq_empty] at hGeoNE
      have hR0 : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω k) = 0 := by
        unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0; rw [hGeoNE]; simp
      have hV0 : conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1 = 0 := by unfold conResVRef; rw [hGeoNE]; simp
      rw [hR0, hV0, sub_self, abs_zero]; exact hBNN
  have hTop : ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ p.Mstk hm true k.1 (ω k) :=
    hTwoSided p.Mstk le_rfl hNotResWinTop hNotResPostTop
  have hSub : ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ (p.Mstk - 1) hm true k.1 (ω k) :=
    hTwoSided (p.Mstk - 1) (Nat.sub_le _ _) hNotResWinSub hNotResPostSub
  refine ⟨hAux, hTop, fun r _ hNotRet => (abs_le.mp (hTop r (fun _ => by cases r <;> (dsimp only [ConResIdx.pathLen, p]; unfold ScheduleBase.Mstk; omega)) hNotRet)).2, hSub⟩

/-- Exact post-activation initialization `Z(k_act, ω) ≤ -W_crit(k_act)` from `¬ ruleConUpWinActual`
    / `¬ ruleConResWinActual` on any positive-probability trajectory `ω`! -/
theorem conResPostZProc_init_le_neg_wCrit (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro) (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (sgn : Bool)
    (hSgnM : sgn = false → (M = certScheduleBaseActual.Mstk ∨ M = certScheduleBaseActual.Mstk - 1) ∧
      3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotWin :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let kActFin : Fin (N + 1) := ⟨conResKAct (N := N) q r, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩
      ¬ ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q kActFin (pathPrefix ω kActFin) ∧
      ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q certScheduleBaseActual.Mstk kActFin (pathPrefix ω kActFin) ∧
      ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (certScheduleBaseActual.Mstk - 1) kActFin (pathPrefix ω kActFin)) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let k_act := conResKAct (N := N) q r
    let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
    liftPrefixProc Z () k_act ω ≤ -conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k_act := by
  intro hn N k_act Z
  let kActFin : Fin (N + 1) := ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩
  have hPt : pathPrefix ω kActFin (Fin.last kActFin.1) = ω kActFin := by unfold pathPrefix; congr 1
  rw [(conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn).1 ω]
  split_ifs with hRet
  · exact le_rfl
  · unfold conResPostRawG conResBarrierExact
    have hCmp := conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hMHi (conResKAct_le_N q r) r
    have hFV0 : 0 ≤ conResFV n k_act := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
    have hVSEx0 : 0 ≤ conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r k_act :=
      le_trans (conResVRef_le_vScaleExact hn3 M_dir RB2 R_bdy hm D₀ r k_act).1
        (conResVRef_le_vScaleExact hn3 M_dir RB2 R_bdy hm D₀ r k_act).2
    set diff := conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω kActFin) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ r k_act
    have hDiffLe : (if sgn then diff else -diff) ≤ (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k_act := by
      have hGV0 : 0 ≤ conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k_act := by
        unfold conResGVVScaleFull
        have hB1 : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (d : PaperBand1DirIdx certScheduleBaseActual.R0),
            0 ≤ concreteBeta1Cell M_dir n k_act c d := fun _ _ => by
          unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos _ _ _).le
          (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
          (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg (concreteRhoCell_nonneg (n := n) k_act (band3RegionResCell (r.template.region i))) zero_le_one)))
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le
            (add_nonneg (hB1 (band3RegionResCell (r.template.region i)) d) zero_le_one)))
          (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k_act).le
      by_cases hGeoNE : (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty
      · by_cases hLivePl : ∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))
        · by_cases hkLe0 : k_act ≤ conResK0 r
          · have hEq := conRes_eq_vRef_of_le_k0 hn M_dir RB2 R_bdy hm D₀ M le_rfl r
              (fun i hi => conResGeo_nonempty_phase1_consistent hn hm r hGeoNE i (r.not_isPinnedSlot_of_mem_placedSlots hi))
              ω hProb kActFin hkLe0
            have hD0 : diff = 0 := by dsimp [diff]; rw [hEq, sub_self]
            rw [hD0]; cases sgn <;> simp <;> linarith
          · push Not at hkLe0
            have hCard1 : 1 ≤ r.template.placedSlots.card + r.freeState1Count := by
              by_contra h0; push Not at h0
              have hPl0 : r.template.placedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
              have hk0Z : conResK0 r = 0 := by unfold conResK0; rw [hPl0]; simp
              have hkAct0 : k_act = 0 := by unfold k_act conResKAct; rw [if_pos ⟨hk0Z, by omega, by omega⟩]
              omega
            by_cases hTop : M = certScheduleBaseActual.Mstk
            · have hAbs : |diff| ≤ (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k_act := by
                by_contra hGt; push Not at hGt
                apply hNotWin.2.1
                clear Z
                subst hTop
                exact ⟨⟨(r, kActFin), by cases r <;> (dsimp only [ConResIdx.pathLen]; unfold ScheduleBase.Mstk; omega), ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, le_rfl⟩, rfl,
                  by unfold conResWinRetired; dsimp only; rwa [hPt],
                  by unfold conResWinVPref conResWinVRef conResWinTol conResWinK1; dsimp only; rw [hPt]; exact hGt⟩
              rcases abs_le.mp hAbs with ⟨h1, h2⟩
              cases sgn <;> simp <;> linarith
            · cases sgn with
              | false =>
                rcases hSgnM rfl with ⟨hTop' | hSub', hrLen⟩
                · exact (hTop hTop').elim
                · have hAbs : |diff| ≤ (1 / 2 : ℝ) * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k_act := by
                    by_contra hGt; push Not at hGt
                    apply hNotWin.2.2
                    clear Z
                    subst hSub'
                    exact ⟨⟨(r, kActFin), hrLen, ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, le_rfl⟩, rfl,
                      by unfold conResWinRetired; dsimp only; rwa [hPt],
                      by unfold conResWinVPref conResWinVRef conResWinTol conResWinK1; dsimp only; rw [hPt]; exact hGt⟩
                  rcases abs_le.mp hAbs with ⟨h1, _⟩; simp; linarith
              | true =>
                simp only [↓reduceIte]
                have hMLt : M < certScheduleBaseActual.Mstk := lt_of_le_of_ne hMHi hTop
                by_contra hGt; push Not at hGt
                apply hNotWin.1
                clear Z
                obtain ⟨d, hdLt, rfl⟩ : ∃ d < certScheduleBaseActual.Mstk - certScheduleBaseActual.Maux,
                    M = certScheduleBaseActual.Maux + d := ⟨M - certScheduleBaseActual.Maux, by omega, by omega⟩
                let dM : Fin (certScheduleBaseActual.Mstk - certScheduleBaseActual.Maux) := ⟨d, hdLt⟩
                exact ⟨⟨(⟨dM, r⟩, kActFin), ⟨hGeoNE, hCard1, hLivePl⟩, hkLe0, le_rfl⟩, rfl,
                  by unfold conUpWinRetired; dsimp only; rwa [hPt],
                  by unfold conUpWinVPref conUpWinVRef conUpWinTol conUpWinK1; dsimp only; rw [hPt]; exact hGt⟩
        · push Not at hLivePl; rcases hLivePl with ⟨i₀, hi0Mem, hNotL⟩
          rcases conRes_eq_zero_of_nonlive_placed hn M_dir RB2 R_bdy hm D₀ M r i₀ hi0Mem hNotL ω hProb kActFin with ⟨hR0, hV0⟩
          have hD0 : diff = 0 := by dsimp [diff]; rw [hR0, hV0, sub_self]
          rw [hD0]; cases sgn <;> simp <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hGeoNE
        have hR0 : conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω kActFin) = 0 := by
          unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0; rw [hGeoNE]; simp
        have hV0 : conResVRef hn M_dir RB2 R_bdy hm D₀ r k_act = 0 := by unfold conResVRef; rw [hGeoNE]; simp
        have hD0 : diff = 0 := by dsimp [diff]; rw [hR0, hV0, sub_self]
        rw [hD0]; cases sgn <;> simp <;> linarith
    dsimp only [diff] at hDiffLe ⊢
    linarith [mul_nonneg hFV0 hVSEx0, hCmp.1, hCmp.2.1]

/-- Extracting the off-line Band-1 cone-blocking cap (`hCone`) from `¬ ruleExtConeJump`! -/
lemma card_band1Line_geomBlocked_le_of_not_coneJump {n R0 RB2 : ℕ}
    (hR0RB2 : R0 ≤ RB2)
    {k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)}
    {pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)}
    (hNotCone : ¬ ruleExtConeJump R0 k pref)
    {u v : Fin n × Fin n} (hvO : v ∈ (pref (Fin.last k.1)).openSet)
    (huv : u ≠ v)
    (hHighSlope : RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))))
    (d : PaperBand1DirIdx R0) :
    let st := pref (Fin.last k.1)
    let l := band1LineOfPtDir d u
    (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤
      1 + (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
  intro st l
  set S_L := (st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v
  by_cases hExZ : ∃ z ∈ S_L, z ≠ u
  · rcases hExZ with ⟨z, hzMem, hzu⟩
    have hzL : z ∈ latticeLinePts l.dir l.toLatticeIntercept := (Finset.mem_inter.mp (Finset.mem_inter.mp hzMem).1).2
    have huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept := mem_latticeLinePts_band1LineOfPtDir d u
    have hDirPrim : IsPrimitiveVec l.dir := isPrimitiveVec_of_mem_paperBand1DirFinset d.2
    have hDirNe : l.dir ≠ (0, 0) := by
      intro h0
      have hG := hDirPrim
      rw [h0] at hG; simp [IsPrimitiveVec] at hG
    have hDetUZ : det2 l.dir ((z.1.1 : ℤ) - (u.1.1 : ℤ), (z.2.1 : ℤ) - (u.2.1 : ℤ)) = 0 := by
      have hzI := (Finset.mem_filter.mp hzL).2
      have huI := (Finset.mem_filter.mp huL).2
      unfold det2; dsimp only; linarith
    have hSub : latticeLinePts l.dir l.toLatticeIntercept ⊆ primLinePts u z := by
      intro w hw
      have hwI := (Finset.mem_filter.mp hw).2
      have huI := (Finset.mem_filter.mp huL).2
      have hDetUW : det2 l.dir ((w.1.1 : ℤ) - (u.1.1 : ℤ), (w.2.1 : ℤ) - (u.2.1 : ℤ)) = 0 := by
        unfold det2; dsimp only; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, (collinear_iff_det2_eq_zero _ _ _).mpr ?_⟩
      unfold Process.toZ det2 at hDetUZ hDetUW ⊢; dsimp only at hDetUZ hDetUW ⊢
      by_cases hdx : l.dir.1 ≠ 0
      · have hProd : l.dir.1 * (((z.1.1 : ℤ) - (u.1.1 : ℤ)) * ((w.2.1 : ℤ) - (u.2.1 : ℤ)) -
            ((z.2.1 : ℤ) - (u.2.1 : ℤ)) * ((w.1.1 : ℤ) - (u.1.1 : ℤ))) = 0 := by
          have h1 : l.dir.1 * ((z.2.1 : ℤ) - (u.2.1 : ℤ)) = l.dir.2 * ((z.1.1 : ℤ) - (u.1.1 : ℤ)) := by linarith
          have h2 : l.dir.1 * ((w.2.1 : ℤ) - (u.2.1 : ℤ)) = l.dir.2 * ((w.1.1 : ℤ) - (u.1.1 : ℤ)) := by linarith
          calc _ = ((z.1.1 : ℤ) - (u.1.1 : ℤ)) * (l.dir.1 * ((w.2.1 : ℤ) - (u.2.1 : ℤ))) -
                   (l.dir.1 * ((z.2.1 : ℤ) - (u.2.1 : ℤ))) * ((w.1.1 : ℤ) - (u.1.1 : ℤ)) := by ring
            _ = _ := by rw [h1, h2]; ring
        exact (mul_eq_zero.mp hProd).resolve_left hdx
      · push Not at hdx
        have hdy : l.dir.2 ≠ 0 := fun h2 => hDirNe (Prod.ext hdx h2)
        have hProd : l.dir.2 * (((z.1.1 : ℤ) - (u.1.1 : ℤ)) * ((w.2.1 : ℤ) - (u.2.1 : ℤ)) -
            ((z.2.1 : ℤ) - (u.2.1 : ℤ)) * ((w.1.1 : ℤ) - (u.1.1 : ℤ))) = 0 := by
          have h1 : l.dir.2 * ((z.1.1 : ℤ) - (u.1.1 : ℤ)) = 0 := by rw [hdx] at hDetUZ; linarith
          have h2 : l.dir.2 * ((w.1.1 : ℤ) - (u.1.1 : ℤ)) = 0 := by rw [hdx] at hDetUW; linarith
          calc _ = (l.dir.2 * ((z.1.1 : ℤ) - (u.1.1 : ℤ))) * ((w.2.1 : ℤ) - (u.2.1 : ℤ)) -
                   ((z.2.1 : ℤ) - (u.2.1 : ℤ)) * (l.dir.2 * ((w.1.1 : ℤ) - (u.1.1 : ℤ))) := by ring
            _ = 0 := by rw [h1, h2]; ring
        exact (mul_eq_zero.mp hProd).resolve_left hdy
    have hNC : ¬ Collinear (Process.toZ u) (Process.toZ v) (Process.toZ z) := by
      intro hCol
      have hDetCol := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      have hvNe : ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) ≠ (0, 0) := by
        intro h0; apply huv
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega))
      have hzNe : ((z.1.1 : ℤ) - (u.1.1 : ℤ), (z.2.1 : ℤ) - (u.2.1 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hzu
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp only at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only at this; omega))
      have hEq1 : rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) =
          rInfVec (primVec ((z.1.1 : ℤ) - (u.1.1 : ℤ), (z.2.1 : ℤ) - (u.2.1 : ℤ))) :=
        primVec_rInf_eq_of_det2_zero hvNe hzNe hDetCol
      have hEq2 : rInfVec (primVec l.dir) =
          rInfVec (primVec ((z.1.1 : ℤ) - (u.1.1 : ℤ), (z.2.1 : ℤ) - (u.2.1 : ℤ))) :=
        primVec_rInf_eq_of_det2_zero hDirNe hzNe hDetUZ
      have hPrimL : rInfVec (primVec l.dir) = rInfVec l.dir := by
        have hEqD : primVec l.dir = l.dir := by
          unfold primVec gcdVec; rw [hDirPrim]; ext <;> simp
        rw [hEqD]
      have hDirLe : rInfVec l.dir ≤ R0 := by
        have hMem := d.2
        unfold paperBand1DirFinset at hMem
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hMem).1 with ⟨h1, h2⟩
        rcases Finset.mem_Icc.mp h1 with ⟨ha, hb⟩
        rcases Finset.mem_Icc.mp h2 with ⟨hc, hd⟩
        dsimp only [l]; rw [band1LineOfPtDir_dir]
        change max (Int.natAbs d.1.1) (Int.natAbs d.1.2) ≤ R0
        exact max_le (by omega) (by omega)
      omega
    have hConeLe : ((lineOffGeomDel st.placed st.openSet u v z).card : ℝ) ≤
        (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0) := by
      by_contra hGt; push Not at hGt
      exact hNotCone ⟨u, v, z, hzu, hvO, hNC, hGt⟩
    have hSLSub : S_L ⊆ lineOffGeomDel st.placed st.openSet u v z :=
      Finset.inter_subset_inter (Finset.inter_subset_inter Finset.Subset.rfl hSub) Finset.Subset.rfl
    have hCardLe : (S_L.card : ℝ) ≤ ((lineOffGeomDel st.placed st.openSet u v z).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hSLSub)
    linarith
  · push Not at hExZ
    have hSub : S_L ⊆ {u} := fun z hz => Finset.mem_singleton.mpr (hExZ z hz)
    have hCardLe1 : (S_L.card : ℝ) ≤ 1 := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) (by simp)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((14 / 1000 : ℝ) * certEps0)]

/-- Deterministic post-activation coverage wrapper (`hCovPost` at `C_g := conCg q`) extracted directly
    from `¬ ruleConFullActual` along any positive-fiber prefix `pref`! -/
theorem conPostTrack_for_win_of_not_conFullActual (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hPos : 0 < prefixFiberProb
      (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
        (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) (Nat.floor (certMass * (n : ℝ)))) k pref)
    (hNotFull : ¬ ruleConFullActual (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ hm q k pref) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    (∀ u : EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk,
      conResKAct (N := N) q u.2 < k.1 → ¬ conResRetired u.2 k.1 (pref (Fin.last k.1)) →
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (pref (Fin.last k.1)) ≤
        conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
        conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ u.2 k.1 +
        conCg q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ u.2 k.1) ∧
    (∀ r : ConResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
      conResKAct (N := N) q r < k.1 → ¬ conResRetired r k.1 (pref (Fin.last k.1)) →
      |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
        conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
        conCg q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1) ∧
    (∀ r : ConResIdx n p.R0 M_dir m_micro D₀ (p.Mstk - 1),
      3 * p.Maux + 4 ≤ r.pathLen →
      conResKAct (N := N) q r < k.1 → ¬ conResRetired r k.1 (pref (Fin.last k.1)) →
      |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (pref (Fin.last k.1)) -
        conResVRef hn M_dir RB2 R_bdy hm D₀ r k.1| ≤
        conResFV n k.1 * conResVScaleFull hn M_dir RB2 R_bdy hm D₀ r k.1 +
        conCg q * conResGVVScaleFull q hn M_dir RB2 R_bdy hm D₀ r k.1) := by
  intro p hn N
  set spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  set μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
  have hExW : ∃ ω, pathPrefix ω k = pref ∧ 0 < μ.prob ω := by
    by_contra hNone; push Not at hNone
    have hZ : prefixFiberProb μ k pref = 0 := by
      unfold prefixFiberProb prefixFiber
      exact Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
    exact hPos.ne' hZ
  rcases hExW with ⟨ω, hPrefEq, hProb⟩
  have hStEq : ω k = pref (Fin.last k.1) := by rw [← hPrefEq]; rfl
  have hTr := conTrackAt_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm k ω hProb (hPrefEq.symm ▸ hNotFull)
  refine ⟨fun u _ hNotRet => ?_, fun r _ hNotRet => ?_, fun r hrLen _ hNotRet => ?_⟩
  · have hM1 : p.Maux ≤ p.Maux + u.1.1 := Nat.le_add_right _ _
    have hM2 : p.Maux + u.1.1 < p.Mstk := by have := u.1.2; omega
    have hB := hTr.1 (p.Maux + u.1.1) hM1 hM2 u.2 (fun h => by cases h) (hStEq.symm ▸ hNotRet)
    change conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ u.2 (ω k) -
      conResVRef hn M_dir RB2 R_bdy hm D₀ u.2 k.1 ≤
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ u.2 k.1 at hB
    have hCmp := (conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hM2.le (Nat.le_of_lt_succ k.2) u.2).2.2
    rw [← hStEq]; linarith [hB, hCmp]
  · have hB := hTr.2.1 r (fun _ => by cases r <;> (dsimp only [ConResIdx.pathLen, p]; unfold ScheduleBase.Mstk; omega)) (hStEq.symm ▸ hNotRet)
    have hCmp := (conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm le_rfl (Nat.le_of_lt_succ k.2) r).2.2
    rw [← hStEq]; exact le_trans hB hCmp
  · have hB := hTr.2.2.2 r (fun _ => hrLen) (hStEq.symm ▸ hNotRet)
    have hCmp := (conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm (Nat.sub_le _ _) (Nat.le_of_lt_succ k.2) r).2.2
    rw [← hStEq]; exact le_trans hB hCmp

private lemma cf_le_add12_eq {M a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ}
    (hM : M = a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6)
    (h7 : 0 ≤ a7) (h8 : 0 ≤ a8) (h9 : 0 ≤ a9) (h10 : 0 ≤ a10) (h11 : 0 ≤ a11) (h12 : 0 ≤ a12) :
    0 ≤ M ∧ a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M ∧ a6 ≤ M ∧
    a7 ≤ M ∧ a8 ≤ M ∧ a9 ≤ M ∧ a10 ≤ M ∧ a11 ≤ M ∧ a12 ≤ M := by
  subst hM
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma cf_remW_combine
    {x1 x2a x2b x2c x2d x2e x3 x4 y1 y2a y2b y2c y2d y2e y3 y4 n L U R : ℝ}
    (h1 : x1 * n ≤ y1 * U)
    (h2a : x2a * (n * L) ≤ y2a * U) (h2b : x2b * (n * L) ≤ y2b * U)
    (h2c : x2c * (n * L) ≤ y2c * U) (h2d : x2d * (n * L) ≤ y2d * U)
    (h2e : x2e * (n * L) ≤ y2e * U)
    (h3 : x3 * n ≤ y3 * U) (h4 : x4 * n ≤ y4 * U)
    (hTot : (y1 + y2a + y2b + y2c + y2d + y2e + y3 + y4) * U ≤ R) :
    (x1 + (x2a + x2b + x2c + x2d + x2e) * L + x3 + x4) * n ≤ R := by
  have hE1 : (x1 + (x2a + x2b + x2c + x2d + x2e) * L + x3 + x4) * n =
      x1 * n + x2a * (n * L) + x2b * (n * L) + x2c * (n * L) + x2d * (n * L) + x2e * (n * L) + x3 * n + x4 * n := by ring
  have hE2 : (y1 + y2a + y2b + y2c + y2d + y2e + y3 + y4) * U =
      y1 * U + y2a * U + y2b * U + y2c * U + y2d * U + y2e * U + y3 * U + y4 * U := by ring
  linarith

private lemma cf_freed_exp_combine {CQ CJ ln log1 log2 log4 rb2 lm L2 rpow : ℝ}
    (hCQ : 0 ≤ CQ) (hCJ : 0 ≤ CJ) (hLog2NN : 0 ≤ log2) (hR : 0 ≤ rpow)
    (hPow12 : log1 ≤ log2) (hLog4 : ln ^ 2 * log2 = log4)
    (hP1 : (ln / rb2) * L2 ≤ 2 * log1 * rpow)
    (hP2 : (ln ^ 2 / rb2) * lm ≤ 2 * log2 * rpow)
    (hSm : 64 * (2 * CQ + CJ) * log4 * rpow ≤ 1) :
    8 * ln ^ 2 * (2 * CQ * (ln / rb2) * L2 + CJ * (ln ^ 2 / rb2) * lm / 3) ≤ 1 := by
  have hP1' : (ln / rb2) * L2 ≤ 2 * log2 * rpow :=
    le_trans hP1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow12 (by norm_num)) hR)
  have hA : 2 * CQ * ((ln / rb2) * L2) ≤ 4 * CQ * log2 * rpow := by
    have h1 := mul_le_mul_of_nonneg_left hP1' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCQ)
    have hR1 : 2 * CQ * (2 * log2 * rpow) = 4 * CQ * log2 * rpow := by ring
    linarith
  have hB : CJ * ((ln ^ 2 / rb2) * lm) / 3 ≤ 2 * CJ * log2 * rpow := by
    have h1 := mul_le_mul_of_nonneg_left hP2 hCJ
    have h2 : 0 ≤ CJ * log2 * rpow := mul_nonneg (mul_nonneg hCJ hLog2NN) hR
    have hR1 : CJ * (2 * log2 * rpow) = 2 * (CJ * log2 * rpow) := by ring
    have hR2 : 2 * CJ * log2 * rpow = 2 * (CJ * log2 * rpow) := by ring
    linarith
  have hSum : 2 * CQ * (ln / rb2) * L2 + CJ * (ln ^ 2 / rb2) * lm / 3 ≤ 2 * (2 * CQ + CJ) * log2 * rpow := by
    have hAs1 : 2 * CQ * (ln / rb2) * L2 = 2 * CQ * ((ln / rb2) * L2) := by ring
    have hAs2 : CJ * (ln ^ 2 / rb2) * lm / 3 = CJ * ((ln ^ 2 / rb2) * lm) / 3 := by ring
    have hRS : 2 * (2 * CQ + CJ) * log2 * rpow = 4 * CQ * log2 * rpow + 2 * CJ * log2 * rpow := by ring
    linarith
  have hMul8 := mul_le_mul_of_nonneg_left hSum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg ln))
  have hEq : 8 * ln ^ 2 * (2 * (2 * CQ + CJ) * log2 * rpow) = 16 * (2 * CQ + CJ) * log4 * rpow := by
    rw [← hLog4]; ring
  have hNonneg : 0 ≤ (2 * CQ + CJ) * log4 * rpow := by
    have h4 : 0 ≤ log4 := by rw [← hLog4]; exact mul_nonneg (sq_nonneg ln) hLog2NN
    exact mul_nonneg (mul_nonneg (by linarith) h4) hR
  have hR16 : 16 * (2 * CQ + CJ) * log4 * rpow = 16 * ((2 * CQ + CJ) * log4 * rpow) := by ring
  have hR64 : 64 * (2 * CQ + CJ) * log4 * rpow = 64 * ((2 * CQ + CJ) * log4 * rpow) := by ring
  linarith

private theorem cf_cal_smallRemW
    {D K_op Dm_max Mstk A_stk Mfac K_d n RB2 : ℕ}
    {eta1 eps0 Cdir uMax psiEff c_beta C_stk c_cell C_area C_step C_con C_w C_selfGB C_G K2 M_abs : ℝ}
    {Q_min p_col_max R1_max H_sl_max P_thin_max c_Q L_mult pairCap δ_B3_max errPick eClk L_n : ℝ}
    {K_sl K_cQ K_pcol K_pair : ℝ}
    (hEtaPos : 0 < eta1) (hEtaLt : eta1 < 1 / 7) (hEtaTiny : eta1 ≤ (1 / 100 : ℝ) * eps0) (hEpsPos : 0 < eps0)
    (hCdirPos : 0 < Cdir) (hUMaxPos : 0 < uMax) (hPsiPos : 0 < psiEff)
    (hcBetaPos : 0 < c_beta) (hCstk : 0 ≤ C_stk) (hcCellPos : 0 < c_cell)
    (hCarea : 0 < C_area) (hCstep : 0 ≤ C_step) (hCconPos : 0 < C_con) (hCwPos : 0 < C_w)
    (hCselfGB0 : 0 ≤ C_selfGB) (hCG0 : 0 ≤ C_G) (hK2Pos : 0 < K2)
    (hKslPos : 0 < K_sl) (hKcQ0 : 0 ≤ K_cQ) (hKpcol0 : 0 ≤ K_pcol) (hKpair0 : 0 ≤ K_pair)
    (hKd1 : A_stk + 1 ≤ K_d) (hKd2 : 3 * Mfac + 25 ≤ K_d)
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hnPos : (0 : ℝ) < (n : ℝ))
    (hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ)) (hLogPos : 0 < Real.log (n : ℝ))
    (hRB2Pos : (0 : ℝ) < (RB2 : ℝ)) (hEClkPos : 0 < eClk) (hLnPos : 0 < L_n)
    (hLMult0 : 0 ≤ L_mult) (hPthin0 : 0 ≤ P_thin_max) (hR10 : 0 ≤ R1_max)
    (hSmall : ∀ (C : ℝ) (k : ℕ) (δ : ℝ), 0 ≤ C → C ≤ M_abs → k ≤ K_d → eta1 / 40 ≤ δ →
      C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ 1)
    (hLPowLe : L_n ^ (3 * Mfac) ≤ (Real.log (n : ℝ)) ^ (3 * Mfac))
    (hcQLe : c_Q ≤ K_cQ * (Real.log (n : ℝ)) ^ (25 : ℕ))
    (hEHi : eClk ≤ (n : ℝ) ^ (-(eta1 / 8)))
    (hELo : (n : ℝ) ^ (-(eta1 / 4)) ≤ eClk)
    (hDeltaB3Eq : (2 * (K_op : ℝ) * δ_B3_max) * (n : ℝ) =
      (2 * (K_op : ℝ) * C_stk) * ((Real.log (n : ℝ)) ^ (A_stk + 1) * eClk))
    (hErrPickEq : errPick = 2 * (C_area / (n : ℝ)) + (6 / c_beta) * c_Q * eClk ^ ((6 : ℝ) / 5))
    (hHslLe : H_sl_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)))
    (hPthinLe : P_thin_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)))
    (hR1Le : R1_max ≤ Cdir * (Real.log (n : ℝ) / (n : ℝ)))
    (hLMultLe : L_mult ≤ (Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4))
    (hPairLe : pairCap ≤ K_pair * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)))
    (hPcolLe : p_col_max ≤ K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)))
    (hInvQMin : 1 / Q_min ≤ (2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)))
    (hInvRB2 : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-eta1))
    (hErrPickLe : errPick ≤ 1 / 10)
    (hLeM_Krem :
      (2 * (K_op : ℝ) * C_stk +
       (2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) +
       ((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) *
         ((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir) +
       (Mstk : ℝ) * (2 * (uMax / c_beta)) *
         ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) +
       2 * C_step + 2 * (K_pcol + 2 / c_cell) * C_G + C_step +
       2 * (Mstk : ℝ) * uMax * (2 * C_area + (6 / c_beta) * K_cQ)) / K2 ≤ M_abs) :
    2 * (K_op : ℝ) * δ_B3_max +
    ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
     ((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * eps0)) *
       ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * psiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
     (Mstk : ℝ) * ((1 + errPick) * (uMax / ((n : ℝ) * c_beta))) *
       ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
     2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
     2 * (p_col_max + 1 / Q_min) * C_G) * L_mult +
    C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
    2 * (Mstk : ℝ) * (uMax / (n : ℝ)) * errPick * (L_n ^ (3 * Mfac) / eClk) ≤
    K2 / (n : ℝ) := by
  rw [le_div_iff₀ hnPos]
  have hnLMult0 : 0 ≤ (n : ℝ) * L_mult := mul_nonneg hnPos.le hLMult0
  have hTwoDKCcon0 : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_con := mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le
  have hTwoKstk0 : 0 ≤ 2 * (K_op : ℝ) * C_stk := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk
  have hLogDivN0 : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hLogPos.le hnPos.le
  have hSixDivB0 : 0 ≤ 6 / c_beta := div_nonneg (by norm_num) hcBetaPos.le
  have hErrFac0 : 0 ≤ 2 * C_area + (6 / c_beta) * K_cQ := add_nonneg (mul_nonneg (by norm_num) hCarea.le) (mul_nonneg hSixDivB0 hKcQ0)
  have hPowDec : ∀ (k : ℕ) (δ : ℝ), k ≤ K_d → eta1 / 40 ≤ δ →
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-(eta1 / 40)) := fun k δ hk hδ =>
    mul_le_mul (pow_le_pow_right₀ hLogGe1 hk) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hδ]))
      (Real.rpow_nonneg hnPos.le _) (pow_nonneg hLogPos.le _)
  let U : ℝ := (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-(eta1 / 40))
  have hT1 : (2 * (K_op : ℝ) * δ_B3_max) * (n : ℝ) ≤ (2 * (K_op : ℝ) * C_stk) * U := by
    rw [hDeltaB3Eq]
    exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hEHi (pow_nonneg hLogPos.le _))
      (hPowDec (A_stk + 1) (eta1 / 8) hKd1 (by linarith only [hEtaPos]))) hTwoKstk0
  have hnL : (n : ℝ) * L_mult ≤ (Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (1 + eta1 / 4) := by
    calc (n : ℝ) * L_mult ≤ (n : ℝ) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4)) :=
          mul_le_mul_of_nonneg_left hLMultLe hnPos.le
      _ = (Real.log (n : ℝ)) ^ (3 * Mfac) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (eta1 / 4)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hnPos]
  have hProdNeg : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) * ((n : ℝ) * L_mult) ≤ U := by
    calc _ ≤ ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (1 + eta1 / 4)) :=
          mul_le_mul_of_nonneg_left hnL (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hnPos.le _))
      _ = (Real.log (n : ℝ)) ^ (3 * Mfac + 2) * (n : ℝ) ^ (-(3 * eta1 / 4)) := by
          rw [show ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (1 + eta1 / 4)) =
            ((Real.log (n : ℝ)) ^ (3 * Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-(1 + eta1)) * (n : ℝ) ^ (1 + eta1 / 4)) by ring,
            ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
      _ ≤ U := hPowDec (3 * Mfac + 2) (3 * eta1 / 4) (by omega) (by linarith only [hEtaPos])
  have hLogN2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) := by
    rw [div_eq_mul_inv, show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) by
      rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt])) (sq_nonneg _)
  have hT2a : ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap)) * ((n : ℝ) * L_mult) ≤
      ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair)) * U := by
    have hHP : H_sl_max * P_thin_max ≤ K_sl ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) := by
      have h1 := mul_le_mul hHslLe hPthinLe hPthin0 (mul_nonneg hKslPos.le hLogDivN0)
      have h2 : K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (K_sl * (Real.log (n : ℝ) / (n : ℝ))) =
          K_sl ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hLogN2 (sq_nonneg _))
    have hIn : (K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap ≤
        ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) := by
      have h1 := mul_le_mul_of_nonneg_left hHP (Nat.cast_nonneg K_op)
      have h2 := mul_le_mul_of_nonneg_left hPairLe (show (0 : ℝ) ≤ 2 * ((max 1 Dm_max : ℝ) ^ 3) from mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) 3))
      rw [show ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) =
          (K_op : ℝ) * (K_sl ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)))) +
          2 * ((max 1 Dm_max : ℝ) ^ 3) * (K_pair * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) by ring]
      exact add_le_add h1 h2
    calc _ ≤ ((2 : ℝ) ^ (D * K_op) * C_con * (((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) *
            ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))))) * ((n : ℝ) * L_mult) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIn hTwoDKCcon0) hnLMult0
      _ = ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair)) *
            ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) * ((n : ℝ) * L_mult)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hProdNeg (mul_nonneg hTwoDKCcon0 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) hKpair0)))
  have hT2b : (((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * eps0)) *
        ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * psiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max)) *
        ((n : ℝ) * L_mult) ≤
      (((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) *
        ((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir)) * U := by
    have hRateIn : (K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * psiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max ≤
        ((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hR1Le (Nat.cast_nonneg D)
      nlinarith only [h1, hHslLe, hPthinLe, Nat.cast_nonneg (α := ℝ) K_op]
    have hPowB : (n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_mult) ≤ U := by
      have h1 : (n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_mult) =
          Real.log (n : ℝ) * (n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * L_mult := by field_simp [hnPos.ne'] <;> ring
      rw [h1]
      calc _ ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4)) :=
            mul_le_mul_of_nonneg_left hLMultLe (mul_nonneg hLogPos.le (Real.rpow_nonneg hnPos.le _))
        _ = (Real.log (n : ℝ)) ^ (3 * Mfac + 1) * (n : ℝ) ^ (-((37 / 100 : ℝ) * eps0 - eta1 / 4)) := by
            rw [show Real.log (n : ℝ) * (n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4)) =
              ((Real.log (n : ℝ)) ^ (3 * Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * (n : ℝ) ^ (eta1 / 4)) by ring,
              ← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ U := hPowDec (3 * Mfac + 1) ((37 / 100 : ℝ) * eps0 - eta1 / 4) (by omega) (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    calc _ ≤ (((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * eps0)) *
            (((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir) * (Real.log (n : ℝ) / (n : ℝ)))) *
            ((n : ℝ) * L_mult) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRateIn (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))) (Real.rpow_nonneg hnPos.le _))) hnLMult0
      _ = (((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) *
            ((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir)) *
            ((n : ℝ) ^ (-(37 / 100 : ℝ) * eps0) * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) * L_mult)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) (mul_nonneg (by norm_num) hKslPos.le))) (mul_nonneg (Nat.cast_nonneg _) hPsiPos.le)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCdirPos.le)))
  have hT2c : ((Mstk : ℝ) * ((1 + errPick) * (uMax / ((n : ℝ) * c_beta))) *
        ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)))) *
        ((n : ℝ) * L_mult) ≤
      ((Mstk : ℝ) * (2 * (uMax / c_beta)) *
        ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2)) * U := by
    have hEP2 : 1 + errPick ≤ 2 := by linarith only [hErrPickLe]
    have hRateLeN : Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-eta1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt])) hLogPos.le
    have hInvRB2Log : 1 / (RB2 : ℝ) ≤ 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) := by
      calc 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-eta1) := hInvRB2
        _ ≤ 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) := by nlinarith only [hLogGe1, Real.rpow_pos_of_pos hnPos (-eta1)]
    have hIn : (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) ≤
        ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) *
          (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) := by
      have hA : (D : ℝ) * R1_max + P_thin_max ≤ ((D : ℝ) * Cdir + K_sl) * (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) := by
        have h1 := mul_le_mul_of_nonneg_left hR1Le (Nat.cast_nonneg D)
        have h2 : (D : ℝ) * R1_max + P_thin_max ≤ ((D : ℝ) * Cdir + K_sl) * (Real.log (n : ℝ) / (n : ℝ)) := by
          rw [show ((D : ℝ) * Cdir + K_sl) * (Real.log (n : ℝ) / (n : ℝ)) =
              (D : ℝ) * (Cdir * (Real.log (n : ℝ) / (n : ℝ))) + K_sl * (Real.log (n : ℝ) / (n : ℝ)) by ring]
          exact add_le_add h1 hPthinLe
        exact le_trans h2 (mul_le_mul_of_nonneg_left hRateLeN (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) hKslPos.le))
      have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg K_op)) hTwoDKCcon0
      have hC := mul_le_mul_of_nonneg_left hInvRB2Log (mul_nonneg (Nat.cast_nonneg K_op) hCselfGB0)
      rw [show ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) *
          (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) =
          (K_op : ℝ) * (((D : ℝ) * Cdir + K_sl) * (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1))) * ((2 : ℝ) ^ (D * K_op) * C_con) +
          (K_op : ℝ) * C_selfGB * (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1))) by ring]
      exact add_le_add hB hC
    have hPowC : (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) * L_mult ≤ U := by
      calc _ ≤ (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4)) :=
            mul_le_mul_of_nonneg_left hLMultLe (mul_nonneg hLogPos.le (Real.rpow_nonneg hnPos.le _))
        _ = (Real.log (n : ℝ)) ^ (3 * Mfac + 1) * (n : ℝ) ^ (-(3 * eta1 / 4)) := by
            rw [show (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) * ((Real.log (n : ℝ)) ^ (3 * Mfac) * (n : ℝ) ^ (eta1 / 4)) =
              ((Real.log (n : ℝ)) ^ (3 * Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-eta1) * (n : ℝ) ^ (eta1 / 4)) by ring,
              ← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ U := hPowDec (3 * Mfac + 1) (3 * eta1 / 4) (by omega) (by linarith only [hEtaPos])
    have hCancelN : (uMax / ((n : ℝ) * c_beta)) * ((n : ℝ) * L_mult) = (uMax / c_beta) * L_mult := by
      field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
    have hRearr : ∀ (a b c : ℝ),
        (a * (b * (uMax / ((n : ℝ) * c_beta))) * c) * ((n : ℝ) * L_mult) =
        (a * (b * (uMax / c_beta))) * (c * L_mult) := fun a b c => by
      calc (a * (b * (uMax / ((n : ℝ) * c_beta))) * c) * ((n : ℝ) * L_mult)
          = (a * b * c) * ((uMax / ((n : ℝ) * c_beta)) * ((n : ℝ) * L_mult)) := by ring
        _ = (a * b * c) * ((uMax / c_beta) * L_mult) := by rw [hCancelN]
        _ = (a * (b * (uMax / c_beta))) * (c * L_mult) := by ring
    calc _ = ((Mstk : ℝ) * ((1 + errPick) * (uMax / c_beta))) *
            (((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * L_mult) :=
          hRearr _ _ _
      _ ≤ ((Mstk : ℝ) * (2 * (uMax / c_beta))) *
            ((((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) *
              (Real.log (n : ℝ) * (n : ℝ) ^ (-eta1))) * L_mult) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEP2 (div_nonneg hUMaxPos.le hcBetaPos.le)) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right hIn hLMult0)
            (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hR10) hPthin0)) hTwoDKCcon0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCselfGB0) (div_nonneg zero_le_one hRB2Pos.le))) hLMult0)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hUMaxPos.le hcBetaPos.le)))
      _ = ((Mstk : ℝ) * (2 * (uMax / c_beta)) *
            ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2)) *
            ((Real.log (n : ℝ) * (n : ℝ) ^ (-eta1)) * L_mult) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowC (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hUMaxPos.le hcBetaPos.le))) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) hKslPos.le)) hTwoDKCcon0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCselfGB0) (by norm_num))))
  have hT2d : (2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * ((n : ℝ) * L_mult) ≤ (2 * C_step) * U := by
    calc _ ≤ (2 * C_step * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)))) * ((n : ℝ) * L_mult) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogN2 (mul_nonneg (by norm_num) hCstep)) hnLMult0
      _ = (2 * C_step) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) * ((n : ℝ) * L_mult)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hProdNeg (mul_nonneg (by norm_num) hCstep)
  have hT2e : (2 * (p_col_max + 1 / Q_min) * C_G) * ((n : ℝ) * L_mult) ≤ (2 * (K_pcol + 2 / c_cell) * C_G) * U := by
    have hInvQ2 : 1 / Q_min ≤ (2 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) := by
      calc 1 / Q_min ≤ (2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * eps0)) := hInvQMin
        _ ≤ (2 / c_cell) * (n : ℝ) ^ (-(1 + eta1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])) (div_nonneg (by norm_num) hcCellPos.le)
        _ ≤ (2 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) := by
            have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
            calc (2 / c_cell) * (n : ℝ) ^ (-(1 + eta1))
                = ((2 / c_cell) * (n : ℝ) ^ (-(1 + eta1))) * 1 := by ring
              _ ≤ ((2 / c_cell) * (n : ℝ) ^ (-(1 + eta1))) * (Real.log (n : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hSq1 (mul_nonneg (div_nonneg (by norm_num) hcCellPos.le) (Real.rpow_nonneg hnPos.le _))
              _ = _ := by ring
    have hPcolQ : p_col_max + 1 / Q_min ≤ (K_pcol + 2 / c_cell) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) := by
      rw [show (K_pcol + 2 / c_cell) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1))) =
          K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) +
          (2 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) by ring]
      exact add_le_add hPcolLe hInvQ2
    calc _ ≤ (2 * ((K_pcol + 2 / c_cell) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)))) * C_G) * ((n : ℝ) * L_mult) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPcolQ (by norm_num)) hCG0) hnLMult0
      _ = (2 * (K_pcol + 2 / c_cell) * C_G) * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + eta1)) * ((n : ℝ) * L_mult)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hProdNeg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hKpcol0 (div_nonneg (by norm_num) hcCellPos.le))) hCG0)
  have hT3 : (C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * (n : ℝ) ≤ C_step * U := by
    have hEq : ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) = (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp [hnPos.ne'] <;> ring
    rw [mul_assoc, hEq]
    exact mul_le_mul_of_nonneg_left (hPowDec 2 1 (by omega) (by linarith only [hEtaLt])) hCstep
  have hT4 : (2 * (Mstk : ℝ) * (uMax / (n : ℝ)) * errPick * (L_n ^ (3 * Mfac) / eClk)) * (n : ℝ) ≤
      (2 * (Mstk : ℝ) * uMax * (2 * C_area + (6 / c_beta) * K_cQ)) * U := by
    have hCancel : (2 * (Mstk : ℝ) * (uMax / (n : ℝ)) * errPick * (L_n ^ (3 * Mfac) / eClk)) * (n : ℝ) =
        (2 * (Mstk : ℝ) * uMax) * (errPick / eClk * L_n ^ (3 * Mfac)) := by
      field_simp [hnPos.ne', hEClkPos.ne'] <;> ring
    rw [hCancel]
    have hRatio : errPick / eClk ≤ (2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) := by
      rw [hErrPickEq, add_div]
      have hA : 2 * (C_area / (n : ℝ)) / eClk ≤ (2 * C_area) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) := by
        calc 2 * (C_area / (n : ℝ)) / eClk
            ≤ 2 * (C_area / (n : ℝ)) / (n : ℝ) ^ (-(eta1 / 4)) :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (div_nonneg hCarea.le hnPos.le)) (Real.rpow_pos_of_pos hnPos _) hELo
          _ = 2 * C_area * (n : ℝ) ^ (-(1 - eta1 / 4)) := by
              rw [show 2 * (C_area / (n : ℝ)) / (n : ℝ) ^ (-(eta1 / 4)) = 2 * C_area * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (eta1 / 4)) by
                rw [Real.rpow_neg hnPos.le, Real.rpow_neg_one]; field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'] <;> ring]
              rw [← Real.rpow_add hnPos]; congr 2; ring
          _ ≤ 2 * C_area * ((Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40))) :=
              mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaLt]))
                (le_mul_of_one_le_left (Real.rpow_nonneg hnPos.le _) (one_le_pow₀ (n := 25) hLogGe1))) (mul_nonneg (by norm_num) hCarea.le)
          _ = _ := by ring
      have hB : (6 / c_beta) * c_Q * eClk ^ ((6 : ℝ) / 5) / eClk ≤
          ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) := by
        have hDivE : eClk ^ ((6 : ℝ) / 5) / eClk = eClk ^ ((1 : ℝ) / 5) := by
          rw [div_eq_iff hEClkPos.ne', ← Real.rpow_add_one hEClkPos.ne']; norm_num
        have hE15 : eClk ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ (-(eta1 / 40)) := by
          calc eClk ^ ((1 : ℝ) / 5)
              ≤ ((n : ℝ) ^ (-(eta1 / 8))) ^ ((1 : ℝ) / 5) :=
                Real.rpow_le_rpow hEClkPos.le hEHi (by norm_num)
            _ = (n : ℝ) ^ (-(eta1 / 40)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
        rw [mul_div_assoc, hDivE]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hcQLe hSixDivB0) hE15
          (Real.rpow_nonneg hEClkPos.le _) (mul_nonneg hSixDivB0 (mul_nonneg hKcQ0 (pow_nonneg hLogPos.le _)))
        rwa [← mul_assoc] at h1
      rw [show (2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) =
          (2 * C_area) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) +
          ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40)) by ring]
      exact add_le_add hA hB
    have hM4 : errPick / eClk * L_n ^ (3 * Mfac) ≤ (2 * C_area + (6 / c_beta) * K_cQ) * U := by
      calc _ ≤ ((2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(eta1 / 40))) * (Real.log (n : ℝ)) ^ (3 * Mfac) :=
            mul_le_mul hRatio hLPowLe (pow_nonneg hLnPos.le _) (mul_nonneg (mul_nonneg hErrFac0 (pow_nonneg hLogPos.le _)) (Real.rpow_nonneg hnPos.le _))
        _ = (2 * C_area + (6 / c_beta) * K_cQ) * ((Real.log (n : ℝ)) ^ (3 * Mfac + 25) * (n : ℝ) ^ (-(eta1 / 40))) := by
            rw [pow_add]; ring
        _ ≤ (2 * C_area + (6 / c_beta) * K_cQ) * U :=
            mul_le_mul_of_nonneg_left (hPowDec (3 * Mfac + 25) (eta1 / 40) hKd2 le_rfl) hErrFac0
    have h1 := mul_le_mul_of_nonneg_left hM4 (show (0 : ℝ) ≤ 2 * (Mstk : ℝ) * uMax from mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg Mstk)) hUMaxPos.le)
    rw [mul_assoc (2 * (Mstk : ℝ) * uMax)]; exact h1
  let K_remW : ℝ :=
    2 * (K_op : ℝ) * C_stk +
    (2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) +
    ((K_op : ℝ) ^ 2) * (500000 * C_w ^ Mstk) *
      ((K_op : ℝ) * ((D : ℝ) * Cdir + 2 * K_sl) + (K_op : ℝ) * psiEff + (K_op : ℝ) * (D : ℝ) * Cdir) +
    (Mstk : ℝ) * (2 * (uMax / c_beta)) *
      ((K_op : ℝ) * ((D : ℝ) * Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) +
    2 * C_step + 2 * (K_pcol + 2 / c_cell) * C_G + C_step +
    2 * (Mstk : ℝ) * uMax * (2 * C_area + (6 / c_beta) * K_cQ)
  have hKremW0 : 0 ≤ K_remW :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      hTwoKstk0
      (mul_nonneg hTwoDKCcon0 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) hKpair0))))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) (mul_nonneg (by norm_num) hKslPos.le))) (mul_nonneg (Nat.cast_nonneg _) hPsiPos.le)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCdirPos.le))))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hUMaxPos.le hcBetaPos.le))) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) hKslPos.le)) hTwoDKCcon0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCselfGB0) (by norm_num)))))
      (mul_nonneg (by norm_num) hCstep))
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hKpcol0 (div_nonneg (by norm_num) hcCellPos.le))) hCG0))
      hCstep)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hUMaxPos.le) hErrFac0)
  have hKremU : K_remW * U ≤ K2 := by
    have hSm := hSmall (K_remW / K2) K_d (eta1 / 40) (div_nonneg hKremW0 hK2Pos.le) hLeM_Krem le_rfl le_rfl
    have hEq : K_remW * U = K2 * ((K_remW / K2) * (Real.log (n : ℝ)) ^ K_d * (n : ℝ) ^ (-(eta1 / 40))) := by
      dsimp [U]; field_simp [hK2Pos.ne'] <;> ring
    rw [hEq]; nlinarith only [hSm, hK2Pos]
  exact cf_remW_combine hT1 hT2a hT2b hT2c hT2d hT2e hT3 hT4 hKremU

set_option maxHeartbeats 1600000 in
private theorem exists_N_conPost_calibrations_core
    (q : certScheduleBaseActual.DEMParams)
    {C_stk c_cell C_area C_step : ℝ}
    (hCstk : 0 ≤ C_stk) (hcCellPos : 0 < c_cell) (hCarea : 0 < C_area) (hCstep : 0 ≤ C_step)
    (A_stk : ℕ)
    {C_con C_w C_selfGB C_G C_J C_Q : ℝ}
    (hCconPos : 0 < C_con) (hCwPos : 0 < C_w)
    (hCselfGB0 : 0 ≤ C_selfGB) (hCG0 : 0 ≤ C_G) (hCJ0 : 0 ≤ C_J) (hCQ0 : 0 ≤ C_Q) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_op : ℕ := 2 * p.Mstk + 1
    let Dm_max : ℕ := K_op * D + K_op
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    ∃ N_cal : ℕ, 100 ≤ N_cal ∧ ∀ n ≥ N_cal,
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let Q_min : ℝ := (1 / 2 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / Q_min
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := p.Cdir / (n : ℝ)
      let H_sl_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
      let P_thin_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
      let ε_area : ℝ := C_area / (n : ℝ)
      let c_Q : ℝ := egloCQ p q n
      let L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) ∧
      (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 ∧
      conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      P_thin_max ≤ 1 / (RB2 : ℝ) ∧
      Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ) ∧
      P_thin_max ≤ 1 ∧
      C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 ∧
      (∀ j ≤ N,
        let δ_B3_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
        let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
        3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta ∧
        errPick ≤ 1 / 10 ∧
        2 * (K_op : ℝ) * δ_B3_max ≤ 0.60 * ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * conResFV n j ∧
        2 * (K_op : ℝ) * δ_B3_max +
        ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
         ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
         (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
         2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
         2 * (p_col_max + 1 / Q_min) * C_G) * L_mult +
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) ≤
        conK2Post q / (n : ℝ)) ∧
      -- Freedman margin (`B ≤ (1/2) W`) and exponent `≥ (ln n)^2`:
      C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult ≤ 1 / 2 ∧
      8 * (Real.log (n : ℝ)) ^ 2 *
        (2 * C_Q * (Real.log (n : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 +
         C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult / 3) ≤ 1 := by
  intro p D K_op Dm_max c_beta
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaLt : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
  have hEpsPos : 0 < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : 0 < certEpsDir := by unfold certEpsDir; norm_num
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) D
  have hEtaTiny : p.eta1 ≤ (1 / 100 : ℝ) * certEps0 := by
    have h1 := p.C3_mul_Vmax_sq_mul_eta1_le
    have hC3 : (400 : ℝ) ≤ p.C3 := p.C3_ge_400
    have hV : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
    have hC3V : (1 : ℝ) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith only [hC3, hV]
    have hEpsEq : p.eps0 = certEps0 := rfl
    rw [hEpsEq] at h1
    nlinarith only [h1, mul_le_mul_of_nonneg_right hC3V hEtaPos.le]
  have hK2Pos : 0 < conK2Post q := conK2Post_pos q
  have hK1Pos : 0 < conK1Post q := conK1Post_pos q
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hUMaxPos : 0 < p.uMax := by linarith only [p.huMax_ge1]
  have hCdirPos : 0 < p.Cdir := p.Cdir_pos
  have hPsiPos : 0 < conPsiEff := by linarith only [conPsiEff_ge_two]
  have hStepLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
  let δ_min : ℝ := p.eta1 / 40
  have hδPos : 0 < δ_min := div_pos hEtaPos (by norm_num)
  let K_cQ : ℝ := (Nat.ceil (4 * q.Cstate / p.c0) : ℝ)
  have hKcQ0 : 0 ≤ K_cQ := Nat.cast_nonneg _
  have hDeriv0 : (0 : ℝ) ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
  let K_sl : ℝ := 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1
  have hKslPos : 0 < K_sl := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) hUMaxPos.le) hEtaPos.le) hDeriv0) zero_lt_one
  let K_d : ℕ := max (A_stk + 5) (3 * q.Mfac + 35)
  -- Master constant `M_master` bounding EVERY single constant prefactor of `n^{-δ_min} (ln n)^{K_d}`:
  let K_pcol : ℝ := (64 / (3 * c_cell)) * 6 + (64 / 3) * (6 / c_cell)
  let K_pair : ℝ := K_pcol + 8 / c_cell + 4 * (p.Cdir + 2 * K_sl) ^ 2
  let K_remW : ℝ :=
    2 * (K_op : ℝ) * C_stk +
    (2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * K_sl ^ 2 + 2 * ((max 1 Dm_max : ℝ) ^ 3) * K_pair) +
    ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) *
      ((K_op : ℝ) * ((D : ℝ) * p.Cdir + 2 * K_sl) + (K_op : ℝ) * conPsiEff + (K_op : ℝ) * (D : ℝ) * p.Cdir) +
    (p.Mstk : ℝ) * (2 * (p.uMax / c_beta)) *
      ((K_op : ℝ) * ((D : ℝ) * p.Cdir + K_sl) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * 2) +
    2 * C_step + 2 * (K_pcol + 2 / c_cell) * C_G + C_step +
    2 * (p.Mstk : ℝ) * p.uMax * (2 * C_area + (6 / c_beta) * K_cQ)
  have hKpcol0 : 0 ≤ K_pcol := add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCellPos.le)) (by norm_num)) (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hcCellPos.le))
  have hKpair0 : 0 ≤ K_pair := add_nonneg (add_nonneg hKpcol0 (div_nonneg (by norm_num) hcCellPos.le)) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hKremW0 : 0 ≤ K_remW :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk)
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) hKpair0))))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) (mul_nonneg (by norm_num) hKslPos.le))) (mul_nonneg (Nat.cast_nonneg _) hPsiPos.le)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCdirPos.le))))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hUMaxPos.le hcBetaPos.le))) (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdirPos.le) hKslPos.le)) (mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCselfGB0) (by norm_num)))))
      (mul_nonneg (by norm_num) hCstep))
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hKpcol0 (div_nonneg (by norm_num) hcCellPos.le))) hCG0))
      hCstep)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hUMaxPos.le) (add_nonneg (mul_nonneg (by norm_num) hCarea.le) (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) hKcQ0)))
  let M_all : ℝ :=
    4 + 4 * (conPsiEff + certAlphaDiscStepLip + 1) + conK1Post q * (p.uMax + 1) + (p.c0 + conK2Post q) +
    K_sl + C_stk + (2 * (K_op : ℝ) * C_stk) / (0.60 * ((1 / 100 : ℝ) * p.c0)) +
    (6 * K_cQ) / c_beta + 20 * (2 * C_area + (6 / c_beta) * K_cQ) +
    K_remW / conK2Post q +
    4 * C_J + 64 * (2 * C_Q + C_J)
  have ht1 : (0 : ℝ) ≤ 4 := by norm_num
  have ht2 : 0 ≤ 4 * (conPsiEff + certAlphaDiscStepLip + 1) := mul_nonneg (by norm_num) (add_nonneg (add_nonneg hPsiPos.le hStepLip0) zero_le_one)
  have ht3 : 0 ≤ conK1Post q * (p.uMax + 1) := mul_nonneg hK1Pos.le (add_nonneg hUMaxPos.le zero_le_one)
  have ht4 : 0 ≤ p.c0 + conK2Post q := add_nonneg hc0Pos.le hK2Pos.le
  have ht5 : 0 ≤ K_sl := hKslPos.le
  have ht6 : 0 ≤ C_stk := hCstk
  have ht7 : 0 ≤ (2 * (K_op : ℝ) * C_stk) / (0.60 * ((1 / 100 : ℝ) * p.c0)) := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hc0Pos.le))
  have ht8 : 0 ≤ (6 * K_cQ) / c_beta := div_nonneg (mul_nonneg (by norm_num) hKcQ0) hcBetaPos.le
  have ht9 : 0 ≤ 20 * (2 * C_area + (6 / c_beta) * K_cQ) := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hCarea.le) (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) hKcQ0))
  have ht10 : 0 ≤ K_remW / conK2Post q := div_nonneg hKremW0 hK2Pos.le
  have ht11 : 0 ≤ 4 * C_J := mul_nonneg (by norm_num) hCJ0
  have ht12 : 0 ≤ 64 * (2 * C_Q + C_J) := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hCQ0) hCJ0)
  obtain ⟨M_abs, hM_eq⟩ : ∃ M_abs : ℝ, M_abs = M_all := ⟨M_all, rfl⟩
  rcases cf_le_add12_eq hM_eq ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 with
    ⟨hMall0, hLeM_4, hLeM_DQ, hLeM_K1, hLeM_K2, hLeM_Ksl, hLeM_Cstk, hLeM_RemF, hLeM_Tol, hLeM_ErrP, hLeM_Krem, hLeM_CJ, hLeM_CQ⟩
  clear ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 hM_eq M_all
  obtain ⟨N_m, _, hNm⟩ := exists_N_const_mul_log_pow_le_rpow (C := M_abs + 1) (δ := δ_min) hδPos K_d
  let N_cal : ℕ := max 100 N_m
  refine ⟨N_cal, le_max_left _ _, fun n hnGe => ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hnGe
  have hnM : N_m ≤ n := le_trans (le_max_right _ _) hnGe
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hMast : (M_abs + 1) * (Real.log (n : ℝ)) ^ K_d ≤ (n : ℝ) ^ δ_min := hNm n hnM
  have hSmall : ∀ (C : ℝ) (k : ℕ) (δ : ℝ), 0 ≤ C → C ≤ M_abs → k ≤ K_d → δ_min ≤ δ →
      C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ 1 := fun C k δ hC0 hCLe hkLe hδLe => by
    rw [Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul]
    calc C * (Real.log (n : ℝ)) ^ k
        ≤ (M_abs + 1) * (Real.log (n : ℝ)) ^ K_d :=
          mul_le_mul (le_trans hCLe (le_add_of_nonneg_right zero_le_one)) (pow_le_pow_right₀ hLogGe1 hkLe)
            (pow_nonneg hLogPos.le _) (add_nonneg hMall0 zero_le_one)
      _ ≤ (n : ℝ) ^ δ_min := hMast
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hn1 hδLe
  have hLGe1 : 1 ≤ egloL n := egloL_ge_one (by omega)
  have hLLeLog : egloL n ≤ Real.log (n : ℝ) := by
    unfold egloL
    calc Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hLogGe1])
      _ = Real.log (n : ℝ) := Real.sqrt_sq hLogPos.le
  have hLPowLe : ∀ m : ℕ, (egloL n) ^ m ≤ (Real.log (n : ℝ)) ^ m := fun m =>
    pow_le_pow_left₀ (egloL_pos (by omega)).le hLLeLog m
  have hcQLe : egloCQ p q n ≤ K_cQ * (Real.log (n : ℝ)) ^ (25 : ℕ) := by
    unfold egloCQ egloCS egloCR
    have hEq : (egloL n) ^ 10 * (K_cQ * (egloL n) ^ 40) = K_cQ * ((egloL n) ^ 2) ^ 25 := by ring
    rw [hEq, egloL_sq_eq_log (by omega)]
  intro N RB2 Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max ε_area c_Q L_mult pairCap
  have hLMult0 : 0 ≤ L_mult := mul_nonneg (pow_nonneg (egloL_pos (by omega)).le _) (Real.rpow_nonneg hnPos.le _)
  have hnLMult0 : 0 ≤ (n : ℝ) * L_mult := mul_nonneg hnPos.le hLMult0
  have hTwoDKCcon0 : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_con := mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le
  have hTwoKstk0 : 0 ≤ 2 * (K_op : ℝ) * C_stk := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk
  have hLogDivN0 : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hLogPos.le hnPos.le
  have hSixDivB0 : 0 ≤ 6 / c_beta := div_nonneg (by norm_num) hcBetaPos.le
  have hErrFac0 : 0 ≤ 2 * C_area + (6 / c_beta) * K_cQ := add_nonneg (mul_nonneg (by norm_num) hCarea.le) (mul_nonneg hSixDivB0 hKcQ0)
  have hPthin0 : 0 ≤ P_thin_max := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) hUMaxPos.le) hEtaPos.le) hDeriv0) hLogDivN0
  have hRB2Half : (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) := by
    have h4 : (4 : ℝ) * (Real.log (n : ℝ)) ^ 0 * (n : ℝ) ^ (-p.eta1) ≤ 1 :=
      hSmall 4 0 p.eta1 (by norm_num) hLeM_4 (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    rw [pow_zero, mul_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h4
    have hFl : (n : ℝ) ^ p.eta1 - 1 ≤ (RB2 : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith only [h4, hFl]
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hnPos _)) hRB2Half
  have hInvRB2 : 1 / (RB2 : ℝ) ≤ 2 * (n : ℝ) ^ (-p.eta1) := by
    rw [Real.rpow_neg hnPos.le, div_le_iff₀ hRB2Pos]
    have h1 := mul_le_mul_of_nonneg_left hRB2Half (inv_nonneg.mpr (Real.rpow_pos_of_pos hnPos p.eta1).le)
    rw [show ((n : ℝ) ^ p.eta1)⁻¹ * ((1 / 2 : ℝ) * (n : ℝ) ^ p.eta1) = 1 / 2 by field_simp [(Real.rpow_pos_of_pos hnPos _).ne']] at h1
    linarith only [h1]
  have hN1Div : Real.log (n : ℝ) / (n : ℝ) = (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-1 : ℝ) := by
    rw [pow_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hLogDeltaQ : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 := by
    have h1 := hSmall (4 * (conPsiEff + certAlphaDiscStepLip + 1)) 1 1 (mul_nonneg (by norm_num) (add_nonneg (add_nonneg hPsiPos.le hStepLip0) zero_le_one))
      hLeM_DQ
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    rw [pow_one, Real.rpow_neg_one] at h1
    rw [show (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) =
      (4 * (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) * (n : ℝ)⁻¹) / 4 by ring]
    linarith only [h1]
  have hK1Sm : conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have h1 := hSmall (conK1Post q * (p.uMax + 1)) 1 1 (mul_nonneg hK1Pos.le (add_nonneg hUMaxPos.le zero_le_one))
      hLeM_K1
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    rwa [hN1Div, ← mul_assoc]
  have hK2Sm : (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have h1 := hSmall (p.c0 + conK2Post q) 1 1 (add_nonneg hc0Pos.le hK2Pos.le)
      hLeM_K2
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    rwa [hN1Div, ← mul_assoc]
  have hThinLeRB2 : P_thin_max ≤ 1 / (RB2 : ℝ) := by
    have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
    have h1 := hSmall K_sl 1 (1 - p.eta1) hKslPos.le
      hLeM_Ksl
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    rw [pow_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h1
    have hPthinLeK : P_thin_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp [P_thin_max, K_sl]; nlinarith only [div_nonneg hLogPos.le hnPos.le]
    refine le_trans hPthinLeK ?_
    rw [le_div_iff₀ hRB2Pos]
    calc K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (RB2 : ℝ)
        ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ p.eta1 := mul_le_mul_of_nonneg_left hRB2Le (mul_nonneg hKslPos.le hLogDivN0)
      _ = (K_sl * Real.log (n : ℝ)) * ((n : ℝ) ^ p.eta1 / (n : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (1 - p.eta1) * ((n : ℝ) ^ p.eta1 / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.rpow_nonneg hnPos.le _) hnPos.le)
      _ = (n : ℝ) ^ ((1 - p.eta1) + p.eta1) / (n : ℝ) := by rw [← mul_div_assoc, ← Real.rpow_add hnPos]
      _ = 1 := by rw [sub_add_cancel, Real.rpow_one, div_self hnPos.ne']
  have hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ) := by
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ P_thin_max := by
      dsimp [P_thin_max]
      have hGe1 : (1 : ℝ) ≤ 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax := by
        unfold certAlphaDiscDerivMax; linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hC0Pos.le) hUMaxPos.le) hEtaPos.le]
      nlinarith only [hGe1, div_nonneg hLogPos.le hnPos.le]
    exact le_trans h1 hThinLeRB2
  have hThinLe1 : P_thin_max ≤ 1 := le_trans hThinLeRB2 (div_le_one_of_le₀ (by
    have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Real.one_le_rpow hn1 hEtaPos.le
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := by
      have h4 := hSmall 4 0 p.eta1 (by norm_num) hLeM_4 (Nat.zero_le _) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
      rw [pow_zero, mul_one, Real.rpow_neg hnPos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hnPos _), one_mul] at h4
      linarith only [h4]
    linarith only [h2, hRB2Half]) hRB2Pos.le)
  have hCstk1Le : C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 :=
    hSmall C_stk A_stk (p.eta1 / 8) hCstk
      hLeM_Cstk
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
  -- Helper bounds on `L_mult`, `p_col_max`, `1 / Q_min`, `pairCap`:
  have hLMultLe : L_mult ≤ (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) :=
    mul_le_mul_of_nonneg_right (hLPowLe (3 * q.Mfac)) (Real.rpow_nonneg hnPos.le _)
  have hInvQMin : 1 / Q_min ≤ (2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
    refine le_of_eq ?_
    dsimp [Q_min]; rw [Real.rpow_neg hnPos.le]
    field_simp [hcCellPos.ne', (Real.rpow_pos_of_pos hnPos _).ne'] <;> ring
  have hMomLe : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := extMomentOrder_le_sq_log_add_two (by omega : 3 ≤ n)
    have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    linarith only [h1, hSq1]
  have hPcolLe : p_col_max ≤ K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
    have h1 : 2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2) ≤ 6 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hA : 2 / ((n : ℝ) * (RB2 : ℝ)) ≤ 4 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [show 2 / ((n : ℝ) * (RB2 : ℝ)) = (2 / (n : ℝ)) * (1 / (RB2 : ℝ)) by ring]
        calc _ ≤ (2 / (n : ℝ)) * (2 * (n : ℝ) ^ (-p.eta1)) := mul_le_mul_of_nonneg_left hInvRB2 (div_nonneg (by norm_num) hnPos.le)
          _ = 4 * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-p.eta1)) := by rw [Real.rpow_neg_one]; ring
          _ = 4 * (n : ℝ) ^ (-(1 + p.eta1)) := by rw [← Real.rpow_add hnPos]; congr 2; ring
      have hB : 1 / ((n : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [show 1 / ((n : ℝ) ^ 2) = (n : ℝ) ^ (-2 : ℝ) by rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]]
        have hExp : (-2 : ℝ) ≤ -(1 + p.eta1) := by linarith only [hEtaLt]
        linarith only [Real.rpow_le_rpow_of_exponent_le hn1 hExp, Real.rpow_pos_of_pos hnPos (-(1 + p.eta1))]
      linarith only [hA, hB]
    have h2 : (extMomentOrder n : ℝ) / Q_min ≤ (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      rw [div_eq_mul_one_div]
      calc (extMomentOrder n : ℝ) * (1 / Q_min)
          ≤ (3 * (Real.log (n : ℝ)) ^ 2) * ((2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
            mul_le_mul hMomLe hInvQMin (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hcCellPos.le) (Real.rpow_nonneg hnPos.le _))) (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by ring
        _ ≤ (6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])) (mul_nonneg (div_nonneg (by norm_num) hcCellPos.le) (sq_nonneg _))
    have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
    have hP1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 64 / (3 * c_cell) from div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCellPos.le))
    have hP1' : (64 / (3 * c_cell)) * (6 * (n : ℝ) ^ (-(1 + p.eta1))) ≤
        (64 / (3 * c_cell)) * 6 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      calc (64 / (3 * c_cell)) * (6 * (n : ℝ) ^ (-(1 + p.eta1)))
          = ((64 / (3 * c_cell)) * 6 * (n : ℝ) ^ (-(1 + p.eta1))) * 1 := by ring
        _ ≤ ((64 / (3 * c_cell)) * 6 * (n : ℝ) ^ (-(1 + p.eta1))) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hSq1 (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCellPos.le)) (by norm_num)) (Real.rpow_nonneg hnPos.le _))
        _ = _ := by ring
    have hP2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 64 / 3 by norm_num)
    have hKeq : K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) =
        (64 / (3 * c_cell)) * 6 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) +
        (64 / 3) * ((6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) := by
      dsimp only [K_pcol]; ring
    have hP2A : (64 / 3) * (extMomentOrder n : ℝ) / Q_min ≤
        (64 / 3) * ((6 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1))) := by
      rw [mul_div_assoc]; exact hP2
    dsimp only [p_col_max]; rw [hKeq]; exact add_le_add (le_trans hP1 hP1') hP2A
  have hPairLe : pairCap ≤ K_pair * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
    have hCone4 : (2 + M_4cyc + M_cone) / Q_min ≤ (8 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hM1 : (1 : ℝ) ≤ (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := Real.one_le_rpow hn1 (mul_nonneg (by norm_num) hEpsPos.le)
      have hM2 : M_cone ≤ M_4cyc := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
      have hTop : 2 + M_4cyc + M_cone ≤ 4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0) := by dsimp [M_4cyc] at hM1 hM2 ⊢; linarith only [hM1, hM2]
      rw [div_eq_mul_one_div]
      calc (2 + M_4cyc + M_cone) * (1 / Q_min)
          ≤ (4 * (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)) * ((2 / c_cell) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
            mul_le_mul hTop hInvQMin (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hcCellPos.le) (Real.rpow_nonneg hnPos.le _))) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _))
        _ = (8 / c_cell) * (n : ℝ) ^ (((21 / 1000 : ℝ) * certEps0) + (-(1 + (96 / 100 : ℝ) * certEps0))) := by
            rw [Real.rpow_add hnPos]; ring
        _ ≤ (8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])) (div_nonneg (by norm_num) hcCellPos.le)
        _ ≤ (8 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
            have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
            calc (8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1))
                = ((8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1))) * 1 := by ring
              _ ≤ ((8 / c_cell) * (n : ℝ) ^ (-(1 + p.eta1))) * (Real.log (n : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hSq1 (mul_nonneg (div_nonneg (by norm_num) hcCellPos.le) (Real.rpow_nonneg hnPos.le _))
              _ = _ := by ring
    have hSqRates : 4 * (R1_max + H_sl_max + P_thin_max) ^ 2 ≤
        4 * (p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      have hSumR : R1_max + H_sl_max + P_thin_max ≤ (p.Cdir + 2 * K_sl) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 : R1_max ≤ p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp [R1_max]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith only [hCdirPos, hLogGe1]) hnPos.le
        have h2 : H_sl_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := le_rfl
        have h3 : P_thin_max ≤ K_sl * (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp [P_thin_max, K_sl]; nlinarith only [div_nonneg hLogPos.le hnPos.le]
        rw [show (p.Cdir + 2 * K_sl) * (Real.log (n : ℝ) / (n : ℝ)) =
            p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) + K_sl * (Real.log (n : ℝ) / (n : ℝ)) + K_sl * (Real.log (n : ℝ) / (n : ℝ)) by ring]
        exact add_le_add (add_le_add h1 h2) h3
      have hSq := pow_le_pow_left₀ (add_nonneg (add_nonneg (div_nonneg hCdirPos.le hnPos.le) (mul_nonneg hKslPos.le hLogDivN0)) hPthin0) hSumR 2
      have hN2 : ((Real.log (n : ℝ) / (n : ℝ)) ^ 2) ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
        rw [div_pow, div_eq_mul_inv, show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) by
          rw [Real.rpow_neg hnPos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])) (sq_nonneg _)
      calc 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
          ≤ 4 * ((p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
            rw [mul_pow] at hSq; exact mul_le_mul_of_nonneg_left hSq (by norm_num)
        _ ≤ 4 * ((p.Cdir + 2 * K_sl) ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
    have hKeq : K_pair * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) =
        K_pcol * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) +
        (8 / c_cell) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) +
        4 * (p.Cdir + 2 * K_sl) ^ 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + p.eta1)) := by
      dsimp only [K_pair]; ring
    dsimp only [pairCap]; rw [hKeq]; exact add_le_add (add_le_add hPcolLe hCone4) hSqRates
  refine ⟨hRB2Half, hLogDeltaQ, hK1Sm, hK2Sm, hThinLeRB2, hLogNRB2, hThinLe1, hCstk1Le, fun j hjN => ?_, ?_, ?_⟩
  · intro δ_B3_max errPick
    have hEB := egloEClock_bounds p (by omega : 1 < n) le_rfl hjN
    have hELo : (n : ℝ) ^ (-(p.eta1 / 4)) ≤ egloEClock p n j := hEB.1
    have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) := hEB.2.1
    have hEPow65 : (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
      calc (egloEClock p n j) ^ ((6 : ℝ) / 5)
          ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (egloEClock_pos _ _ _).le hEHi (by norm_num)
        _ = (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
    have hTolHalf : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta := by
      have h1 := hSmall ((6 * K_cQ) / c_beta) 25 (3 * p.eta1 / 20) (div_nonneg (mul_nonneg (by norm_num) hKcQ0) hcBetaPos.le)
        hLeM_Tol
        (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
      have h2 : 3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ 3 * (K_cQ * (Real.log (n : ℝ)) ^ 25) * (n : ℝ) ^ (-(3 * p.eta1 / 20)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcQLe (by norm_num)) hEPow65 (Real.rpow_nonneg (egloEClock_pos _ _ _).le _) (mul_nonneg (by norm_num) (mul_nonneg hKcQ0 (pow_nonneg hLogPos.le _)))
      have h3 : 3 * (K_cQ * (Real.log (n : ℝ)) ^ 25) * (n : ℝ) ^ (-(3 * p.eta1 / 20)) =
          ((1 / 2 : ℝ) * c_beta) * (((6 * K_cQ) / c_beta) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) := by
        field_simp [hcBetaPos.ne'] <;> ring
      rw [h3] at h2; nlinarith only [h1, h2, hcBetaPos]
    have hErrPickLe : errPick ≤ 1 / 10 := by
      have hE1 : 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
          (2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
        have hA : 2 * ε_area ≤ 2 * C_area * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
          dsimp [ε_area]
          rw [show 2 * (C_area / (n : ℝ)) = 2 * C_area * (n : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring]
          have hL1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ hLogGe1
          have hP1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(3 * p.eta1 / 20)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
          calc 2 * C_area * (n : ℝ) ^ (-1 : ℝ)
              ≤ 2 * C_area * ((Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) :=
                mul_le_mul_of_nonneg_left (le_trans hP1 (by nlinarith only [hL1, Real.rpow_pos_of_pos hnPos (-(3 * p.eta1 / 20))])) (mul_nonneg (by norm_num) hCarea.le)
            _ = _ := by ring
        have hB : (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤
            ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hcQLe hSixDivB0) hEPow65
            (Real.rpow_nonneg (egloEClock_pos _ _ _).le _) (mul_nonneg hSixDivB0 (mul_nonneg hKcQ0 (pow_nonneg hLogPos.le _)))
          rwa [← mul_assoc] at h1
        rw [show (2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) =
            2 * C_area * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) +
            ((6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) by ring]
        exact add_le_add hA hB
      have hSm := hSmall (20 * (2 * C_area + (6 / c_beta) * K_cQ)) 25 (3 * p.eta1 / 20) (mul_nonneg (by norm_num) hErrFac0)
        hLeM_ErrP
        (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
      have hEq20 : 20 * (2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20)) =
          20 * ((2 * C_area + (6 / c_beta) * K_cQ) * (Real.log (n : ℝ)) ^ 25 * (n : ℝ) ^ (-(3 * p.eta1 / 20))) := by ring
      dsimp only [errPick]; linarith only [hE1, hSm, hEq20]
    have hSmallRemF : 2 * (K_op : ℝ) * δ_B3_max ≤ 0.60 * ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * conResFV n j := by
      have hEFac : egloEClock p n j = (egloEClock p n j) ^ ((99 : ℝ) / 100) * conResFV n j := by
        unfold conResFV; rw [← Real.rpow_add (egloEClock_pos _ _ _), show ((99 : ℝ) / 100) + ((1 : ℝ) / 100) = 1 by norm_num, Real.rpow_one]
      have hE99 : (egloEClock p n j) ^ ((99 : ℝ) / 100) ≤ (n : ℝ) ^ (-(99 * p.eta1 / 800)) := by
        calc (egloEClock p n j) ^ ((99 : ℝ) / 100)
            ≤ ((n : ℝ) ^ (-(p.eta1 / 8))) ^ ((99 : ℝ) / 100) :=
              Real.rpow_le_rpow (egloEClock_pos _ _ _).le hEHi (by norm_num)
          _ = (n : ℝ) ^ (-(99 * p.eta1 / 800)) := by rw [← Real.rpow_mul hnPos.le]; congr 1; ring
      have hDenPos : 0 < 0.60 * ((1 / 100 : ℝ) * p.c0) := mul_pos (by norm_num) (mul_pos (by norm_num) hc0Pos)
      have hSm := hSmall ((2 * (K_op : ℝ) * C_stk) / (0.60 * ((1 / 100 : ℝ) * p.c0))) A_stk (99 * p.eta1 / 800)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCstk) hDenPos.le)
        hLeM_RemF
        (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
      have hKey : 2 * (K_op : ℝ) * C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(99 * p.eta1 / 800)) ≤
          0.60 * ((1 / 100 : ℝ) * p.c0) := by
        have hEq : 2 * (K_op : ℝ) * C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(99 * p.eta1 / 800)) =
            (0.60 * ((1 / 100 : ℝ) * p.c0)) *
              (((2 * (K_op : ℝ) * C_stk) / (0.60 * ((1 / 100 : ℝ) * p.c0))) * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(99 * p.eta1 / 800))) := by
          field_simp [hDenPos.ne'] <;> ring
        rw [hEq]; nlinarith only [hSm, hDenPos]
      dsimp only [δ_B3_max]; rw [hEFac]
      have hFV0 : 0 ≤ conResFV n j := Real.rpow_nonneg (egloEClock_pos _ _ _).le _
      calc 2 * (K_op : ℝ) * (C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * ((egloEClock p n j) ^ ((99 : ℝ) / 100) * conResFV n j))
          = (2 * (K_op : ℝ) * C_stk * (Real.log (n : ℝ)) ^ A_stk * (egloEClock p n j) ^ ((99 : ℝ) / 100)) * ((Real.log (n : ℝ) / (n : ℝ)) * conResFV n j) := by ring
        _ ≤ (2 * (K_op : ℝ) * C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(99 * p.eta1 / 800))) * ((Real.log (n : ℝ) / (n : ℝ)) * conResFV n j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE99 (mul_nonneg hTwoKstk0 (pow_nonneg hLogPos.le _))) (mul_nonneg hLogDivN0 hFV0)
        _ ≤ (0.60 * ((1 / 100 : ℝ) * p.c0)) * ((Real.log (n : ℝ) / (n : ℝ)) * conResFV n j) :=
            mul_le_mul_of_nonneg_right hKey (mul_nonneg hLogDivN0 hFV0)
        _ = _ := by ring
    have hSmallRemW :
        2 * (K_op : ℝ) * δ_B3_max +
        ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
         ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
         (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
         2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
         2 * (p_col_max + 1 / Q_min) * C_G) * L_mult +
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) ≤
        conK2Post q / (n : ℝ) :=
      cf_cal_smallRemW (D := D) (K_op := K_op) (Dm_max := Dm_max) (Mstk := p.Mstk)
        (A_stk := A_stk) (Mfac := q.Mfac) (K_d := K_d) (n := n) (RB2 := RB2)
        (δ_B3_max := δ_B3_max) (errPick := errPick) (eClk := egloEClock p n j) (L_n := egloL n)
        (K_sl := K_sl) (K_cQ := K_cQ) (K_pcol := K_pcol) (K_pair := K_pair)
        hEtaPos hEtaLt hEtaTiny hEpsPos hCdirPos hUMaxPos hPsiPos hcBetaPos hCstk hcCellPos hCarea hCstep
        hCconPos hCwPos hCselfGB0 hCG0 hK2Pos hKslPos hKcQ0 hKpcol0 hKpair0
        (by dsimp [K_d]; omega) (by dsimp [K_d]; omega)
        hn1 hnPos hLogGe1 hLogPos hRB2Pos (egloEClock_pos p n j) (egloL_pos (by omega))
        hLMult0 hPthin0 (div_nonneg hCdirPos.le hnPos.le)
        hSmall (hLPowLe (3 * q.Mfac)) hcQLe hEHi hELo
        (by dsimp [δ_B3_max]; field_simp [hnPos.ne'] <;> ring)
        rfl le_rfl
        (by dsimp [P_thin_max, K_sl]; nlinarith only [hLogDivN0])
        (by dsimp [R1_max]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith only [hCdirPos, hLogGe1]) hnPos.le)
        hLMultLe hPairLe hPcolLe hInvQMin hInvRB2 hErrPickLe hLeM_Krem
    exact ⟨hTolHalf, hErrPickLe, hSmallRemF, hSmallRemW⟩
  · -- Freedman margin `C_J * ((ln n)^2 / RB2) * L_mult ≤ 1 / 2`:
    have h1 : ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult ≤ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4)) := by
      rw [div_eq_mul_one_div]
      calc (Real.log (n : ℝ)) ^ 2 * (1 / (RB2 : ℝ)) * L_mult
          ≤ (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hInvRB2 (sq_nonneg _)) hLMultLe hLMult0 (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)))
        _ = 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4)) := by
            rw [show (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
              2 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 4)) by ring,
              ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
    have hSm := hSmall (4 * C_J) (3 * q.Mfac + 2) (3 * p.eta1 / 4) (mul_nonneg (by norm_num) hCJ0)
      hLeM_CJ
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    calc C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult
        = C_J * (((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult) := mul_assoc _ _ _
      _ ≤ C_J * (2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4))) := mul_le_mul_of_nonneg_left h1 hCJ0
      _ = (4 * C_J * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4))) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hSm (by norm_num)
  · -- Freedman exponent `8 * (ln n)^2 * (2 C_Q (ln n / RB2) L_mult^2 + C_J ((ln n)^2 / RB2) L_mult / 3) ≤ 1`:
    have hL2Sharp : L_mult ^ 2 = (Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2) := by
      dsimp only [L_mult]
      rw [mul_pow, ← pow_mul, show 3 * q.Mfac * 2 = 2 * (3 * q.Mfac) by ring, pow_mul,
          egloL_sq_eq_log (by omega), ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 4)) 2, ← Real.rpow_mul hnPos.le,
          show p.eta1 / 4 * (2 : ℕ) = p.eta1 / 2 by push_cast; ring]
    have hP1S : (Real.log (n : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 ≤ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 2)) := by
      rw [hL2Sharp, div_eq_mul_one_div]
      calc Real.log (n : ℝ) * (1 / (RB2 : ℝ)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2))
          ≤ Real.log (n : ℝ) * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvRB2 hLogPos.le) (mul_nonneg (pow_nonneg hLogPos.le _) (Real.rpow_nonneg hnPos.le _))
        _ = 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) * (n : ℝ) ^ (-(p.eta1 / 2)) := by
            rw [show Real.log (n : ℝ) * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 2)) =
              2 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * Real.log (n : ℝ)) * ((n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 2)) by ring,
              ← pow_succ, ← Real.rpow_add hnPos]; congr 2; ring
    have hP2S : ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult ≤ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 2)) := by
      rw [div_eq_mul_one_div]
      calc (Real.log (n : ℝ)) ^ 2 * (1 / (RB2 : ℝ)) * L_mult
          ≤ (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hInvRB2 (sq_nonneg _)) hLMultLe hLMult0 (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hnPos.le _)))
        _ = 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(3 * p.eta1 / 4)) := by
            rw [show (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (-p.eta1)) * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) =
              2 * ((Real.log (n : ℝ)) ^ (3 * q.Mfac) * (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) ^ (-p.eta1) * (n : ℝ) ^ (p.eta1 / 4)) by ring,
              ← pow_add, ← Real.rpow_add hnPos]; congr 2; ring
        _ ≤ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) * (n : ℝ) ^ (-(p.eta1 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])) (mul_nonneg (by norm_num) (pow_nonneg hLogPos.le _))
    have hSm := hSmall (64 * (2 * C_Q + C_J)) (3 * q.Mfac + 4) (p.eta1 / 2)
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hCQ0) hCJ0))
      hLeM_CQ
      (by dsimp [K_d]; omega) (by dsimp only [δ_min]; linarith only [hEtaPos, hEtaLt, hEtaTiny, hEpsPos])
    have hPow1Le2 : (Real.log (n : ℝ)) ^ (3 * q.Mfac + 1) ≤ (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) :=
      pow_le_pow_right₀ hLogGe1 (by omega)
    have hLog4Eq : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (3 * q.Mfac + 2) = (Real.log (n : ℝ)) ^ (3 * q.Mfac + 4) := by
      rw [← pow_add]; congr 1; omega
    exact cf_freed_exp_combine hCQ0 hCJ0 (pow_nonneg hLogPos.le _) (Real.rpow_nonneg hnPos.le _)
      hPow1Le2 hLog4Eq hP1S hP2S hSm

set_option maxHeartbeats 1600000 in
/-- **UNIFIED SCALAR CALIBRATIONS FOR POST-ACTIVATION `E_con^+` / `E_con` MARTINGALE DISCHARGE**:
    Produces ONE explicit `N_cal` (independent of `n`) above which ALL scalar smallness inequalities
    for `condExp_conResPostZProc_le_zero`, `conResPostZProc_jump_cap_on_good`,
    `conResPostZProc_quadVar_step_le`, `condProb_conBadThinStep_le`, and the Freedman margin +
    `exp(-(ln n)^2)` exponent hold uniformly! -/
theorem exists_N_conPost_calibrations
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {C_stk c_cell C_area C_step : ℝ}
    (hCstk : 0 ≤ C_stk) (hcCellPos : 0 < c_cell) (hCarea : 0 < C_area) (hCstep : 0 ≤ C_step)
    (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let Dm_max : ℕ := K_op * D + K_op
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ p.Mstk)
    let C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
    let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
    let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
    let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
    let C_G : ℝ := (2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_con + 2 * C_ex + 2 * (C_ex + 2 * C_W)
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
    let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_con
    let C_b1 : ℝ := (K_op : ℝ) * (40000 * C_w ^ p.Mstk)
    let C_gb : ℝ := (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk))
    let C_rate : ℝ := max 1 (max p.Cdir (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1))
    let C_J : ℝ := (p.Mstk : ℝ) * C_pin +
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (K_op : ℝ) * (40000 * C_w ^ p.Mstk) +
      (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk)) +
      2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) + ((K_op : ℝ) + 1) * (40000 * C_w ^ p.Mstk) + C_det
    let C_Q : ℝ := 6 * (
      ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_det ^ 2)
    ∃ N_cal : ℕ, 100 ≤ N_cal ∧ ∀ n ≥ N_cal,
      let N := Nat.floor (certMass * (n : ℝ))
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let Q_min : ℝ := (1 / 2 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
      let p_col_max : ℝ := (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
        (64 / 3) * (extMomentOrder n : ℝ) / Q_min
      let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
      let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
      let R1_max : ℝ := p.Cdir / (n : ℝ)
      let H_sl_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
      let P_thin_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
      let ε_area : ℝ := C_area / (n : ℝ)
      let c_Q : ℝ := egloCQ p q n
      let L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      (1 / 2 : ℝ) * (n : ℝ) ^ p.eta1 ≤ (RB2 : ℝ) ∧
      (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 ∧
      conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 ∧
      P_thin_max ≤ 1 / (RB2 : ℝ) ∧
      Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ) ∧
      P_thin_max ≤ 1 ∧
      C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8)) ≤ 1 ∧
      (∀ j ≤ N,
        let δ_B3_max : ℝ := C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j
        let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
        3 * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta ∧
        errPick ≤ 1 / 10 ∧
        2 * (K_op : ℝ) * δ_B3_max ≤ 0.60 * ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * conResFV n j ∧
        2 * (K_op : ℝ) * δ_B3_max +
        ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
         ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
         (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
         2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
         2 * (p_col_max + 1 / Q_min) * C_G) * L_mult +
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) ≤
        conK2Post q / (n : ℝ)) ∧
      -- Freedman margin (`B ≤ (1/2) W`) and exponent `≥ (ln n)^2`:
      C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult ≤ 1 / 2 ∧
      8 * (Real.log (n : ℝ)) ^ 2 *
        (2 * C_Q * (Real.log (n : ℝ) / (RB2 : ℝ)) * L_mult ^ 2 +
         C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult / 3) ≤ 1 := by
  intro p D K_ref K_op Dm_max c_beta C_con C_stk1 C_w C_gbT C_bdy C_same C_tot C_selfGB C_pin
    C_ex C_W C_G C_deltaQ C_lip_ref C_lip_W C_det C_Fpl C_b1 C_gb C_rate C_J C_Q
  have hEtaPos : 0 < p.eta1 := p.eta1_pos
  have hEtaLt : p.eta1 < 1 / 7 := p.eta1_lt_one_div_seven
  have hEpsPos : 0 < certEps0 := by unfold certEps0; norm_num
  have hEpsDirPos : 0 < certEpsDir := by unfold certEpsDir; norm_num
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) hEpsDirPos) D
  have hEtaTiny : p.eta1 ≤ (1 / 100 : ℝ) * certEps0 := by
    have h1 := p.C3_mul_Vmax_sq_mul_eta1_le
    have hC3 : (400 : ℝ) ≤ p.C3 := p.C3_ge_400
    have hV : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
    have hC3V : (1 : ℝ) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith only [hC3, hV]
    have hEpsEq : p.eps0 = certEps0 := rfl
    rw [hEpsEq] at h1
    nlinarith only [h1, mul_le_mul_of_nonneg_right hC3V hEtaPos.le]
  have hK2Pos : 0 < conK2Post q := conK2Post_pos q
  have hK1Pos : 0 < conK1Post q := conK1Post_pos q
  have hC0Pos : 0 < p.C0 := p.C0_pos
  have hc0Pos : 0 < p.c0 := p.c0_pos
  have hUMaxPos : 0 < p.uMax := by linarith [p.huMax_ge1]
  have hCdirPos : 0 < p.Cdir := p.Cdir_pos
  have hPsiPos : 0 < conPsiEff := by linarith [conPsiEff_ge_two]
  have hCconPos : 0 < C_con := add_pos_of_nonneg_of_pos (pow_nonneg (by norm_num) _) (by norm_num)
  have hCstk1Pos : 0 < C_stk1 := mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)) hCconPos
  have hCwPos : 0 < C_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) hEtaPos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCbdy0 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) hC0Pos.le) hEtaPos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCsame0 : 0 ≤ C_same := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCtot0 : 0 ≤ C_tot := mul_nonneg (by norm_num) (add_nonneg hCsame0 (mul_nonneg (add_nonneg (add_nonneg hCbdy0 hCgbT0) zero_le_one) (pow_nonneg hCwPos.le _)))
  have hCselfGB0 : 0 ≤ C_selfGB := mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCstk1Pos.le) hCsame0) hCsame0) hCgbT0) zero_le_one)) (pow_nonneg hCwPos.le _)
  have hCpin0 : 0 ≤ C_pin := le_trans (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _)) (le_max_right _ _)
  have hCex0 : 0 ≤ C_ex := pow_nonneg (by norm_num) _
  have hCW0 : 0 ≤ C_W := mul_nonneg (mul_nonneg conBeta0Inv_pos.le (Real.exp_pos _).le) (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)
  have hCG0 : 0 ≤ C_G := add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le) (mul_nonneg (Nat.cast_nonneg _) hCpin0)) hCconPos.le) (mul_nonneg (by norm_num) hCex0)) (mul_nonneg (by norm_num) (add_nonneg hCex0 (mul_nonneg (by norm_num) hCW0)))
  have hStepLip0 : (0 : ℝ) ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
  have hCdeltaQ0 : 0 ≤ C_deltaQ := add_nonneg (add_nonneg hPsiPos.le hStepLip0) zero_le_one
  have hClipRef0 : 0 ≤ C_lip_ref := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (add_nonneg (add_nonneg hUMaxPos.le zero_le_one) hCdeltaQ0)
  have hClipW0 : 0 ≤ C_lip_W := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg conBeta0Inv_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)) (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hc0Pos.le) (mul_nonneg (by norm_num) hK2Pos.le)) (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hK1Pos.le) zero_le_one) (add_nonneg hUMaxPos.le zero_le_one)) (by norm_num)) (Real.exp_pos _).le)) hCdeltaQ0)
  have hCdet0 : 0 ≤ C_det := add_nonneg (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hc0Pos.le)) hClipRef0) (mul_nonneg (by norm_num) hClipW0)
  have hCFpl0 : 0 ≤ C_Fpl := mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le
  have hCb1_0 : 0 ≤ C_b1 := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))
  have hCgb0 : 0 ≤ C_gb := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hCtot0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _))))
  have hCrate0 : 0 ≤ C_rate := le_trans zero_le_one (le_max_left _ _)
  have hCJ0 : 0 ≤ C_J := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpin0) (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one)) hCdirPos.le))) zero_le_one) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _)))) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hCtot0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _)))))) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (pow_nonneg (by norm_num) _) hCconPos.le))) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (mul_nonneg (by norm_num) (pow_nonneg hCwPos.le _)))) hCdet0
  have hCQ0 : 0 ≤ C_Q := by
    have h1 : 0 ≤ (K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCrate0) hCFpl0
    have h2 : 0 ≤ (K_op : ℝ) * C_rate * C_Fpl := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCrate0) hCFpl0
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpin0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hUMaxPos.le) hcBetaPos.le)) hCFpl0)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCb1_0) h1)) (add_nonneg (mul_nonneg hCb1_0 h1) (sq_nonneg _))) (mul_nonneg hCgb0 (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hCrate0) hCFpl0))) (add_nonneg (mul_nonneg hCb1_0 h2) (sq_nonneg _))) (sq_nonneg _))
  -- Collect one power-vs-polylog exponent `δ_min = p.eta1 / 40 > 0` dominating ALL decay rates!
  exact exists_N_conPost_calibrations_core q hCstk hcCellPos hCarea hCstep A_stk
    hCconPos hCwPos hCselfGB0 hCG0 hCJ0 hCQ0

/-! ### 4. Unified Single-Index Post-Activation Freedman Engine (`probOf_conResPost_single_cross_le`) -/

private noncomputable def cfConCw (C_stk1 : ℝ) : ℝ := max 64 C_stk1

private noncomputable def cfConCgbT (M_dir : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)

private noncomputable def cfConCbdy (M_dir : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)

private noncomputable def cfConCsame (C_con : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)

private noncomputable def cfConCtot (M_dir : ℕ) (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  2000000 * (cfConCsame C_con + (cfConCbdy M_dir + cfConCgbT M_dir + 1) * (cfConCw C_stk1) ^ p.Mstk)

private noncomputable def cfConCselfGB (M_dir : ℕ) (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  200000000 * ((K_ref : ℝ) * C_stk1 * cfConCsame C_con + cfConCsame C_con + cfConCgbT M_dir + 1) * (cfConCw C_stk1) ^ p.Mstk

private noncomputable def cfConCpin (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * (cfConCw C_stk1) ^ p.Mstk)

private noncomputable def cfConCex : ℝ := (320000 : ℝ) ^ certScheduleBaseActual.Mstk

private noncomputable def cfConCW (q : certScheduleBaseActual.DEMParams) : ℝ :=
  conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac

private noncomputable def cfConCG (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  (2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * cfConCpin C_con C_stk1 + C_con + 2 * cfConCex + 2 * (cfConCex + 2 * cfConCW q)

private noncomputable def cfConCdeltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1

private noncomputable def cfConClipRef : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + cfConCdeltaQ)

private noncomputable def cfConClipW (q : certScheduleBaseActual.DEMParams) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  conBeta0Inv * Real.exp (2 * conK2Post q) *
    ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
    ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
    (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + cfConCdeltaQ)

private noncomputable def cfConCdet (q : certScheduleBaseActual.DEMParams) : ℝ :=
  (2 + 2 * certScheduleBaseActual.c0) * cfConClipRef + 2 * cfConClipW q

private noncomputable def cfConCFpl (C_con : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  (2 : ℝ) ^ (D * K_op) * C_con

private noncomputable def cfConCb1 (C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let K_op : ℕ := 2 * p.Mstk + 1
  (K_op : ℝ) * (40000 * (cfConCw C_stk1) ^ p.Mstk)

private noncomputable def cfConCgb (M_dir : ℕ) (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let K_op : ℕ := 2 * p.Mstk + 1
  (K_op : ℝ) * (cfConCtot M_dir C_con C_stk1 + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * (cfConCw C_stk1) ^ p.Mstk))

private noncomputable def cfConCrate : ℝ :=
  let p := certScheduleBaseActual
  max 1 (max p.Cdir (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1))

private noncomputable def cfConCJ (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  (p.Mstk : ℝ) * cfConCpin C_con C_stk1 +
    ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (K_op : ℝ) * (40000 * (cfConCw C_stk1) ^ p.Mstk) +
    (K_op : ℝ) * (cfConCtot M_dir C_con C_stk1 + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * (cfConCw C_stk1) ^ p.Mstk)) +
    2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) + ((K_op : ℝ) + 1) * (40000 * (cfConCw C_stk1) ^ p.Mstk) + cfConCdet q

private noncomputable def cfConCQ (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 C_rate : ℝ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_op : ℕ := 2 * p.Mstk + 1
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D
  6 * (
    ((p.Mstk : ℝ) * cfConCpin C_con C_stk1) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * cfConCFpl C_con) +
    ((D : ℝ) * cfConCb1 C_stk1) * ((K_op : ℝ) * (D : ℝ) * C_rate * cfConCFpl C_con) +
    (cfConCb1 C_stk1 * ((K_op : ℝ) * (D : ℝ) * C_rate * cfConCFpl C_con) + ((K_op : ℝ) * (D : ℝ) * C_rate * cfConCFpl C_con) ^ 2) +
    cfConCgb M_dir C_con C_stk1 * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * cfConCFpl C_con) +
    (cfConCb1 C_stk1 * ((K_op : ℝ) * C_rate * cfConCFpl C_con) + ((K_op : ℝ) * C_rate * cfConCFpl C_con) ^ 2) +
    (cfConCdet q) ^ 2)

private lemma cfConCw_pos (C_stk1 : ℝ) : 0 < cfConCw C_stk1 :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) (le_max_left 64 C_stk1)

private lemma cfConCgbT_nonneg (M_dir : ℕ) : 0 ≤ cfConCgbT M_dir := by
  unfold cfConCgbT; dsimp only
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) certScheduleBaseActual.C0_pos.le) certScheduleBaseActual.eta1_pos.le))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

private lemma cfConCbdy_nonneg (M_dir : ℕ) : 0 ≤ cfConCbdy M_dir := by
  unfold cfConCbdy; dsimp only
  exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) certScheduleBaseActual.C0_pos.le) certScheduleBaseActual.eta1_pos.le))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

private lemma cfConCsame_nonneg {C_con : ℝ} (hCcon : 0 ≤ C_con) : 0 ≤ cfConCsame C_con := by
  unfold cfConCsame; dsimp only
  exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hCcon)
    (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)

private lemma cfConCtot_nonneg (M_dir : ℕ) {C_con : ℝ} (hCcon : 0 ≤ C_con) (C_stk1 : ℝ) :
    0 ≤ cfConCtot M_dir C_con C_stk1 := by
  unfold cfConCtot; dsimp only
  exact mul_nonneg (by norm_num) (add_nonneg (cfConCsame_nonneg hCcon)
    (mul_nonneg (add_nonneg (add_nonneg (cfConCbdy_nonneg M_dir) (cfConCgbT_nonneg M_dir)) zero_le_one)
      (pow_nonneg (cfConCw_pos C_stk1).le _)))

private lemma cfConCselfGB_nonneg (M_dir : ℕ) {C_con C_stk1 : ℝ} (hCcon : 0 ≤ C_con) (hCstk1 : 0 ≤ C_stk1) :
    0 ≤ cfConCselfGB M_dir C_con C_stk1 := by
  unfold cfConCselfGB; dsimp only
  exact mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCstk1) (cfConCsame_nonneg hCcon))
      (cfConCsame_nonneg hCcon)) (cfConCgbT_nonneg M_dir)) zero_le_one))
    (pow_nonneg (cfConCw_pos C_stk1).le _)

private lemma cfConCpin_nonneg (C_con C_stk1 : ℝ) : 0 ≤ cfConCpin C_con C_stk1 := by
  unfold cfConCpin; dsimp only
  exact le_trans (mul_nonneg (by norm_num) (pow_nonneg (cfConCw_pos C_stk1).le _)) (le_max_right _ _)

private lemma cfConCex_nonneg : 0 ≤ cfConCex := pow_nonneg (by norm_num) _

private lemma cfConCW_nonneg (q : certScheduleBaseActual.DEMParams) : 0 ≤ cfConCW q :=
  mul_nonneg (mul_nonneg conBeta0Inv_pos.le (Real.exp_pos _).le)
    (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)

private lemma cfConCG_nonneg (q : certScheduleBaseActual.DEMParams) {C_con : ℝ} (hCcon : 0 ≤ C_con) (C_stk1 : ℝ) :
    0 ≤ cfConCG q C_con C_stk1 := by
  unfold cfConCG; dsimp only
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pow_nonneg zero_le_two _) hCcon)
    (mul_nonneg (Nat.cast_nonneg _) (cfConCpin_nonneg C_con C_stk1))) hCcon)
    (mul_nonneg zero_le_two cfConCex_nonneg))
    (mul_nonneg zero_le_two (add_nonneg cfConCex_nonneg (mul_nonneg zero_le_two (cfConCW_nonneg q))))

private lemma cfConCdeltaQ_nonneg : 0 ≤ cfConCdeltaQ := by
  unfold cfConCdeltaQ certAlphaDiscStepLip
  exact add_nonneg (add_nonneg (le_trans zero_le_two conPsiEff_ge_two) (by norm_num)) zero_le_one

private lemma cfConClipRef_nonneg : 0 ≤ cfConClipRef := by
  unfold cfConClipRef; dsimp only
  have hu : 0 < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (add_nonneg (add_nonneg hu.le zero_le_one) cfConCdeltaQ_nonneg)

private lemma cfConClipW_pos (q : certScheduleBaseActual.DEMParams) : 0 < cfConClipW q := by
  unfold cfConClipW; dsimp only
  have hu : 0 < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
  have hN : (0 : ℝ) < ((3 + certScheduleBaseActual.Mstk +
      2 * (2 * certScheduleBaseActual.Mstk + 1) * Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) +
      (2 * certScheduleBaseActual.Mstk + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide : 0 < 3) _) _) _)
  exact mul_pos (mul_pos (mul_pos (mul_pos conBeta0Inv_pos (Real.exp_pos _)) hN)
    (pow_pos (mul_pos (by norm_num) (Real.exp_pos _)) _))
    (add_pos_of_pos_of_nonneg (add_pos (add_pos (mul_pos zero_lt_two certScheduleBaseActual.c0_pos)
      (mul_pos zero_lt_two (conK2Post_pos q)))
      (mul_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (conK1Post_pos q).le) zero_lt_one)
        (add_pos hu zero_lt_one)) (by norm_num)) (Real.exp_pos _))) cfConCdeltaQ_nonneg)

private lemma cfConCdet_pos (q : certScheduleBaseActual.DEMParams) : 0 < cfConCdet q := by
  unfold cfConCdet
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (add_nonneg zero_le_two (mul_nonneg zero_le_two certScheduleBaseActual.c0_pos.le)) cfConClipRef_nonneg)
    (mul_pos zero_lt_two (cfConClipW_pos q))

private lemma cfConCFpl_nonneg {C_con : ℝ} (hCcon : 0 ≤ C_con) : 0 ≤ cfConCFpl C_con := by
  unfold cfConCFpl; dsimp only
  exact mul_nonneg (pow_nonneg zero_le_two _) hCcon

private lemma cfConCb1_nonneg (C_stk1 : ℝ) : 0 ≤ cfConCb1 C_stk1 := by
  unfold cfConCb1; dsimp only
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (cfConCw_pos C_stk1).le _))

private lemma cfConCgb_nonneg (M_dir : ℕ) {C_con : ℝ} (hCcon : 0 ≤ C_con) (C_stk1 : ℝ) :
    0 ≤ cfConCgb M_dir C_con C_stk1 := by
  unfold cfConCgb; dsimp only
  exact mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (cfConCtot_nonneg M_dir hCcon C_stk1)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (cfConCw_pos C_stk1).le _))))

private lemma cfConCrate_ge_one : 1 ≤ cfConCrate := le_max_left _ _
private lemma cfConCrate_nonneg : 0 ≤ cfConCrate := le_trans zero_le_one cfConCrate_ge_one
private lemma cfConCrate_ge_Cdir : certScheduleBaseActual.Cdir ≤ cfConCrate :=
  le_trans (le_max_left _ _) (le_max_right _ _)
private lemma cfConCrate_ge_deriv :
    20 * certScheduleBaseActual.C0 * certScheduleBaseActual.uMax * certScheduleBaseActual.eta1 +
      certAlphaDiscDerivMax + 1 ≤ cfConCrate :=
  le_trans (le_max_right _ _) (le_max_right _ _)

private lemma cfConCJ_pos (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) {C_con : ℝ} (hCcon : 0 ≤ C_con) (C_stk1 : ℝ) :
    0 < cfConCJ M_dir q C_con C_stk1 := by
  unfold cfConCJ; dsimp only
  have h40k : 0 ≤ 40000 * (cfConCw C_stk1) ^ certScheduleBaseActual.Mstk :=
    mul_nonneg (by norm_num) (pow_nonneg (cfConCw_pos C_stk1).le _)
  have h1 : 0 ≤ (certScheduleBaseActual.Mstk : ℝ) * cfConCpin C_con C_stk1 :=
    mul_nonneg (Nat.cast_nonneg _) (cfConCpin_nonneg C_con C_stk1)
  have h2a : 0 ≤ (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) +
      2 * ((Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) *
        (4 * (certScheduleBaseActual.R0 : ℝ) + 1) * certScheduleBaseActual.Cdir) + 1 :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one)) certScheduleBaseActual.Cdir_pos.le)))
      zero_le_one
  have h2 := mul_nonneg (mul_nonneg h2a (Nat.cast_nonneg (2 * certScheduleBaseActual.Mstk + 1))) h40k
  have h3 := mul_nonneg (Nat.cast_nonneg (2 * certScheduleBaseActual.Mstk + 1))
    (add_nonneg (cfConCtot_nonneg M_dir hCcon C_stk1) (mul_nonneg (Nat.cast_nonneg (certScheduleBaseActual.Mstk + 2)) h40k))
  have h4 := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (2 * certScheduleBaseActual.Mstk + 1)))
    (mul_nonneg (pow_nonneg zero_le_two (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) * (2 * certScheduleBaseActual.Mstk + 1))) hCcon)
  have h5 := mul_nonneg (add_nonneg (Nat.cast_nonneg (2 * certScheduleBaseActual.Mstk + 1)) zero_le_one) h40k
  exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5) (cfConCdet_pos q)

private lemma cfConCQ_pos (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams)
    {C_con C_rate : ℝ} (hCcon : 0 ≤ C_con) (C_stk1 : ℝ) (hCrate : 0 ≤ C_rate) :
    0 < cfConCQ M_dir q C_con C_stk1 C_rate := by
  unfold cfConCQ; dsimp only
  have hu : 0 < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
  have hcB : 0 < (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) :=
    pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) _
  have hF := cfConCFpl_nonneg hCcon
  have hB1 := cfConCb1_nonneg C_stk1
  have h1 : 0 ≤ ((2 * certScheduleBaseActual.Mstk + 1 : ℕ) : ℝ) *
      (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * C_rate * cfConCFpl C_con :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCrate) hF
  have h2 : 0 ≤ ((2 * certScheduleBaseActual.Mstk + 1 : ℕ) : ℝ) * C_rate * cfConCFpl C_con :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCrate) hF
  have hQ1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg certScheduleBaseActual.Mstk) (cfConCpin_nonneg C_con C_stk1))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg certScheduleBaseActual.Mstk) (div_nonneg (mul_nonneg zero_le_two hu.le) hcB.le)) hF)
  have hQ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) hB1) h1
  have hQ3 := add_nonneg (mul_nonneg hB1 h1)
    (sq_nonneg (((2 * certScheduleBaseActual.Mstk + 1 : ℕ) : ℝ) * (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) : ℝ) * C_rate * cfConCFpl C_con))
  have hQ4 := mul_nonneg (cfConCgb_nonneg M_dir hCcon C_stk1)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (2 * certScheduleBaseActual.Mstk + 1))
      (add_nonneg (Nat.cast_nonneg (Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) zero_le_one)) hCrate) hF)
  have hQ5 := add_nonneg (mul_nonneg hB1 h2)
    (sq_nonneg (((2 * certScheduleBaseActual.Mstk + 1 : ℕ) : ℝ) * C_rate * cfConCFpl C_con))
  exact mul_pos (by norm_num : (0 : ℝ) < 6)
    (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg (add_nonneg hQ1 hQ2) hQ3) hQ4) hQ5)
      (sq_pos_of_pos (cfConCdet_pos q)))

private lemma cfConCw_eq (C_stk1 : ℝ) : cfConCw C_stk1 = max 64 C_stk1 := rfl

private lemma cfConCselfGB_eq (M_dir : ℕ) (C_con C_stk1 : ℝ) :
    cfConCselfGB M_dir C_con C_stk1 =
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let K_op : ℕ := 2 * p.Mstk + 1
      let C_w : ℝ := max 64 C_stk1
      let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
      200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk := by
  unfold cfConCselfGB cfConCsame cfConCgbT cfConCw; rfl

private lemma cfConCG_eq (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 : ℝ) :
    cfConCG q C_con C_stk1 =
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_op : ℕ := 2 * p.Mstk + 1
      let C_w : ℝ := max 64 C_stk1
      let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
      let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
      let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
      (2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_con + 2 * C_ex + 2 * (C_ex + 2 * C_W) := by
  unfold cfConCG cfConCpin cfConCex cfConCW cfConCw; rfl

private lemma cfConCJ_eq (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 : ℝ) :
    cfConCJ M_dir q C_con C_stk1 =
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let K_op : ℕ := 2 * p.Mstk + 1
      let C_w : ℝ := max 64 C_stk1
      let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
      let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
      let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ p.Mstk)
      let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
      let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
      let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
      let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
        ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
        ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
        (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
      let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
      (p.Mstk : ℝ) * C_pin +
        ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (K_op : ℝ) * (40000 * C_w ^ p.Mstk) +
        (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk)) +
        2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) + ((K_op : ℝ) + 1) * (40000 * C_w ^ p.Mstk) + C_det := by
  unfold cfConCJ cfConCpin cfConCtot cfConCsame cfConCbdy cfConCgbT cfConCw cfConCdet cfConClipRef cfConClipW cfConCdeltaQ; rfl

private lemma cfConCQ_eq (M_dir : ℕ) (q : certScheduleBaseActual.DEMParams) (C_con C_stk1 C_rate : ℝ) :
    cfConCQ M_dir q C_con C_stk1 C_rate =
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let K_op : ℕ := 2 * p.Mstk + 1
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      let C_w : ℝ := max 64 C_stk1
      let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
      let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
      let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ p.Mstk)
      let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
      let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
      let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
      let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
        ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
        ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
        (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
      let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
      let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_con
      let C_b1 : ℝ := (K_op : ℝ) * (40000 * C_w ^ p.Mstk)
      let C_gb : ℝ := (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk))
      6 * (
        ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
        ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) +
        (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) +
        C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) +
        (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2) +
        C_det ^ 2) := by
  unfold cfConCQ cfConCpin cfConCFpl cfConCb1 cfConCgb cfConCtot cfConCsame cfConCbdy cfConCgbT cfConCw cfConCdet cfConClipRef cfConClipW cfConCdeltaQ; rfl

private lemma cf_freed_summand_le {W B ν L cQ cJ : ℝ}
    (hWPos : 0 < W) (hBPos : 0 < B) (hνPos : 0 < ν)
    (hBLe : B ≤ cJ * W) (hBHalf : B ≤ (1 / 2 : ℝ) * W) (hνLe : ν ≤ cQ * W ^ 2)
    (hFreed : 8 * L ^ 2 * (cQ + cJ / 3) ≤ 1) :
    Real.exp (-((W - B) ^ 2 / (2 * (ν + (W - B) * B / 3)))) ≤ Real.exp (-(L ^ 2)) := by
  have hWB0 : 0 < W - B := by linarith only [hWPos, hBHalf]
  have hDenPos : 0 < 2 * (ν + (W - B) * B / 3) := by nlinarith only [hνPos, hWB0, hBPos]
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, le_div_iff₀ hDenPos]
  have hNumGe : (1 / 4 : ℝ) * W ^ 2 ≤ (W - B) ^ 2 := by nlinarith only [hWPos, hBHalf]
  have hWB : (W - B) * B ≤ cJ * W ^ 2 := by
    calc (W - B) * B ≤ W * B := mul_le_mul_of_nonneg_right (by linarith only [hBPos]) hBPos.le
      _ ≤ W * (cJ * W) := mul_le_mul_of_nonneg_left hBLe hWPos.le
      _ = cJ * W ^ 2 := by ring
  have hDenLe : 2 * (ν + (W - B) * B / 3) ≤ 2 * (cQ + cJ / 3) * W ^ 2 := by
    linarith only [hνLe, hWB]
  have hMul := mul_le_mul_of_nonneg_left hDenLe (sq_nonneg L)
  have hKey := mul_le_mul_of_nonneg_right hFreed (sq_nonneg W)
  have hEq : L ^ 2 * (2 * (cQ + cJ / 3) * W ^ 2) = (1 / 4 : ℝ) * (8 * L ^ 2 * (cQ + cJ / 3) * W ^ 2) := by ring
  linarith only [hNumGe, hMul, hKey, hEq]

set_option maxHeartbeats 1600000 in
private theorem probOf_conResPost_single_cross_le_core
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    {C_stk : ℝ} (hCstk : 0 ≤ C_stk) (A_stk : ℕ)
    {C_con C_stk1 : ℝ}
    (hCconEq : C_con = (330000 : ℝ) ^ certScheduleBaseActual.Mstk + 2)
    (hCconPos : 0 < C_con) (hCstk1Pos : 0 < C_stk1) :
    let p := certScheduleBaseActual
    ∃ N_post : ℕ, 100 ≤ N_post ∧ ∀ n ≥ N_post, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref) →
        (∀ k pref, ¬ rStop k pref →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
          PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) ∧
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k.1 (pref (Fin.last k.1))) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        ∀ {M : ℕ}, p.Maux ≤ M → M ≤ p.Mstk →
        ∀ (r : ConResIdx n p.R0 M_dir m_micro D₀ M) (sgn : Bool),
          (sgn = false → (M = p.Mstk ∨ M = p.Mstk - 1) ∧ 3 * p.Maux + 4 ≤ r.pathLen) →
          (∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
          let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
          μ.probOf (fun ω =>
              ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
            3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ (2 : ℕ))) := by
  intro p
  have hEpsPos : (0 : ℝ) < certEps0 := by unfold certEps0; norm_num
  have hEtaTiny : p.eta1 ≤ (1 / 100 : ℝ) * certEps0 := by
    have h1 := p.C3_mul_Vmax_sq_mul_eta1_le
    have hC3 : (400 : ℝ) ≤ p.C3 := p.C3_ge_400
    have hV : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
    have hC3V : (1 : ℝ) ≤ p.C3 * (p.Vmax : ℝ) ^ 2 := by nlinarith only [hC3, hV]
    have hEpsEq : p.eps0 = certEps0 := rfl
    rw [hEpsEq] at h1
    nlinarith only [h1, mul_le_mul_of_nonneg_right hC3V p.eta1_pos.le]
  obtain ⟨N_det, hNdet3, hDet⟩ := exists_N_gloFull_deterministic (D₀ := D₀) hM hDiv80k hMSize q hNqSl3 hQSlLive
  obtain ⟨N_core, _, hCoreCal⟩ := exists_N_gloCore_calibration_gen p certScheduleBaseActual_T le_rfl hM hDiv80k hMSize q
  obtain ⟨c_cell, hcCellPos, N_base, _, hBase⟩ := exists_N_band2_base_invariants p.R0 M_dir p.R0_pos hM hDiv80k hMSize
    p.C0_pos.le p.eta1_pos.le hNqSl3 (fun n hnGe hn c hcLive k hkN hkEx => by
      simpa only [certScheduleBaseActual_uMax] using hQSlLive n hnGe hn c hcLive k hkN hkEx)
  obtain ⟨_, C_area, N_cal4, _, hCareaPos, _, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨C_step, N_step, hCstep0, _, hStepAll⟩ := conResBarrierExact_and_vRef_step_bounds q hQD M_dir hM hDiv80k hMSize
  obtain ⟨N_bdUp, _, hBdUp⟩ := conUpBoundAt_of_not_win_and_post hM hDiv80k hMSize q hQD (conCg q) (conCg_ge_two q)
  obtain ⟨N_bdRes, _, hBdRes⟩ := conResBoundAt_of_not_win_and_post hM hDiv80k hMSize q hQD (conCg q) (conCg_ge_two q)
  -- `n`-independent constants via top-level opaque defs + abstract `C_con`/`C_stk1` (zero `Fintype.card` reduction!):
  have hUMaxPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hCJPos : 0 < cfConCJ M_dir q C_con C_stk1 := cfConCJ_pos M_dir q hCconPos.le C_stk1
  have hCQPos : 0 < cfConCQ M_dir q C_con C_stk1 cfConCrate := cfConCQ_pos M_dir q hCconPos.le C_stk1 cfConCrate_nonneg
  obtain ⟨N_cal, _, hCal⟩ := exists_N_conPost_calibrations_core q hCstk hcCellPos hCareaPos hCstep0 A_stk
    hCconPos (cfConCw_pos C_stk1) (cfConCselfGB_nonneg M_dir hCconPos.le hCstk1Pos.le)
    (cfConCG_nonneg q hCconPos.le C_stk1) hCJPos.le hCQPos.le
  -- Grazing calibration thresholds (`hCalGraz`):
  have hOneSubTolPos : 0 < (1 - certGloCoreRelTol) * c_cell := by
    have h1 := certGloCoreRelTol_le_quarter; nlinarith only [h1, hcCellPos]
  obtain ⟨N_g1, _, hNg1⟩ := exists_N_const_le_rpow (C := 48 / ((1 - certGloCoreRelTol) * c_cell))
    (δ := (9 / 100000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos)
  obtain ⟨N_g2, _, hNg2⟩ := exists_N_const_mul_log_pow_le_rpow (C := 48 / ((1 - certGloCoreRelTol) * c_cell))
    (δ := (8601 / 10000 : ℝ) * certEps0) (mul_pos (by norm_num) hEpsPos) 2
  obtain ⟨N_g3, _, hNg3⟩ := exists_N_const_le_rpow
    (C := (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) / 0.40)
    (δ := (999 / 10000 : ℝ) * certEps0 - p.eta1) (by linarith only [hEtaTiny, hEpsPos])
  let N_post : ℕ := max (max (max 100 N_qSl) (max N_det (max N_core N_base)))
    (max (max (max N_cal4 N_step) (max N_bdUp N_bdRes)) (max N_cal (max N_g1 (max N_g2 N_g3))))
  have h100_le : 100 ≤ N_post := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨N_post, h100_le, ?_⟩
  intro n hnGe hn3 hn N m_micro hm RB2 R_bdy spec μ
      rExtExtra rStop hCovGlo hCovExt hCovCon hCovAux hStk M hMLo hMHi r sgn hSgnM hPlLive Z
  have hn100 : 100 ≤ n := le_trans h100_le hnGe
  have hn8 : 8 ≤ n := le_trans (by decide : 8 ≤ 100) hn100
  have hnQSl : N_qSl ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hnGe
  have hnDet : N_det ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hnGe
  have hnCore : N_core ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnBase : N_base ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hnGe
  have hnCal4 : N_cal4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnStep : N_step ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnBdUp : N_bdUp ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnBdRes : N_bdRes ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hnGe
  have hnCal : N_cal ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnGe
  have hnG1 : N_g1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hnGe
  have hnG2 : N_g2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hnGe
  have hnG3 : N_g3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hnGe
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  -- Unpack all n-dependent deterministic calibrations:
  rcases hCoreCal n hnCore hn with ⟨hScaleSum, _, _⟩
  rcases hBase n hnBase hn with ⟨_, hActBase, hTgtLt1, hLineSum, hGeomAll⟩
  rcases hCal4 n hnCal4 hn with
    ⟨hR0RB2, hRB2_1, hRB2LeR, hRLeN, hmRB2LeN, _, hRB2Bound, _, _, hMomMicro, hMomBdy, _,
     hnSize, _, _, hCAreaLe, hAreaFinset, _, _, _, _, _, _, hRbdyLo, hRbdyHi, hLogRB2⟩
  rcases hCal n hnCal with
    ⟨hRB2Half, hLogSm, hK1Sm, hK2Sm, hThinRB2, hLogNRB2, hThinLe1, hCstk1Le, hCalJ, hMarginCal, hFreedCal⟩
  have hRB2Pos : 0 < RB2 := lt_of_lt_of_le Nat.zero_lt_one hRB2_1
  have hRB2RealPos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2Pos
  have hAreaAll : ∀ c : PaperRefinedCell p.R0,
      (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 →
      0 < polyArea p.R0 M_dir c ∧
      |polyArea p.R0 M_dir c * ((n : ℝ) ^ 2) / ((paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) - 1| ≤
        C_area / (n : ℝ) := fun c hcNE => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcNE)
    have hcMem : c ∈ paperRefinedCellFinset p.R0 M_dir := by
      have hEq : paperRefinedCellOfPt hn p.R0 M_dir v = c := (Finset.mem_filter.mp hv).2
      rw [← hEq]; exact paperRefinedCellOfPt_mem_finset hn p.R0 M_dir v
    exact hAreaFinset c hcMem hcNE
  have hQSlLo : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      ∀ j ≤ N, j ≤ paperRefinedCellExitTick n p.R0 c →
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 j c := fun c hcL j hjN hjEx => by
    have h1 := hQSlLive n hnQSl hn c hcL j hjN hjEx
    have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rw [hEq]; exact h1
  have hCalGraz :
      48 / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((9 / 100000 : ℝ) * certEps0) ∧
      16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell) ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) ∧
      (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (RB2 : ℝ) *
        ((n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0)) ≤ 0.40 := by
    refine ⟨hNg1 n hnG1, ?_, ?_⟩
    · have hMom3 : (extMomentOrder n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
        have h1 := extMomentOrder_le_sq_log_add_two hn3
        have hSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hLogGe1]
        linarith only [h1, hSq1]
      calc 16 * (extMomentOrder n : ℝ) / ((1 - certGloCoreRelTol) * c_cell)
          ≤ 16 * (3 * (Real.log (n : ℝ)) ^ 2) / ((1 - certGloCoreRelTol) * c_cell) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMom3 (by norm_num)) hOneSubTolPos.le
        _ = (48 / ((1 - certGloCoreRelTol) * c_cell)) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ ((8601 / 10000 : ℝ) * certEps0) := hNg2 n hnG2
    · have hRB2Le : (RB2 : ℝ) ≤ (n : ℝ) ^ p.eta1 := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      have hG3 := hNg3 n hnG3
      have hProd : (2 * ((paperRefinedCellFinset p.R0 M_dir).card : ℝ)) * (n : ℝ) ^ p.eta1 *
            (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) ≤ 0.40 := by
        have hExp : (n : ℝ) ^ p.eta1 * (n : ℝ) ^ (-(999 / 10000 : ℝ) * certEps0) =
            ((n : ℝ) ^ ((999 / 10000 : ℝ) * certEps0 - p.eta1))⁻¹ := by
          rw [← Real.rpow_add hnPos, ← Real.rpow_neg hnPos.le]; congr 1; ring
        rw [mul_assoc, hExp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hnPos _)]
        have hG3' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.40)).mp hG3
        linarith only [hG3']
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2Le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg hnPos.le _)) hProd
  -- `n`-dependent scalar envelopes matching `ConcreteConDrift`:
  let Q_min : ℝ := (1 / 2 : ℝ) * c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))
  let p_col_max : ℝ := (64 / (3 * c_cell)) * (2 / ((n : ℝ) * (RB2 : ℝ)) + 1 / ((n : ℝ) ^ 2)) +
    (64 / 3) * (extMomentOrder n : ℝ) / Q_min
  let M_4cyc : ℝ := (n : ℝ) ^ ((21 / 1000 : ℝ) * certEps0)
  let M_cone : ℝ := (n : ℝ) ^ ((14 / 1000 : ℝ) * certEps0)
  let R1_max : ℝ := p.Cdir / (n : ℝ)
  let H_sl_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
  let P_thin_max : ℝ := (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))
  let ε_area : ℝ := C_area / (n : ℝ)
  let c_Q : ℝ := egloCQ p q n
  let L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
  have hQPos : 0 < Q_min := mul_pos (mul_pos (by norm_num) hcCellPos) (Real.rpow_pos_of_pos hnPos _)
  have hCcellPow0 : 0 ≤ c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) := mul_nonneg hcCellPos.le (Real.rpow_nonneg hnPos.le _)
  have hCstk1_0 : 0 ≤ C_stk1 := hCstk1Pos.le
  have hDeriv0 : (0 : ℝ) ≤ certAlphaDiscDerivMax := by unfold certAlphaDiscDerivMax; norm_num
  have hLogDivN0 : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hLogPos.le hnPos.le
  have hLogSqDivRB2Pos : 0 < (Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ) := div_pos (sq_pos_of_pos hLogPos) hRB2RealPos
  have hLogDivRB2Pos : 0 < Real.log (n : ℝ) / (RB2 : ℝ) := div_pos hLogPos hRB2RealPos
  have hLogDivNRB20 : 0 ≤ Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := div_nonneg hLogPos.le (mul_nonneg hnPos.le hRB2RealPos.le)
  have hPcol0 : 0 ≤ p_col_max := add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hcCellPos.le)) (add_nonneg (div_nonneg (by norm_num) (mul_nonneg hnPos.le hRB2RealPos.le)) (div_nonneg zero_le_one (sq_nonneg _)))) (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hQPos.le)
  have hM40 : 0 ≤ M_4cyc := Real.rpow_nonneg hnPos.le _
  have hMcone0 : 0 ≤ M_cone := Real.rpow_nonneg hnPos.le _
  have hR10 : 0 ≤ R1_max := div_nonneg p.Cdir_pos.le hnPos.le
  have hHsl0 : 0 ≤ H_sl_max := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) hUMaxPos.le) p.eta1_pos.le) hDeriv0) zero_le_one) hLogDivN0
  have hPthin0 : 0 ≤ P_thin_max := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) hUMaxPos.le) p.eta1_pos.le) hDeriv0) hLogDivN0
  have hEpsArea0 : 0 ≤ ε_area := div_nonneg hCareaPos.le hnPos.le
  have hEpsAreaHalf : ε_area ≤ 1 / 2 := le_trans hCAreaLe (le_trans (min_le_left _ _) (by norm_num))
  have h2Exp0 : 0 ≤ 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := mul_nonneg (by norm_num) (Real.exp_pos _).le
  -- Effective stopping rule adding `ruleStateAborted` and `ruleZeroProbPrefix μ` (a.s. identical to `rStop`!):
  let rStopEff := orFailureRule (orFailureRule rStop ruleStateAborted) (ruleZeroProbPrefix μ)
  have hCovEmpty : ∀ k pref, ¬ rStop k pref → ¬ ruleGloOpenLower spec concreteEmptyThresh k pref :=
    fun k pref hNS => (hDet n hnDet hn k pref (hCovGlo k pref hNS)).2.1
  have hStopEqAS : ∀ ω, 0 < μ.prob ω → prefixStop rStopEff ω = prefixStop rStop ω := fun ω hProb => by
    dsimp only [rStopEff]
    rw [prefixStop_or_zeroProbPrefix_eq_of_prob_pos μ _ hProb,
        prefixStop_or_ruleStateAborted_eq_of_prob_pos spec rStop hCovEmpty ω hProb]
  -- Transfer `probOf` from `rStop` to `rStopEff`:
  have hProbTransfer : μ.probOf (fun ω => ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z () k ω) =
      μ.probOf (fun ω => ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) :=
    probOf_congr_of_prob_pos μ fun ω hProb => by simp only [hStopEqAS ω hProb]
  rw [hProbTransfer]
  -- Define per-`r` observable bad step predicate:
  let bad_r : ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) → Prop := fun j ω =>
    if hj : j < N then
      fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 ∨
      conBadBand1Lines j hj ω ∨
      (¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧ conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω)
    else False
  -- State-level invariant extraction on any `j < N` and `ω` with `j < prefixStop rStopEff ω`:
  have hGoodAtJ : ∀ (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      j < prefixStop rStopEff ω →
      let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj.le⟩
      let st := ω jF
      0 < prefixFiberProb μ jF (pathPrefix ω jF) ∧
      (∃ ω', pathPrefix ω' jF = pathPrefix ω jF ∧ 0 < μ.prob ω') ∧
      st.aborted = false ∧
      Disjoint st.openSet st.placed ∧
      (∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0) ∧
      (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc) ∧
      (∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        ∀ d : PaperBand1DirIdx p.R0,
          let l := band1LineOfPtDir d u
          (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone) ∧
      (∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1) ∧
      (∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ R1_max) ∧
      (∀ u ∈ st.openSet,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
        pThinOfState spec j st u ≤ P_thin_max) ∧
      (∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤
          C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j) ∧
      HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j st ∧
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j st ∧
      PreExtBoundAt hn M_dir RB2 j st ∧
      ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) ∧
      ¬ ruleGloEgloQ p hn M_dir RB2 c_Q jF (pathPrefix ω jF) ∧
      (∀ M', p.Maux ≤ M' → M' ≤ p.Mstk → ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con j st) ∧
      ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M hm (!sgn) j st := by
    intro j hj ω hjLtEff jF st
    have hPtJ : pathPrefix ω jF (Fin.last j) = st := by unfold pathPrefix; congr 1
    rcases exists_prob_pos_prefix_eq_of_lt_stop μ (orFailureRule rStop ruleStateAborted) hj.le hjLtEff with ⟨hFibJ, ω', hPrefEq, hProb'⟩
    have hStEq' : ω' jF = st := by
      have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
    have hNotEff : ¬ rStopEff jF (pathPrefix ω jF) :=
      not_rule_of_lt_prefixStop rStopEff ω hjLtEff jF le_rfl
    have hNotStop : ¬ rStop jF (pathPrefix ω jF) := fun h => hNotEff (Or.inl (Or.inl h))
    have hNotAb : st.aborted = false := by
      have h1 : ¬ ruleStateAborted jF (pathPrefix ω jF) := fun h => hNotEff (Or.inl (Or.inr h))
      unfold ruleStateAborted at h1; rw [hPtJ] at h1; exact Bool.eq_false_iff.mpr h1
    have hLtStop' : j < prefixStop rStop ω' := by
      have hLtEff' : j < prefixStop rStopEff ω' :=
        (decide_eq_decide.mp (prefixStop_gt_isMeasurable hj.le rStopEff ω ω'
          (pathFiltration_hist_eq_of_pathPrefix_eq hj.le hPrefEq.symm))).mp hjLtEff
      rwa [hStopEqAS ω' hProb'] at hLtEff'
    have hDisj : Disjoint st.openSet st.placed := by
      rw [← hStEq']; exact ((fullThreeBandKernel_stateInvariant_of_prob_pos spec ω' hProb').2.2 j hj.le).2.1
    have hNotGlo := hCovGlo jF (pathPrefix ω jF) hNotStop
    have hNotExt := hCovExt jF (pathPrefix ω jF) hNotStop
    have hNotCon := hCovCon jF (pathPrefix ω jF) hNotStop
    have hAux := hCovAux jF (pathPrefix ω jF) hNotStop
    rcases hDet n hnDet hn jF (pathPrefix ω jF) hNotGlo with ⟨hNotCore, hNotEmpty, hNotSlack, _⟩
    have hNotMacro : ¬ ruleGloMacroOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotCore (Or.inl h)
    have hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q jF (pathPrefix ω jF) :=
      fun h => hNotGlo (Or.inl (Or.inr (Or.inr (Or.inl h))))
    have hNotHS : ¬ ruleExtHighSlopeLineOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inl h)
    have hNot4C : ¬ ruleExtFourCycle p.R0 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inl (Or.inl h)))
    have hNotHaz : ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inl h)))
    have hNotCone : ¬ ruleExtConeJump p.R0 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotGrz : ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotSub : ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 165000 p.eta1 jF (pathPrefix ω jF) :=
      fun h => hNotExt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hNonempty : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
      intro c hc h0; apply hNotEmpty
      refine ⟨hj, c, hc, ?_⟩; rw [hPtJ, h0, Nat.cast_zero]; unfold concreteEmptyThresh; norm_num
    have hQGe : ∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := by
      intro c hc
      have hAbs : |((st.openSet ∩ spec.cellPts c).card : ℝ) -
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c| ≤
          certGloCoreRelTol * concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        by_contra hGt; push Not at hGt
        exact hNotMacro ⟨hj, c, hc, by rw [hPtJ]; exact hGt⟩
      have hQRefGe : c_cell * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c := by
        simpa only [p, certScheduleBaseActual_uMax] using (hActBase j hj c hc).2.1
      have hTolQ : certGloCoreRelTol ≤ 1 / 4 := certGloCoreRelTol_le_quarter
      have hLo := (abs_le.mp hAbs).1
      dsimp only [Q_min]; nlinarith only [hLo, hQRefGe, hTolQ, hCcellPow0]
    have hColHit : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max := by
      intro u v _ _ huv hHS
      have hC := not_ruleExtHighSlopeLineOpen_implies_colHit_le hn p.R0 M_dir RB2 hRB2Pos p.C0 165000 p.eta1
        hcCellPos hQPos jF hj (pathPrefix ω jF)
        (by simpa only [certScheduleBaseActual_uMax] using hNotCore) hNotHS
        (fun c hc => (hActBase j hj c hc).1)
        (fun c hc => by
          have h1 := (hActBase j hj c hc).2.1
          dsimp only [Q_min]; nlinarith only [h1, hCcellPow0])
        huv hHS
      dsimp only at hC; rw [hPtJ] at hC
      simpa only [spec, p, certScheduleBaseActual_uMax] using hC
    have hM4 : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        ((allFourCycleMidpoints p.R0 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc := by
      intro u v _ _ huv; by_contra hGt; push Not at hGt
      exact hNot4C ⟨u, v, huv, by rw [hPtJ]; exact hGt⟩
    have hCone : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet → u ≠ v →
        RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
        ∀ d : PaperBand1DirIdx p.R0,
          let l := band1LineOfPtDir d u
          (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone := by
      intro u v _ hvO huv hHS d
      have hC := card_band1Line_geomBlocked_le_of_not_coneJump hR0RB2 hNotCone (by rw [hPtJ]; exact hvO) huv hHS d
      dsimp only at hC ⊢; rwa [hPtJ] at hC
    have hSlackAll : ∀ l : PaperBand1LineIdx n p.R0, (st.lineState l).1 < 2 →
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
        spec.targetRate j l ≤ 1 ∧
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 := by
      intro l hlLt2
      have hHitLe : realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l := by
        by_contra hGt; push Not at hGt
        exact hNotSlack ⟨hj, l, by rw [hPtJ]; exact hlLt2, Or.inl (by rw [hPtJ]; exact hGt)⟩
      have hTgt : spec.targetRate j l < 1 := by
        simpa only [spec, p, certScheduleBaseActual_uMax] using hTgtLt1 j hj l
      exact ⟨hHitLe, hTgt.le, lt_of_le_of_lt hHitLe hTgt⟩
    have hR1Le : ∀ l : PaperBand1LineIdx n p.R0, spec.targetRate j l ≤ R1_max := fun l =>
      band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hj.le l.dirIdx _
    have hB3Pt : ∀ u ∈ st.openSet,
        |band3DelProb spec j st u -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))| ≤
          C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j := fun u hu => by
      have h1 := hStk.hB3Pt j hj ω' hLtStop' u (by rwa [hStEq'])
      rwa [hStEq'] at h1
    have hNotB2Line : ¬ ruleExtBand2LineBound (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 165000 p.eta1)
        p.R0 RB2 ((21 / 10 : ℝ) * 165000) jF (pathPrefix ω jF) :=
      not_ruleExtBand2Parts_implies_not_ruleExtBand2LineBound hn3 p.R0 M_dir RB2 p.R0_pos hcCellPos hcCellPos
        hCalGraz hGeomAll
        (fun t ht c' hc' =>
          ⟨by unfold concreteQRef concreteQRefGen concreteQHatGen; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hActBase t ht c' hc').1 (Real.exp_pos _).le,
           (hActBase t ht c' hc').2.1⟩)
        (by simpa only [p, certScheduleBaseActual_uMax] using hNotMacro) hNotGrz hNotSub
    have hSlAll : ∀ u ∈ st.openSet,
        band2DelProb spec j st u ≤ spec.hLowMax j ∧
        (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
        band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
        pThinOfState spec j st u ≤ P_thin_max := by
      intro u hu
      have hB2Lt := not_ruleExtBand2_implies_band2DelProb_lt_hLowMax (by omega : 1 < n) p.R0 M_dir RB2
        p.C0_pos (by norm_num : (0 : ℝ) < 165000) p.eta1_pos jF hj (pathPrefix ω jF) hNotB2Line hNotHaz u
      dsimp only at hB2Lt; rw [hPtJ] at hB2Lt
      have hB2Le : band2DelProb spec j st u ≤ spec.hLowMax j := by
        change band2DelProb (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1) j st u ≤
          concreteHLowMax p.C0 p.uMax p.eta1 n j
        simpa only [p, certScheduleBaseActual_uMax] using hB2Lt.le
      have hB2NN : 0 ≤ band2DelProb spec j st u :=
        (realHitProb_bounds (spec.A_cur j) (spec.pCell j) _ _ (spec.hp0 j) (spec.hpSum j).le).1
      have hPSubLe : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
        concretePSub_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hLowEq : spec.hLowMax j = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) := by
        change concreteHLowMax p.C0 p.uMax p.eta1 n j = _; unfold concreteHLowMax; ring
      have hLowPlusSub : spec.hLowMax j + spec.pSub j u ≤ P_thin_max := by
        have hEq : P_thin_max = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) +
            certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [P_thin_max]; ring
        rw [hEq, hLowEq]; exact add_le_add le_rfl hPSubLe
      have hEHi : egloEClock p n j ≤ (n : ℝ) ^ (-(p.eta1 / 8)) :=
        (egloEClock_bounds p (by omega : 1 < n) le_rfl hj.le).2.1
      have hB3ErrLe : C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * egloEClock p n j ≤
          Real.log (n : ℝ) / (n : ℝ) := by
        calc _ ≤ C_stk * (Real.log (n : ℝ)) ^ A_stk * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (-(p.eta1 / 8)) :=
              mul_le_mul_of_nonneg_left hEHi (mul_nonneg (mul_nonneg hCstk (pow_nonneg hLogPos.le _)) hLogDivN0)
          _ = (C_stk * (Real.log (n : ℝ)) ^ A_stk * (n : ℝ) ^ (-(p.eta1 / 8))) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ 1 * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hCstk1Le hLogDivN0
          _ = _ := one_mul _
      have hDerivLe := concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le u
      have hB3Le : band3DelProb spec j st u ≤ (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 := (abs_le.mp (hB3Pt u hu)).2
        have h2 := mul_le_mul_of_nonneg_right hDerivLe hLogDivN0
        have hEq : (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) =
            certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) := by ring
        linarith only [h1, h2, hB3ErrLe, hEq]
      have hThinLe : pThinOfState spec j st u ≤ P_thin_max := by
        unfold pThinOfState
        have hSub0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ hn p.R0 M_dir RB2 j u
        have hLow0 : 0 ≤ spec.hLowMax j := by
          rw [hLowEq]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) hUMaxPos.le) p.eta1_pos.le) hLogDivN0
        have hMaxLe : max 0 (spec.hLowMax j - band2DelProb spec j st u) ≤ spec.hLowMax j :=
          max_le hLow0 (by linarith only [hB2NN])
        split_ifs
        · exact le_trans (min_le_right _ _) (max_le hPthin0 (by linarith only [hMaxLe, hLowPlusSub]))
        · exact hPthin0
      refine ⟨hB2Le, by linarith only [hB2NN, hLowPlusSub, hThinLe1], ?_, hThinLe⟩
      have hEqH : H_sl_max = 20 * p.C0 * p.uMax * p.eta1 * (Real.log (n : ℝ) / (n : ℝ)) +
          (certAlphaDiscDerivMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [H_sl_max]; ring
      rw [hLowEq] at hB2Le; linarith only [hB2Le, hB3Le, hEqH]
    have hPostForWin := conPostTrack_for_win_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm jF (pathPrefix ω jF) hFibJ hNotCon
    have hConAll : ∀ M', p.Maux ≤ M' → M' ≤ p.Mstk → ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con j st := by
      intro M' hM'Lo hM'Hi
      by_cases hTop : M' = p.Mstk
      · rw [hTop, hCconEq]
        have hB := hBdRes n hnBdRes hn3 RB2 R_bdy m_micro D₀ hm jF (pathPrefix ω jF) hFibJ
          (fun h => hNotCon (Or.inr (Or.inr (Or.inl (Or.inl h))))) hPostForWin.2.1
        rwa [hPtJ] at hB
      · rw [hCconEq]
        have hB := hBdUp n hnBdUp hn3 RB2 R_bdy m_micro D₀ hm jF (pathPrefix ω jF) hFibJ
          (fun h => hNotCon (Or.inl h)) hPostForWin.1 M' hM'Lo (lt_of_le_of_ne hM'Hi hTop)
        rwa [hPtJ] at hB
    have hTrAll := conTrackAt_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm jF ω' hProb' (hPrefEq.symm ▸ hNotCon)
    have hTrack : ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M hm (!sgn) j st := by
      rw [← hStEq']
      have hCastTr : ∀ {M₁ M₂ : ℕ} {b : Bool}, M₁ = M₂ →
          ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M₂ hm b j (ω' jF) →
          ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M₁ hm b j (ω' jF) := by
        rintro _ _ _ rfl h; exact h
      cases sgn with
      | true =>
        change ConTrackAt q hn M_dir RB2 R_bdy m_micro D₀ M hm false j (ω' jF)
        by_cases hTop : M = p.Mstk
        · exact hCastTr hTop hTrAll.2.2.1
        · exact hTrAll.1 M hMLo (lt_of_le_of_ne hMHi hTop)
      | false =>
        rcases (hSgnM rfl).1 with hTop | hSub
        · exact hCastTr hTop hTrAll.2.1
        · exact hCastTr hSub hTrAll.2.2.2
    exact ⟨hFibJ, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hDisj, hNonempty, hQGe, hColHit, hM4, hCone,
      hSlackAll, hR1Le, hSlAll, hB3Pt,
      (by have h := hAux.1; rwa [hPtJ] at h), (by have h := hAux.2.2; rwa [hPtJ] at h),
      (by have h := hAux.2.1; rwa [hPtJ] at h), hNotHaz, hNotQ, hConAll, hTrack⟩
  -- Split crossing event by bad step vs good Freedman crossing:
  have hSplit :
      μ.probOf (fun ω => ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
      μ.probOf (fun ω => ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω) +
      μ.probOf (fun ω =>
        (∀ i < N, i < prefixStop rStopEff ω → ¬ bad_r i ω) ∧
        ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) := by
    refine le_trans (μ.probOf_mono ?_) (μ.probOf_or_le _ _)
    intro ω hCross
    by_cases hBad : ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω
    · exact Or.inl hBad
    · push Not at hBad; exact Or.inr ⟨hBad, hCross⟩
  -- Part A: Bad-step probability `≤ 2 * N * exp(-(ln n)^2)`:
  have hBadTail : μ.probOf (fun ω => ∃ i < N, i < prefixStop rStopEff ω ∧ bad_r i ω) ≤
      2 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hBound := probOf_exists_prefixStop_bad_le μ rStopEff bad_r (p_bad := 2 * Real.exp (-((Real.log (n : ℝ)) ^ 2)))
      h2Exp0 fun j hj ω hjLt => by
      rcases hGoodAtJ j hj ω hjLt with
        ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hDisj, hNonempty, _, _, _, _, _, _, hSlAll, _, hHS, hStk1, hPreExt, _, _, hConAll, _⟩
      have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
      rw [← condExp_eq_of_pathPrefix_eq hj.le μ _ hPrefEq]
      have hB1 : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if conBadBand1Lines j hj ω₁ then (1 : ℝ) else 0) ω' ≤
          Real.exp (-((Real.log (n : ℝ)) ^ 2)) :=
        condProb_conBadBand1Lines_le hn8 hM hDiv80k hMSize hnSize hj ω' hProb'
          (by rwa [hStEq']) (by rw [hStEq']; exact hNonempty)
      have hThin : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
            (fun ω₁ => if ¬ conResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
              conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' ≤
          Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
        by_cases hNotRetJ : ¬ conResRetired r j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩)
        · have hEqT : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if ¬ conResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' =
              μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' := by
            rw [← sub_eq_zero, ← finProb_condExp_sub]
            refine condExp_zero_of_fiber_zero μ _ j _ ω' fun ω₁ hH _ => ?_
            have hAtJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            rw [hAtJ]; simp [hNotRetJ]
          rw [hEqT]
          exact condProb_conBadThinStep_le hn8 hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
            hMLo hMHi hj hCstk1_0 hCconPos.le hPthin0
            ω' hProb' (by rwa [hStEq']) (by rwa [hStEq']) (by rw [hStEq']; exact hNonempty)
            (fun u hu => by rw [hStEq']; exact (hSlAll u (by rwa [← hStEq'])).2.2.2)
            (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hStEq']) (by rw [hStEq']; exact hConAll M hMLo hMHi)
            (fun c hcL hjEx => hQSlLo c hcL j hj.le hjEx) hMomMicro hMomBdy r hNotRetJ
        · have hZero : μ.condExp (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) j
              (fun ω₁ => if ¬ conResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ then (1 : ℝ) else 0) ω' = 0 := by
            refine condExp_zero_of_fiber_zero μ _ j _ ω' fun ω₁ hH _ => ?_
            have hAtJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ :=
              agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
            rw [hAtJ, if_neg (fun h => hNotRetJ h.1)]
          rw [hZero]; exact (Real.exp_pos _).le
      refine le_trans ?_ (le_trans (add_le_add hB1 hThin) (by rw [two_mul]))
      rw [← μ.condExp_add, ← sub_nonpos, ← finProb_condExp_sub]
      unfold FinProbSpace.condExp
      split_ifs with hFib0
      · exact le_rfl
      · refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω₁ _ => ?_)
          (by unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
        split_ifs with hH
        · by_cases hP1 : 0 < μ.prob ω₁
          · refine mul_nonpos_of_nonneg_of_nonpos hP1.le ?_
            have hTransPos : 0 < fullThreeBandTrans spec j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω₁ ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
              markovPathSpace_trans_pos_of_prob_pos (fullThreeBandKernel spec) _ hj hP1
            have hBadIff : bad_r j ω₁ ↔
                fullThreeBandTrans spec j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω₁ ⟨j + 1, Nat.succ_lt_succ hj⟩) = 0 ∨
                conBadBand1Lines j hj ω₁ ∨
                (¬ conResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧
                  conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁) := by
              dsimp only [bad_r]; rw [dif_pos hj]
            by_cases h1 : conBadBand1Lines j hj ω₁ <;>
              by_cases h2 : ¬ conResRetired r j (ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩) ∧ conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ <;>
              simp [hBadIff, hTransPos.ne', h1, h2]
          · have h0 : μ.prob ω₁ = 0 := le_antisymm (not_lt.mp hP1) (μ.prob_nonneg ω₁)
            rw [h0, zero_mul]
        · exact le_rfl
    linarith only [hBound]
  -- Part B: Good-step critical-window excursion Freedman bound `≤ N * exp(-(ln n)^2)`:
  let k_act := conResKAct (N := N) q r
  let W_crit : ℕ → ℝ := fun k' => conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k'
  let B_cap : ℕ → ℝ := fun k' => cfConCJ M_dir q C_con C_stk1 * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k'
  let ν_cap : ℕ → ℝ := fun k' => 2 * cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / (RB2 : ℝ)) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2
  have hFreed := stopped_criticalWindow_trunc_freedman_single μ
    (pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N) N
    (prefixStop rStopEff) (fun j hj => prefixStop_gt_isMeasurable hj.le rStopEff)
    (fun k ω => liftPrefixProc Z () k ω) (fun k hk => liftPrefixProc_isMeasurable Z () k hk)
    k_act (conResKAct_le_N q r) W_crit bad_r
    -- `hInit`:
    (fun ω hkActLt => by
      rcases exists_prob_pos_prefix_eq_of_lt_stop μ (orFailureRule rStop ruleStateAborted) (conResKAct_le_N q r) hkActLt with
        ⟨_, ω', hPrefEq, hProb'⟩
      have hNotEff := not_rule_of_lt_prefixStop rStopEff ω hkActLt ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ le_rfl
      have hNotCon := hCovCon ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ (pathPrefix ω _) (fun h => hNotEff (Or.inl (Or.inl h)))
      have hNotWin' : ¬ ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ (pathPrefix ω' _) ∧
          ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ (pathPrefix ω' _) ∧
          ¬ ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (p.Mstk - 1) ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ (pathPrefix ω' _) :=
        ⟨fun h => hNotCon (Or.inl (hPrefEq ▸ h)),
         fun h => hNotCon (Or.inr (Or.inr (Or.inl (Or.inl (hPrefEq ▸ h))))),
         fun h => hNotCon (Or.inr (Or.inr (Or.inl (Or.inr (hPrefEq ▸ h)))))⟩
      have hZeq : liftPrefixProc Z () k_act ω = liftPrefixProc Z () k_act ω' := by
        unfold liftPrefixProc; rw [dif_pos (conResKAct_le_N q r), dif_pos (conResKAct_le_N q r), hPrefEq]
      rw [hZeq]
      exact conResPostZProc_init_le_neg_wCrit q hQD hn3 hM hDiv80k hMSize hnSize hm hMLo hMHi r sgn hSgnM ω' hProb' hNotWin')
    B_cap ν_cap
    -- `hBPos`:
    (fun k' _ => mul_pos (mul_pos hCJPos hLogSqDivRB2Pos) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k'))
    -- `hνPos`:
    (fun k' _ => mul_pos (mul_pos (mul_pos (by norm_num) hCQPos) hLogDivRB2Pos)
      (sq_pos_of_pos (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k')))
    -- `hMargin`:
    (fun k' hk' => by
      have hk'N : k' ≤ N := (Finset.mem_Ico.mp hk').2.le
      have hVS := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q hn3 hM hDiv80k hMSize hnSize hm hMHi le_rfl hk'N r
      have hWPos := (conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hMHi hk'N r).1
      have hBLe : B_cap k' ≤ (1 / 2 : ℝ) * W_crit k' := by
        dsimp only [B_cap, W_crit]
        calc _ ≤ cfConCJ M_dir q C_con C_stk1 * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * (L_mult * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k') :=
              mul_le_mul_of_nonneg_left hVS (mul_nonneg hCJPos.le hLogSqDivRB2Pos.le)
          _ = (cfConCJ M_dir q C_con C_stk1 * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult) * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k' := by ring
          _ ≤ (1 / 2 : ℝ) * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k' := mul_le_mul_of_nonneg_right hMarginCal hWPos.le
      linarith only [hBLe, hWPos])
    -- `hSuperCrit`:
    (fun j hj hkActLt ω hjLt hZLo hZHi => by
      rcases hGoodAtJ j hj ω hjLt with
        ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hDisj, hNonempty, hQGe, hColHit, hM4, hCone,
         hSlackAll, hR1Le, hSlAll, hB3Pt, hHS, hStk1, hPreExt, hNotHaz, hNotQ, hConAll, hTrack⟩
      have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
      have hZeq : liftPrefixProc Z () j ω' = liftPrefixProc Z () j ω := by
        unfold liftPrefixProc; rw [dif_pos hj.le, dif_pos hj.le, hPrefEq]
      rw [← condExp_eq_of_pathPrefix_eq hj.le μ _ hPrefEq]
      rcases hCalJ j hj.le with ⟨hTolHalf, hErrPickLe, hSmallRemF, hSmallRemW⟩
      dsimp only [cfConCw, cfConCselfGB, cfConCG, cfConCsame, cfConCgbT, cfConCpin, cfConCex, cfConCW] at hSmallRemW
      exact condExp_conResPostZProc_le_zero q hQD hn8 hM hDiv80k hMSize hnSize hR0RB2 hRB2_1 hRB2LeR hRLeN
        hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi hMLo hMHi sgn r (fun h => (hSgnM h).2) hPlLive hj hkActLt
        hCstk1_0 hCconPos.le hQPos
        hPcol0 hM40 hMcone0
        hR10 hHsl0 hPthin0
        (mul_nonneg (mul_nonneg (mul_nonneg hCstk (pow_nonneg hLogPos.le _)) hLogDivN0) (egloEClock_pos _ _ _).le)
        (egloCQ_pos p q (by omega)).le hEpsArea0 hEpsAreaHalf
        hCstep0 ω' hProb' (by rwa [hStEq']) (by rwa [hStEq']) (by rw [hStEq']; exact hNonempty)
        (by rw [hStEq']; exact hQGe) (by rw [hStEq']; exact hColHit)
        (by rw [hStEq']; exact hM4) (by rw [hStEq']; exact hCone)
        (by rw [hStEq']; exact hSlackAll) hR1Le (by rw [hStEq']; exact hSlAll)
        (by rw [hStEq']; exact hB3Pt) (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hStEq'])
        (by rwa [hPrefEq]) (by rwa [hPrefEq]) hScaleSum hAreaAll (fun M' h1 h2 => by rw [hStEq']; exact hConAll M' h1 h2)
        (by rwa [hStEq']) (fun c hcL hjEx => hQSlLo c hcL j hj.le hjEx) hMomMicro hMomBdy
        (hStepAll n hnStep RB2 R_bdy m_micro D₀ M j hm hMHi r hkActLt hj hPlLive)
        hTolHalf hErrPickLe hSmallRemF hSmallRemW
        (by change -W_crit j < liftPrefixProc Z () j ω'; rw [hZeq]; exact hZLo)
        (by change liftPrefixProc Z () j ω' < 0; rw [hZeq]; exact hZHi))
    -- `hJumpGood`:
    (fun k' hk' j hj hk'j ω hjLt hNotBad => by
      have hkActLe : k_act ≤ k' := (Finset.mem_Ico.mp hk').1
      rcases hGoodAtJ j hj ω hjLt with
        ⟨hFibJ, _, hNotAb, hDisj, hNonempty, _, _, _, _, _, _, _, _, hHS, hStk1, hPreExt, hNotHaz, _, hConAll, _⟩
      dsimp only [bad_r] at hNotBad; rw [dif_pos hj] at hNotBad
      push Not at hNotBad
      rcases hNotBad with ⟨hTransNe0, hGoodB1, hGoodThinImp⟩
      have hTransPos : 0 < fullThreeBandTrans spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
        lt_of_le_of_ne ((fullThreeBandKernel spec).nonneg j _ _) (Ne.symm hTransNe0)
      rcases exists_prob_pos_next_of_prefix_and_trans_pos (fullThreeBandKernel spec) _ hj hFibJ hTransPos with
        ⟨ω₁, hPrefEq1, hProb1⟩
      have hStJ : ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        have h := congrFun hPrefEq1 ⟨j, Nat.lt_succ_of_le (Nat.le_succ j)⟩; simpa [pathPrefix] using h
      have hStJ1 : ω₁ ⟨j + 1, Nat.succ_lt_succ hj⟩ = ω ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
        have h := congrFun hPrefEq1 (Fin.last (j + 1)); simpa [pathPrefix] using h
      have hPrefEqJ : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ = pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ := by
        funext i; have h := congrFun hPrefEq1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩
        simpa [pathPrefix] using h
      have hDiffEq : liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω =
          liftPrefixProc Z () (j + 1) ω₁ - liftPrefixProc Z () j ω₁ := by
        simp only [liftPrefixProc, dif_pos (Nat.succ_le_of_lt hj), dif_pos hj.le, hPrefEq1, hPrefEqJ]
      rw [hDiffEq]
      by_cases hNotRetJ : ¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
      · have hGoodB1' : ¬ conBadBand1Lines j hj ω₁ := by
          unfold conBadBand1Lines at hGoodB1 ⊢; rwa [hStJ, hStJ1]
        have hGoodThin' : ¬ conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω₁ := by
          have hGT := hGoodThinImp hNotRetJ
          unfold conBadThinStep at hGT ⊢; rwa [hStJ, hStJ1]
        dsimp only [B_cap]; rw [cfConCJ_eq M_dir q C_con C_stk1]
        exact conResPostZProc_jump_cap_on_good q hQD hn8 hM hDiv80k hMSize hnSize hLogSm hK1Sm hK2Sm
          hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi hLogRB2 hMLo hMHi sgn r
          hkActLe hk'j hj hCstk1_0 hCconPos.le hPthin0
          hThinRB2 hLogNRB2 ω₁ hProb1 (by rwa [hStJ]) (by rwa [hStJ]) (by rw [hStJ]; exact hNonempty)
          (by rwa [hStJ]) (by rwa [hStJ]) (by rwa [hStJ]) (by rwa [hPrefEqJ]) (by rw [hStJ]; exact hConAll M hMLo hMHi)
          (fun c hcL hjEx => hQSlLo c hcL j hj.le hjEx) hMomMicro hMomBdy hGoodB1' hGoodThin'
      · push Not at hNotRetJ
        rw [(conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn).2.2 j hj ω₁ (le_trans hkActLe hk'j), if_neg]
        · exact mul_nonneg (mul_nonneg hCJPos.le hLogSqDivRB2Pos.le) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k').le
        · rintro ⟨_, hLtRet⟩
          have hNR := not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω₁ hLtRet ⟨j, Nat.lt_succ_of_le hj.le⟩ (Nat.le_succ j)
          unfold conResFullRetireRule at hNR
          have hLast : pathPrefix ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = ω₁ ⟨j, Nat.lt_succ_of_le hj.le⟩ := by unfold pathPrefix; congr 1
          rw [hLast, hStJ] at hNR; exact hNR hNotRetJ)
    -- `hQuad`:
    (fun k' hk' k hkN ω => by
      have hkActLe : k_act ≤ k' := (Finset.mem_Ico.mp hk').1
      refine le_trans (Finset.sum_le_sum
        (g := fun _ => cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2)
        fun j hjR => ?_) ?_
      · split_ifs with hAct
        · have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hjR) hkN
          have hk'j : k' ≤ j := by omega
          rcases hGoodAtJ j hjN ω hAct.2.1 with
            ⟨_, ⟨ω', hPrefEq, hProb'⟩, hNotAb, hDisj, hNonempty, _, _, _, _, hSlackAll, hR1Le, hSlAll, _,
             hHS, hStk1, hPreExt, hNotHaz, hNotQ, hConAll, _⟩
          have hStEq' : ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ := by
            have h := congrFun hPrefEq (Fin.last j); simpa [pathPrefix] using h
          rw [← condExp_eq_of_pathPrefix_eq hjN.le μ _ hPrefEq]
          rcases hCalJ j hjN.le with ⟨hTolHalf, hErrPickLe, _, _⟩
          have hRatesLe : R1_max ≤ cfConCrate * (Real.log (n : ℝ) / (n : ℝ)) ∧
              H_sl_max ≤ cfConCrate * (Real.log (n : ℝ) / (n : ℝ)) ∧
              P_thin_max ≤ cfConCrate * (Real.log (n : ℝ) / (n : ℝ)) := by
            have hC1 : p.Cdir ≤ cfConCrate := cfConCrate_ge_Cdir
            have hC2 : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + 1 ≤ cfConCrate := cfConCrate_ge_deriv
            refine ⟨?_, mul_le_mul_of_nonneg_right hC2 hLogDivN0, ?_⟩
            · dsimp only [R1_max]
              calc p.Cdir / (n : ℝ) ≤ p.Cdir * (Real.log (n : ℝ) / (n : ℝ)) := by
                    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith only [p.Cdir_pos, hLogGe1]) hnPos.le
                _ ≤ cfConCrate * (Real.log (n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hC1 hLogDivN0
            · dsimp only [P_thin_max]; exact mul_le_mul_of_nonneg_right (by linarith only [hC2]) hLogDivN0
          rw [cfConCQ_eq M_dir q C_con C_stk1 cfConCrate]
          exact conResPostZProc_quadVar_step_le q hQD hn8 hM hDiv80k hMSize hnSize hLogSm hK1Sm hK2Sm
            hR0RB2 hRB2_1 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi hLogRB2 hMLo hMHi sgn r
            hkActLe hk'j hjN hCstk1_0 hCconPos.le hR10 hHsl0 hPthin0
            (egloCQ_pos p q (by omega)).le hEpsArea0 hEpsAreaHalf
            cfConCrate_ge_one hRatesLe hLogNRB2 hTolHalf hErrPickLe ω' hProb' (by rwa [hStEq']) (by rwa [hStEq'])
            (by rw [hStEq']; exact hNonempty) hR1Le
            (fun u hu => by rw [hStEq']; exact ⟨(hSlAll u (by rwa [← hStEq'])).2.2.1, (hSlAll u (by rwa [← hStEq'])).2.2.2⟩)
            (fun l hl => by rw [hStEq']; exact (hSlackAll l (by rwa [← hStEq'])).1)
            (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hStEq']) (by rwa [hPrefEq]) (by rwa [hPrefEq])
            hScaleSum hAreaAll (by rw [hStEq']; exact hConAll M hMLo hMHi)
            (fun c hcL hjEx => hQSlLo c hcL j hjN.le hjEx) hMomMicro hMomBdy
        · exact mul_nonneg (mul_nonneg hCQPos.le hLogDivNRB20) (sq_nonneg _)
      · have hKLe2n : (k : ℝ) ≤ 2 * (n : ℝ) := by
          have h1 : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
          have hCM0 : (0 : ℝ) ≤ certMass := by unfold certMass; norm_num
          have h2 : (N : ℝ) ≤ certMass * (n : ℝ) := Nat.floor_le (mul_nonneg hCM0 hnPos.le)
          have h3 : certMass ≤ 2 := by unfold certMass; norm_num
          nlinarith only [h1, h2, h3, hnPos]
        calc (∑ _j ∈ Finset.range k, cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2)
            = (k : ℝ) * (cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ)) * (cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2) :=
              mul_le_mul_of_nonneg_right hKLe2n (mul_nonneg (mul_nonneg hCQPos.le hLogDivNRB20) (sq_nonneg _))
          _ = ν_cap k' := by
              dsimp only [ν_cap]
              have hCancel : (2 * (n : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) = 2 * (Real.log (n : ℝ) / (RB2 : ℝ)) := by
                field_simp [hnPos.ne', hRB2RealPos.ne'] <;> ring
              calc (2 * (n : ℝ)) * (cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2)
                  = cfConCQ M_dir q C_con C_stk1 cfConCrate * ((2 * (n : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2 := by ring
                _ = cfConCQ M_dir q C_con C_stk1 cfConCrate * (2 * (Real.log (n : ℝ) / (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2 := by rw [hCancel]
                _ = 2 * cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / (RB2 : ℝ)) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2 := by ring)
  -- Bound each Freedman summand by `exp(-(ln n)^2)`:
  have hFreedSum :
      (∑ k' ∈ Finset.Ico k_act N,
        Real.exp (-((W_crit k' - B_cap k') ^ 2 / (2 * (ν_cap k' + (W_crit k' - B_cap k') * B_cap k' / 3))))) ≤
      (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hEach : ∀ k' ∈ Finset.Ico k_act N,
        Real.exp (-((W_crit k' - B_cap k') ^ 2 / (2 * (ν_cap k' + (W_crit k' - B_cap k') * B_cap k' / 3)))) ≤
        Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun k' hk' => by
      have hk'N : k' ≤ N := (Finset.mem_Ico.mp hk').2.le
      have hVS := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q hn3 hM hDiv80k hMSize hnSize hm hMHi le_rfl hk'N r
      have hWPos := (conResWCrit_compare_full (RB2 := RB2) (R_bdy := R_bdy) q hQD hn3 hM hDiv80k hMSize hnSize hm hMHi hk'N r).1
      have hBPos : 0 < B_cap k' := mul_pos (mul_pos hCJPos hLogSqDivRB2Pos) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k')
      have hνPos : 0 < ν_cap k' := mul_pos (mul_pos (mul_pos (by norm_num) hCQPos) hLogDivRB2Pos)
        (sq_pos_of_pos (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k'))
      have hBLe : B_cap k' ≤ (cfConCJ M_dir q C_con C_stk1 * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * L_mult) * W_crit k' := by
        dsimp only [B_cap, W_crit]
        calc _ ≤ cfConCJ M_dir q C_con C_stk1 * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * (L_mult * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k') :=
              mul_le_mul_of_nonneg_left hVS (mul_nonneg hCJPos.le hLogSqDivRB2Pos.le)
          _ = _ := by ring
      have hBHalf : B_cap k' ≤ (1 / 2 : ℝ) * W_crit k' :=
        le_trans hBLe (mul_le_mul_of_nonneg_right hMarginCal hWPos.le)
      have hνLe : ν_cap k' ≤ (2 * cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / (RB2 : ℝ)) * L_mult ^ 2) * (W_crit k') ^ 2 := by
        dsimp only [ν_cap, W_crit]
        have hSq := pow_le_pow_left₀ (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r k').le hVS 2
        rw [mul_pow] at hSq
        calc _ ≤ 2 * cfConCQ M_dir q C_con C_stk1 cfConCrate * (Real.log (n : ℝ) / (RB2 : ℝ)) * (L_mult ^ 2 * (conResWCrit q hn M_dir RB2 R_bdy hm D₀ r k') ^ 2) :=
              mul_le_mul_of_nonneg_left hSq (mul_nonneg (mul_nonneg (by norm_num) hCQPos.le) hLogDivRB2Pos.le)
          _ = _ := by ring
      exact cf_freed_summand_le hWPos hBPos hνPos hBLe hBHalf hνLe hFreedCal
    have hCard : ((Finset.Ico k_act N).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (by rw [Nat.card_Ico]; exact Nat.sub_le N k_act) le_rfl
    calc _ ≤ ∑ _k' ∈ Finset.Ico k_act N, Real.exp (-((Real.log (n : ℝ)) ^ 2)) := Finset.sum_le_sum hEach
      _ = ((Finset.Ico k_act N).card : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  have hFreed' : μ.probOf (fun ω =>
      (∀ i < N, i < prefixStop rStopEff ω → ¬ bad_r i ω) ∧
      ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStopEff ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
      (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := le_trans hFreed hFreedSum
  linarith only [hSplit, hBadTail, hFreed']

/-- **UNIFIED SINGLE-INDEX POST-ACTIVATION FREEDMAN DISCHARGE (`probOf_conResPost_single_cross_le`)**:
    For EVERY `M ∈ [p.Maux, p.Mstk]`, EVERY `r : ConResIdx ... M` with live placed slots, and
    EVERY valid sign (`sgn = true` for `M < p.Mstk`, `sgn ∈ {true, false}` for `M = p.Mstk`),
    proves `ℙ(∃ k ≤ N, k_act < k ∧ k ≤ prefixStop rStop ∧ 0 ≤ Z_{r, sgn}(k)) ≤ 3 * N * exp(-(ln n)^2)`! -/
theorem probOf_conResPost_single_cross_le
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    {C_stk : ℝ} (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    ∃ N_post : ℕ, 100 ≤ N_post ∧ ∀ n ≥ N_post, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref) →
        (∀ k pref, ¬ rStop k pref →
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
          PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) ∧
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k.1 (pref (Fin.last k.1))) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        ∀ {M : ℕ}, p.Maux ≤ M → M ≤ p.Mstk →
        ∀ (r : ConResIdx n p.R0 M_dir m_micro D₀ M) (sgn : Bool),
          (sgn = false → (M = p.Mstk ∨ M = p.Mstk - 1) ∧ 3 * p.Maux + 4 ≤ r.pathLen) →
          (∀ i ∈ r.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) →
          let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
          μ.probOf (fun ω =>
              ∃ k ≤ N, conResKAct (N := N) q r < k ∧ k ≤ prefixStop rStop ω ∧ 0 ≤ liftPrefixProc Z () k ω) ≤
            3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ (2 : ℕ))) := by
  intro p D C_con C_stk1
  have hCconPos : 0 < C_con := by dsimp only [C_con]; exact add_pos_of_nonneg_of_pos (pow_nonneg (by norm_num : (0 : ℝ) ≤ 330000) p.Mstk) zero_lt_two
  have hCstk1Pos : 0 < C_stk1 := by dsimp only [C_stk1]; exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 28) (pow_pos zero_lt_two (2 * D))) hCconPos
  exact probOf_conResPost_single_cross_le_core hM hDiv80k hMSize q hQD hNqSl3 hQSlLive hCstk A_stk rfl hCconPos hCstk1Pos

/-! ### 5. Master `ruleConFullActual` Tail Bound & Complete `I_con` First-Failure Discharge -/

/-- Explicit vanishing tail bound for the COMPLETE actual `I_con` (`E_con^+` + `E_con`) stopping rule
    `ruleConFullActual`! -/
noncomputable def conFullActualTailBound (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  conUpWinActualTailBound M_dir D₀ q n +
  2 * conResWinActualTailBound M_dir D₀ q n +
  (2 * (((p.Mstk - p.Maux : ℕ) : ℝ) + 4) * C_con_win) * ((n : ℝ) ^ (10 : ℕ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))

/-- `conFullActualTailBound M_dir D₀ q n → 0` as `n → ∞`! -/
theorem conFullActualTailBound_tendsto_zero (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    Tendsto (conFullActualTailBound M_dir D₀ q) atTop (nhds 0) := by
  unfold conFullActualTailBound
  dsimp only
  have h1 := conUpWinActualTailBound_tendsto_zero M_dir D₀ q
  have h2 := (conResWinActualTailBound_tendsto_zero M_dir D₀ q).const_mul 2
  rw [mul_zero] at h2
  have h3 := tendsto_poly_mul_exp_neg_sq_log_zero
    (2 * (((certScheduleBaseActual.Mstk - certScheduleBaseActual.Maux : ℕ) : ℝ) + 4) *
      (9 * ((2 : ℝ) ^ certScheduleBaseActual.Mstk * (((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) *
        (1 + (D₀ : ℝ) ^ 2) * (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (5 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1))) 10
  simpa only [add_zero] using (h1.add h2).add h3

set_option maxHeartbeats 800000 in
/-- **MASTER COMPLETE ACTUAL `I_con` FIRST-FAILURE TAIL (`concretePaperSpecFull_conFullActual_tail_discharged`)**:
    Discharges ALL FOUR components of `ruleConFullActual`:
    1. `ruleConUpWinActual` (`E_con^+` activation window, via `ConcreteConSeqDischarge`),
    2. `ruleConUpPostActual` (`E_con^+` post-activation martingale, via `probOf_conResPost_single_cross_le`),
    3. `ruleConResWinActual` (`E_con` activation window, via `ConcreteConSeqDischarge`),
    4. `ruleConResPostActual` (`E_con` post-activation two-sided martingale, via `probOf_conResPost_single_cross_le`),
    with explicit vanishing tail bound `conFullActualTailBound M_dir D₀ q n → 0`! -/
theorem concretePaperSpecFull_conFullActual_tail_discharged
    {M_dir D₀ : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c)
    {C_stk : ℝ} (hCstk : 0 ≤ C_stk) (A_stk : ℕ) :
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    let C_con : ℝ := (330000 : ℝ) ^ p.Mstk + 2
    let C_stk1 : ℝ := 28 * (2 : ℝ) ^ (2 * D) * C_con
    ∃ N_con : ℕ, 100 ≤ N_con ∧ ∀ n ≥ N_con, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM p n
      let hm : 0 < m_micro := egloMicroGridM_pos p n
      let RB2 := Nat.floor ((n : ℝ) ^ p.eta1)
      let R_bdy := Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
      let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
      ∀ (rExtExtra rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N),
        (∀ k pref, ¬ rStop k pref → ¬ ruleGloFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleExtActual hn p.R0 M_dir RB2 p.C0 p.eta1 rExtExtra k pref) →
        (∀ k pref, ¬ rStop k pref → ¬ ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q k pref) →
        (∀ k pref, ¬ rStop k pref →
          ¬ ruleExtBand1LineEarlyLower p.R0 γ k pref ∧
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
          PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1)) ∧
          StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k.1 (pref (Fin.last k.1))) →
        EgloRSDepth1StkBound hn3 M_dir RB2 D₀ C_stk A_stk rStop →
        μ.probOf (fun ω =>
            prefixStop (ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ N ∧
            prefixStop (ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
          conFullActualTailBound M_dir D₀ q n := by
  intro p D γ C_con C_stk1
  have hQSlLiveN : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c :=
    fun n hnGe hn c hcL k _ hkEx => hQSlLive n hnGe hn c hcL k hkEx
  obtain ⟨N_det, _, hDet⟩ := exists_N_gloFull_deterministic (D₀ := D₀) hM hDiv80k hMSize q hNqSl3 hQSlLiveN
  obtain ⟨_, _, N_cal4, _, _, _, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_bdUp, _, hBdUp⟩ := conUpBoundAt_of_not_win_and_post hM hDiv80k hMSize q hQD (conCg q) (conCg_ge_two q)
  obtain ⟨N_upWin, _, hUpWin⟩ := concretePaperSpecFull_conUpWinActual_tail_discharged hM hDiv80k hMSize q hQD D₀ (conCg q) (conCg_ge_two q)
  obtain ⟨N_resWin, _, hResWin⟩ := concretePaperSpecFull_conResWinActual_tail_discharged hM hDiv80k hMSize q hQD D₀ (conCg q) (conCg_ge_two q)
  obtain ⟨N_post, _, hPost⟩ := probOf_conResPost_single_cross_le hM hDiv80k hMSize q hQD hNqSl3 hQSlLiveN hCstk A_stk
  let N_con : ℕ := max (max (max 100 N_qSl) (max N_det N_cal4)) (max (max N_bdUp N_upWin) (max N_resWin N_post))
  refine ⟨N_con, by omega, ?_⟩
  intro n hnGe hn3 hn N m_micro hm RB2 R_bdy spec μ
      rExtExtra rStop hCovGlo hCovExt hCovCon hCovAux hStk
  have hn100 : 100 ≤ n := by omega
  have hnQSl : N_qSl ≤ n := by omega
  have hnDet : N_det ≤ n := by omega
  have hnCal4 : N_cal4 ≤ n := by omega
  have hnBdUp : N_bdUp ≤ n := by omega
  have hnUpWin : N_upWin ≤ n := by omega
  have hnResWin : N_resWin ≤ n := by omega
  have hnPost : N_post ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) :=
    (hCal4 n hnCal4 hn).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQSlLo : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c := fun c hcL k hkEx => by
    have h1 := hQSlLive n hnQSl hn c hcL k hkEx
    have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rw [hEq]; exact h1
  -- Decompose `ruleConFullActual`:
  let rUpWin := ruleConUpWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q
  let rUpPost := ruleConUpPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q
  let rResWinTop := ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk
  let rResWinSub := ruleConResWinActual hn M_dir RB2 R_bdy m_micro D₀ hm q (p.Mstk - 1)
  let rResPostTop := ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q p.Mstk
  let rResPostSub := ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q (p.Mstk - 1)
  have hUnion4 :
      μ.probOf (fun ω => prefixStop (ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ N ∧
          prefixStop (ruleConFullActual hn M_dir RB2 R_bdy m_micro D₀ hm q) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop rUpWin ω ≤ N ∧ prefixStop rUpWin ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rUpPost ω ≤ N ∧ prefixStop rUpPost ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rResWinTop ω ≤ N ∧ prefixStop rResWinTop ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rResWinSub ω ≤ N ∧ prefixStop rResWinSub ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rResPostTop ω ≤ N ∧ prefixStop rResPostTop ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rResPostSub ω ≤ N ∧ prefixStop rResPostSub ω ≤ prefixStop rStop ω) := by
    change μ.probOf (fun ω =>
        prefixStop (orFailureRule rUpWin (orFailureRule rUpPost (orFailureRule (orFailureRule rResWinTop rResWinSub) (orFailureRule rResPostTop rResPostSub)))) ω ≤ N ∧
        prefixStop (orFailureRule rUpWin (orFailureRule rUpPost (orFailureRule (orFailureRule rResWinTop rResWinSub) (orFailureRule rResPostTop rResPostSub)))) ω ≤ prefixStop rStop ω) ≤ _
    have h1 := probOf_prefixStop_or_firstFailure_le μ rUpWin (orFailureRule rUpPost (orFailureRule (orFailureRule rResWinTop rResWinSub) (orFailureRule rResPostTop rResPostSub))) rStop
    have h2 := probOf_prefixStop_or_firstFailure_le μ rUpPost (orFailureRule (orFailureRule rResWinTop rResWinSub) (orFailureRule rResPostTop rResPostSub)) rStop
    have h3 := probOf_prefixStop_or_firstFailure_le μ (orFailureRule rResWinTop rResWinSub) (orFailureRule rResPostTop rResPostSub) rStop
    have h4 := probOf_prefixStop_or_firstFailure_le μ rResWinTop rResWinSub rStop
    have h5 := probOf_prefixStop_or_firstFailure_le μ rResPostTop rResPostSub rStop
    linarith only [h1, h2, h3, h4, h5]
  -- Guard `rStop` by `ruleZeroProbPrefix μ` (a.s. identical!) so `ConcreteConSeqDischarge` receives `0 < prefixFiberProb`:
  let rStopZ := orFailureRule rStop (ruleZeroProbPrefix μ)
  have hStopZEq : ∀ r' : FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) N,
      μ.probOf (fun ω => prefixStop r' ω ≤ N ∧ prefixStop r' ω ≤ prefixStop rStop ω) =
      μ.probOf (fun ω => prefixStop r' ω ≤ N ∧ prefixStop r' ω ≤ prefixStop rStopZ ω) := fun r' =>
    probOf_congr_of_prob_pos μ fun ω hProb => by
      dsimp only [rStopZ]; rw [prefixStop_or_zeroProbPrefix_eq_of_prob_pos μ rStop hProb]
  have hFibOfNotZ : ∀ j pref, ¬ rStopZ j pref → ¬ rStop j pref ∧ 0 < prefixFiberProb μ j pref := fun j pref hNZ => by
    refine ⟨fun h => hNZ (Or.inl h), ?_⟩
    have hNe : prefixFiberProb μ j pref ≠ 0 := fun h0 => hNZ (Or.inr h0)
    have hNN : 0 ≤ prefixFiberProb μ j pref := by unfold prefixFiberProb; exact Finset.sum_nonneg fun _ _ => μ.prob_nonneg _
    exact lt_of_le_of_ne hNN hNe.symm
  have hCovGloZ : ∀ j pref, ¬ rStopZ j pref →
      ¬ ruleGloCore hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
      ¬ ruleGloEgloQ p hn M_dir RB2 (egloCQ p q n) j pref ∧
      ¬ ruleGloBand1LineOpenTrack hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref := fun j pref hNZ => by
    have hGlo := hCovGlo j pref (hFibOfNotZ j pref hNZ).1
    exact ⟨(hDet n hnDet hn j pref hGlo).1,
      fun h => hGlo (Or.inl (Or.inr (Or.inr (Or.inl h)))),
      fun h => hGlo (Or.inl (Or.inr (Or.inl h)))⟩
  -- (1) `rUpWin` tail via `concretePaperSpecFull_conUpWinActual_tail_discharged`:
  have hT1 : μ.probOf (fun ω => prefixStop rUpWin ω ≤ N ∧ prefixStop rUpWin ω ≤ prefixStop rStop ω) ≤
      conUpWinActualTailBound M_dir D₀ q n := by
    rw [hStopZEq rUpWin]
    exact hUpWin n hnUpWin hn rStopZ hQSlLo hCovGloZ
      (fun j pref hNZ => by
        have hA := hCovAux j pref (hFibOfNotZ j pref hNZ).1
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩)
      (fun j pref hNZ =>
        (conPostTrack_for_win_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm j pref
          (hFibOfNotZ j pref hNZ).2 (hCovCon j pref (hFibOfNotZ j pref hNZ).1)).1)
  -- (3a) & (3b) `rResWinTop` (`M = p.Mstk`) & `rResWinSub` (`M = p.Mstk - 1`) tails via `concretePaperSpecFull_conResWinActual_tail_discharged`:
  have hCovExtForResWin : ∀ (j : Fin (N + 1)) (pref : Fin (j.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)),
      ¬ rStopZ j pref →
      ¬ ruleExtBand1LineEarlyLower p.R0 γ j pref ∧
      ¬ ruleExtBand2Hazard p.R0 RB2 p.C0 p.eta1 j pref ∧
      ¬ ruleExtBand2SubstOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
      ¬ ruleExtBand2CornerGrazing hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j pref ∧
      HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm j.1 (pref (Fin.last j.1)) ∧
      PreExtBoundAt hn M_dir RB2 j.1 (pref (Fin.last j.1)) ∧
      StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 j.1 (pref (Fin.last j.1)) ∧
      (∀ M', p.Maux ≤ M' → M' < p.Mstk →
        ConTierBoundAt hn M_dir RB2 R_bdy m_micro D₀ M' hm C_con j.1 (pref (Fin.last j.1))) := fun j pref hNZ => by
    rcases hFibOfNotZ j pref hNZ with ⟨hNS, hFibJ⟩
    have hA := hCovAux j pref hNS
    have hE := hCovExt j pref hNS
    have hNC := hCovCon j pref hNS
    have hP := conPostTrack_for_win_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm j pref hFibJ hNC
    exact ⟨hA.1, fun h => hE (Or.inr (Or.inr (Or.inl h))),
      fun h => hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [p] at h; rwa [certScheduleBaseActual_uMax] at h))))))),
      fun h => hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [p] at h; rwa [certScheduleBaseActual_uMax] at h)))))),
      hA.2.1, hA.2.2.1, hA.2.2.2,
      hBdUp n hnBdUp hn3 RB2 R_bdy m_micro D₀ hm j pref hFibJ (fun h => hNC (Or.inl h)) hP.1⟩
  have hT3a : μ.probOf (fun ω => prefixStop rResWinTop ω ≤ N ∧ prefixStop rResWinTop ω ≤ prefixStop rStop ω) ≤
      conResWinActualTailBound M_dir D₀ q n := by
    rw [hStopZEq rResWinTop]
    exact hResWin n hnResWin hn rStopZ hQSlLo hCovGloZ hCovExtForResWin
      (by dsimp only [p]; unfold ScheduleBase.Mstk; omega) le_rfl
      (fun j pref hNZ r _ =>
        (conPostTrack_for_win_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm j pref
          (hFibOfNotZ j pref hNZ).2 (hCovCon j pref (hFibOfNotZ j pref hNZ).1)).2.1 r)
  have hT3b : μ.probOf (fun ω => prefixStop rResWinSub ω ≤ N ∧ prefixStop rResWinSub ω ≤ prefixStop rStop ω) ≤
      conResWinActualTailBound M_dir D₀ q n := by
    rw [hStopZEq rResWinSub]
    exact hResWin n hnResWin hn rStopZ hQSlLo hCovGloZ hCovExtForResWin
      (by dsimp only [p]; unfold ScheduleBase.Mstk; omega) (Nat.sub_le _ _)
      (fun j pref hNZ =>
        (conPostTrack_for_win_of_not_conFullActual q hQD hn3 hM hDiv80k hMSize hnSize hm j pref
          (hFibOfNotZ j pref hNZ).2 (hCovCon j pref (hFibOfNotZ j pref hNZ).1)).2.2)
  -- Cardinality helpers for `(2)` and `(4)`:
  let C_con_win : ℝ := 9 *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  have hBase0 : (0 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (sq_nonneg _))) (Nat.cast_nonneg _)
  have hCconWin0 : 0 ≤ C_con_win :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hBase0 _))) (pow_nonneg (by norm_num) _)
  have h3NExp0 : 0 ≤ 3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) :=
    le_trans (Nat.floor_le (mul_nonneg (by unfold certMass; norm_num) hnPos.le))
      (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
  have hPerM : ∀ M ≤ p.Mstk, (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ) ≤ (C_con_win / 3) * (n : ℝ) ^ 9 := by
    intro M hMLe
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hMicroLe : (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 (div_nonneg p.eta1_pos.le (by norm_num))
      have hC := (Nat.ceil_lt_add_one (Real.rpow_nonneg hnPos.le (p.eta1 / 3))).le
      dsimp only [m_micro]; unfold egloMicroGridM
      by_cases hM1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))
      · rw [max_eq_right hM1]; linarith only [h1, hC]
      · rw [max_eq_left (by omega)]; push_cast; linarith only [h1]
    have hPowMicro : ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * M + 1) ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by
      have hOneM : (1 : ℝ) + (m_micro : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
        have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
              show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
          linarith only [h1]
        have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := Real.one_le_rpow hn1 (mul_nonneg (by norm_num) p.eta1_pos.le)
        linarith only [hSq, hGe1]
      have hExpLe1 : ((2 / 3 : ℝ) * p.eta1) * ((2 * M + 1 : ℕ) : ℝ) ≤ 1 := by
        have hC3 := p.C3_mul_Vmax_sq_mul_eta1_le
        have hC3Ge := p.C3_ge_400
        have hEps1 := p.heps0_lt1
        have hVGe : ((2 * M + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by
          have h1 : 2 * M + 1 ≤ p.Vmax := by unfold ScheduleBase.Vmax; omega
          have h2 : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (by have := p.Vmax_ge_86; omega : 1 ≤ p.Vmax)
          have h3 : ((2 * M + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast h1
          nlinarith only [h2, h3]
        have h400 : 400 * ((p.Vmax : ℝ) ^ 2 * p.eta1) ≤ 0.01 * p.eps0 := by
          have hA := mul_le_mul_of_nonneg_right hC3Ge (mul_nonneg (sq_nonneg (p.Vmax : ℝ)) p.eta1_pos.le)
          linarith only [hC3, hA]
        have hM1 := mul_le_mul_of_nonneg_right hVGe p.eta1_pos.le
        nlinarith only [h400, hM1, hEps1, p.eta1_pos]
      calc ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * M + 1)
          = (1 + (m_micro : ℝ) ^ 2) ^ (2 * M + 1) := by push_cast; rfl
        _ ≤ (5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ^ (2 * M + 1) := pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg _)) hOneM _
        _ = (5 : ℝ) ^ (2 * M + 1) * (n : ℝ) ^ (((2 / 3 : ℝ) * p.eta1) * ((2 * M + 1 : ℕ) : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) (2 * M + 1), ← Real.rpow_mul hnPos.le]
        _ ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (1 : ℝ) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
              (Real.rpow_le_rpow_of_exponent_le hn1 hExpLe1) (Real.rpow_nonneg hnPos.le _) (pow_nonneg (by norm_num) _)
        _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by rw [Real.rpow_one]
    have hBase1 : (1 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
        (Fintype.card (Band1StateSig p.R0) : ℝ) := by
      have h1 : 1 ≤ (paperRefinedCellFinset p.R0 M_dir).card :=
        Finset.card_pos.mpr ⟨paperRefinedCellOfReal p.R0 M_dir (0, 0),
          paperRefinedCellOfReal_mem_finset p.R0 M_dir le_rfl zero_lt_one le_rfl zero_lt_one⟩
      have h2 : 1 ≤ Fintype.card (Band1StateSig p.R0) := Fintype.card_pos
      have h1R : (1 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) := by exact_mod_cast h1
      have h2R : (1 : ℝ) ≤ (Fintype.card (Band1StateSig p.R0) : ℝ) := by exact_mod_cast h2
      have h3R : (1 : ℝ) ≤ 1 + (D₀ : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have h13 : (1 : ℝ) ≤ ((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) :=
        by nlinarith only [h1R, h3R]
      nlinarith only [h13, h2R]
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
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hMLe) (pow_le_pow_right₀ hBase1 (by omega))
        (pow_nonneg hBase0 _) (pow_nonneg (by norm_num) _)
    calc (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M) : ℝ)
        ≤ 3 * (n : ℝ) ^ 8 *
            ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
              (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
            ((5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ)) :=
          le_trans hIdx (mul_le_mul (mul_le_mul_of_nonneg_left hTpl (mul_nonneg (by norm_num) (pow_nonneg hnPos.le _))) hPowMicro
            (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hnPos.le _)) (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hBase0 _))))
      _ = (C_con_win / 3) * (n : ℝ) ^ 9 := by dsimp only [C_con_win]; ring
  -- (2) `rUpPost` tail by union bound over `u : EconPlusResIdx`:
  have hT2 : μ.probOf (fun ω => prefixStop rUpPost ω ≤ N ∧ prefixStop rUpPost ω ≤ prefixStop rStop ω) ≤
      (2 * ((p.Mstk - p.Maux : ℕ) : ℝ) * C_con_win) * ((n : ℝ) ^ (10 : ℕ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hSub : μ.probOf (fun ω => prefixStop rUpPost ω ≤ N ∧ prefixStop rUpPost ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ u ∈ (Finset.univ : Finset (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk)),
          (∀ i ∈ u.2.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))) ∧
          ∃ k ≤ N, conResKAct (N := N) q u.2 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ u.2 true) () k ω) := by
      refine μ.probOf_mono fun ω ⟨hLeN, hLeStop⟩ => ?_
      let tFin : Fin (N + 1) := ⟨prefixStop rUpPost ω, Nat.lt_succ_of_le hLeN⟩
      have hFire : rUpPost tFin (pathPrefix ω tFin) :=
        ((firstFailure_eq_iff (fun k => rUpPost k (pathPrefix ω k)) tFin).mp rfl).1
      rcases hFire with ⟨u, hLive, hActLt, hZGe⟩
      refine ⟨u, Finset.mem_univ u, hLive, prefixStop rUpPost ω, hLeN, hActLt, hLeStop, ?_⟩
      unfold liftPrefixProc; rw [dif_pos hLeN]; exact hZGe
    have hSum := le_trans hSub (μ.probOf_exists_le _ _)
    have hEach : ∀ u ∈ (Finset.univ : Finset (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk)),
        μ.probOf (fun ω =>
          (∀ i ∈ u.2.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))) ∧
          ∃ k ≤ N, conResKAct (N := N) q u.2 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ u.2 true) () k ω) ≤
        3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun u _ => by
      by_cases hLive : ∀ i ∈ u.2.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))
      · refine le_trans (μ.probOf_mono fun ω h => h.2) ?_
        exact hPost n hnPost hn3 rExtExtra rStop hCovGlo hCovExt hCovCon
          (fun k pref hNS => let hA := hCovAux k pref hNS; ⟨hA.2.1, hA.2.2.1, hA.2.2.2⟩) hStk
          (Nat.le_add_right p.Maux u.1.1) (by dsimp only [p]; have h1 : u.1.1 < certScheduleBaseActual.Mstk - certScheduleBaseActual.Maux := u.1.2; omega) u.2 true (fun h => by cases h) hLive
      · have hZ : μ.probOf (fun ω =>
            (∀ i ∈ u.2.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (u.2.template.region i))) ∧
            ∃ k ≤ N, conResKAct (N := N) q u.2 < k ∧ k ≤ prefixStop rStop ω ∧
              0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ u.2 true) () k ω) = 0 := by
          unfold FinProbSpace.probOf; exact Finset.sum_eq_zero fun ω _ => if_neg (fun h => hLive h.1)
        rw [hZ]; exact h3NExp0
    have hCardUp : (Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk) : ℝ) ≤
        ((p.Mstk - p.Maux : ℕ) : ℝ) * ((C_con_win / 3) * (n : ℝ) ^ 9) := by
      unfold EconPlusResIdx
      rw [Fintype.card_sigma, Nat.cast_sum]
      calc (∑ dM : Fin (p.Mstk - p.Maux), (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ (p.Maux + dM.1)) : ℝ))
          ≤ ∑ _dM : Fin (p.Mstk - p.Maux), (C_con_win / 3) * (n : ℝ) ^ 9 :=
            Finset.sum_le_sum fun dM _ => hPerM (p.Maux + dM.1) (by have := dM.2; omega)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ ∑ _u ∈ (Finset.univ : Finset (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk)),
              3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := le_trans hSum (Finset.sum_le_sum hEach)
      _ = (Fintype.card (EconPlusResIdx n p.R0 M_dir m_micro D₀ p.Maux p.Mstk) : ℝ) *
            (3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (((p.Mstk - p.Maux : ℕ) : ℝ) * ((C_con_win / 3) * (n : ℝ) ^ 9)) *
            (3 * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
          mul_le_mul hCardUp (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNLe2n (by norm_num)) (Real.exp_pos _).le)
            h3NExp0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (div_nonneg hCconWin0 (by norm_num)) (pow_nonneg hnPos.le _)))
      _ = _ := by ring
  -- (4a) & (4b) `rResPostTop` (`M = p.Mstk`) & `rResPostSub` (`M = p.Mstk - 1`) tails:
  have hResPostTail : ∀ (M : ℕ), p.Maux ≤ M → M ≤ p.Mstk → (M = p.Mstk ∨ M = p.Mstk - 1) →
      μ.probOf (fun ω =>
          prefixStop (ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q M) ω ≤ N ∧
          prefixStop (ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q M) ω ≤ prefixStop rStop ω) ≤
        (4 * C_con_win) * ((n : ℝ) ^ (10 : ℕ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun M hMLo hMHi hMOr => by
    let rRP := ruleConResPostActual hn M_dir RB2 R_bdy m_micro D₀ hm q M
    have hSub : μ.probOf (fun ω => prefixStop rRP ω ≤ N ∧ prefixStop rRP ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ rs ∈ (Finset.univ : Finset (ConResIdx n p.R0 M_dir m_micro D₀ M × Bool)),
          (3 * p.Maux + 4 ≤ rs.1.pathLen ∧
            ∀ i ∈ rs.1.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
          ∃ k ≤ N, conResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ rs.1 rs.2) () k ω) := by
      refine μ.probOf_mono fun ω ⟨hLeN, hLeStop⟩ => ?_
      let tFin : Fin (N + 1) := ⟨prefixStop rRP ω, Nat.lt_succ_of_le hLeN⟩
      have hFire : rRP tFin (pathPrefix ω tFin) :=
        ((firstFailure_eq_iff (fun k => rRP k (pathPrefix ω k)) tFin).mp rfl).1
      rcases hFire with ⟨r, sgn, hrLen, hLive, hActLt, hZGe⟩
      refine ⟨(r, sgn), Finset.mem_univ _, ⟨hrLen, hLive⟩, prefixStop rRP ω, hLeN, hActLt, hLeStop, ?_⟩
      unfold liftPrefixProc; rw [dif_pos hLeN]; exact hZGe
    have hSum := le_trans hSub (μ.probOf_exists_le _ _)
    have hEach : ∀ rs ∈ (Finset.univ : Finset (ConResIdx n p.R0 M_dir m_micro D₀ M × Bool)),
        μ.probOf (fun ω =>
          (3 * p.Maux + 4 ≤ rs.1.pathLen ∧
            ∀ i ∈ rs.1.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
          ∃ k ≤ N, conResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ rs.1 rs.2) () k ω) ≤
        3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun rs _ => by
      by_cases hCond : 3 * p.Maux + 4 ≤ rs.1.pathLen ∧
          ∀ i ∈ rs.1.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))
      · refine le_trans (μ.probOf_mono fun ω h => h.2) ?_
        exact hPost n hnPost hn3 rExtExtra rStop hCovGlo hCovExt hCovCon
          (fun k pref hNS => let hA := hCovAux k pref hNS; ⟨hA.2.1, hA.2.2.1, hA.2.2.2⟩) hStk
          hMLo hMHi rs.1 rs.2 (fun _ => ⟨hMOr, hCond.1⟩) hCond.2
      · have hZ : μ.probOf (fun ω =>
            (3 * p.Maux + 4 ≤ rs.1.pathLen ∧
              ∀ i ∈ rs.1.template.placedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
            ∃ k ≤ N, conResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
              0 ≤ liftPrefixProc (fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ rs.1 rs.2) () k ω) = 0 := by
          unfold FinProbSpace.probOf; exact Finset.sum_eq_zero fun ω _ => if_neg (fun h => hCond h.1)
        rw [hZ]; exact h3NExp0
    have hCardRes : (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M × Bool) : ℝ) ≤
        2 * ((C_con_win / 3) * (n : ℝ) ^ 9) := by
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
      exact mul_le_mul_of_nonneg_left (hPerM M hMHi) (by norm_num)
    calc _ ≤ ∑ _rs ∈ (Finset.univ : Finset (ConResIdx n p.R0 M_dir m_micro D₀ M × Bool)),
              3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := le_trans hSum (Finset.sum_le_sum hEach)
      _ = (Fintype.card (ConResIdx n p.R0 M_dir m_micro D₀ M × Bool) : ℝ) *
            (3 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * ((C_con_win / 3) * (n : ℝ) ^ 9)) *
            (3 * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
          mul_le_mul hCardRes (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNLe2n (by norm_num)) (Real.exp_pos _).le)
            h3NExp0 (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hCconWin0 (by norm_num)) (pow_nonneg hnPos.le _)))
      _ = _ := by ring
  have hT4a := hResPostTail p.Mstk (by dsimp only [p]; unfold ScheduleBase.Mstk; omega) le_rfl (Or.inl rfl)
  have hT4b := hResPostTail (p.Mstk - 1) (by dsimp only [p]; unfold ScheduleBase.Mstk; omega) (Nat.sub_le _ _) (Or.inr rfl)
  unfold conFullActualTailBound; dsimp only
  linarith only [hUnion4, hT1, hT2, hT3a, hT3b, hT4a, hT4b]

end NoThreeInLine.Closure
