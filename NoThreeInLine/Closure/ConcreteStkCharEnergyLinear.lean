import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkCharEnergyStep

/-!
# Sliver-Free Character-Energy Linear Drift & Supermartingale Reduction (`ConcreteStkCharEnergyLinear`)

Completes the exact one-step conditional drift core for `charEnergyStageInt` directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` with **ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Signed One-Step Weighted-Count Drift (`fullThreeBandKernel_oneStep_weightedStateLabeled_drift_exact_signed`)**:
   - Companion to `ConcreteGloRSAndDrift.fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed`
     that retains `- ∑ v ∈ S_v, wt v * (band3DelProb - α'_disc ln n / n)` inside the LHS absolute value
     so the Band-3 interior migration `egloCharMigIntScalar` enters with its EXACT negative sign!
2. **Unsigned Schur Bound for `r_j` & Relative-Scale Perturbations (`charEnergyStageInt_migScalar_schur_le`)**:
   - Applies `DEM.schur_test_L2` directly to `∑ u_{s'}(c) (N_B / n²) * |f B| * (|egloCharMigIntScalar B| / N_B)`,
     simultaneously controlling the `O(ln n / n²)` residual `r_j` migration remainder and the
     `O((ln n / n)²)` `(qSl_j / qSl_{j+1}) (β_j / β_{j+1}) - 1` migration factor error!
3. **Micro-Cell Signed `charYVec` Drift (`charYVec_oneStep_condExp_signed`)** &
   **Full `charEnergyStageInt` One-Step Supermartingale Drift (`charEnergyStageInt_oneStep_drift_nonpos`)**:
   - Combines `egloBand3_char_drift_decomp_signed`, `charEnergyStageInt_self_stage_bp_le` (`s = s'`),
     `charEnergyStageInt_kernel_schur_le` (`s < s'` and relative `p₂ / Q₂` perturbation),
     `ds_hat_abs_err_le_of_not_egloSHat`, `egloWhRhoHat_sum_err_le`, `charEnergyStepL2_le_raw_add_det`,
     `charEnergyStepL2Raw_condExp_le`, `phiStage_sq_step_lower`, and `DEM.char_energy_drift_nonpos`
     to prove `𝔼[(E_{j+1} - Φ_{j+1}²) - (E_j - Φ_j²) | ℱ_j] ≤ 0`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Signed One-Step Weighted-Count Drift (Preserving Exact Band-3 Sign) -/

private lemma condExp_sum_charLin {Ω β : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (S : Finset β) (F : β → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ j (fun ω' => ∑ b ∈ S, F b ω') ω = ∑ b ∈ S, μ.condExp ℱ j (F b) ω := by
  induction S using Finset.induction_on with
  | empty => unfold FinProbSpace.condExp; simp
  | insert a s ha ih =>
    have hEq : (fun ω' => ∑ b ∈ insert a s, F b ω') = fun ω' => F a ω' + ∑ b ∈ s, F b ω' := by
      funext ω'; exact Finset.sum_insert ha
    rw [hEq, μ.condExp_add ℱ j, ih, Finset.sum_insert ha]

private lemma condExp_mono_fiber_charLin {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (f g : Ω → ℝ) (ω : Ω)
    (hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' → f ω' ≤ g ω') :
    μ.condExp ℱ j f ω ≤ μ.condExp ℱ j g ω := by
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · unfold FinProbSpace.condExp; rw [if_pos hFib, if_pos hFib]
  · unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
    have hFibPos : 0 < μ.fiberProb ℱ j ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
        (Ne.symm hFib)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω' _ => ?_) hFibPos.le
    by_cases hH : ℱ.hist j ω' = ℱ.hist j ω
    · rw [if_pos hH, if_pos hH]
      by_cases hPos : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hPt ω' hH hPos) hPos.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hPos) (μ.prob_nonneg ω')
        simp [h0]
    · rw [if_neg hH, if_neg hH]

set_option maxHeartbeats 800000 in
/-- **EXACT SIGNED ONE-STEP WEIGHTED-COUNT DRIFT**:
    Identical to `ConcreteGloRSAndDrift.fullThreeBandKernel_oneStep_weightedStateLabeled_drift_signed`
    except `- ∑ v ∈ S_v, wt v * (band3DelProb - α'_disc * ln n / n)` is retained inside the LHS abs! -/
theorem fullThreeBandKernel_oneStep_weightedStateLabeled_drift_exact_signed
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {k : ℕ} (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0)
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    {wt : (Fin n × Fin n) → ℝ} (hwt : ∀ v, |wt v| ≤ 1)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace
      (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts k)
    (hB2Le : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k)
    (hThinLe1 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
          (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v) +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l) < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n k d.1 (c.band1Band d)
    let barAlphaRate : ℝ :=
      concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k c * (Real.log (n : ℝ) / (n : ℝ))
    let drift : ℝ :=
      (metzlerOp rC (weightedStateOpenCount wt st A) σ - weightedStateOpenCount wt st A σ) -
        (spec.hLowMax k + barAlphaRate) * weightedStateOpenCount wt st A σ
    let b3Res : ℝ :=
      ∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))
    let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v ω' => v ∉ (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet
    let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
        (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
      fun v d ω' => (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState (band1LineOfPtDir d v) =
        bumpLineState (st.lineState (band1LineOfPtDir d v))
    let pairErr : (Fin n × Fin n) → ℝ := fun v =>
      (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
          μ.condExp ℱ k (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
      (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
          μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
    |μ.condExp ℱ k
        (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                   weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω -
       drift + b3Res| ≤
      (∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec k st v +
         (spec.hLowMax k + spec.pSub k v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
         pairErr v)) +
      (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) := by
  intro spec μ ℱ st rC barAlphaRate drift b3Res died hit pairErr
  have hB2Col : ∀ p w v', spec.isBand2Triple p w v' → Collinear (Process.toZ p) (Process.toZ w) (Process.toZ v') :=
    fun _ _ _ h => h.2.2.2.1
  have hPSubNN : ∀ v ∈ st.openSet ∩ A, 0 ≤ spec.pSub k v := fun v _ =>
    concretePSubGen_nonneg _ _ _ _ hn R0 M_dir RB2 k v
  have hFiberPath : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
      ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st ∧
      FullBand1Invariant spec st ∧
      FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
      (∀ l, (st.lineState l).1 ≤ ((ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).lineState l).1) ∧
      (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩).openSet ⊆ st.openSet := by
    intro ω' hH hPos
    have hAtK : ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ = st :=
      agree_of_pathFiltration_eq hk.le hH ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩ le_rfl
    have hInvK : FullBand1Invariant spec st := by
      rw [← hAtK]; exact fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos k hk.le
    have hInvNext : FullBand1Invariant spec (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) :=
      fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hPos (k + 1) hk
    have hStepPos : 0 < fullThreeBandTrans spec k st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
      rw [← hAtK]
      have hProdPos : 0 < (if ω' 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) *
          ∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ) := hPos
      by_contra hLe
      have h0 : fullThreeBandTrans spec k (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩)
          (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) = 0 :=
        le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg k _ _)
      have hProd0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω' i.castSucc) (ω' i.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin N)) h0
      rw [hProd0, mul_zero] at hProdPos; exact lt_irrefl 0 hProdPos
    exact ⟨hAtK, hInvK, hInvNext,
      fullThreeBandTrans_lineState_mono spec k st _ hStepPos,
      fullThreeBandTrans_openSet_subset spec k st _ hStepPos⟩
  have hInvSt : FullBand1Invariant spec st := by
    have hPosFib : 0 < μ.fiberProb ℱ k ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl])
        (Ne.symm hFiber)
    obtain ⟨ω', _, hTermPos⟩ : ∃ ω' ∈ (Finset.univ : Finset _),
        0 < (if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0) := by
      by_contra hAll; push Not at hAll
      exact not_lt_of_ge ((Finset.sum_le_sum hAll).trans_eq Finset.sum_const_zero) hPosFib
    by_cases hH : ℱ.hist k ω' = ℱ.hist k ω
    · rw [if_pos hH] at hTermPos; exact (hFiberPath ω' hH hTermPos).2.1
    · rw [if_neg hH] at hTermPos; exact (lt_irrefl 0 hTermPos).elim
  let enter : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  let leave : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun v ω' => if v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ then (1 : ℝ) else 0
  -- Exact decomposition of `𝔼[ΔweightedStateOpenCount | ℱ_k]`:
  have hDecomp : μ.condExp ℱ k
      (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                 weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
      (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω) := by
    have hPt : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
        weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ =
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
        (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨hAtK, _, _, _, hSubOpen⟩
      rw [hAtK]
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      have hNextSub : stateLabeledOpenSet next A σ ⊆ st.openSet ∩ A := fun v hv =>
        Finset.mem_inter.mpr ⟨hSubOpen (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
          (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2⟩
      have hNextSum : weightedStateOpenCount wt next A σ = ∑ v ∈ st.openSet ∩ A, wt v * enter v ω' := by
        unfold weightedStateOpenCount; dsimp only [enter]
        have hEach : ∀ v ∈ st.openSet ∩ A,
            wt v * (if v ∈ stateLabeledOpenSet next A σ then (1 : ℝ) else 0) =
            if v ∈ stateLabeledOpenSet next A σ then wt v else 0 := fun v _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hEach, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hNextSub h, h⟩, fun h => h.2⟩)
          fun _ _ => rfl
      have hSplit := (Finset.sum_filter_add_sum_filter_not (st.openSet ∩ A)
        (fun v => siteStateSig st v = σ) (fun v => wt v * enter v ω')).symm
      have hStayLeave : (∑ v ∈ stateLabeledOpenSet st A σ, wt v * enter v ω') +
          (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') = weightedStateOpenCount wt st A σ := by
        rw [← Finset.sum_add_distrib]; unfold weightedStateOpenCount
        refine Finset.sum_congr rfl fun v _ => by
          dsimp only [enter, leave, next]
          by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ <;> simp [hM]
      rw [hNextSum, hSplit]
      change ((∑ v ∈ stateLabeledOpenSet st A σ, wt v * enter v ω') +
          ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
          weightedStateOpenCount wt st A σ = _
      linarith
    have hEqCE : μ.condExp ℱ k
        (fun ω' => weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
                   weightedStateOpenCount wt (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ) ω =
        μ.condExp ℱ k
          (fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
                     (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω')) ω :=
      le_antisymm
        (condExp_mono_fiber_charLin μ ℱ k _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
        (condExp_mono_fiber_charLin μ ℱ k _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
    rw [hEqCE]
    have hSub : (fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') -
            (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω')) =
        fun ω' => (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * enter v ω') +
          (-1 : ℝ) * (∑ v ∈ stateLabeledOpenSet st A σ, wt v * leave v ω') := funext fun _ => by ring
    rw [hSub, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k,
        condExp_sum_charLin μ ℱ k, condExp_sum_charLin μ ℱ k]
    have hC1 : (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          μ.condExp ℱ k (fun ω' => wt v * enter v ω') ω) =
        ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω :=
      Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (wt v) (enter v) ω
    have hC2 : (∑ v ∈ stateLabeledOpenSet st A σ,
          μ.condExp ℱ k (fun ω' => wt v * leave v ω') ω) =
        ∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω :=
      Finset.sum_congr rfl fun v _ => μ.condExp_const_mul ℱ k (wt v) (leave v) ω
    rw [hC1, hC2]; ring
  -- Per-site enter bound via singleton `stateLabeled_drift_bounds_signed`:
  have hEnterBound : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
      |μ.condExp ℱ k (enter v) ω -
          (∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤ pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigNe : siteStateSig st v ≠ σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    have hSubSing : ({v} : Finset (Fin n × Fin n)) ⊆ paperRefinedCellPts hn R0 M_dir c := by
      intro u hu; rw [Finset.mem_singleton.mp hu]; exact hASub hvA
    have hInterSing : st.openSet ∩ {v} = {v} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hvSt, h⟩⟩
    have hSing := fullThreeBandKernel_oneStep_stateLabeled_drift_bounds_signed hn R0 M_dir RB2 C0 uMax eta1 hk
      c {v} σ hSubSing ω hFiber hNotAb hNonempty
      (fun u hu => by rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2]; exact hALive v hvInter)
      (fun u hu => by rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2]; exact hB2Le v hvInter)
      (fun u hu => by rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2]; exact hThinLe1 v hvInter)
      hSlackAll
    dsimp only at hSing
    have hEmpSt : stateLabeledOpenSet st {v} σ = ∅ := by
      ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact hSigNe
    have hDriftSing :
        (∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * ((stateLabeledOpenSet st {v} (Function.update σ d false)).card : ℝ) else 0) -
          ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
            ((stateLabeledOpenSet st {v} σ).card : ℝ) =
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0 := by
      rw [hEmpSt, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      cases hσd : σ d
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      · by_cases hUpd : siteStateSig st v = Function.update σ d false
        · have hSet : stateLabeledOpenSet st {v} (Function.update σ d false) = {v} := by
            ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hUpd⟩⟩
          simp only [hUpd, and_self, ↓reduceIte, hSet, Finset.card_singleton, Nat.cast_one, mul_one]
        · have hSet : stateLabeledOpenSet st {v} (Function.update σ d false) = ∅ := by
            ext u; simp only [stateLabeledOpenSet, hInterSing, Finset.mem_filter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact hUpd
          simp only [hUpd, and_false, ↓reduceIte, hSet, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hErrSing : stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c {v} σ ω = pairErr v := by
      unfold stateLabeledDriftErrSigned; dsimp only
      rw [hEmpSt, Finset.sum_empty, abs_zero, Finset.sum_empty, add_zero, zero_add, hInterSing, Finset.sum_singleton]
      exact ite_eq_left_iff.mpr fun h => absurd hSigNe h
    have hCESing : μ.condExp ℱ k
        (fun ω' => ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ).card : ℝ) -
                   ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) {v} σ).card : ℝ)) ω =
        μ.condExp ℱ k (enter v) ω := by
      have hPtS : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
          ((stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ).card : ℝ) -
            ((stateLabeledOpenSet (ω' ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) {v} σ).card : ℝ) = enter v ω' := by
        intro ω' hH hP
        rw [(hFiberPath ω' hH hP).1, hEmpSt, Finset.card_empty, Nat.cast_zero, sub_zero]; dsimp only [enter]
        by_cases hM : v ∈ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
        · have hS1 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = {v} := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp hM).1).1, h⟩,
              h ▸ (Finset.mem_filter.mp hM).2⟩⟩
          simp only [hM, ↓reduceIte, hS1, Finset.card_singleton, Nat.cast_one]
        · have hS0 : stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) {v} σ = ∅ := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨huO, rfl⟩ hSig; exact hM (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, hvA⟩, hSig⟩)
          simp only [hM, ↓reduceIte, hS0, Finset.card_empty, Nat.cast_zero]
      exact le_antisymm
        (condExp_mono_fiber_charLin μ ℱ k _ _ ω fun ω' hH hP => (hPtS ω' hH hP).le)
        (condExp_mono_fiber_charLin μ ℱ k _ _ ω fun ω' hH hP => (hPtS ω' hH hP).ge)
    change |μ.condExp ℱ k _ ω - _| ≤ stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c {v} σ ω at hSing
    rwa [hCESing, hDriftSing, hErrSing] at hSing
  -- Per-site leave bound preserving exact Band-3 residual:
  have hHitProb : ∀ v ∈ st.openSet ∩ A, ∀ d : PaperBand1DirIdx R0,
      μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω = rC d := by
    intro v hv d
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hv).1
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub (Finset.mem_inter.mp hv).2
    have hlOpen : (st.lineState (band1LineOfPtDir d v)).1 < 2 := by
      have hvL : v ∈ spec.linePts (band1LineOfPtDir d v) := mem_latticeLinePts_band1LineOfPtDir d v
      have hNe2 : st.lineState (band1LineOfPtDir d v) ≠ 2 := fun h2 => Finset.disjoint_left.mp (hInvSt.1 _ h2) hvSt hvL
      have hLt3 := (st.lineState (band1LineOfPtDir d v)).2
      have hValNe2 : (st.lineState (band1LineOfPtDir d v)).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
      omega
    have hSl := hSlackAll (band1LineOfPtDir d v) hlOpen
    have hEqT := fullThreeBandKernel_oneStep_lineBump_eq_target spec hk (band1LineOfPtDir d v)
      ω hFiber hNotAb hNonempty hlOpen hSl.1 hSl.2.1 hSl.2.2
    rwa [concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k c hvCell d] at hEqT
  have hLeaveBound : ∀ v ∈ stateLabeledOpenSet st A σ,
      |μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        step3OverlapErr spec k st v +
        (spec.hLowMax k + spec.pSub k v) *
          ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
        pairErr v := by
    intro v hv
    have hvInter : v ∈ st.openSet ∩ A := (Finset.mem_filter.mp hv).1
    have hSigEq : siteStateSig st v = σ := (Finset.mem_filter.mp hv).2
    have hvSt : v ∈ st.openSet := (Finset.mem_inter.mp hvInter).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvInter).2
    have hvCell : v ∈ paperRefinedCellPts hn R0 M_dir c := hASub hvA
    have hPSubEq : spec.pSub k v = barAlphaRate -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hCellOf : paperRefinedCellOfPt hn R0 M_dir v = c := (Finset.mem_filter.mp hvCell).2
      change concretePSubGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v = _
      unfold concretePSubGen; rw [hCellOf]; dsimp only [barAlphaRate]; ring
    have hSlackV : ∀ l ∈ band1CloseSet spec st v,
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
          spec.targetRate k l ∧ spec.targetRate k l ≤ 1 ∧
        realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1 :=
      fun l hl => hSlackAll l (by rw [(Finset.mem_filter.mp hl).2.1]; decide)
    have hDiedHi := fullThreeBandKernel_oneStep_siteDel_upper_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    have hDiedLo := fullThreeBandKernel_oneStep_siteDel_lower_exact spec hk v ω hFiber hNotAb hNonempty
      hB2Col hvSt (hALive v hvInter) (hB2Le v hvInter) (hPSubNN v hvInter) (hThinLe1 v hvInter) hSlackV
    set S0 : Finset (PaperBand1DirIdx R0) := Finset.univ.filter (fun d => σ d = false)
    have hLeaveIff : ∀ ω', ℱ.hist k ω' = ℱ.hist k ω → 0 < μ.prob ω' →
        (v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ ↔ died v ω' ∨ ∃ d ∈ S0, hit v d ω') := by
      intro ω' hH hPos
      rcases hFiberPath ω' hH hPos with ⟨_, _, hInvNext, hMono, _⟩
      set next := ω' ⟨k + 1, Nat.succ_lt_succ hk⟩
      by_cases hNextOpen : v ∈ next.openSet
      · have hNotDied : ¬ died v ω' := fun h => h hNextOpen
        have hChar := fun d => siteStateSig_next_char hn R0 M_dir RB2 C0 uMax eta1 hInvSt hInvNext hMono hvSt hNextOpen d
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, hvA, true_and, hNotDied, false_or]
        constructor
        · intro hNe
          have hEx : ∃ d : PaperBand1DirIdx R0, siteStateSig next v d ≠ σ d := by
            by_contra hAll; push Not at hAll; exact hNe (funext hAll)
          rcases hEx with ⟨d, hdNe⟩
          cases hSd : σ d
          · have hNextT : siteStateSig next v d = true := by
              cases hN : siteStateSig next v d; exact (hdNe (by rw [hN, hSd])).elim; rfl
            exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hSd⟩, ((hChar d).2.2 (by rw [hSigEq, hSd])).mp hNextT⟩
          · exact (hdNe (by rw [(hChar d).2.1 (by rw [hSigEq, hSd]), hSd])).elim
        · rintro ⟨d, hdS0, hHit⟩ hEq
          have hSd : σ d = false := (Finset.mem_filter.mp hdS0).2
          have hNextT := ((hChar d).2.2 (by rw [hSigEq, hSd])).mpr hHit
          have := congrFun hEq d; rw [hNextT, hSd] at this; cases this
      · have hDied : died v ω' := hNextOpen
        simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, hNextOpen, false_and, not_false_eq_true, hDied, true_or]
    have hLeaveHi : μ.condExp ℱ k (leave v) ω ≤
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        ∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω := by
      have hPt := condExp_mono_fiber_charLin μ ℱ k (leave v)
        (fun ω' => (if died v ω' then (1 : ℝ) else 0) + ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) ω
        (fun ω' hH hPos => by
          dsimp only [leave]
          by_cases hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
          · rw [if_pos hL]
            rcases (hLeaveIff ω' hH hPos).mp hL with hD | ⟨d, hdS0, hHit⟩
            · rw [if_pos hD]; linarith [Finset.sum_nonneg (s := S0) fun d' _ => (by split_ifs <;> norm_num : (0 : ℝ) ≤ if hit v d' ω' then 1 else 0)]
            · have h1 : (1 : ℝ) ≤ ∑ d' ∈ S0, if hit v d' ω' then (1 : ℝ) else 0 := by
                calc (1 : ℝ) = if hit v d ω' then 1 else 0 := (if_pos hHit).symm
                  _ ≤ _ := Finset.single_le_sum (f := fun d' => if hit v d' ω' then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) hdS0
              have hD0 : (0 : ℝ) ≤ if died v ω' then 1 else 0 := by split_ifs <;> norm_num
              linarith
          · rw [if_neg hL]; exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      rwa [μ.condExp_add ℱ k, condExp_sum_charLin μ ℱ k] at hPt
    have hLeaveLo :
        μ.condExp ℱ k (fun ω' => if died v ω' then (1 : ℝ) else 0) ω +
        (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) - pairErr v ≤
        μ.condExp ℱ k (leave v) ω := by
      have hS0Eq : S0 = Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false) := by
        dsimp only [S0]; rw [hSigEq]
      have hPt := condExp_mono_fiber_charLin μ ℱ k
        (fun ω' => ((if died v ω' then (1 : ℝ) else 0) + ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) -
          ((∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) +
           ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0))
        (leave v) ω (fun ω' hH hPos => by
          dsimp only [leave]
          by_cases hL : v ∉ stateLabeledOpenSet (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ
          · rw [if_pos hL]
            let H : Finset (PaperBand1DirIdx R0) := S0.filter fun d => hit v d ω'
            have hSumH : (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) = (H.card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hPairH : ((H.card * (H.card - 1) : ℕ) : ℝ) ≤
                ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
              have hIn : ∀ d₁ ∈ H, ((H.card - 1 : ℕ) : ℝ) ≤
                  ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := fun d₁ hd₁ => by
                have hSubH : H.erase d₁ ⊆ Finset.univ.erase d₁ := fun x hx =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
                calc ((H.card - 1 : ℕ) : ℝ) = ((H.erase d₁).card : ℝ) := by rw [Finset.card_erase_of_mem hd₁]
                  _ = ∑ d₂ ∈ H.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 := by
                      rw [Finset.sum_congr rfl fun d₂ hd₂ =>
                        if_pos ⟨(Finset.mem_filter.mp hd₁).2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd₂)).2⟩]
                      simp
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSubH fun _ _ _ => by split_ifs <;> norm_num
              calc ((H.card * (H.card - 1) : ℕ) : ℝ) = ∑ _d₁ ∈ H, ((H.card - 1 : ℕ) : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
                _ ≤ ∑ d₁ ∈ H, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
                      Finset.sum_le_sum hIn
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
                      fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            rw [hSumH]
            by_cases hD : died v ω'
            · have hDH : (∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) = (H.card : ℝ) := by
                have hEq : (∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) =
                    ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun d _ => by simp [hD]
                rw [hEq, hSumH]
              rw [if_pos hD, hDH]
              have hP0 : (0 : ℝ) ≤ ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
                  if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
              linarith only [hP0]
            · rw [if_neg hD, zero_add]
              have hD0 : (0 : ℝ) ≤ ∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
              have hNat : H.card ≤ 1 + H.card * (H.card - 1) := by
                cases hc : H.card with
                | zero => omega
                | succ m =>
                  cases m with
                  | zero => omega
                  | succ k' => simp only [Nat.add_sub_cancel]; nlinarith
              have hNatR : (H.card : ℝ) ≤ 1 + ((H.card * (H.card - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
              linarith only [hNatR, hPairH, hD0]
          · rw [if_neg hL]
            have hNotD : ¬ died v ω' := fun hD => hL ((hLeaveIff ω' hH hPos).mpr (Or.inl hD))
            have hNotH : ∀ d ∈ S0, ¬ hit v d ω' := fun d hd hHit => hL ((hLeaveIff ω' hH hPos).mpr (Or.inr ⟨d, hd, hHit⟩))
            rw [if_neg hNotD, zero_add]
            have hS0Z : (∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun d hd => if_neg (hNotH d hd)
            rw [hS0Z]
            have hNN : 0 ≤ (∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) +
                ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0 :=
              add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            linarith only [hNN])
      have hSubEq : (fun ω' => ((if died v ω' then (1 : ℝ) else 0) + ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) -
            ((∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) +
             ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0)) =
          fun ω' => ((if died v ω' then (1 : ℝ) else 0) + ∑ d ∈ S0, if hit v d ω' then (1 : ℝ) else 0) +
            (-1 : ℝ) * ((∑ d ∈ S0, if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) +
              ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) :=
        funext fun _ => by ring
      rw [hSubEq, μ.condExp_add ℱ k, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k, μ.condExp_add ℱ k,
          condExp_sum_charLin μ ℱ k, condExp_sum_charLin μ ℱ k, condExp_sum_charLin μ ℱ k] at hPt
      have hInner : (∑ d₁ : PaperBand1DirIdx R0,
            μ.condExp ℱ k (fun ω' => ∑ d₂ ∈ Finset.univ.erase d₁, if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω) =
          ∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
            μ.condExp ℱ k (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω :=
        Finset.sum_congr rfl fun d₁ _ => condExp_sum_charLin μ ℱ k _ _ ω
      rw [hInner] at hPt
      dsimp only [pairErr]; rw [← hS0Eq]; linarith only [hPt]
    have hSumS0 : (∑ d ∈ S0, μ.condExp ℱ k (fun ω' => if hit v d ω' then (1 : ℝ) else 0) ω) =
        ∑ d ∈ S0, rC d := Finset.sum_congr rfl fun d _ => hHitProb v hvInter d
    have hCloseEq : (∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + (∑ d ∈ S0, rC d) =
        ∑ d : PaperBand1DirIdx R0, rC d := by
      rw [sum_band1CloseSet_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 k st c hvCell]
      simp_rw [hSigEq]
      have hS0' : (∑ d ∈ S0, rC d) = ∑ d : PaperBand1DirIdx R0, if σ d = false then rC d else 0 := by
        dsimp only [S0]; rw [Finset.sum_filter]
      rw [hS0', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by cases σ d <;> simp [rC]
    have hTgtNN : ∀ l, 0 ≤ spec.targetRate k l := fun l => band1BlockTargetRate_nonneg _ _ _ _ _
    have hHitNN : ∀ T, 0 ≤ realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) T := fun T =>
      (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1
    have hOvNN : 0 ≤ step3OverlapErr spec k st v := by
      unfold step3OverlapErr
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hHitNN _)
        (mul_nonneg (add_nonneg (hHitNN _) (hHitNN _)) (Finset.sum_nonneg fun l _ => hTgtNN l)))
        (Finset.sum_nonneg fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
          add_nonneg (hHitNN _) (mul_nonneg (by norm_num)
            (mul_nonneg (hTgtNN l₁) (hTgtNN l₂))))
    have hProdNN : 0 ≤ (spec.hLowMax k + spec.pSub k v) *
        ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) := by
      have h1 : 0 ≤ spec.hLowMax k := le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 k) (spec.hpSum k).le).1 (hB2Le v hvInter)
      have h2 : 0 ≤ spec.pSub k v := hPSubNN v hvInter
      have h3 : 0 ≤ ∑ l ∈ band1CloseSet spec st v, spec.targetRate k l :=
        Finset.sum_nonneg fun l _ => hTgtNN l
      have h4 : 0 ≤ band3DelProb spec k st v := hHitNN _
      positivity
    have hPairNN : 0 ≤ pairErr v := by
      dsimp only [pairErr]
      refine add_nonneg (Finset.sum_nonneg fun _ _ => ?_) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
      · unfold FinProbSpace.condExp; split_ifs; exact le_rfl
        exact div_nonneg (Finset.sum_nonneg fun ω' _ => by split_ifs; exact mul_nonneg (μ.prob_nonneg ω') (by dsimp only; split_ifs <;> norm_num); exact le_rfl)
          (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
      · unfold FinProbSpace.condExp; split_ifs; exact le_rfl
        exact div_nonneg (Finset.sum_nonneg fun ω' _ => by split_ifs; exact mul_nonneg (μ.prob_nonneg ω') (by dsimp only; split_ifs <;> norm_num); exact le_rfl)
          (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
    rw [hSumS0] at hLeaveHi hLeaveLo
    rw [abs_le]; constructor <;> linarith only [hLeaveHi, hLeaveLo, hDiedHi, hDiedLo, hCloseEq, hPSubEq, hOvNN, hProdNN, hPairNN]
  -- Assemble signed identity retaining `+ b3Res` inside the LHS abs!
  have hInflowEq :
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) =
      ∑ d : PaperBand1DirIdx R0,
        if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0 := by
    have hMulIn : ∀ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) =
        ∑ d : PaperBand1DirIdx R0,
          if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d * wt v else 0 := fun v _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hMulIn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases hσd : σ d
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [true_and, ↓reduceIte]
      have hNeUpd : Function.update σ d false ≠ σ := fun h => by have := congrFun h d; simp [hσd] at this
      have hFilt : ((st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ)).filter
            (fun v => siteStateSig st v = Function.update σ d false) =
          stateLabeledOpenSet st A (Function.update σ d false) := by
        ext v; simp only [Finset.mem_filter, stateLabeledOpenSet]
        exact ⟨fun ⟨⟨hv, _⟩, hEq⟩ => ⟨hv, hEq⟩, fun ⟨hv, hEq⟩ => ⟨⟨hv, hEq ▸ hNeUpd⟩, hEq⟩⟩
      rw [← Finset.sum_filter, hFilt, ← Finset.mul_sum]; rfl
  have hOutflowEq :
      (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)) =
      ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
        weightedStateOpenCount wt st A σ := by
    unfold weightedStateOpenCount; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hDriftEq : drift =
      (∑ d : PaperBand1DirIdx R0,
          if σ d = true then rC d * weightedStateOpenCount wt st A (Function.update σ d false) else 0) -
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) *
          weightedStateOpenCount wt st A σ := by
    dsimp only [drift]; unfold metzlerOp; ring
  rw [hDecomp, hDriftEq, ← hInflowEq, ← hOutflowEq]
  have hDiffSigned :
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
       (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω)) -
      ((∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) -
       (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate))) + b3Res =
      (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)) -
      (∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))) := by
    dsimp only [b3Res]
    have hE1 : (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * (μ.condExp ℱ k (enter v) ω -
            ∑ d : PaperBand1DirIdx R0,
              if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)) =
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), wt v * μ.condExp ℱ k (enter v) ω) -
        (∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
          wt v * ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hE2 : (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))) =
        (∑ v ∈ stateLabeledOpenSet st A σ, wt v * μ.condExp ℱ k (leave v) ω) -
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate)) -
        (∑ v ∈ stateLabeledOpenSet st A σ,
          wt v * (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hE1, hE2]
  rw [hDiffSigned]
  have hSumEnter :
      |∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
        wt v * (μ.condExp ℱ k (enter v) ω -
          ∑ d : PaperBand1DirIdx R0,
            if σ d = true ∧ siteStateSig st v = Function.update σ d false then rC d else 0)| ≤
      ∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0 := by
    calc _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ),
              |wt v * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (st.openSet ∩ A).filter (fun v => siteStateSig st v ≠ σ), pairErr v := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul]; exact le_trans (mul_le_mul (hwt v) (hEnterBound v hv) (abs_nonneg _) zero_le_one) (one_mul _).le
      _ = _ := by rw [Finset.sum_filter]
  have hSumLeave :
      |∑ v ∈ stateLabeledOpenSet st A σ,
        wt v * (μ.condExp ℱ k (leave v) ω - ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax k + barAlphaRate) -
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))))| ≤
      ∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec k st v +
         (spec.hLowMax k + spec.pSub k v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate k l) + spec.hLowMax k + band3DelProb spec k st v) +
         pairErr v) := by
    calc _ ≤ ∑ v ∈ stateLabeledOpenSet st A σ, |wt v * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
            rw [abs_mul]; exact le_trans (mul_le_mul (hwt v) (hLeaveBound v hv) (abs_nonneg _) zero_le_one) (one_mul _).le
  exact le_trans (abs_sub _ _) (by linarith only [hSumEnter, hSumLeave])

/-! ### 2. Unsigned Schur Control for `egloCharMigIntScalar` & Relative-Scale Perturbations -/

/-- Exact rewrite of the interior migration sum `-(2 / n²) ∑ u_{s'} w * egloCharMigIntScalar`
    into `-(2 / n⁵) * band3WeightedKernelForm` with explicit relative weight `γ(c₂)`! -/
theorem sum_charTotalW_mul_egloCharMigIntScalar_eq_kernelForm
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (j : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let s := certStageOfStep n j
    let γ : PaperRefinedCell R0 → ℝ := fun c₂ =>
      let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      if c₂ ∈ spec.A_cur j ∧ u2 ≠ 0 ∧ Q2 ≠ 0 then (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) else 0
    (2 / ((n : ℝ) ^ 2)) *
      (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c₃ *
        ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm *
            egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm) =
    (2 / ((n : ℝ) ^ 5)) *
      band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st a isIm s' γ := by
  intro spec s γ
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Notice `egloCharMigIntScalar` sums `c₂ ∈ spec.A_cur j`; for every `c₂ ∈ paperRefinedCellFinset`,
  -- if `c₂ ∉ spec.A_cur j` then `γ c₂ = 0`, and if `c₂ ∈ spec.A_cur j` then `0 < u2` (`unifiedStageCellVelGen`).
  -- And if `Q2 = 0` then `spec.pCell j c₂ / Q2 = 0` in Lean (`x / 0 = 0`), matching `γ c₂ = 0`!
  unfold egloCharMigIntScalar band3WeightedKernelForm
  have hActSub : spec.A_cur j ⊆ paperRefinedCellFinset R0 M_dir := fun c₂ hc₂ => by
    dsimp only [spec, concretePaperSpecFull] at hc₂
    exact (unifiedStageActiveCellsGen_mem_cases (gridTreeGet certStageGrid) _ hc₂).1
  have hPerB3 : ∀ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∀ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
      ∑ c₂ ∈ spec.A_cur j,
        (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
              (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
                egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                  (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm))) =
      (1 / ((n : ℝ) ^ 3)) *
        ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            (γ c₂ * unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂ *
              charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) n j c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false) := by
    intro c₃ _ ij₃ _
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.inter_eq_right.mpr hActSub, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
    by_cases hc2A : c₂ ∈ spec.A_cur j
    · rw [if_pos hc2A]
      set u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
      set qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      set Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      have hqHat2Pos : 0 < qHat2 := mul_pos (charBetaTot_pos M_dir n j c₂) (Real.exp_pos _)
      by_cases hQ2Zero : Q2 = 0
      · have hγ0 : γ c₂ = 0 := by dsimp only [γ]; rw [if_neg (fun h => h.2.2 hQ2Zero)]
        rw [hQ2Zero, div_zero, zero_mul]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun _ _ => by rw [hγ0, zero_mul, zero_mul, zero_mul]
      · by_cases hu2Zero : u2 = 0
        · have hp2Zero : spec.pCell j c₂ = 0 := by
            change unifiedStagePCellGen (gridTreeGet certValGrid) certStageMass R0 M_dir (certStageOfStep n j) c₂ = 0
            have hu2Z : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n j) c₂ = 0 := hu2Zero
            rw [unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ R0 M_dir (certStageOfStep n j) hc2A, hu2Z, zero_mul]
          have hγ0 : γ c₂ = 0 := by dsimp only [γ]; rw [if_neg (fun h => h.2.1 hu2Zero)]
          rw [hp2Zero, zero_div, zero_mul]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun _ _ => by rw [hγ0, zero_mul, zero_mul, zero_mul]
        · have hγEq : γ c₂ * u2 = (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2) := by
            have hγDef : γ c₂ = (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) := by
              dsimp only [γ]; exact if_pos ⟨hc2A, hu2Zero, hQ2Zero⟩
            rw [hγDef]; field_simp [hu2Zero] <;> ring
          -- Exact `N_{B₂}` cancellation between `egloT2Hat` (divides by `N_{B₂}`) and `∑ egloQHat` (multiplies by `N_{B₂}`)!
          have hCancelN2 : ∀ c₁ : PaperRefinedCell R0, ∀ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm) =
              qHat2 * charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false := by
            intro c₁ ij₂ _
            by_cases hN0 : (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).card = 0
            · have hEmp : microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩ = ∅ := Finset.card_eq_zero.mp hN0
              have hT0 : egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ = 0 := by
                unfold egloT2Hat; simp [hN0]
              have hCos0 : ∀ v, band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁) ∅ false = 0 := fun v => by
                unfold band3CollinearPairsCos; simp
              rw [hT0, zero_mul, hEmp]
              simp [hCos0]
            · have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).card : ℝ) :=
                Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
              have hβPos := charBetaTot_pos M_dir n j c₂
              have hqSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂ := Real.exp_pos _
              unfold egloT2Hat charTotalW charYVec
              simp only [if_neg hNBPos.ne', if_neg hN0, ← Finset.sum_div]
              have hqEq : qHat2 = charBetaTot M_dir n j c₂ * concreteQSlHatGen (gridTreeGet certStageGrid)
                  (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂ := rfl
              rw [hqEq]; field_simp [hNBPos.ne', hβPos.ne', hqSlPos.ne'] <;> ring
          have hSwap :
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                  (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
                    egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                      (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm))) =
              (qHat2 / (n : ℝ)) *
                ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
                  charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm *
                    (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                      unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) n j c₁ *
                      ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                        band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                          (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false) := by
            have hLHS1 : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                    (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
                      egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                        (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm))) =
                ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
                  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                      certStageMass (certStageOfStep n) n j c₁ / (n : ℝ)) *
                    (egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                      (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm)) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            rw [hLHS1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ij₂ hij₂ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [hCancelN2 c₁ ij₂ hij₂]; ring
          rw [hSwap, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij₂ _ => ?_
          rw [hγEq]; field_simp [hnPos.ne'] <;> ring
    · rw [if_neg hc2A]
      have hγ0 : γ c₂ = 0 := by dsimp only [γ]; rw [if_neg (fun h => hc2A h.1)]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun _ _ => by rw [hγ0, zero_mul, zero_mul, zero_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₃ hc₃ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij₃ hij₃ => ?_
  rw [hPerB3 c₃ hc₃ ij₃ hij₃, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij₂ _ => by ring

set_option maxHeartbeats 800000 in
/-- **GENERAL UNSIGNED SCHUR BOUND FOR `egloCharMigIntScalar`**:
    Controls `(2 / n²) * ∑ c₃, u_{s'} c₃ * ∑ ij₃, |f c₃ ij₃| * |egloCharMigIntScalar B₃|` for ANY
    test array `f` (used for both `r_j` and the `O(ln n / n)` scale-factor perturbation!) via `DEM.schur_test_L2`. -/
theorem charEnergyStageInt_migScalar_schur_le
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) (hRB2 : 1 ≤ RB2)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (a : NonTrivCharIdx D₀) (isIm : Bool) (s' : Fin 10594)
    (f : PaperRefinedCell R0 → Fin m × Fin m → ℝ)
    {M_γ : ℝ} (hMγ0 : 0 ≤ M_γ)
    (hγLe : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₂
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2) ≤ M_γ * u2) :
    let hn : 0 < n := by omega
    let s := certStageOfStep n j
    let normF : ℝ := ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c₃ *
      ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
        (((microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) * (f c₃ ij₃) ^ 2
    (2 / ((n : ℝ) ^ 2)) *
      (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c₃ *
        ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
          |f c₃ ij₃| * |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm|) ≤
      M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) *
        Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, s)) *
        Real.sqrt normF := by
  intro hn s normF
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let ρ : PaperRefinedCell R0 → ℝ :=
    unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) n j
  have hρNN : ∀ c, 0 ≤ ρ c := fun c => unifiedStepCellDensityGen_nonneg _ _ _ _ n j c
  have hρLe : ∀ c, ρ c ≤ 320000 := fun c => unifiedStepCellDensity_le hn hjN c
  let u_s : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s
  let u_s' : PaperRefinedCell R0 → ℝ :=
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s'
  let allFull : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
    ((paperRefinedCellFinset R0 M_dir).sigma (fun c => fullMicroSquares hn R0 M_dir hm c)).map
      ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩
  let I_ne : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
    allFull.filter fun p => (microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card ≠ 0
  let μI : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    u_s p.1 * (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  let μJ : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    u_s' p.1 * (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  let x : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
    |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨p.1, p.2.1, p.2.2⟩ a isIm|
  let y : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p => |f p.1 p.2|
  let K : (PaperRefinedCell R0 × (Fin m × Fin m)) → (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p₂ p₃ =>
    let N₂ := ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)
    let N₃ := ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)
    if N₂ = 0 ∨ N₃ = 0 then 0
    else (2 / ((n : ℝ) * N₂ * N₃)) * M_γ *
      ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
        ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
          (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
            (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)
  have hActSub : spec.A_cur j ⊆ paperRefinedCellFinset R0 M_dir := fun c₂ hc₂ => by
    dsimp only [spec, concretePaperSpecFull] at hc₂
    exact (unifiedStageActiveCellsGen_mem_cases (gridTreeGet certStageGrid) _ hc₂).1
  have hSumAll : ∀ g : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ,
      (∑ p ∈ allFull, g p) = ∑ c ∈ paperRefinedCellFinset R0 M_dir,
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, g (c, ij) := fun g => by
    dsimp only [allFull]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
  -- Pointwise bound on `|egloCharMigIntScalar B₃|`:
  have hMigAbs : ∀ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∀ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
      |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm| ≤
        (1 / ((n : ℝ) ^ 3)) * ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            (M_γ * u_s c₂ * |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm|) *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ)) := by
    intro c₃ _ ij₃ _
    unfold egloCharMigIntScalar
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    have hPerC2 : ∀ c₂ ∈ spec.A_cur j,
        |(spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
            (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm)))| ≤
        (1 / ((n : ℝ) ^ 3)) * ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
          (M_γ * u_s c₂ * |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm|) *
          (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ)) := by
      intro c₂ hc₂
      set qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      have hqHat2Pos : 0 < qHat2 := mul_pos (charBetaTot_pos M_dir n j c₂) (Real.exp_pos _)
      have hpQNN : 0 ≤ spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
        div_nonneg (spec.hp0 j c₂ hc₂) (Nat.cast_nonneg _)
      rw [abs_mul, abs_of_nonneg hpQNN]
      have hIn : |∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (ρ c₁ / (n : ℝ)) *
            (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm))| ≤
          (qHat2 / (n : ℝ)) * ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm| *
            (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hEachC1 : ∀ c₁ ∈ paperRefinedCellFinset R0 M_dir,
            |(ρ c₁ / (n : ℝ)) * ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm)| ≤
            (ρ c₁ / (n : ℝ)) * ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              qHat2 * |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm| *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                  (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ) := fun c₁ _ => by
          rw [abs_mul, abs_of_nonneg (div_nonneg (hρNN c₁) hnPos.le)]
          refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij₂ _ => ?_))
            (div_nonneg (hρNN c₁) hnPos.le)
          by_cases hN0 : (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).card = 0
          · have hT0 : egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ = 0 := by
              unfold egloT2Hat; simp [hN0]
            rw [hT0, zero_mul, abs_zero]; positivity
          · have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
            have hβPos := charBetaTot_pos M_dir n j c₂
            have hqSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂ := Real.exp_pos _
            have hProd : egloT2Hat hn R0 M_dir RB2 D₀ hm a isIm c₁ ⟨c₂, ij₂.1, ij₂.2⟩ ⟨c₃, ij₃.1, ij₃.2⟩ *
                (∑ σ₂ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c₂, ij₂.1, ij₂.2⟩ σ₂ a isIm) =
                qHat2 * charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                  band3CollinearPairsCos D₀ a RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) false := by
              unfold egloT2Hat charTotalW charYVec
              simp only [if_neg hNBPos.ne', if_neg hN0, ← Finset.sum_div]
              have hqEq : qHat2 = charBetaTot M_dir n j c₂ * concreteQSlHatGen (gridTreeGet certStageGrid)
                  (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂ := rfl
              rw [hqEq]; field_simp [hNBPos.ne', hβPos.ne', hqSlPos.ne'] <;> ring
            rw [hProd, abs_mul, abs_mul, abs_of_pos hqHat2Pos]
            refine mul_le_mul_of_nonneg_left
              (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ =>
                abs_band3CollinearPairsCos_le D₀ a RB2 v _ _ false)) (by positivity)
        calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, _ := Finset.sum_le_sum hEachC1
          _ = _ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ij₂ _ =>
                Finset.sum_congr rfl fun c₁ _ =>
                  Finset.sum_congr rfl fun v _ => by ring
      have hMul := mul_le_mul_of_nonneg_left hIn hpQNN
      rw [← mul_assoc] at hMul
      have hScal : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) * (qHat2 / (n : ℝ)) ≤
          (1 / ((n : ℝ) ^ 3)) * (M_γ * u_s c₂) := by
        have hG := hγLe c₂ hc₂
        have hEq1 : (spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) * (qHat2 / (n : ℝ)) =
            (1 / ((n : ℝ) ^ 3)) * ((spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)) *
              (((n : ℝ) ^ 2) * qHat2)) := by field_simp [hnPos.ne']
        rw [hEq1]; exact mul_le_mul_of_nonneg_left hG (by positivity)
      refine le_trans hMul (le_trans (mul_le_mul_of_nonneg_right hScal (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (hρNN _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))) ?_)
      rw [mul_assoc, Finset.mul_sum]
      exact le_of_eq (congrArg ((1 / ((n : ℝ) ^ 3)) * ·) (Finset.sum_congr rfl fun ij₂ _ => by ring))
    exact le_trans (Finset.sum_le_sum hPerC2)
      (Finset.sum_le_sum_of_subset_of_nonneg hActSub fun c₂ _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg hMγ0 (unifiedStageCellVelGen_nonneg _ _ _ _ _)) (abs_nonneg _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (hρNN _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))))
  -- Reduce to `∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * y p₃` and apply `DEM.schur_test_L2`!
  have hLHSLe :
      (2 / ((n : ℝ) ^ 2)) *
        (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, u_s' c₃ *
          ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            |f c₃ ij₃| * |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm|) ≤
      ∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * y p₃ := by
    have h1 : (2 / ((n : ℝ) ^ 2)) *
        (∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, u_s' c₃ *
          ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            |f c₃ ij₃| * |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₃, ij₃.1, ij₃.2⟩ a isIm|) ≤
        (2 / ((n : ℝ) ^ 5)) *
          ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              u_s' c₃ * |f c₃ ij₃| * (M_γ * u_s c₂ * |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm|) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                  (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c₃ hc₃ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ij₃ hij₃ => mul_le_mul_of_nonneg_left (hMigAbs c₃ hc₃ ij₃ hij₃) (abs_nonneg _))
          (unifiedStageCellVelGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s' c₃))
        (show 0 ≤ 2 / ((n : ℝ) ^ 2) by positivity)) (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₃ _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij₃ _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun ij₂ _ => by ring
    refine le_trans h1 (le_of_eq ?_)
    have hMap : (2 / ((n : ℝ) ^ 5)) *
          ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              u_s' c₃ * |f c₃ ij₃| * (M_γ * u_s c₂ * |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c₂, ij₂.1, ij₂.2⟩ a isIm|) *
              (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
                ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩,
                  (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                    (microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩) : ℝ)) =
        ∑ p₂ ∈ allFull, ∑ p₃ ∈ allFull, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * y p₃ := by
      rw [hSumAll]
      simp_rw [hSumAll]
      rw [Finset.mul_sum]
      have hRHS : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
            ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
              μI (c₂, ij₂) * μJ (c₃, ij₃) * K (c₂, ij₂) (c₃, ij₃) * x (c₂, ij₂) * y (c₃, ij₃)) =
          ∑ c₃ ∈ paperRefinedCellFinset R0 M_dir, ∑ ij₃ ∈ fullMicroSquares hn R0 M_dir hm c₃,
            ∑ ij₂ ∈ fullMicroSquares hn R0 M_dir hm c₂,
              μI (c₂, ij₂) * μJ (c₃, ij₃) * K (c₂, ij₂) (c₃, ij₃) * x (c₂, ij₂) * y (c₃, ij₃) := fun c₂ _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₃ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hRHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₃ _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ij₃ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij₂ _ => ?_
      dsimp only [μI, μJ, K, x, y]
      by_cases hN2 : ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩).card : ℝ) = 0
      · have hE2 : microSubCellPts hn R0 M_dir hm ⟨c₂, ij₂.1, ij₂.2⟩ = ∅ :=
          Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hN2)
        have hB0 : ∀ c₁ v, (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) ∅ : ℝ) = 0 := fun c₁ v => by
          unfold band3CollinearPairs; simp
        rw [if_pos (Or.inl hN2), hE2]; simp [hB0]
      · by_cases hN3 : ((microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩).card : ℝ) = 0
        · have hE3 : microSubCellPts hn R0 M_dir hm ⟨c₃, ij₃.1, ij₃.2⟩ = ∅ :=
            Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hN3)
          rw [if_pos (Or.inr hN3), hE3]; simp
        · rw [if_neg (not_or.mpr ⟨hN2, hN3⟩)]; field_simp [hnPos.ne', hN2, hN3] <;> ring
    rw [hMap]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p₂ hp₂ hNot => ?_) |>.trans
      (Finset.sum_congr rfl fun p₂ _ => Finset.sum_subset (Finset.filter_subset _ _) fun p₃ hp₃ hNot => ?_)
    · refine Finset.sum_eq_zero fun p₃ _ => ?_
      have h0 : (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hp₂, hNe⟩)
      dsimp only [μI]; simp [h0]
    · have h0 : (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hp₃, hNe⟩)
      dsimp only [μJ]; simp [h0]
  -- Row/column sums bounded identically to `charEnergyStageInt_kernel_schur_le`!
  let M_rc : ℝ := M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
  have hMrcNN : 0 ≤ M_rc := by dsimp only [M_rc]; positivity
  have hDisjCells : ((paperRefinedCellFinset R0 M_dir : Finset (PaperRefinedCell R0)) : Set _).PairwiseDisjoint
      (fun c => paperRefinedCellPts hn R0 M_dir c) := by
    intro c₁ _ c₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hNe (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hDisjIne : (I_ne : Set (PaperRefinedCell R0 × (Fin m × Fin m))).PairwiseDisjoint
      (fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩) :=
    fun p₁ _ p₂ _ hNe => fullMicroSquares_disjoint_pts hn R0 M_dir hm hNe
  have hKnn : ∀ p₂ ∈ I_ne, ∀ p₃ ∈ I_ne, 0 ≤ K p₂ p₃ := fun p₂ _ p₃ _ => by
    dsimp only [K]; split_ifs; exact le_rfl
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (hρNN _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hRow : ∀ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μJ p₃ * |K p₂ p₃| ≤ M_rc := by
    intro p₂ hp₂
    have hN2Ne : (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card ≠ 0 := (Finset.mem_filter.mp hp₂).2
    have hN2Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN2Ne)
    have hEach : ∀ p₃ ∈ I_ne, μJ p₃ * |K p₂ p₃| ≤
        (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ))) *
          ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
      intro p₃ hp₃
      have hN3Ne : (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card ≠ 0 := (Finset.mem_filter.mp hp₃).2
      have hN3Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN3Ne)
      rw [abs_of_nonneg (hKnn p₂ hp₂ p₃ hp₃)]
      dsimp only [μJ, K]; rw [if_neg (not_or.mpr ⟨hN2Pos.ne', hN3Pos.ne'⟩)]
      have hSymm : ∀ c₁, (∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)) =
          ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
            (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
        intro c₁; exact_mod_cast sum_band3CollinearPairs_swap_v_w RB2 (paperRefinedCellPts hn R0 M_dir c₁) _ _
      have hSimp : ∀ S : ℝ,
          u_s' p₃.1 * (((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((2 / ((n : ℝ) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
              ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) * M_γ * S) =
          (2 * u_s' p₃.1 * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ))) * S := fun S => by
        field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne'] <;> ring
      rw [hSimp]
      have hSumLe : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)) ≤
          (320000 : ℝ) * ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
        calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (320000 : ℝ) *
                  ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) :=
                Finset.sum_le_sum fun c₁ _ => mul_le_mul_of_nonneg_right (hρLe c₁) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = (320000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                  ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
                    (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
                rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun c₁ _ => hSymm c₁
          _ = _ := by rw [Finset.sum_comm]
      have huLe := stage_cell_velocity_le s' p₃.1
      have hPrefLe : 2 * u_s' p₃.1 * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)) ≤
          2 * (160000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith only [huLe, hMγ0]) (by positivity)
      have hMul := mul_le_mul hPrefLe hSumLe
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hρNN _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
      refine le_trans hMul (le_of_eq ?_); ring
    calc _ ≤ (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ))) *
              ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩,
                ∑ p₃ ∈ I_ne, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                  (band3CollinearPairs RB2 w (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩) : ℝ) := by
            refine le_trans (Finset.sum_le_sum hEach) (le_of_eq ?_)
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ))) *
              (((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
                    refine Finset.sum_le_sum fun w _ => ?_
                    rw [Finset.sum_comm, ← band3CollinearPairs_biUnion RB2 w (paperRefinedCellFinset R0 M_dir)
                      (paperRefinedCellPts hn R0 M_dir) hDisjCells I_ne (fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩) hDisjIne]
                    exact band3CollinearPairs_le_24_sq_log hn3 hRB2 w _ _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_rc := by dsimp only [M_rc]; field_simp [hnPos.ne', hN2Pos.ne'] <;> ring
  have hCol : ∀ p₃ ∈ I_ne, ∑ p₂ ∈ I_ne, μI p₂ * |K p₂ p₃| ≤ M_rc := by
    intro p₃ hp₃
    have hN3Ne : (microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card ≠ 0 := (Finset.mem_filter.mp hp₃).2
    have hN3Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN3Ne)
    have hEach : ∀ p₂ ∈ I_ne, μI p₂ * |K p₂ p₃| ≤
        (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) *
          ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
                (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
      intro p₂ hp₂
      have hN2Ne : (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card ≠ 0 := (Finset.mem_filter.mp hp₂).2
      have hN2Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN2Ne)
      rw [abs_of_nonneg (hKnn p₂ hp₂ p₃ hp₃)]
      dsimp only [μI, K]; rw [if_neg (not_or.mpr ⟨hN2Pos.ne', hN3Pos.ne'⟩)]
      have hSimp : ∀ S : ℝ,
          u_s p₂.1 * (((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((2 / ((n : ℝ) * ((microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩).card : ℝ) *
              ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) * M_γ * S) =
          (2 * u_s p₂.1 * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) * S := fun S => by
        field_simp [hnPos.ne', hN2Pos.ne', hN3Pos.ne'] <;> ring
      rw [hSimp]
      have hSumLe : (∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, ρ c₁ *
            ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ)) ≤
          (320000 : ℝ) * ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
            ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
              (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
        calc _ ≤ ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir, (320000 : ℝ) *
                  ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) :=
                Finset.sum_le_sum fun c₁ _ => mul_le_mul_of_nonneg_right (hρLe c₁) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = (320000 : ℝ) * ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                  ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) :=
                (Finset.mul_sum _ _ _).symm
          _ = _ := by rw [Finset.sum_comm]
      have huLe := stage_cell_velocity_le s p₂.1
      have hPrefLe : 2 * u_s p₂.1 * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)) ≤
          2 * (160000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith only [huLe, hMγ0]) (by positivity)
      have hMul := mul_le_mul hPrefLe hSumLe
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hρNN _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
      refine le_trans hMul (le_of_eq ?_); ring
    calc _ ≤ (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) *
              ∑ v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩,
                ∑ p₂ ∈ I_ne, ∑ c₁ ∈ paperRefinedCellFinset R0 M_dir,
                  (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (microSubCellPts hn R0 M_dir hm ⟨p₂.1, p₂.2.1, p₂.2.2⟩) : ℝ) := by
            refine le_trans (Finset.sum_le_sum hEach) (le_of_eq ?_)
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * (160000 : ℝ) * (320000 : ℝ) * M_γ / (((n : ℝ) ^ 3) * ((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ))) *
              (((microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _v ∈ microSubCellPts hn R0 M_dir hm ⟨p₃.1, p₃.2.1, p₃.2.2⟩, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    rw [Finset.sum_comm, ← band3CollinearPairs_biUnion RB2 v (paperRefinedCellFinset R0 M_dir)
                      (paperRefinedCellPts hn R0 M_dir) hDisjCells I_ne (fun p => microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩) hDisjIne]
                    exact band3CollinearPairs_le_24_sq_log hn3 hRB2 v _ _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_rc := by dsimp only [M_rc]; field_simp [hnPos.ne', hN3Pos.ne'] <;> ring
  have hSchur := schur_test_L2 I_ne I_ne μI μJ K x y
    (fun p _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))
    (fun p _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))
    hRow hCol
  have hSumX : (∑ p ∈ I_ne, μI p * (x p) ^ 2) ≤ charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, s) := by
    calc _ ≤ ∑ p ∈ allFull, μI p * (x p) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _)
      _ = ∑ c ∈ paperRefinedCellFinset R0 M_dir, u_s c *
            ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
              (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ a isIm) ^ 2 := by
            rw [hSumAll]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by dsimp only [μI, x]; rw [sq_abs]; ring
      _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
            (unifiedStageCellVelGen_nonneg _ _ _ _ _)
  have hSumY : (∑ p ∈ I_ne, μJ p * (y p) ^ 2) ≤ normF := by
    calc _ ≤ ∑ p ∈ allFull, μJ p * (y p) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _)
      _ = normF := by
            rw [hSumAll]; dsimp only [normF]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by dsimp only [μJ, y]; rw [sq_abs]; ring
  have hNormFNN : 0 ≤ normF := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
  have hENN := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, s)
  have hSqLe : (∑ p₂ ∈ I_ne, ∑ p₃ ∈ I_ne, μI p₂ * μJ p₃ * K p₂ p₃ * x p₂ * y p₃) ^ 2 ≤
      (M_rc * Real.sqrt (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, s)) * Real.sqrt normF) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hENN, Real.sq_sqrt hNormFNN]
    have hM := mul_le_mul hSumX hSumY (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (sq_nonneg _)) hENN
    calc _ ≤ (M_rc * M_rc) * (∑ p ∈ I_ne, μI p * (x p) ^ 2) * (∑ p ∈ I_ne, μJ p * (y p) ^ 2) := hSchur
      _ = (M_rc ^ 2) * ((∑ p ∈ I_ne, μI p * (x p) ^ 2) * (∑ p ∈ I_ne, μJ p * (y p) ^ 2)) := by ring
      _ ≤ (M_rc ^ 2) * (charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (a, isIm, s) * normF) :=
            mul_le_mul_of_nonneg_left hM (sq_nonneg _)
      _ = _ := by ring
  have hFin := Real.sqrt_le_sqrt hSqLe
  rw [Real.sqrt_sq (Finset.sum_nonneg fun p₂ hp₂ => Finset.sum_nonneg fun p₃ hp₃ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))
          (mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity))) (hKnn p₂ hp₂ p₃ hp₃)) (abs_nonneg _)) (abs_nonneg _)),
      Real.sqrt_sq (by positivity)] at hFin
  exact le_trans hLHSLe hFin

/-! ### 3. Micro-Cell `charYVec` Signed Drift & Full `charEnergyStageInt` One-Step Supermartingale Drift -/

/-- Exact micro-cell one-step conditional drift of `charYVec` isolating the signed Band-3 migration
    `-(qSl_j / qSl_{j+1}) * (egloCharMigIntScalar / N_B) * v_j σ`! -/
theorem charYVec_oneStep_condExp_signed
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    {j : ℕ} (hj : j < N) (c : PaperRefinedCell R0) (ij : Fin m × Fin m)
    (hBNe : (microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0)
    (a : NonTrivCharIdx D₀) (isIm : Bool) (σ : Band1StateSig R0)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace
      (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j ω ≠ 0)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩,
      v ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩,
      ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) v) +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l) ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ∧
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ 1 ∧
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l) < 1)
    {Δ_max rem_B3 err_ov : ℝ}
    (hΔLe1 : Δ_max ≤ 1)
    (hΔBound : (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
      concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) *
      Real.log (n : ℝ) ≤ Δ_max)
    (hB3Decomp :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
      let q3 := band1SigProbStep M_dir n j c σ *
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      |(∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ,
          egloCharWeight D₀ a isIm v *
            (band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))) -
        egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm * q3| ≤ rem_B3)
    (hOvLe :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let A := microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩
      let died : (Fin n × Fin n) → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
        fun v ω' => v ∉ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet
      let hit : (Fin n × Fin n) → PaperBand1DirIdx R0 →
          (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
        fun v d ω' => (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState (band1LineOfPtDir d v) =
          bumpLineState (st.lineState (band1LineOfPtDir d v))
      let pairErr : (Fin n × Fin n) → ℝ := fun v =>
        (∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => siteStateSig st v d = false),
            μ.condExp ℱ j (fun ω' => if died v ω' ∧ hit v d ω' then (1 : ℝ) else 0) ω) +
        (∑ d₁ : PaperBand1DirIdx R0, ∑ d₂ ∈ Finset.univ.erase d₁,
            μ.condExp ℱ j (fun ω' => if hit v d₁ ω' ∧ hit v d₂ ω' then (1 : ℝ) else 0) ω)
      (∑ v ∈ stateLabeledOpenSet st A σ,
        (step3OverlapErr spec j st v +
         (spec.hLowMax j + spec.pSub j v) *
           ((∑ l ∈ band1CloseSet spec st v, spec.targetRate j l) + spec.hLowMax j + band3DelProb spec j st v) +
         pairErr v)) +
      (∑ v ∈ st.openSet ∩ A, if siteStateSig st v ≠ σ then pairErr v else 0) ≤ err_ov) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
    let NB := ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
    let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let y0 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm
    |μ.condExp ℱ j (fun ω' =>
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ -
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B a isIm σ) ω +
      (q0 / q1) * (egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm / NB) *
        band1SigProbStep M_dir n j c σ| ≤
      3 * |metzlerOp rC y0 σ - y0 σ| +
      (3 * Δ_max ^ 2 + 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))) * |y0 σ| +
      (rem_B3 + err_ov) / (NB * q1) := by
  intro hn spec μ ℱ st B NB q0 q1 rC y0
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNBPos : 0 < NB := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBNe)
  have hq0Pos : 0 < q0 := Real.exp_pos _
  have hq1Pos : 0 < q1 := Real.exp_pos _
  let barAlphaRate : ℝ :=
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 j c * (Real.log (n : ℝ) / (n : ℝ))
  let Δ_ex : ℝ :=
    (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
    concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ)
  have hQRatioEq : q0 / q1 = Real.exp Δ_ex := by
    dsimp only [q0, q1, Δ_ex]; unfold concreteQSlHatGen
    rw [← Real.exp_sub]; congr 1; ring
  have hΔNN : 0 ≤ Δ_ex := by
    dsimp only [Δ_ex]
    exact concreteAlphaTotGen_step_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn3 R0 M_dir RB2 hC0 huMax heta1 j c
  have hΔLe1' : Δ_ex ≤ 1 := le_trans hΔBound hΔLe1
  have hExpLe3 : Real.exp Δ_ex ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr hΔLe1') (by linarith [Real.exp_one_lt_d9])
  have hQuadErr : |Δ_ex - (spec.hLowMax j + barAlphaRate)| ≤
      (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by
    have hQ := concreteAlphaTotGen_step_sub_left_le hn3 R0 M_dir RB2 (C0 := C0) (uMax := uMax) (eta1 := eta1) j c
    change |Δ_ex - (concreteHLowMax C0 uMax eta1 n j + barAlphaRate)| ≤ _
    dsimp only [Δ_ex, barAlphaRate] at hQ ⊢
    rw [abs_of_nonneg hQ.1]
    exact hQ.2
  -- Exact scalar Taylor bound: `|(exp Δ_ex - 1) - exp Δ_ex * (hLowMax + barAlphaRate)| ≤ 3 Δ_max² + 3 * quadErr`!
  have hScalarCancel : |(q0 / q1 - 1) - (q0 / q1) * (spec.hLowMax j + barAlphaRate)| ≤
      3 * Δ_max ^ 2 + 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
    rw [hQRatioEq]
    have hId : (Real.exp Δ_ex - 1) - Real.exp Δ_ex * (spec.hLowMax j + barAlphaRate) =
        (Real.exp Δ_ex - 1 - Δ_ex) - (Real.exp Δ_ex - 1) * Δ_ex +
        Real.exp Δ_ex * (Δ_ex - (spec.hLowMax j + barAlphaRate)) := by ring
    rw [hId]
    have hE1 : |Real.exp Δ_ex - 1 - Δ_ex| ≤ Δ_ex ^ 2 := by
      have hUp := Real.exp_bound (by rw [abs_of_nonneg hΔNN]; exact hΔLe1' : |Δ_ex| ≤ 1) (n := 2) (by norm_num)
      -- Simpler direct Taylor bound: `1 + x ≤ exp x` and `exp x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`:
      have hLo : 0 ≤ Real.exp Δ_ex - 1 - Δ_ex := by linarith [Real.add_one_le_exp Δ_ex]
      have hHi : Real.exp Δ_ex - 1 - Δ_ex ≤ Δ_ex ^ 2 := by
        have hSub := Real.sum_le_exp_of_nonneg hΔNN 2
        have hT := Real.exp_bound (x := Δ_ex) (by rw [abs_of_nonneg hΔNN]; exact hΔLe1') (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, zero_add, pow_one, Nat.factorial_one] at hT
        have hUp' := (abs_le.mp hT).2
        have hFac : (1 : ℝ) * ((2 : ℕ).succ : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℝ)) = 3 / 4 := by norm_num
        rw [abs_of_nonneg hΔNN] at hUp'
        nlinarith only [hUp', sq_nonneg Δ_ex]
      rw [abs_of_nonneg hLo]; exact hHi
    have hE2 : |(Real.exp Δ_ex - 1) * Δ_ex| ≤ 2 * Δ_ex ^ 2 := by
      have h0 : 0 ≤ Real.exp Δ_ex - 1 := by linarith [Real.add_one_le_exp Δ_ex]
      have hLe2 : Real.exp Δ_ex - 1 ≤ 2 * Δ_ex := by
        have h1 := (abs_le.mp hE1).2; nlinarith only [h1, hΔNN, hΔLe1']
      rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg hΔNN]
      nlinarith only [hLe2, hΔNN]
    have hE3 : |Real.exp Δ_ex * (Δ_ex - (spec.hLowMax j + barAlphaRate))| ≤
        3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hExpLe3 hQuadErr (abs_nonneg _) (by norm_num)
    have hSqMono : Δ_ex ^ 2 ≤ Δ_max ^ 2 := pow_le_pow_left₀ hΔNN hΔBound 2
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    linarith only [hE1, hE2, hE3, hSqMono]
  -- Exact conditional-expectation identity for `charYVec (j+1) - charYVec j`:
  have hCEY : μ.condExp ℱ j (fun ω' =>
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ -
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B a isIm σ) ω =
      (1 / (NB * q1)) * μ.condExp ℱ j (fun ω' =>
        weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
        weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω +
      (q0 / q1 - 1) * y0 σ := by
    have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ -
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B a isIm σ =
        (1 / (NB * q1)) *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
           weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) +
        (q0 / q1 - 1) * y0 σ := by
      intro ω' hH _
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      rw [hAtJ]
      have hy0 : charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm σ =
          weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ / (NB * q0) := by
        dsimp only [NB, q0]; unfold charYVec egloQHat; dsimp only; exact if_neg hBNe
      have hy1 : charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ =
          weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ / (NB * q1) := by
        dsimp only [NB, q1]; unfold charYVec egloQHat; dsimp only; exact if_neg hBNe
      change charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ -
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm σ =
        (1 / (NB * q1)) *
          (weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
           weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) +
        (q0 / q1 - 1) * charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm σ
      rw [hy1, hy0]; field_simp [hNBPos.ne', hq0Pos.ne', hq1Pos.ne'] <;> ring
    have hEq := le_antisymm
      (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
      (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
    rw [hEq, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, μ.condExp_const ℱ j _ ω hFiber]
  -- Apply `fullThreeBandKernel_oneStep_weightedStateLabeled_drift_exact_signed`!
  have hSigned := fullThreeBandKernel_oneStep_weightedStateLabeled_drift_exact_signed hn R0 M_dir RB2 C0 uMax eta1
    hj c (microSubCellPts hn R0 M_dir hm B) σ (microSubCellPts_subset_cell hn R0 M_dir hm B)
    (egloCharWeight_abs_le_one D₀ a isIm) ω hFiber hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
  dsimp only at hSigned
  have hDriftScale :
      ((metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ -
        weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) -
       (spec.hLowMax j + barAlphaRate) *
        weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) / (NB * q1) =
      (q0 / q1) * (metzlerOp rC y0 σ - y0 σ) - (q0 / q1) * (spec.hLowMax j + barAlphaRate) * y0 σ := by
    have hYEq : ∀ τ : Band1StateSig R0,
        weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) τ =
          (NB * q0) * y0 τ := fun τ => by
      have hyτ : y0 τ = weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) τ / (NB * q0) := by
        dsimp only [y0, NB, q0]; unfold charYVec egloQHat; dsimp only; exact if_neg hBNe
      rw [hyτ]; field_simp [hNBPos.ne', hq0Pos.ne']
    have hMetScale : metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ =
        (NB * q0) * metzlerOp rC y0 σ := by
      unfold metzlerOp; simp_rw [hYEq]; rw [mul_add, Finset.mul_sum]
      congr 1; ring; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hMetScale, hYEq σ]; field_simp [hNBPos.ne', hq0Pos.ne', hq1Pos.ne'] <;> ring
  -- Combine `hCEY`, `hSigned`, `hB3Decomp`, `hOvLe`, and `hScalarCancel`!
  let b3Res := ∑ v ∈ stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm B) σ,
    egloCharWeight D₀ a isIm v * (band3DelProb spec j st v -
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))
  let migTerm := egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm *
    (band1SigProbStep M_dir n j c σ * q0)
  have hRewrite :
      μ.condExp ℱ j (fun ω' =>
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B a isIm σ -
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B a isIm σ) ω +
      (q0 / q1) * (egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm / NB) *
        band1SigProbStep M_dir n j c σ =
      (q0 / q1) * (metzlerOp rC y0 σ - y0 σ) +
      ((q0 / q1 - 1) - (q0 / q1) * (spec.hLowMax j + barAlphaRate)) * y0 σ +
      (migTerm - b3Res) / (NB * q1) +
      (μ.condExp ℱ j (fun ω' =>
          weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
          weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω -
        ((metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ -
          weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) -
         (spec.hLowMax j + barAlphaRate) *
          weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) + b3Res) / (NB * q1) := by
    rw [hCEY]
    have hMigEq : (q0 / q1) * (egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B a isIm / NB) *
        band1SigProbStep M_dir n j c σ = migTerm / (NB * q1) := by
      dsimp only [migTerm]; field_simp [hNBPos.ne', hq1Pos.ne'] <;> ring
    rw [hMigEq]
    linarith only [hDriftScale,
      show (1 / (NB * q1)) *
          μ.condExp ℱ j (fun ω' =>
            weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
            weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω =
          μ.condExp ℱ j (fun ω' =>
            weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
            weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω / (NB * q1) by ring,
      show (migTerm - b3Res) / (NB * q1) = migTerm / (NB * q1) - b3Res / (NB * q1) by ring,
      show (μ.condExp ℱ j (fun ω' =>
              weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
              weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω -
            ((metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ -
              weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) -
             (spec.hLowMax j + barAlphaRate) *
              weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) + b3Res) / (NB * q1) =
          μ.condExp ℱ j (fun ω' =>
              weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
              weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω / (NB * q1) -
          ((metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ -
            weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) -
           (spec.hLowMax j + barAlphaRate) *
            weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) / (NB * q1) +
          b3Res / (NB * q1) by ring]
  rw [hRewrite]
  have hT1 : |(q0 / q1) * (metzlerOp rC y0 σ - y0 σ)| ≤ 3 * |metzlerOp rC y0 σ - y0 σ| := by
    rw [abs_mul, hQRatioEq, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hExpLe3 (abs_nonneg _)
  have hT2 : |((q0 / q1 - 1) - (q0 / q1) * (spec.hLowMax j + barAlphaRate)) * y0 σ| ≤
      (3 * Δ_max ^ 2 + 3 * ((certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)))) * |y0 σ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hScalarCancel (abs_nonneg _)
  have hT3 : |(migTerm - b3Res) / (NB * q1)| ≤ rem_B3 / (NB * q1) := by
    rw [abs_div, abs_of_pos (mul_pos hNBPos hq1Pos), abs_sub_comm]
    exact div_le_div_of_nonneg_right hB3Decomp (mul_pos hNBPos hq1Pos).le
  have hT4 : |(μ.condExp ℱ j (fun ω' =>
          weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) (microSubCellPts hn R0 M_dir hm B) σ -
          weightedStateOpenCount (egloCharWeight D₀ a isIm) (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (microSubCellPts hn R0 M_dir hm B) σ) ω -
        ((metzlerOp rC (weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B)) σ -
          weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) -
         (spec.hLowMax j + barAlphaRate) *
          weightedStateOpenCount (egloCharWeight D₀ a isIm) st (microSubCellPts hn R0 M_dir hm B) σ) + b3Res) / (NB * q1)| ≤
      err_ov / (NB * q1) := by
    rw [abs_div, abs_of_pos (mul_pos hNBPos hq1Pos)]
    exact div_le_div_of_nonneg_right (le_trans hSigned hOvLe) (mul_pos hNBPos hq1Pos).le
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)) le_rfl) ?_
  linarith only [hT1, hT2, hT3, hT4, show (rem_B3 + err_ov) / (NB * q1) = rem_B3 / (NB * q1) + err_ov / (NB * q1) by ring]

set_option maxHeartbeats 2400000 in
/-- **MASTER ONE-STEP `charEnergyStageInt` CONDITIONAL DRIFT BOUND**:
    Projects `charYVec_oneStep_condExp_signed` onto `(w, r)` across all interior micro-squares of stage `s'`,
    combining exact `2 * linPart + S₂` expansion with:
    - signed interior Band-3 migration `-(2 / n⁵) * band3WeightedKernelForm` (controlled by
      `charEnergyStageInt_self_stage_bp_le` for `s = s'` and `charEnergyStageInt_kernel_schur_le` for `s < s'`),
    - `charEnergyStageInt_migScalar_schur_le` for the `O(ln n / n²)` residual `r_j` and scale-factor errors,
    - `L²` Band-1 + quadrature remainders `O(1 / n) * E_j` (**ZERO `ln n`!**),
    - weighted Cauchy–Schwarz forcing from `rem_B3 + err_ov`, and
    - expected Itô step norm `𝔼[S₂ | ℱ_j]`. -/
theorem charEnergyStageInt_oneStep_condExp_le
    {n N : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 D₀ : ℕ) (hRB2 : 1 ≤ RB2)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hj : j < N) (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (idx : CharEnergyIdx D₀)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace
      (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j ω ≠ 0)
    {c_beta ε_v ε_β Δ_max R1_tot M_γ F_rem_S F_rem_rho F_rem_E ito_bd : ℝ}
    (hcBeta : 0 < c_beta) (hεv0 : 0 ≤ ε_v) (hεβ0 : 0 ≤ ε_β) (hΔ0 : 0 ≤ Δ_max) (hΔLe1 : Δ_max ≤ 1)
    (hR10 : 0 ≤ R1_tot) (hMγ0 : 0 ≤ M_γ) (hFS0 : 0 ≤ F_rem_S) (hFRho0 : 0 ≤ F_rem_rho)
    (hFE0 : 0 ≤ F_rem_E)
    (hBetaLo : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      c_beta ≤ charBetaTot M_dir n j c ∧ c_beta ≤ charBetaTot M_dir n (j + 1) c)
    (hVStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir, ∀ σ : Band1StateSig R0,
      |band1SigProbStep M_dir n (j + 1) c σ - band1SigProbStep M_dir n j c σ| ≤ ε_v)
    (hBStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      |charBetaTot M_dir n (j + 1) c - charBetaTot M_dir n j c| ≤ ε_β)
    (hR1Bound : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      (∀ d : PaperBand1DirIdx R0, 0 ≤ band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ∧
      (∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 (c.band1Band d)) ≤ R1_tot)
    (hQStep : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      let hn : 0 < n := by omega
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      q0 / q1 ≤ 3 ∧ |q0 / q1 - 1| ≤ 2 * Δ_max)
    (hγLe : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n j) c₂
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2) ≤ M_γ * u2)
    (hYDrift : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c →
      ∀ ij ∈ fullMicroSquares (by omega : 0 < n) R0 M_dir hm c,
      (microSubCellPts (by omega : 0 < n) R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 →
      ∀ σ : Band1StateSig R0,
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
        let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
        let NB := ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
        let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
        let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let y0 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
        |μ.condExp ℱ j (fun ω' =>
            charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ -
            charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B idx.1 idx.2.1 σ) ω +
          (q0 / q1) * (egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1 / NB) *
            band1SigProbStep M_dir n j c σ| ≤
          3 * |metzlerOp rC y0 σ - y0 σ| +
          F_rem_E * |y0 σ| +
          F_rem_S + F_rem_rho)
    (hIto :
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
      μ.condExp ℱ j (fun ω' =>
        charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω ≤ ito_bd) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let s := certStageOfStep n j
    let E_s := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st (idx.1, idx.2.1, s)
    let E_s' := charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let γ : PaperRefinedCell R0 → ℝ := fun c₂ =>
      let u2 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass s c₂
      let qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c₂
      let Q2 := ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
      if c₂ ∈ spec.A_cur j ∧ u2 ≠ 0 ∧ Q2 ≠ 0 then (spec.pCell j c₂ / Q2) * (((n : ℝ) ^ 2) * qHat2 / u2) else 0
    let C_err : ℝ := 4 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) + 4 * twoPowD * (ε_β / c_beta + ε_v)
    let C_migRem : ℝ := (2 * Δ_max + 3 * (ε_β / c_beta) + 3 * twoPowD * (ε_v + ε_β / c_beta)) *
        M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
    let C_force : ℝ := 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (400 : ℝ)
    μ.condExp ℱ j (fun ω' =>
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) ω ≤
      -(2 / ((n : ℝ) ^ 5)) *
        band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 γ +
      C_migRem * Real.sqrt E_s * Real.sqrt E_s' +
      C_err * E_s' +
      C_force * (F_rem_S + F_rem_rho) * Real.sqrt E_s' +
      ito_bd := by
  intro hn spec μ ℱ st s E_s E_s' twoPowD γ C_err C_migRem C_force
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2DPos : 0 < twoPowD := Nat.cast_pos.mpr Fintype.card_pos
  have h2DGe1 : (1 : ℝ) ≤ twoPowD := Nat.one_le_cast.mpr Fintype.card_pos
  have hEsNN : 0 ≤ E_s := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st _
  have hEs'NN : 0 ≤ E_s' := charEnergyStageInt_nonneg hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx
  -- Step 1: Exact `E(j+1) - E(j) = 2 * linPart + S₂` on the `ℱ_j` fiber!
  let linPart : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ := fun ω' =>
    ∑ c ∈ paperRefinedCellFinset R0 M_dir,
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
      ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
        (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
          (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
            (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
             charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) +
           ∑ σ : Band1StateSig R0,
            charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
             (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ))
  have hSplitCE : μ.condExp ℱ j (fun ω' =>
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx) ω =
      2 * μ.condExp ℱ j linPart ω +
      μ.condExp ℱ j (fun ω' =>
        charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx) ω := by
    have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx -
        charEnergyStageInt hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) idx =
        2 * linPart ω' +
        charEnergyStepL2 hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j
          (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) idx := by
      intro ω' hH _
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      rw [hAtJ]; unfold charEnergyStageInt charEnergyStepL2; dsimp only [linPart]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      set u_c := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c
      rw [← mul_sub, ← mul_assoc, mul_comm 2 u_c, mul_assoc, ← mul_add, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine congrArg (u_c * ·) (Finset.sum_congr rfl fun ij _ => ?_)
      set w_ij := (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
      rw [← mul_sub, ← mul_assoc, mul_comm 2 w_ij, mul_assoc, ← mul_add]
      refine congrArg (w_ij * ·) ?_
      set aW := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
      set bW := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
      have hR : (∑ σ : Band1StateSig R0,
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) -
          (∑ σ : Band1StateSig R0,
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) =
          2 * (∑ σ : Band1StateSig R0,
            charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
              (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
               charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ)) +
          (∑ σ : Band1StateSig R0,
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
             charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith only [hR, show bW ^ 2 - aW ^ 2 = 2 * (aW * (bW - aW)) + (bW - aW) ^ 2 by ring]
    have hEq := le_antisymm
      (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
      (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
    rw [hEq, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j]
  -- Step 2: Per micro-cell bound on `2 * (w_j * 𝔼[Δw] + ∑ r_j σ * 𝔼[Δr σ])`!
  have hPerMicro : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
      0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c →
      ∀ ij ∈ fullMicroSquares hn R0 M_dir hm c,
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 →
      let B : MicroSubCell R0 m := ⟨c, ij.1, ij.2⟩
      let NB := ((microSubCellPts hn R0 M_dir hm B).card : ℝ)
      let w0 := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
      let r0 := charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
      let mig := egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
      2 * (w0 * μ.condExp ℱ j (fun ω' =>
            charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 - w0) ω +
           ∑ σ : Band1StateSig R0, r0 σ * μ.condExp ℱ j (fun ω' =>
            charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - r0 σ) ω) ≤
        -2 * w0 * (mig / NB) +
        (2 * Δ_max + 3 * (ε_β / c_beta)) * (2 * |w0| * (|mig| / NB)) +
        3 * (ε_v + ε_β / c_beta) * (∑ σ : Band1StateSig R0, 2 * |r0 σ| * (|mig| / NB)) +
        C_err * (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) +
        2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) *
          Real.sqrt (w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2) := by
    intro c hc huPos ij hij hBNe B NB w0 r0 mig
    have hNBPos : 0 < NB := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBNe)
    let β0 := charBetaTot M_dir n j c
    let β1 := charBetaTot M_dir n (j + 1) c
    let v0 := band1SigProbStep M_dir n j c
    let v1 := band1SigProbStep M_dir n (j + 1) c
    let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let y0 : Band1StateSig R0 → ℝ := charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st B idx.1 idx.2.1
    let dY : Band1StateSig R0 → ℝ := fun σ =>
      μ.condExp ℱ j (fun ω' =>
        charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - y0 σ) ω
    have hβ0 : c_beta ≤ β0 := (hBetaLo c hc).1
    have hβ1 : c_beta ≤ β1 := (hBetaLo c hc).2
    have hβ0Pos : 0 < β0 := lt_of_lt_of_le hcBeta hβ0
    have hβ1Pos : 0 < β1 := lt_of_lt_of_le hcBeta hβ1
    have hq0Pos : 0 < q0 := Real.exp_pos _
    have hq1Pos : 0 < q1 := Real.exp_pos _
    have hβ0Le1 : β0 ≤ 1 := Finset.prod_le_one₀ (fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (fun _ _ => betaTotOf_band1ParamOfLoad_le_one _)
    have hQLe3 : q0 / q1 ≤ 3 := (hQStep c hc).1
    have hQSub : |q0 / q1 - 1| ≤ 2 * Δ_max := (hQStep c hc).2
    have hSumV0 : ∑ σ : Band1StateSig R0, v0 σ = β0 := sum_band1SigProbStep_eq_prod j c
    -- Note `dY σ` agrees with the `ω' j`-substituted condExp in `hYDrift`:
    have hYDrift' : ∀ σ : Band1StateSig R0,
        |dY σ + (q0 / q1) * (mig / NB) * v0 σ| ≤ 3 * |metzlerOp rC y0 σ - y0 σ| + F_rem_E * |y0 σ| + F_rem_S + F_rem_rho := by
      intro σ
      have hEqCE : dY σ = μ.condExp ℱ j (fun ω' =>
          charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ -
          charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) B idx.1 idx.2.1 σ) ω :=
        le_antisymm
          (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH _ => by
            rw [agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl])
          (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH _ => by
            rw [agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl])
      rw [hEqCE]; exact hYDrift c hc huPos ij hij hBNe σ
    -- Exact `𝔼[Δw]` and `𝔼[Δr σ]` linear identities!
    have hDW_eq : μ.condExp ℱ j (fun ω' =>
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 - w0) ω =
        (∑ σ : Band1StateSig R0, dY σ) / β1 + w0 * ((β0 - β1) / β1) := by
      have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 - w0 =
          (1 / β1) * (∑ σ : Band1StateSig R0,
            (charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - y0 σ)) +
          w0 * ((β0 - β1) / β1) := fun ω' _ _ => by
        unfold charTotalW; rw [Finset.sum_sub_distrib]
        change (∑ σ, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ) / β1 -
            (∑ σ, y0 σ) / β0 =
          (1 / β1) * ((∑ σ, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ) -
            ∑ σ, y0 σ) + ((∑ σ, y0 σ) / β0) * ((β0 - β1) / β1)
        field_simp [hβ0Pos.ne', hβ1Pos.ne'] <;> ring
      have hEq := le_antisymm
        (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
        (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
      rw [hEq, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, condExp_sum_charLin μ ℱ j,
          μ.condExp_const ℱ j _ ω hFiber]; ring
    have hDR_eq : ∀ σ : Band1StateSig R0, μ.condExp ℱ j (fun ω' =>
          charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - r0 σ) ω =
        dY σ - ((∑ τ : Band1StateSig R0, dY τ) / β1 + w0 * ((β0 - β1) / β1)) * v1 σ - w0 * (v1 σ - v0 σ) := by
      intro σ
      have hPt : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - r0 σ =
          (charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 σ - y0 σ) +
          (-v1 σ) * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) B idx.1 idx.2.1 - w0) +
          (-w0 * (v1 σ - v0 σ)) := fun ω' _ _ => by
        dsimp only [r0, y0, w0, v0, v1]; unfold charResidualR; ring
      have hEq := le_antisymm
        (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).le)
        (condExp_mono_fiber_charLin μ ℱ j _ _ ω fun ω' hH hP => (hPt ω' hH hP).ge)
      rw [hEq, μ.condExp_add ℱ j, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j,
          μ.condExp_const ℱ j _ ω hFiber, hDW_eq]; ring
    -- Bound `∑ σ, |err_y σ|` cleanly in terms of `|w0| + ∑ |r0 σ|` and `F_rem_S + F_rem_rho`!
    let errY : Band1StateSig R0 → ℝ := fun σ => dY σ + (q0 / q1) * (mig / NB) * v0 σ
    have hSumY0 : (∑ σ : Band1StateSig R0, |y0 σ|) ≤ |w0| + ∑ σ : Band1StateSig R0, |r0 σ| := by
      have hEach : ∀ σ, |y0 σ| ≤ |w0| * v0 σ + |r0 σ| := fun σ => by
        have hEq : y0 σ = w0 * v0 σ + r0 σ := by dsimp only [r0]; unfold charResidualR; ring
        have hV0NN : 0 ≤ v0 σ := (band1SigProbStep_bounds c σ).1
        rw [hEq]; calc |w0 * v0 σ + r0 σ| ≤ |w0 * v0 σ| + |r0 σ| := abs_add_le _ _
          _ = |w0| * v0 σ + |r0 σ| := by rw [abs_mul, abs_of_nonneg hV0NN]
      calc _ ≤ ∑ σ : Band1StateSig R0, (|w0| * v0 σ + |r0 σ|) := Finset.sum_le_sum fun σ _ => hEach σ
        _ = |w0| * (∑ σ : Band1StateSig R0, v0 σ) + ∑ σ : Band1StateSig R0, |r0 σ| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = |w0| * β0 + ∑ σ : Band1StateSig R0, |r0 σ| := by rw [hSumV0]
        _ ≤ |w0| * 1 + ∑ σ : Band1StateSig R0, |r0 σ| := add_le_add (mul_le_mul_of_nonneg_left hβ0Le1 (abs_nonneg _)) le_rfl
        _ = _ := by ring
    have hSumMet : (∑ σ : Band1StateSig R0, |metzlerOp rC y0 σ - y0 σ|) ≤ 2 * R1_tot * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) := by
      -- Direct 2-line L¹ Metzler bound cleanly via `(hR1Bound c hc)`!
      have hPerM : ∀ σ : Band1StateSig R0, |metzlerOp rC y0 σ - y0 σ| ≤
          (∑ d : PaperBand1DirIdx R0, rC d) * |y0 σ| +
          ∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * |y0 (Function.update σ d false)| else 0 := fun σ => by
        have hU : metzlerOp rC y0 σ - y0 σ = (-(∑ d, rC d) * y0 σ) +
            ∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * y0 (Function.update σ d false) else 0 := by
          unfold metzlerOp; ring
        rw [hU]; refine le_trans (abs_add_le _ _) (add_le_add ?_ (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)))
        · rw [abs_mul, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun d _ => (hR1Bound c hc).1 d)]
        · split_ifs; rw [abs_mul, abs_of_nonneg ((hR1Bound c hc).1 d)]; rw [abs_zero]
      have hFlip : (∑ σ : Band1StateSig R0, ∑ d : PaperBand1DirIdx R0,
            if σ d = true then rC d * |y0 (Function.update σ d false)| else 0) ≤
          (∑ d : PaperBand1DirIdx R0, rC d) * ∑ τ : Band1StateSig R0, |y0 τ| := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun d _ => ?_
        let St : Finset (Band1StateSig R0) := Finset.univ.filter fun σ => σ d = true
        have hInj : Set.InjOn (fun σ : Band1StateSig R0 => Function.update σ d false) (St : Set _) := by
          intro σ₁ h₁ σ₂ h₂ hEq; funext d'
          by_cases hd : d' = d
          · rw [hd, (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2, (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2]
          · have := congrFun hEq d'; simpa [Function.update_of_ne hd] using this
        rw [← Finset.sum_filter]
        have hImgEq : ∑ τ ∈ St.image (fun σ => Function.update σ d false), rC d * |y0 τ| =
            ∑ σ ∈ St, rC d * |y0 (Function.update σ d false)| :=
          Finset.sum_image (f := fun τ => rC d * |y0 τ|) (g := fun σ => Function.update σ d false)
            (fun σ₁ h₁ σ₂ h₂ hEq => hInj h₁ h₂ hEq)
        calc ∑ σ ∈ St, rC d * |y0 (Function.update σ d false)|
            = ∑ τ ∈ St.image (fun σ => Function.update σ d false), rC d * |y0 τ| := hImgEq.symm
          _ ≤ ∑ τ : Band1StateSig R0, rC d * |y0 τ| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => mul_nonneg ((hR1Bound c hc).1 d) (abs_nonneg _)
          _ = rC d * ∑ τ : Band1StateSig R0, |y0 τ| := (Finset.mul_sum _ _ _).symm
      have hSum1 : (∑ σ : Band1StateSig R0, |metzlerOp rC y0 σ - y0 σ|) ≤ 2 * (∑ d, rC d) * ∑ σ, |y0 σ| := by
        have hA := Finset.sum_le_sum (s := (Finset.univ : Finset (Band1StateSig R0))) fun σ _ => hPerM σ
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hA; linarith only [hA, hFlip]
      exact le_trans hSum1 (mul_le_mul (mul_le_mul_of_nonneg_left (hR1Bound c hc).2 (by norm_num)) hSumY0
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    have hSumErrY : (∑ σ : Band1StateSig R0, |errY σ|) ≤
        (6 * R1_tot + F_rem_E) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) + twoPowD * (F_rem_S + F_rem_rho) := by
      calc _ ≤ ∑ σ : Band1StateSig R0, (3 * |metzlerOp rC y0 σ - y0 σ| + F_rem_E * |y0 σ| + (F_rem_S + F_rem_rho)) :=
              Finset.sum_le_sum fun σ _ => by linarith only [hYDrift' σ]
        _ = 3 * (∑ σ, |metzlerOp rC y0 σ - y0 σ|) + F_rem_E * (∑ σ, |y0 σ|) + twoPowD * (F_rem_S + F_rem_rho) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [twoPowD]; ring
        _ ≤ 3 * (2 * R1_tot * (|w0| + ∑ σ, |r0 σ|)) + F_rem_E * (|w0| + ∑ σ, |r0 σ|) + twoPowD * (F_rem_S + F_rem_rho) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSumMet (by norm_num)) (mul_le_mul_of_nonneg_left hSumY0 hFE0)) le_rfl
        _ = _ := by ring
    -- Bound `w0 * 𝔼[Δw]` and `∑ r0 σ * 𝔼[Δr σ]`!
    have hMigScaleErr : |(q0 / q1) * (β0 / β1) - 1| ≤ 2 * Δ_max + 3 * (ε_β / c_beta) := by
      have hId : (q0 / q1) * (β0 / β1) - 1 = (q0 / q1 - 1) + (q0 / q1) * ((β0 - β1) / β1) := by
        field_simp [hβ1Pos.ne'] <;> ring
      rw [hId]
      have h2 : |(q0 / q1) * ((β0 - β1) / β1)| ≤ 3 * (ε_β / c_beta) := by
        rw [abs_mul, abs_of_pos (div_pos hq0Pos hq1Pos), abs_div, abs_sub_comm, abs_of_pos hβ1Pos]
        exact mul_le_mul hQLe3 (div_le_div₀ hεβ0 (hBStep c hc) hcBeta hβ1) (by positivity) (by norm_num)
      exact le_trans (abs_add_le _ _) (add_le_add hQSub h2)
    have hDW_split : (∑ σ : Band1StateSig R0, dY σ) / β1 + w0 * ((β0 - β1) / β1) =
        -(mig / NB) - ((q0 / q1) * (β0 / β1) - 1) * (mig / NB) + (∑ σ, errY σ) / β1 + w0 * ((β0 - β1) / β1) := by
      have hSumDY : ∑ σ : Band1StateSig R0, dY σ = (∑ σ, errY σ) - (q0 / q1) * (mig / NB) * β0 := by
        have hEq : ∀ σ, dY σ = errY σ - (q0 / q1) * (mig / NB) * v0 σ := fun σ => by dsimp only [errY]; ring
        simp_rw [hEq]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSumV0]
      rw [hSumDY]; field_simp [hβ1Pos.ne'] <;> ring
    have hWProd : w0 * ((∑ σ : Band1StateSig R0, dY σ) / β1 + w0 * ((β0 - β1) / β1)) ≤
        -w0 * (mig / NB) + (2 * Δ_max + 3 * (ε_β / c_beta)) * (|w0| * (|mig| / NB)) +
        (|w0| / c_beta) * (∑ σ, |errY σ|) + (ε_β / c_beta) * w0 ^ 2 := by
      rw [hDW_split]
      have h1 : w0 * (-((q0 / q1) * (β0 / β1) - 1) * (mig / NB)) ≤ (2 * Δ_max + 3 * (ε_β / c_beta)) * (|w0| * (|mig| / NB)) := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hNBPos]
        calc |w0| * (|(q0 / q1) * (β0 / β1) - 1| * (|mig| / NB))
            ≤ |w0| * ((2 * Δ_max + 3 * (ε_β / c_beta)) * (|mig| / NB)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMigScaleErr (by positivity)) (abs_nonneg _)
          _ = _ := by ring
      have h2 : w0 * ((∑ σ, errY σ) / β1) ≤ (|w0| / c_beta) * (∑ σ, |errY σ|) := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_div, abs_of_pos hβ1Pos, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.abs_sum_le_sum_abs _ _) hcBeta hβ1) (abs_nonneg _)
      have h3 : w0 * (w0 * ((β0 - β1) / β1)) ≤ (ε_β / c_beta) * w0 ^ 2 := by
        refine le_trans (le_abs_self _) ?_
        rw [show w0 * (w0 * ((β0 - β1) / β1)) = ((β0 - β1) / β1) * w0 ^ 2 by ring, abs_mul,
            abs_of_nonneg (sq_nonneg w0), abs_div, abs_sub_comm, abs_of_pos hβ1Pos]
        exact mul_le_mul_of_nonneg_right (div_le_div₀ hεβ0 (hBStep c hc) hcBeta hβ1) (sq_nonneg _)
      linarith only [h1, h2, h3,
        show w0 * (-(mig / NB) - ((q0 / q1) * (β0 / β1) - 1) * (mig / NB) + (∑ σ, errY σ) / β1 + w0 * ((β0 - β1) / β1)) =
          -w0 * (mig / NB) + w0 * (-((q0 / q1) * (β0 / β1) - 1) * (mig / NB)) +
          w0 * ((∑ σ, errY σ) / β1) + w0 * (w0 * ((β0 - β1) / β1)) by ring]
    have hRProd : ∀ σ : Band1StateSig R0,
        r0 σ * (dY σ - ((∑ τ : Band1StateSig R0, dY τ) / β1 + w0 * ((β0 - β1) / β1)) * v1 σ - w0 * (v1 σ - v0 σ)) ≤
        3 * (ε_v + ε_β / c_beta) * (|r0 σ| * (|mig| / NB)) +
        |r0 σ| * |errY σ| + (|r0 σ| / c_beta) * (∑ τ, |errY τ|) +
        (ε_β / c_beta + ε_v) * (|r0 σ| * |w0|) := by
      intro σ
      have hIdR : dY σ - ((∑ τ : Band1StateSig R0, dY τ) / β1 + w0 * ((β0 - β1) / β1)) * v1 σ - w0 * (v1 σ - v0 σ) =
          -(q0 / q1) * (mig / NB) * ((v0 σ - v1 σ) + ((β1 - β0) / β1) * v1 σ) +
          errY σ - ((∑ τ, errY τ) / β1) * v1 σ - w0 * ((β0 - β1) / β1) * v1 σ - w0 * (v1 σ - v0 σ) := by
        have hSumDY : ∑ τ : Band1StateSig R0, dY τ = (∑ τ, errY τ) - (q0 / q1) * (mig / NB) * β0 := by
          have hEq : ∀ τ, dY τ = errY τ - (q0 / q1) * (mig / NB) * v0 τ := fun τ => by dsimp only [errY]; ring
          simp_rw [hEq]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSumV0]
        have hDY : dY σ = errY σ - (q0 / q1) * (mig / NB) * v0 σ := by dsimp only [errY]; ring
        rw [hSumDY, hDY]; field_simp [hβ1Pos.ne'] <;> ring
      have hv1B := band1SigProbStep_bounds (M_dir := M_dir) (n := n) (k := j + 1) c σ
      have hVecErr : |(v0 σ - v1 σ) + ((β1 - β0) / β1) * v1 σ| ≤ ε_v + ε_β / c_beta := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_sub_comm]; exact hVStep c hc σ
        · rw [abs_mul, abs_div, abs_of_pos hβ1Pos, abs_of_nonneg hv1B.1]
          exact le_trans (mul_le_mul (div_le_div₀ hεβ0 (hBStep c hc) hcBeta hβ1) hv1B.2 hv1B.1 (by positivity)) (mul_one _).le
      rw [hIdR]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      have hIn : |-(q0 / q1) * (mig / NB) * ((v0 σ - v1 σ) + ((β1 - β0) / β1) * v1 σ) +
            errY σ - ((∑ τ, errY τ) / β1) * v1 σ - w0 * ((β0 - β1) / β1) * v1 σ - w0 * (v1 σ - v0 σ)| ≤
          3 * (ε_v + ε_β / c_beta) * (|mig| / NB) + |errY σ| + (1 / c_beta) * (∑ τ, |errY τ|) +
          (ε_β / c_beta + ε_v) * |w0| := by
        have h1 : |-(q0 / q1) * (mig / NB) * ((v0 σ - v1 σ) + ((β1 - β0) / β1) * v1 σ)| ≤
            3 * (ε_v + ε_β / c_beta) * (|mig| / NB) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hq0Pos hq1Pos), abs_div, abs_of_pos hNBPos]
          calc (q0 / q1) * (|mig| / NB) * _ ≤ 3 * (|mig| / NB) * (ε_v + ε_β / c_beta) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hQLe3 (by positivity)) hVecErr (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have h2 : |((∑ τ, errY τ) / β1) * v1 σ| ≤ (1 / c_beta) * (∑ τ, |errY τ|) := by
          rw [abs_mul, abs_div, abs_of_pos hβ1Pos, abs_of_nonneg hv1B.1, one_div_mul_eq_div]
          exact le_trans (mul_le_mul (div_le_div₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.abs_sum_le_sum_abs _ _) hcBeta hβ1) hv1B.2 hv1B.1 (by positivity)) (mul_one _).le
        have h3 : |w0 * ((β0 - β1) / β1) * v1 σ| ≤ (ε_β / c_beta) * |w0| := by
          rw [abs_mul, abs_mul, abs_div, abs_sub_comm, abs_of_pos hβ1Pos, abs_of_nonneg hv1B.1]
          calc |w0| * (|β1 - β0| / β1) * v1 σ ≤ |w0| * (ε_β / c_beta) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div₀ hεβ0 (hBStep c hc) hcBeta hβ1) (abs_nonneg _))
                  hv1B.2 hv1B.1 (by positivity)
            _ = _ := by ring
        have h4 : |w0 * (v1 σ - v0 σ)| ≤ ε_v * |w0| := by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hVStep c hc σ) (abs_nonneg _)
        refine le_trans (abs_sub _ _) ?_
        refine le_trans (add_le_add (le_trans (abs_sub _ _) (add_le_add
          (le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl) ?_
        linarith only [h1, h2, h3, h4]
      have hMul := mul_le_mul_of_nonneg_left hIn (abs_nonneg (r0 σ))
      linarith only [hMul,
        show |r0 σ| * (3 * (ε_v + ε_β / c_beta) * (|mig| / NB) + |errY σ| + (1 / c_beta) * (∑ τ, |errY τ|) +
              (ε_β / c_beta + ε_v) * |w0|) =
            3 * (ε_v + ε_β / c_beta) * (|r0 σ| * (|mig| / NB)) + |r0 σ| * |errY σ| +
            (|r0 σ| / c_beta) * (∑ τ, |errY τ|) + (ε_β / c_beta + ε_v) * (|r0 σ| * |w0|) by ring]
    -- Combine `hDW_eq`, `hDR_eq`, `hWProd`, `hRProd`, `hSumErrY`, and Cauchy–Schwarz on `(|w0|, |r0|)`!
    let S_wr : ℝ := w0 ^ 2 + ∑ σ : Band1StateSig R0, (r0 σ) ^ 2
    have hSwrNN : 0 ≤ S_wr := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hL1Le : |w0| + ∑ σ : Band1StateSig R0, |r0 σ| ≤ Real.sqrt (1 + twoPowD) * Real.sqrt S_wr := by
      have hCS_r : (∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 ≤ twoPowD * ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Band1StateSig R0)) (fun _ => (1 : ℝ)) (fun σ => |r0 σ|)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] using h
      have hSq : (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 ≤ (1 + twoPowD) * S_wr := by
        have h1 : (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 ≤
            (1 + twoPowD) * (w0 ^ 2 + (∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 / twoPowD) := by
          have hQuad : 0 ≤ (twoPowD * |w0| - ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 / twoPowD := by positivity
          have hId : (1 + twoPowD) * (w0 ^ 2 + (∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 / twoPowD) -
              (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 =
              (twoPowD * |w0| - ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 / twoPowD := by
            rw [← sq_abs w0]; field_simp [h2DPos.ne'] <;> ring
          linarith only [hQuad, hId]
        have h2 : (∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 / twoPowD ≤ ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 :=
          (div_le_iff₀ h2DPos).mpr (by linarith only [hCS_r])
        dsimp only [S_wr]; nlinarith only [h1, h2, h2DPos]
      have hRt := Real.sqrt_le_sqrt hSq
      rw [Real.sqrt_sq (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
          Real.sqrt_mul (by positivity)] at hRt
      exact hRt
    have hL1Sq : (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ^ 2 ≤ 2 * twoPowD * S_wr := by
      have hRt := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hL1Le 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hSwrNN] at hRt
      nlinarith only [hRt, h2DGe1, hSwrNN]
    have hRtLe : Real.sqrt (1 + twoPowD) ≤ 2 * twoPowD := by
      rw [Real.sqrt_le_iff]; constructor; positivity; nlinarith only [h2DGe1]
    have hRmaxLe : ∀ σ, |r0 σ| ≤ Real.sqrt S_wr := fun σ => by
      have h1 : (r0 σ) ^ 2 ≤ S_wr := le_add_of_nonneg_of_le (sq_nonneg _)
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ σ))
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq_eq_abs] at h2
    have hSumRerr : (∑ σ : Band1StateSig R0, |r0 σ| * |errY σ|) ≤ Real.sqrt S_wr * (∑ σ, |errY σ|) := by
      calc _ ≤ ∑ σ : Band1StateSig R0, Real.sqrt S_wr * |errY σ| :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hRmaxLe σ) (abs_nonneg _)
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hRW_amgm : (∑ σ : Band1StateSig R0, |r0 σ| * |w0|) ≤ twoPowD * S_wr := by
      have hEach : ∀ σ, |r0 σ| * |w0| ≤ w0 ^ 2 + (r0 σ) ^ 2 := fun σ => by
        rw [← sq_abs w0, ← sq_abs (r0 σ)]; nlinarith only [sq_nonneg (|w0| - |r0 σ|)]
      calc _ ≤ ∑ σ : Band1StateSig R0, (w0 ^ 2 + (r0 σ) ^ 2) := Finset.sum_le_sum fun σ _ => hEach σ
        _ = twoPowD * w0 ^ 2 + ∑ σ, (r0 σ) ^ 2 := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ twoPowD * S_wr := by
            have hRNN : 0 ≤ ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            dsimp only [S_wr]; nlinarith only [h2DGe1, hRNN]
    have hSumTotErr : (|w0| / c_beta) * (∑ σ, |errY σ|) + (∑ σ, |r0 σ| * |errY σ|) +
        (∑ σ, (|r0 σ| / c_beta) * (∑ τ, |errY τ|)) ≤
        2 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) * S_wr +
        (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr := by
      have hErrNN : 0 ≤ ∑ σ : Band1StateSig R0, |errY σ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hW0R0NN : 0 ≤ |w0| + ∑ σ : Band1StateSig R0, |r0 σ| := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hFacSum : (|w0| / c_beta) * (∑ σ, |errY σ|) + (∑ σ, |r0 σ| * |errY σ|) +
            (∑ σ, (|r0 σ| / c_beta) * (∑ τ, |errY τ|)) ≤
          (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (∑ σ, |errY σ|) := by
        have hEqR : (∑ σ : Band1StateSig R0, (|r0 σ| / c_beta) * (∑ τ, |errY τ|)) =
            ((∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (∑ τ, |errY τ|) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
        rw [hEqR]
        linarith only [hSumRerr,
          show (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (∑ σ, |errY σ|) =
            Real.sqrt S_wr * (∑ σ, |errY σ|) + (|w0| / c_beta) * (∑ σ, |errY σ|) +
            ((∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (∑ σ, |errY σ|) by ring]
      have hBase := mul_le_mul_of_nonneg_left hSumErrY (show 0 ≤ Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta by positivity)
      have hPart1 : (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
            ((6 * R1_tot + F_rem_E) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|)) ≤
          2 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) * S_wr := by
        have hA1 : Real.sqrt S_wr * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ≤ 2 * twoPowD * S_wr := by
          calc Real.sqrt S_wr * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|)
              ≤ Real.sqrt S_wr * (Real.sqrt (1 + twoPowD) * Real.sqrt S_wr) :=
                mul_le_mul_of_nonneg_left hL1Le (Real.sqrt_nonneg _)
            _ = Real.sqrt (1 + twoPowD) * (Real.sqrt S_wr * Real.sqrt S_wr) := by ring
            _ = Real.sqrt (1 + twoPowD) * S_wr := by rw [Real.mul_self_sqrt hSwrNN]
            _ ≤ (2 * twoPowD) * S_wr := mul_le_mul_of_nonneg_right hRtLe hSwrNN
        have hA2 : ((|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ≤
            (2 * twoPowD / c_beta) * S_wr := by
          rw [div_mul_eq_mul_div, ← sq, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hL1Sq hcBeta.le
        have hCoeffNN : 0 ≤ 6 * R1_tot + F_rem_E := by positivity
        have hSumA : (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
              (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) ≤ 2 * twoPowD * (1 + 1 / c_beta) * S_wr := by
          linarith only [hA1, hA2,
            show (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) =
              Real.sqrt S_wr * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) +
              ((|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) by ring,
            show 2 * twoPowD * (1 + 1 / c_beta) * S_wr = 2 * twoPowD * S_wr + (2 * twoPowD / c_beta) * S_wr by ring]
        have hM := mul_le_mul_of_nonneg_left hSumA hCoeffNN
        linarith only [hM,
          show (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
              ((6 * R1_tot + F_rem_E) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|)) =
            (6 * R1_tot + F_rem_E) * ((Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
              (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|)) by ring,
          show 2 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) * S_wr =
            (6 * R1_tot + F_rem_E) * (2 * twoPowD * (1 + 1 / c_beta) * S_wr) by ring]
      have hPart2 : (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) * (twoPowD * (F_rem_S + F_rem_rho)) ≤
          (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr := by
        have hF : Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta ≤
            (1 + 2 * twoPowD / c_beta) * Real.sqrt S_wr := by
          have hDiv : (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta ≤ (2 * twoPowD / c_beta) * Real.sqrt S_wr := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (le_trans hL1Le (mul_le_mul_of_nonneg_right hRtLe (Real.sqrt_nonneg _))) hcBeta.le
          linarith only [hDiv]
        have hM := mul_le_mul_of_nonneg_right hF (show 0 ≤ twoPowD * (F_rem_S + F_rem_rho) by positivity)
        linarith only [hM, show (1 + 2 * twoPowD / c_beta) * Real.sqrt S_wr * (twoPowD * (F_rem_S + F_rem_rho)) =
          (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr by ring]
      linarith only [hFacSum, hBase, hPart1, hPart2,
        show (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
            ((6 * R1_tot + F_rem_E) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) + twoPowD * (F_rem_S + F_rem_rho)) =
          (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
            ((6 * R1_tot + F_rem_E) * (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|)) +
          (Real.sqrt S_wr + (|w0| + ∑ σ : Band1StateSig R0, |r0 σ|) / c_beta) *
            (twoPowD * (F_rem_S + F_rem_rho)) by ring]
    rw [hDW_eq]; simp_rw [hDR_eq]
    have hSumR := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Band1StateSig R0))) => hRProd σ
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSumR
    have hBetaSq : (ε_β / c_beta) * w0 ^ 2 + (ε_β / c_beta + ε_v) * (∑ σ : Band1StateSig R0, |r0 σ| * |w0|) ≤
        2 * twoPowD * (ε_β / c_beta + ε_v) * S_wr := by
      have hRNN : 0 ≤ ∑ σ : Band1StateSig R0, (r0 σ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : (ε_β / c_beta) * w0 ^ 2 ≤ (ε_β / c_beta) * S_wr := by
        dsimp only [S_wr]; nlinarith only [hRNN, show 0 ≤ ε_β / c_beta by positivity]
      have h2 : (ε_β / c_beta + ε_v) * (∑ σ : Band1StateSig R0, |r0 σ| * |w0|) ≤
          (ε_β / c_beta + ε_v) * (twoPowD * S_wr) :=
        mul_le_mul_of_nonneg_left hRW_amgm (by positivity)
      have h3 : (ε_β / c_beta) * S_wr ≤ twoPowD * (ε_β / c_beta) * S_wr := by
        have : 0 ≤ (ε_β / c_beta) * S_wr := by positivity
        nlinarith only [h2DGe1, this]
      have h4 : (ε_β / c_beta + ε_v) * (twoPowD * S_wr) = twoPowD * (ε_β / c_beta) * S_wr + twoPowD * ε_v * S_wr := by ring
      linarith only [h1, h2, h3, h4, hSwrNN, show 0 ≤ twoPowD * ε_v * S_wr by positivity,
        show 2 * twoPowD * (ε_β / c_beta + ε_v) * S_wr = 2 * twoPowD * (ε_β / c_beta) * S_wr + 2 * twoPowD * ε_v * S_wr by ring]
    have hMul2 : 2 * (w0 * ((∑ σ : Band1StateSig R0, dY σ) / β1 + w0 * ((β0 - β1) / β1)) +
          ∑ σ : Band1StateSig R0, r0 σ * (dY σ - ((∑ τ : Band1StateSig R0, dY τ) / β1 + w0 * ((β0 - β1) / β1)) * v1 σ - w0 * (v1 σ - v0 σ))) ≤
        -2 * w0 * (mig / NB) +
        (2 * Δ_max + 3 * (ε_β / c_beta)) * (2 * |w0| * (|mig| / NB)) +
        3 * (ε_v + ε_β / c_beta) * (∑ σ : Band1StateSig R0, 2 * |r0 σ| * (|mig| / NB)) +
        C_err * S_wr +
        2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr := by
      have hSum2 : ∑ σ : Band1StateSig R0, 2 * |r0 σ| * (|mig| / NB) =
          2 * ∑ σ : Band1StateSig R0, |r0 σ| * (|mig| / NB) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hSum2]
      have hAlgCerr : C_err * S_wr =
          2 * (2 * twoPowD * (1 + 1 / c_beta) * (6 * R1_tot + F_rem_E) * S_wr +
            2 * twoPowD * (ε_β / c_beta + ε_v) * S_wr) := by dsimp only [C_err]; ring
      have hAlgW : (2 * Δ_max + 3 * (ε_β / c_beta)) * (2 * |w0| * (|mig| / NB)) =
          2 * ((2 * Δ_max + 3 * (ε_β / c_beta)) * (|w0| * (|mig| / NB))) := by ring
      have hAlgR : 3 * (ε_v + ε_β / c_beta) * (2 * ∑ σ : Band1StateSig R0, |r0 σ| * (|mig| / NB)) =
          2 * (3 * (ε_v + ε_β / c_beta) * ∑ σ : Band1StateSig R0, |r0 σ| * (|mig| / NB)) := by ring
      have hAlgF : 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr =
          2 * ((1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_wr) := by ring
      linarith only [hWProd, hSumR, hSumTotErr, hBetaSq, hAlgCerr, hAlgW, hAlgR, hAlgF]
    exact hMul2
  -- Step 3: Sum `hPerMicro` across `(c, ij)` weighted by `u_{s'} c * (N_B / n²)`, cancelling `N_B` in `mig / NB`!
  have hLinExpand : 2 * μ.condExp ℱ j linPart ω =
      ∑ c ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            (2 * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
              μ.condExp ℱ j (fun ω' =>
                charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
                charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ω +
             ∑ σ : Band1StateSig R0,
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
                μ.condExp ℱ j (fun ω' =>
                  charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                  charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ω)) := by
    dsimp only [linPart]
    rw [condExp_sum_charLin μ ℱ j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [μ.condExp_const_mul ℱ j, condExp_sum_charLin μ ℱ j, ← mul_assoc, mul_comm 2, mul_assoc, Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun ij _ => ?_)
    rw [μ.condExp_const_mul ℱ j, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, condExp_sum_charLin μ ℱ j]
    have hRSum : (∑ σ : Band1StateSig R0,
        μ.condExp ℱ j (fun ω' =>
          charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
             charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ)) ω) =
        ∑ σ : Band1StateSig R0,
          charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
            μ.condExp ℱ j (fun ω' =>
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
              charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ω :=
      Finset.sum_congr rfl fun σ _ => μ.condExp_const_mul ℱ j _ _ ω
    rw [hRSum]; ring
  have hLinBound : 2 * μ.condExp ℱ j linPart ω ≤
      -(2 / ((n : ℝ) ^ 2)) *
        (∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
              egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) +
      (2 * Δ_max + 3 * (ε_β / c_beta)) *
        ((2 / ((n : ℝ) ^ 2)) * ∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1| *
              |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1|) +
      3 * (ε_v + ε_β / c_beta) *
        (∑ σ : Band1StateSig R0,
          (2 / ((n : ℝ) ^ 2)) * ∑ c ∈ paperRefinedCellFinset R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
            ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
              |charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ| *
                |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1|) +
      C_err * E_s' +
      2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) *
        (∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
              Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)) := by
    rw [hLinExpand]
    have hPerC : ∀ c ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
              (2 * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
                μ.condExp ℱ j (fun ω' =>
                  charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 -
                  charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ω +
               ∑ σ : Band1StateSig R0,
                charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ *
                  μ.condExp ℱ j (fun ω' =>
                    charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ -
                    charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ω)) ≤
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (-(2 / ((n : ℝ) ^ 2)) *
                (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
                  egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) +
             (2 * Δ_max + 3 * (ε_β / c_beta)) * (2 / ((n : ℝ) ^ 2)) *
                (|charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1| *
                  |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1|) +
             3 * (ε_v + ε_β / c_beta) * (2 / ((n : ℝ) ^ 2)) *
                (∑ σ : Band1StateSig R0,
                  |charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ| *
                    |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1|) +
             C_err * ((((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                 ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)) +
             2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) *
                ((((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                  Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                    ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2))) := by
      intro c hc
      by_cases huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij hij => ?_) huPos.le
        by_cases hBNe : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0
        · have hw0 : charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 = 0 := by
            unfold charTotalW charYVec; simp [hBNe]
          have hr0 : ∀ σ, charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ = 0 := fun σ => by
            unfold charResidualR charYVec; simp [hw0, hBNe]
          simp [hBNe, hw0, hr0]
        · have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBNe)
          have hM := mul_le_mul_of_nonneg_left (hPerMicro c hc huPos ij hij hBNe)
            (show 0 ≤ ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2) by positivity)
          refine le_trans hM (le_of_eq ?_)
          set NB_r := ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)
          set cf_r := NB_r / ((n : ℝ) ^ 2)
          set W_r := charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
          set M_r := egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1
          set S_r := W_r ^ 2 + ∑ σ : Band1StateSig R0,
            (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2
          have hE1 : cf_r * (-2 * W_r * (M_r / NB_r)) = -(2 / ((n : ℝ) ^ 2)) * (W_r * M_r) := by
            dsimp only [cf_r]; field_simp [hnPos.ne', hNBPos.ne'] <;> ring
          have hE2 : cf_r * ((2 * Δ_max + 3 * (ε_β / c_beta)) * (2 * |W_r| * (|M_r| / NB_r))) =
              (2 * Δ_max + 3 * (ε_β / c_beta)) * (2 / ((n : ℝ) ^ 2)) * (|W_r| * |M_r|) := by
            dsimp only [cf_r]; field_simp [hnPos.ne', hNBPos.ne'] <;> ring
          have hSumR : cf_r *
                (3 * (ε_v + ε_β / c_beta) * (∑ σ : Band1StateSig R0,
                  2 * |charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ| *
                    (|M_r| / NB_r))) =
              3 * (ε_v + ε_β / c_beta) * (2 / ((n : ℝ) ^ 2)) *
                ∑ σ : Band1StateSig R0,
                  |charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ| * |M_r| := by
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by dsimp only [cf_r]; field_simp [hnPos.ne', hNBPos.ne'] <;> ring
          have hE4 : cf_r * (C_err * S_r) = C_err * (cf_r * S_r) := by ring
          have hE5 : cf_r * (2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * Real.sqrt S_r) =
              2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * (cf_r * Real.sqrt S_r) := by ring
          rw [mul_add, mul_add, mul_add, mul_add, hE1, hE2, hSumR, hE4, hE5]
      · have hu0 : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c = 0 :=
          le_antisymm (not_lt.mp huPos) (unifiedStageCellVelGen_nonneg _ _ _ _ _)
        rw [hu0, zero_mul, zero_mul]
    refine le_trans (Finset.sum_le_sum hPerC) (le_of_eq ?_)
    have hSplit5 : ∀ (u : PaperRefinedCell R0 → ℝ)
        (A B C D E : PaperRefinedCell R0 → (Fin m × Fin m) → ℝ),
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, (A c ij + B c ij + C c ij + D c ij + E c ij)) =
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, A c ij) +
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, B c ij) +
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, C c ij) +
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, D c ij) +
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, E c ij) := by
      intro u A B C D E
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hPull : ∀ (u : PaperRefinedCell R0 → ℝ) (a : ℝ)
        (f : PaperRefinedCell R0 → (Fin m × Fin m) → ℝ),
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, a * f c ij) =
        a * ∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f c ij := by
      intro u a f
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by ring
    have hPull2 : ∀ (u : PaperRefinedCell R0 → ℝ) (a b : ℝ)
        (f : PaperRefinedCell R0 → (Fin m × Fin m) → ℝ),
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, a * b * f c ij) =
        a * (b * ∑ c ∈ paperRefinedCellFinset R0 M_dir, u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f c ij) := by
      intro u a b f
      rw [← mul_assoc]; exact hPull u (a * b) f
    have hPull3 : ∀ (u : PaperRefinedCell R0 → ℝ) (a b : ℝ)
        (f : PaperRefinedCell R0 → (Fin m × Fin m) → Band1StateSig R0 → ℝ),
        (∑ c ∈ paperRefinedCellFinset R0 M_dir, u c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, a * b * ∑ σ : Band1StateSig R0, f c ij σ) =
        a * ∑ σ : Band1StateSig R0, b *
          ∑ c ∈ paperRefinedCellFinset R0 M_dir, u c *
            ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f c ij σ := by
      intro u a b f
      rw [Finset.mul_sum]
      calc _ = ∑ c ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
                a * (b * (u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f c ij σ)) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              calc _ = ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ∑ σ : Band1StateSig R0,
                        u c * (a * b * f c ij σ) := by
                      refine Finset.sum_congr rfl fun ij _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                _ = ∑ σ : Band1StateSig R0, ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                        u c * (a * b * f c ij σ) := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun σ _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun ij _ => by ring
        _ = ∑ σ : Band1StateSig R0, ∑ c ∈ paperRefinedCellFinset R0 M_dir,
                a * (b * (u c * ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, f c ij σ)) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hSplit5]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
    · exact hPull _ _ _
    · exact hPull2 _ _ _ _
    · exact hPull3 _ _ _ _
    · dsimp only [E_s']; unfold charEnergyStageInt; exact hPull _ _ _
    · exact hPull _ _ _
  -- Step 4: Rewrite Term 1 via `sum_charTotalW_mul_egloCharMigIntScalar_eq_kernelForm`,
  -- Terms 2 & 3 via `charEnergyStageInt_migScalar_schur_le`, and Term 5 via Cauchy–Schwarz (`√(160000) = 400`)!
  have hTerm1Eq := sum_charTotalW_mul_egloCharMigIntScalar_eq_kernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2
  have hTerm2 : (2 / ((n : ℝ) ^ 2)) * ∑ c ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          |charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1| *
            |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1| ≤
      M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * Real.sqrt E_s * Real.sqrt E_s' := by
    have hS := charEnergyStageInt_migScalar_schur_le hn3 R0 M_dir RB2 D₀ hRB2 hm C0 uMax eta1 hjN st idx.1 idx.2.1 idx.2.2
      (fun c ij => charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) hMγ0 hγLe
    have hNormLe : (∑ c ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2) ≤ E_s' :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (unifiedStageCellVelGen_nonneg _ _ _ _ _)
    exact le_trans hS (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNormLe) (by positivity))
  have hTerm3 : (∑ σ : Band1StateSig R0,
        (2 / ((n : ℝ) ^ 2)) * ∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            |charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ| *
              |egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1|) ≤
      twoPowD * (M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * Real.sqrt E_s * Real.sqrt E_s') := by
    calc _ ≤ ∑ _σ : Band1StateSig R0,
              (M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * Real.sqrt E_s * Real.sqrt E_s') := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hS := charEnergyStageInt_migScalar_schur_le hn3 R0 M_dir RB2 D₀ hRB2 hm C0 uMax eta1 hjN st idx.1 idx.2.1 idx.2.2
              (fun c ij => charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) hMγ0 hγLe
            have hNormLe : (∑ c ∈ paperRefinedCellFinset R0 M_dir,
                unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
                ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
                  (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
                    (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) ≤ E_s' :=
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ σ))) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
                (unifiedStageCellVelGen_nonneg _ _ _ _ _)
            exact le_trans hS (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNormLe) (by positivity))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTerm5 : (∑ c ∈ paperRefinedCellFinset R0 M_dir,
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
        ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
              ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)) ≤
      (400 : ℝ) * Real.sqrt E_s' := by
    let allFull : Finset (PaperRefinedCell R0 × (Fin m × Fin m)) :=
      ((paperRefinedCellFinset R0 M_dir).sigma (fun c => fullMicroSquares hn R0 M_dir hm c)).map
        ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩
    let wt : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
      unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 p.1 *
        (((microSubCellPts hn R0 M_dir hm ⟨p.1, p.2.1, p.2.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
    let sv : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ := fun p =>
      (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨p.1, p.2.1, p.2.2⟩ idx.1 idx.2.1) ^ 2 +
        ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨p.1, p.2.1, p.2.2⟩ idx.1 idx.2.1 σ) ^ 2
    have hWtNN : ∀ p, 0 ≤ wt p := fun p => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hSvNN : ∀ p, 0 ≤ sv p := fun p => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq allFull (fun p => Real.sqrt (wt p)) (fun p => Real.sqrt (wt p) * Real.sqrt (sv p))
    have hSumAll' : ∀ g : (PaperRefinedCell R0 × (Fin m × Fin m)) → ℝ,
        (∑ p ∈ allFull, g p) = ∑ c ∈ paperRefinedCellFinset R0 M_dir,
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, g (c, ij) := fun g => by
      dsimp only [allFull]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
    have hLHS : (∑ p ∈ allFull, Real.sqrt (wt p) * (Real.sqrt (wt p) * Real.sqrt (sv p))) =
        ∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
              Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
      rw [hSumAll']
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hWtNN (c, ij))]; dsimp only [wt, sv]; ring
    have hWtSum : (∑ p ∈ allFull, (Real.sqrt (wt p)) ^ 2) ≤ (400 : ℝ) ^ 2 := by
      have hEqW : (∑ p ∈ allFull, (Real.sqrt (wt p)) ^ 2) =
          ∑ c ∈ paperRefinedCellFinset R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
            ((∑ ij ∈ fullMicroSquares hn R0 M_dir hm c, ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) / ((n : ℝ) ^ 2)) := by
        rw [hSumAll']
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by rw [Real.sq_sqrt (hWtNN (c, ij))]
      rw [hEqW]
      calc _ ≤ ∑ c ∈ paperRefinedCellFinset R0 M_dir, (160000 : ℝ) *
                (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) / ((n : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun c _ => mul_le_mul (stage_cell_velocity_le idx.2.2 c)
                (div_le_div_of_nonneg_right (sum_fullMicroSquares_card_le_cell_card hn R0 M_dir hm c) (sq_nonneg _))
                (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (sq_nonneg _)) (by norm_num)
        _ = (160000 : ℝ) * ((∑ c ∈ paperRefinedCellFinset R0 M_dir, ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) / ((n : ℝ) ^ 2)) := by
              rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ (160000 : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hnPos)).mpr (sum_paperRefinedCellPts_card_le_nsq hn R0 M_dir)) (by norm_num)
        _ = (400 : ℝ) ^ 2 := by norm_num
    have hSvSum : (∑ p ∈ allFull, (Real.sqrt (wt p) * Real.sqrt (sv p)) ^ 2) = E_s' := by
      rw [hSumAll']; dsimp only [E_s']; unfold charEnergyStageInt
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => ?_
      rw [mul_pow, Real.sq_sqrt (hWtNN (c, ij)), Real.sq_sqrt (hSvNN (c, ij))]; dsimp only [wt, sv]; ring
    rw [hLHS, hSvSum] at hCS
    have hSq : (∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
              Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)) ^ 2 ≤
        ((400 : ℝ) * Real.sqrt E_s') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hEs'NN]
      exact le_trans hCS (mul_le_mul_of_nonneg_right hWtSum hEs'NN)
    have hRt := Real.sqrt_le_sqrt hSq
    have hLNN : 0 ≤ ∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
              Real.sqrt ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
                ∑ σ : Band1StateSig R0, (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _))
    rw [Real.sqrt_sq hLNN, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at hRt
    exact hRt
  rw [hSplitCE]
  have hM2 := mul_le_mul_of_nonneg_left hTerm2 (show 0 ≤ 2 * Δ_max + 3 * (ε_β / c_beta) by positivity)
  have hM3 := mul_le_mul_of_nonneg_left hTerm3 (show 0 ≤ 3 * (ε_v + ε_β / c_beta) by positivity)
  have hM5 := mul_le_mul_of_nonneg_left hTerm5 (show 0 ≤ 2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) by positivity)
  have hT1Neg : -(2 / ((n : ℝ) ^ 2)) *
        (∑ c ∈ paperRefinedCellFinset R0 M_dir,
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass idx.2.2 c *
          ∑ ij ∈ fullMicroSquares hn R0 M_dir hm c,
            charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 *
              egloCharMigIntScalar hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) =
      -(2 / ((n : ℝ) ^ 5)) * band3WeightedKernelForm hn R0 M_dir RB2 D₀ hm C0 uMax eta1 j st idx.1 idx.2.1 idx.2.2 γ := by
    linarith only [hTerm1Eq]
  have hAlgMig : C_migRem * Real.sqrt E_s * Real.sqrt E_s' =
      (2 * Δ_max + 3 * (ε_β / c_beta)) *
        (M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * Real.sqrt E_s * Real.sqrt E_s') +
      3 * (ε_v + ε_β / c_beta) *
        (twoPowD * (M_γ * (48 * (160000 : ℝ) * (320000 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) * Real.sqrt E_s * Real.sqrt E_s')) := by
    dsimp only [C_migRem]; ring
  have hAlgForce : C_force * (F_rem_S + F_rem_rho) * Real.sqrt E_s' =
      2 * (1 + 2 * twoPowD / c_beta) * twoPowD * (F_rem_S + F_rem_rho) * ((400 : ℝ) * Real.sqrt E_s') := by
    dsimp only [C_force]; ring
  linarith only [hLinBound, hT1Neg, hM2, hM3, hM5, hIto, hAlgMig, hAlgForce]

end NoThreeInLine.Closure

