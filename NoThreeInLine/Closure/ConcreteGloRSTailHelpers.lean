import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloRSNormDrift

/-!
# Concrete `I_glo` Triple-Residual Step Bounds & Assembled 1-Step Drifts (`ConcreteGloRSTailHelpers`)

Provides the complete deterministic and conditional-expectation bridges between
`ConcreteGloRSNormDrift` and `ConcreteGloRSTailBase.concretePaperSpecFull_prodMetzler_truncated_firstFailure_tail_var`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Unified Rule `ruleGloEgloRSWithOsc` & Live-Cell `cellAffectedSet` Bad-Step Chernoff Bound**:
   - `ruleGloEgloRSWithOsc`: combines `ruleExtBand1LiveOpen`, `ruleExtBand2CornerGrazingLive`,
     `ruleGloOscWeight`, and `ruleGloEgloRSActual`;
   - `concretePaperSpecFull_cellAffected_bad_prob_live_le`: proves
     `ℙ(|cellAffectedSet st st' C| / qSl(k+1, c) > B_aff | ℱ_k) ≤ 2 exp(-L_ch)` on ANY live cell
     `c` (`k ≤ exitTick c`) with `B_aff = O(n (ln n)²)`!
2. **Exact Single-Site Affected Probability, `rawDiff` Truncation Bounds & `A_step` Conditional-`L¹` Bounds**:
   - `oneStepWeight_siteAffected_le`: `ℙ(u ∈ cellAffectedSet st st' C | ℱ_k) ≤ D * R1_max + H_sl_max + P_thin_max`;
   - `egloROpenWt_step_diff_le_of_affected` / `egloSOpenWt_step_diff_le_of_affected`: unified
     polymorphic bounds for `|Rwt(st') - Rwt(st)|` and `|Swt(st') - Swt(st)|` in terms of
     `|cellAffectedSet|`;
   - `egloTR_step_diff_le_of_affected` / `egloTRHat_step_diff_le_of_affected` /
     `egloTSClean_step_diff_le_of_affected` / `egloTSHat_step_diff_le_of_affected`;
   - `egloR_condAbs_le`, `egloRHat_condAbs_le`, `egloS_condAbs_le`, `egloSHat_condAbs_le` (`A_step`!);
   - Global deterministic `egloR_rawAbs_le`, `egloRHat_rawAbs_le`, `egloS_rawAbs_le`, `egloSHat_rawAbs_le`.
3. **Assembled 1-Step Normalized Drift Bounds (`egloR_stepDrift_le`, `egloRHat_stepDrift_le`,
   `egloS_stepDrift_le`, `egloSHat_stepDrift_le`)**.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Unified Rule `ruleGloEgloRSWithOsc` & Live-Cell `cellAffectedSet` Bad-Step Bound -/

/-- Unified `E_glo` triple-residual + weighted-oscillation + all-live low-slope line rule. -/
noncomputable def ruleGloEgloRSWithOsc (p : ScheduleBase) {n : ℕ} (hn : 0 < n)
    (M_dir RB2 D₀ : ℕ) (c_R c_S : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n p.R0)) (Nat.floor (certMass * (n : ℝ))) :=
  orFailureRule
    (orFailureRule (ruleExtBand1LiveOpen hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1)
      (ruleExtBand2CornerGrazingLive hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1))
    (orFailureRule (ruleGloOscWeight p hn M_dir RB2 D₀)
      (ruleGloEgloRSActual p hn M_dir RB2 D₀ c_R c_S))

lemma stepFromCoins_openSet_subset {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (v : L_idx → Bool) (t : (Fin n × Fin n) → Bool) :
    (stepFromCoins linePts st w v t).openSet ⊆ st.openSet := by
  intro u hu
  unfold stepFromCoins at hu
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1

lemma stepFromCoins_placed_eq_insert {n : ℕ} {L_idx : Type*} [Fintype L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n))
    (st : FullProcessState n L_idx) (w : Fin n × Fin n)
    (v : L_idx → Bool) (t : (Fin n × Fin n) → Bool) :
    (stepFromCoins linePts st w v t).placed = insert w st.placed := rfl

lemma openSet_sdiff_subset_cellAffectedSet {n R0 : ℕ}
    (st next : FullProcessState n (PaperBand1LineIdx n R0)) (C : Finset (Fin n × Fin n)) :
    (st.openSet \ next.openSet) ∩ C ⊆ cellAffectedSet st next C := by
  intro u hu
  rcases Finset.mem_inter.mp hu with ⟨huSdiff, huC⟩
  rcases Finset.mem_sdiff.mp huSdiff with ⟨huO, huNot⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, huC⟩, Or.inl huNot⟩

lemma cellAffectedSet_mono {n R0 : ℕ}
    (st next : FullProcessState n (PaperBand1LineIdx n R0))
    {A B : Finset (Fin n × Fin n)} (hSub : A ⊆ B) :
    cellAffectedSet st next A ⊆ cellAffectedSet st next B := by
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huOA, hCond⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huOA).1, hSub (Finset.mem_inter.mp huOA).2⟩, hCond⟩

/-- **LIVE-CELL `cellAffectedSet` CONDITIONAL BAD-STEP CHERNOFF BOUND**:
    On ANY live cell `c` (`k ≤ exitTick c`), whenever `¬ ruleExtBand1LiveOpen`,
    `¬ ruleExtBand2Hazard`, `¬ ruleExtBand2SubstOpen`, `¬ ruleExtBand2CornerGrazingLive` hold,
    the normalized affected-site count `|cellAffectedSet st st' C| / qSl(k+1, c)` exceeds `B_aff`
    with conditional probability at most `2 * exp(-L_ch)`! -/
theorem concretePaperSpecFull_cellAffected_bad_prob_live_le
    {n N k R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2) (hRB2LeN : RB2 ≤ n)
    (hM : 0 < M_dir) (hk : k < N) (hNLe : N = Nat.floor (certMass * (n : ℝ)))
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c : PaperRefinedCell R0) (hcFin : c ∈ paperRefinedCellFinset R0 M_dir)
    (hcLive : paperRefinedCellIsLive R0 c) (hkEx : k ≤ paperRefinedCellExitTick n R0 c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
        (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hNotB1Live : ¬ ruleExtBand1LiveOpen (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      ⟨k, by omega⟩ (fun i => ω ⟨i.1, by omega⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard R0 RB2 C0 eta1
      ⟨k, by omega⟩ (fun i => ω ⟨i.1, by omega⟩))
    (hNotSubst : ¬ ruleExtBand2SubstOpen (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      ⟨k, by omega⟩ (fun i => ω ⟨i.1, by omega⟩))
    (hNotGraz : ¬ ruleExtBand2CornerGrazingLive (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1
      ⟨k, by omega⟩ (fun i => ω ⟨i.1, by omega⟩))
    {R1_max P_thin_max B1_norm B2_norm B3_norm M_v M_t L_ch B_aff : ℝ}
    (hR10 : 0 ≤ R1_max) (hPt0 : 0 ≤ P_thin_max) (hB10 : 0 ≤ B1_norm) (hB30 : 0 ≤ B3_norm)
    (hMv0 : 0 ≤ M_v) (hMt0 : 0 ≤ M_t) (hLch0 : 0 ≤ L_ch)
    (hQStepLe2 :
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c /
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (k + 1) c ≤ 2)
    (hVirtRate : ∀ l : PaperBand1LineIdx n R0,
      pVirtOfState (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) l ≤ R1_max)
    (hThinRate : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, Nat.lt_succ_of_le hk.le⟩) u ≤ P_thin_max)
    (hOpenCellLe : (((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ) ≤
      ((n : ℝ) ^ 2) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hB3Cap : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ∀ w ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c',
      (band3CollinearPairs RB2 w (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).placed
        ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c) : ℝ) ≤
      B3_norm * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hB1NormGe :
      let qCur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c
      48 * (n : ℝ) + 16 * (extMomentOrder n : ℝ) / qCur ≤ B1_norm)
    (hB2NormGe :
      let qCur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c
      (9 * C0 * eta1 * Real.log (n : ℝ)) *
        ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) +
          (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
            (extMomentOrder n : ℝ) / qCur))) ≤ B2_norm)
    (hMvGe : ((Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) : ℕ) : ℝ) * R1_max ≤ M_v)
    (hMtGe : ((n : ℝ) ^ 2) * P_thin_max ≤ M_t)
    (hBaffGe :
      let qCur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c
      2 * (1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_norm + B2_norm + B3_norm +
        2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur)) ≤ B_aff) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let C := paperRefinedCellPts hn R0 M_dir c
    let qNext := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (k + 1) c
    μ.condExp ℱ k (fun ω' =>
      if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) C).card : ℝ) / qNext
      then (1 : ℝ) else 0) ω ≤ 2 * Real.exp (-L_ch) := by
  intro hn spec μ ℱ st C qNext
  set qCur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hqCurPos : 0 < qCur := Real.exp_pos _
  have hqNextPos : 0 < qNext := Real.exp_pos _
  have hkN : k < Nat.floor (certMass * (n : ℝ)) := by omega
  let pref : Fin (k + 1) → FullProcessState n (PaperBand1LineIdx n R0) := fun i => ω ⟨i.1, by omega⟩
  have hPrefLast : pref (Fin.last k) = st := rfl
  -- Band-1 per-line cap on `C` from `¬ ruleExtBand1LiveOpen`:
  have hB1Cap : ∀ l : PaperBand1LineIdx n R0,
      ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ) ≤ B1_norm * qCur := by
    intro l
    have hNotGt : ¬ (16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) * qCur) + (extMomentOrder n : ℝ)) <
        ((spec.linePts l ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) := fun hGt =>
      hNotB1Live ⟨hkN, l, c, hcFin, hcLive, hkEx, hGt⟩
    have hLe := not_lt.mp hNotGt
    have hLineCard : ((spec.linePts l ∩ spec.cellPts c).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (spec.linePts l ∩ spec.cellPts c).card ≤ (latticeLinePts l.dir l.toLatticeIntercept).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h2 := card_latticeLinePts_le_n (n := n) l.dir_ne_zero l.toLatticeIntercept
      exact_mod_cast le_trans h1 h2
    calc ((latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ C)).card : ℝ)
        ≤ 16 * (3 * (((spec.linePts l ∩ spec.cellPts c).card : ℝ) * qCur) + (extMomentOrder n : ℝ)) := hLe
      _ ≤ 16 * (3 * ((n : ℝ) * qCur) + (extMomentOrder n : ℝ)) := by
          gcongr
      _ = (48 * (n : ℝ) + 16 * (extMomentOrder n : ℝ) / qCur) * qCur := by field_simp [hqCurPos.ne']; ring
      _ ≤ B1_norm * qCur := mul_le_mul_of_nonneg_right hB1NormGe hqCurPos.le
  -- Band-2 killer cap on `C` from `band2KillerSet_inter_cell_card_le_of_not_band2Rules`:
  have hB2Cap : ∀ c' ∈ spec.A_cur k, ∀ w ∈ st.openSet ∩ spec.cellPts c',
      (((band2KillerSet spec st w) ∩ C).card : ℝ) ≤ B2_norm * qCur := by
    intro _ _ w _
    have hB2 := band2KillerSet_inter_cell_card_le_of_not_band2Rules hn R0 M_dir RB2 hR0 hRB2LeN
      ⟨k, Nat.lt_succ_of_le hkN.le⟩ hkN pref hNotHaz hNotSubst hNotGraz c hcFin hcLive hkEx w
    dsimp only at hB2
    rw [hPrefLast] at hB2
    have hEq : (9 * C0 * eta1 * Real.log (n : ℝ)) *
          ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) * qCur +
            (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qCur +
              (extMomentOrder n : ℝ)))) =
        ((9 * C0 * eta1 * Real.log (n : ℝ)) *
          ((102 / 100 : ℝ) * band2Riccati 0 * (2 * (n : ℝ)) +
            (RB2 : ℝ) * (16 * (3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) +
              (extMomentOrder n : ℝ) / qCur)))) * qCur := by
      field_simp [hqCurPos.ne']
    exact le_trans hB2 (by rw [hEq]; exact mul_le_mul_of_nonneg_right hB2NormGe hqCurPos.le)
  -- Check `B_tot = B_aff * qNext` satisfies `hBTotGe`:
  have hqCurLe : qCur ≤ 2 * qNext := (div_le_iff₀ hqNextPos).mp hQStepLe2
  have hBTotGe : 1 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (B1_norm * qCur) +
      (B2_norm * qCur) + (B3_norm * qCur) +
      2 * (B1_norm * qCur) * (2 * M_v + L_ch) + (2 * (M_t * qCur) + L_ch) ≤ B_aff * qNext := by
    have hFacEq : 1 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (B1_norm * qCur) +
        (B2_norm * qCur) + (B3_norm * qCur) +
        2 * (B1_norm * qCur) * (2 * M_v + L_ch) + (2 * (M_t * qCur) + L_ch) =
        (1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_norm + B2_norm + B3_norm +
          2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur)) * qCur := by
      field_simp [hqCurPos.ne']
    have hParenNN : 0 ≤ 1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_norm + B2_norm + B3_norm +
        2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur) := by
      have hB2NN : 0 ≤ B2_norm := le_trans (by
        have hRicNN : 0 ≤ band2Riccati 0 := by unfold band2Riccati; norm_num
        have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        positivity) hB2NormGe
      positivity
    rw [hFacEq]
    calc _ ≤ (1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_norm + B2_norm + B3_norm +
            2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur)) * (2 * qNext) :=
          mul_le_mul_of_nonneg_left hqCurLe hParenNN
      _ = (2 * (1 / qCur + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * B1_norm + B2_norm + B3_norm +
            2 * B1_norm * (2 * M_v + L_ch) + (2 * M_t + L_ch / qCur))) * qNext := by ring
      _ ≤ B_aff * qNext := mul_le_mul_of_nonneg_right hBaffGe hqNextPos.le
  -- Apply `concretePaperSpecFull_cellAffected_bad_prob_le` with `θV = θT = 1`!
  have hMain := concretePaperSpecFull_cellAffected_bad_prob_le hn hR0RB2 hk c ω hFiber hNotAb hDisj hNonempty
    (B1_cap := B1_norm * qCur) (B2_cap := B2_norm * qCur) (B3_cap := B3_norm * qCur)
    (aV := 2 * M_v + L_ch) (aT := 2 * (M_t * qCur) + L_ch) (θV := 1) (θT := 1) (B_tot := B_aff * qNext)
    (mul_nonneg hB10 hqCurPos.le) zero_le_one zero_le_one hB1Cap hB2Cap hB3Cap hBTotGe
  dsimp only at hMain
  have hEqCond : (fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
      if B_aff < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) C).card : ℝ) / qNext then (1 : ℝ) else 0) =
      (fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
        if B_aff * qNext < ((cellAffectedSet st (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) C).card : ℝ) then (1 : ℝ) else 0) := by
    funext ω'; exact if_congr (lt_div_iff₀ hqNextPos) rfl rfl
  rw [hEqCond]
  refine le_trans hMain ?_
  have hExp1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hSumV : (∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l) ≤ M_v := by
    calc ∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l
        ≤ ∑ _l ∈ band1LinesMeeting (R0 := R0) C, R1_max := Finset.sum_le_sum fun l _ => hVirtRate l
      _ = ((band1LinesMeeting (R0 := R0) C).card : ℝ) * R1_max := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card (PaperBand1DirIdx R0) * (n / M_dir + 2) : ℕ) : ℝ) * R1_max :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_band1LinesMeeting_cell_le hn hM c) hR10
      _ ≤ M_v := hMvGe
  have hSumV0 : 0 ≤ ∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l :=
    Finset.sum_nonneg fun l _ => (pVirtOfState_bounds spec k st l).1
  have hSumT : (∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u) ≤ M_t * qCur := by
    calc ∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u
        ≤ ∑ _u ∈ st.openSet ∩ C, P_thin_max := Finset.sum_le_sum fun u hu => hThinRate u hu
      _ = ((st.openSet ∩ C).card : ℝ) * P_thin_max := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n : ℝ) ^ 2) * qCur) * P_thin_max := mul_le_mul_of_nonneg_right hOpenCellLe hPt0
      _ = (((n : ℝ) ^ 2) * P_thin_max) * qCur := by ring
      _ ≤ M_t * qCur := mul_le_mul_of_nonneg_right hMtGe hqCurPos.le
  have hSumT0 : 0 ≤ ∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u :=
    Finset.sum_nonneg fun u _ => (pThinOfState_bounds spec k st u).1
  have hE1 : Real.exp ((Real.exp 1 - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l) -
      1 * (2 * M_v + L_ch)) ≤ Real.exp (-L_ch) := by
    apply Real.exp_le_exp.mpr
    have h1 : (Real.exp 1 - 1) * (∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l) ≤ 2 * M_v := by
      calc _ ≤ 2 * (∑ l ∈ band1LinesMeeting (R0 := R0) C, pVirtOfState spec k st l) :=
            mul_le_mul_of_nonneg_right hExp1 hSumV0
        _ ≤ 2 * M_v := mul_le_mul_of_nonneg_left hSumV (by norm_num)
    linarith
  have hE2 : Real.exp ((Real.exp 1 - 1) * (∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u) -
      1 * (2 * (M_t * qCur) + L_ch)) ≤ Real.exp (-L_ch) := by
    apply Real.exp_le_exp.mpr
    have h1 : (Real.exp 1 - 1) * (∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u) ≤ 2 * (M_t * qCur) := by
      calc _ ≤ 2 * (∑ u ∈ st.openSet ∩ C, pThinOfState spec k st u) :=
            mul_le_mul_of_nonneg_right hExp1 hSumT0
        _ ≤ 2 * (M_t * qCur) := mul_le_mul_of_nonneg_left hSumT (by norm_num)
    linarith
  linarith

/-! ### 2. Single-Site Affected Probability, `rawDiff` Truncation Bounds & `A_step` Conditional-`L¹` Bounds -/

private lemma sub_toZ_ne_zero_th {n : ℕ} {u v : Fin n × Fin n} (h : u ≠ v) :
    ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) ≠ (0, 0) := by
  intro hEq; apply h
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- **EXACT SINGLE-SITE AFFECTED PROBABILITY BOUND**:
    For ANY open site `u ∈ st.openSet`, the one-step probability that `u` is deleted OR changes
    its `2^D`-state Band-1 signature is at most `D * R1_max + H_sl_max + P_thin_max`! -/
lemma oneStepWeight_siteAffected_le {n k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0 : 0 < R0) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hDisj : Disjoint st.openSet st.placed)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      (st.openSet ∩ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, (st.lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (u : Fin n × Fin n) (huO : u ∈ st.openSet)
    (hR1 : ∀ d : PaperBand1DirIdx R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k (band1LineOfPtDir d u) ≤ R1_max)
    (hSl : band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st u +
      band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st u ≤ H_sl_max)
    (hThin : pThinOfState (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k st u ≤ P_thin_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      if (u ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∨
          siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) u ≠ siteStateSig st u)
      then oneStepWeight spec k st s else 0) ≤
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max := by
  intro spec
  have hOneDir : Nonempty (PaperBand1DirIdx R0) := by
    have hPos : 0 < (paperBand1DirFinset R0).card := paperBand1DirFinset_card_pos hR0
    rcases Finset.card_pos.mp hPos with ⟨d, hd⟩
    exact ⟨⟨d, hd⟩⟩
  -- For each outcome `s` where `u` is affected, at least one of the `D + 2` elementary events occurs!
  have hPtLe : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      (if (u ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∨
          siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) u ≠ siteStateSig st u)
      then oneStepWeight spec k st s else 0) ≤
      (∑ d : PaperBand1DirIdx R0,
        if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
        then oneStepWeight spec k st s else 0) +
      (if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0) +
      (if s.2.2 u = true then oneStepWeight spec k st s else 0) := by
    intro s
    have hwNN : 0 ≤ oneStepWeight spec k st s := oneStepWeight_nonneg spec k st s
    set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
    by_cases hAff : u ∉ st'.openSet ∨ siteStateSig st' u ≠ siteStateSig st u
    · rw [if_pos hAff]
      -- Case split on whether `s.1 ∈ st.openSet`: if `s.1 ∉ st.openSet`, `oneStepWeight = 0`!
      by_cases hPickO : s.1 ∈ st.openSet
      · -- Check if any Band-1 line through `u` was hit or virtually hit, or Band-2/3 killer, or thinned:
        by_cases hB1 : ∃ d : PaperBand1DirIdx R0, s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true
        · rcases hB1 with ⟨d₀, hd₀⟩
          have h1 : oneStepWeight spec k st s ≤ ∑ d : PaperBand1DirIdx R0,
              if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
              then oneStepWeight spec k st s else 0 := by
            have hT := Finset.single_le_sum (s := Finset.univ)
              (f := fun d : PaperBand1DirIdx R0 => if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true) then oneStepWeight spec k st s else 0)
              (fun d _ => by split_ifs <;> [exact hwNN; exact le_rfl]) (Finset.mem_univ d₀)
            rwa [if_pos hd₀] at hT
          have h2 : 0 ≤ if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
          have h3 : 0 ≤ if s.2.2 u = true then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
          linarith
        · push Not at hB1
          by_cases hThinU : s.2.2 u = true
          · rw [if_pos hThinU]
            have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0,
                if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
                then oneStepWeight spec k st s else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
            have h2 : 0 ≤ if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
            linarith
          · -- Must be in `band2KillerSet ∪ band3KillerSet`!
            have hInB23 : s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u := by
              have hLineEq : ∀ d : PaperBand1DirIdx R0, st'.lineState (band1LineOfPtDir d u) = st.lineState (band1LineOfPtDir d u) := fun d => by
                dsimp only [st']; unfold stepFromCoins; dsimp only
                rw [if_neg (fun h => (hB1 d).2 h.2.2), if_neg (hB1 d).1]
              have hSigEq : siteStateSig st' u = siteStateSig st u := funext fun d => by
                unfold siteStateSig; rw [hLineEq d]
              have huNotOpen : u ∉ st'.openSet := hAff.resolve_right (fun h => h hSigEq)
              have huGeom : u ∈ geometricBlocked st.placed s.1 := by
                by_contra hNotG
                apply huNotOpen
                dsimp only [st']; unfold stepFromCoins; dsimp only
                refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huO, ?_⟩, Bool.eq_false_iff.mpr hThinU⟩
                simp only [Finset.mem_union, not_or]
                refine ⟨⟨hNotG, ?_⟩, ?_⟩
                · intro hReal
                  rcases Finset.mem_biUnion.mp hReal with ⟨l, _, hl⟩
                  by_cases hc : s.1 ∈ spec.linePts l ∧ st.lineState l = 1
                  · rw [if_pos hc] at hl
                    have hlEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp hl
                    exact (hB1 l.dirIdx).1 (hlEq ▸ hc.1)
                  · rw [if_neg hc] at hl; exact Finset.notMem_empty u hl
                · intro hVirt
                  rcases Finset.mem_biUnion.mp hVirt with ⟨l, _, hl⟩
                  by_cases hc : ((st.lineState l).1 < 2 ∧ s.1 ∉ spec.linePts l ∧ s.2.1 l = true) ∧
                      (if (st.lineState l).1 < 2 ∧ s.1 ∉ spec.linePts l ∧ s.2.1 l = true then
                        bumpLineState (if s.1 ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l)
                       else if s.1 ∈ spec.linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
                  · rw [if_pos hc] at hl
                    have hlEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp hl
                    exact (hB1 l.dirIdx).2 (hlEq ▸ hc.1.2.2)
                  · rw [if_neg hc] at hl; exact Finset.notMem_empty u hl
              by_cases h2 : s.1 ∈ band2KillerSet spec st u
              · exact Finset.mem_union_left _ h2
              · apply Finset.mem_union_right
                refine (mem_band3KillerSet_iff spec st u s.1).mpr ⟨hPickO, huGeom, h2, ?_⟩
                intro l hl hMem
                rcases Finset.mem_filter.mp hl with ⟨_, _, huL⟩
                have hlEq := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp huL
                exact (hB1 l.dirIdx).1 (hlEq ▸ hMem)
            rw [if_pos hInB23]
            have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0,
                if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
                then oneStepWeight spec k st s else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
            have h3 : 0 ≤ if s.2.2 u = true then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
            linarith
      · have hPickZero : oneStepPickProb spec k st s.1 = 0 := by
          unfold oneStepPickProb
          refine Finset.sum_eq_zero fun c' _ => ?_
          rw [if_neg (fun h => hPickO (Finset.mem_inter.mp h).1)]
        have hw0 : oneStepWeight spec k st s = 0 := by unfold oneStepWeight; rw [hPickZero, zero_mul, zero_mul]
        rw [hw0]
        have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0,
            if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
            then (0 : ℝ) else 0 := by simp
        have h2 : 0 ≤ if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then (0 : ℝ) else 0 := by simp
        have h3 : 0 ≤ if s.2.2 u = true then (0 : ℝ) else 0 := by simp
        linarith
    · rw [if_neg hAff]
      have h1 : 0 ≤ ∑ d : PaperBand1DirIdx R0,
          if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
          then oneStepWeight spec k st s else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have h2 : 0 ≤ if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
      have h3 : 0 ≤ if s.2.2 u = true then oneStepWeight spec k st s else 0 := by split_ifs <;> linarith
      linarith
  -- Sum over all `s : OneStepOutcome`!
  refine le_trans (Finset.sum_le_sum fun s _ => hPtLe s) ?_
  calc ∑ s, ((∑ d : PaperBand1DirIdx R0,
            if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
            then oneStepWeight spec k st s else 0) +
          (if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0) +
          (if s.2.2 u = true then oneStepWeight spec k st s else 0))
      = (∑ d : PaperBand1DirIdx R0, ∑ s,
            if (s.1 ∈ spec.linePts (band1LineOfPtDir d u) ∨ s.2.1 (band1LineOfPtDir d u) = true)
            then oneStepWeight spec k st s else 0) +
        (∑ s, if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u then oneStepWeight spec k st s else 0) +
        (∑ s, if s.2.2 u = true then oneStepWeight spec k st s else 0) := by
          simp_rw [Finset.sum_add_distrib]; congr 2; exact Finset.sum_comm
    _ ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => by
                    set l := band1LineOfPtDir d u
                    have hLt2 : (st.lineState l).1 < 2 := by
                      have hNe2 : st.lineState l ≠ 2 := fun h2 =>
                        Finset.disjoint_left.mp (hInv.1 l h2) huO (mem_latticeLinePts_band1LineOfPtDir d u)
                      have h3 := (st.lineState l).2
                      have hNe : (st.lineState l).1 ≠ 2 := fun h => hNe2 (Fin.ext h)
                      omega
                    have hHit := oneStepWeight_lineHit_eq_targetRate spec k st hNonempty l hLt2 (hSlackAll l hLt2)
                    exact le_trans (le_of_eq hHit) (hR1 d)
              _ = (Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · have hB23 : (∑ s, if s.1 ∈ band2KillerSet spec st u ∪ band3KillerSet spec st u
                  then oneStepWeight spec k st s else 0) =
                realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c')
                  (band2KillerSet spec st u ∪ band3KillerSet spec st u) :=
              oneStepWeight_realHit spec k st _
            rw [hB23]
            have hSub := realHitProb_union_le (spec.A_cur k) (spec.pCell k) (spec.hp0 k)
              (fun c' => st.openSet ∩ spec.cellPts c') (band2KillerSet spec st u) (band3KillerSet spec st u)
            exact le_trans hSub hSl
          · rw [oneStepWeight_thin spec k st hNonempty u]; exact hThin

/-- **POLYMORPHIC `R_k / R̂_k` ONE-STEP INCREMENT BOUND IN TERMS OF `cellAffectedSet`**:
    For ANY `st, st'` with `st'.openSet ⊆ st.openSet` and ANY weight `|wt| ≤ 1`,
    bounds `|egloROpenWt wt st' σ - egloROpenWt wt st σ|` via the three affected sets! -/
lemma egloROpenWt_step_diff_le_of_affected {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    {M_v M_w M_p : ℝ} (hMv0 : 0 ≤ M_v) (hMw0 : 0 ≤ M_w) (hMp0 : 0 ≤ M_p)
    (hV : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ M_v)
    (hW : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      (band3CollinearPairs RB2 w
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃) : ℝ) ≤ M_w)
    (hP : ∀ p ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁,
      (band3CollinearPairs RB2 p
        (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ M_p)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    |egloROpenWt hn R0 M_dir RB2 hm wt st' c₁ c₂ B₃ σ -
     egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) * M_v +
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) * M_w +
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₁)).card : ℝ) * M_p := by
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set aff₁ := cellAffectedSet st st' C₁
  set aff₂ := cellAffectedSet st st' C₂
  set aff₃ := cellAffectedSet st st' B
  rw [egloROpenWt_eq_sum_triples, egloROpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
  have hPtLe : ∀ t ∈ band3TripleFinset RB2 C₁ C₂ B,
      |wt t.2.2 * (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st'.openSet ∧
            ∀ d, siteStateSig st' (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
       wt t.2.2 * (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
            ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0)| ≤
      (if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) +
      (if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) +
      (if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) := by
    intro t ht
    have ht1 : t.1 ∈ C₁ := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    have ht2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1
    have ht3 : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2
    rw [← mul_sub, abs_mul]
    set P' : Prop := ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st'.openSet ∧
      ∀ d, siteStateSig st' (![t.1, t.2.1, t.2.2] i) d = σ (i, d)
    set P : Prop := ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
      ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d)
    have hDiffLe1 : |(if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    by_cases hOpenAll : t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
    · by_cases hAny : t.2.2 ∈ aff₃ ∨ t.2.1 ∈ aff₂ ∨ t.1 ∈ aff₁
      · have hL : |wt t.2.2| * |(if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0)| ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul (hwt t.2.2) hDiffLe1 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rcases hAny with h3 | h2 | h1
        · have hIf : (if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hOpenAll.1, hOpenAll.2.1, h3⟩
          have a0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have b0 : 0 ≤ if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
        · have hIf : (if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨hOpenAll.1, h2, hOpenAll.2.2⟩
          have a0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have b0 : 0 ≤ if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
        · have hIf : (if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨h1, hOpenAll.2.1, hOpenAll.2.2⟩
          have a0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have b0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
      · push Not at hAny
        have hNotAff : ∀ u C', u ∈ st.openSet → u ∈ C' → u ∉ cellAffectedSet st st' C' →
            u ∈ st'.openSet ∧ siteStateSig st' u = siteStateSig st u := fun u C' huO huC hNot => by
          by_contra hNeg; push Not at hNeg
          apply hNot; refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, huC⟩, ?_⟩
          by_cases hO' : u ∈ st'.openSet
          · exact Or.inr (hNeg hO')
          · exact Or.inl hO'
        have h1 := hNotAff t.1 C₁ hOpenAll.1 ht1 hAny.2.2
        have h2 := hNotAff t.2.1 C₂ hOpenAll.2.1 ht2 hAny.2.1
        have h3 := hNotAff t.2.2 B hOpenAll.2.2 ht3 hAny.1
        have hIff : P' ↔ P := by
          constructor <;> (intro h i; fin_cases i)
          · exact ⟨hOpenAll.1, fun d => (congrFun h1.2 d).symm.trans ((h 0).2 d)⟩
          · exact ⟨hOpenAll.2.1, fun d => (congrFun h2.2 d).symm.trans ((h 1).2 d)⟩
          · exact ⟨hOpenAll.2.2, fun d => (congrFun h3.2 d).symm.trans ((h 2).2 d)⟩
          · exact ⟨h1.1, fun d => (congrFun h1.2 d).trans ((h 0).2 d)⟩
          · exact ⟨h2.1, fun d => (congrFun h2.2 d).trans ((h 1).2 d)⟩
          · exact ⟨h3.1, fun d => (congrFun h3.2 d).trans ((h 2).2 d)⟩
        have hEq0 : (if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0) = 0 := by
          by_cases hp : P <;> simp [hp, hIff.mpr, hIff]
        rw [hEq0, abs_zero, mul_zero]
        have a0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have b0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have c0 : 0 ≤ if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    · have hNP : ¬ P := fun h => hOpenAll ⟨(h 0).1, (h 1).1, (h 2).1⟩
      have hNP' : ¬ P' := fun h => hOpenAll ⟨hSubOpen (h 0).1, hSubOpen (h 1).1, hSubOpen (h 2).1⟩
      rw [if_neg hNP', if_neg hNP, sub_self, abs_zero, mul_zero]
      have a0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have b0 : 0 ≤ if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have c0 : 0 ≤ if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
  -- Evaluate the 3 sums over `band3TripleFinset` as sums of `band3CollinearPairs`!
  have hS3 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) =
      ∑ v ∈ aff₃, (band3CollinearPairs RB2 v (st.openSet ∩ C₁) (st.openSet ∩ C₂) : ℝ) := by
    have hEq := egloROpenWt_eq_sum_triples hn R0 M_dir RB2 hm (fun _ => 1) st c₁ c₂ B₃ (fun _ => false)
    -- Direct double-counting via `Finset.sum_filter` and `Finset.sum_product`:
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    have hSw : ∀ w ∈ C₂, (∑ p ∈ C₁, ∑ v ∈ B,
          if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
          then (if p ∈ st.openSet ∧ w ∈ st.openSet ∧ v ∈ aff₃ then (1 : ℝ) else 0) else 0) =
        ∑ v ∈ B, ∑ p ∈ C₁,
          if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
          then (if p ∈ st.openSet ∧ w ∈ st.openSet ∧ v ∈ aff₃ then (1 : ℝ) else 0) else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
    have hSub3 : aff₃ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
    rw [← Finset.sum_subset hSub3]
    · refine Finset.sum_congr rfl fun v hv => ?_
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      simp only [Nat.cast_one]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₁ ⊆ C₁)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₂ ⊆ C₂)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          simp only [(Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hw).1, hv, and_self, ↓reduceIte]
        · intro w hwC hwNot
          have hwNO : w ∉ st.openSet := fun h => hwNot (Finset.mem_inter.mpr ⟨h, hwC⟩)
          simp [hwNO]
      · intro p hpC hpNot
        have hpNO : p ∉ st.openSet := fun h => hpNot (Finset.mem_inter.mpr ⟨h, hpC⟩)
        refine Finset.sum_eq_zero fun w _ => by simp [hpNO]
    · intro v _ hvNot; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => by simp [hvNot]
  have hS2 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) =
      ∑ w ∈ aff₂, (band3CollinearPairs RB2 w (st.openSet ∩ C₁) (st.openSet ∩ B) : ℝ) := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    have hSub2 : aff₂ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    rw [← Finset.sum_subset hSub2]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hEquiv : ∀ p ∈ C₁, ∀ v ∈ B,
          (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ↔
          (w ≠ p ∧ w ≠ v ∧ p ≠ v ∧ Collinear (toZ w) (toZ p) (toZ v) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)))) := fun p _ v _ => by
        constructor
        · rintro ⟨hvp, hvw, hpw, hCol, hR⟩
          have hCol' : Collinear (toZ w) (toZ p) (toZ v) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hvp.symm) (sub_toZ_ne_zero_th hpw)
            (by unfold Collinear Process.toZ at hCol; unfold det2; linarith)
          exact ⟨hpw.symm, hvw.symm, hvp.symm, hCol', by rw [← hEq]; exact hR⟩
        · rintro ⟨hwp, hwv, hpv, hCol, hR⟩
          have hCol' : Collinear (toZ v) (toZ p) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hpv) (sub_toZ_ne_zero_th hwp.symm)
            (by unfold Collinear Process.toZ at hCol; unfold det2; linarith)
          exact ⟨hpv.symm, hwv.symm, hwp.symm, hCol', by rw [hEq]; exact hR⟩
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      simp only [Nat.cast_one]
      rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₁ ⊆ C₁)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ B ⊆ B)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          simp only [(Finset.mem_inter.mp hp).1, hw, (Finset.mem_inter.mp hv).1, and_self, ↓reduceIte]
          by_cases h : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
          · rw [if_pos h, if_pos ((hEquiv p (Finset.mem_inter.mp hp).2 v (Finset.mem_inter.mp hv).2).mp h)]
          · rw [if_neg h, if_neg (mt (hEquiv p (Finset.mem_inter.mp hp).2 v (Finset.mem_inter.mp hv).2).mpr h)]
        · intro v hvB hvNot
          have hvNO : v ∉ st.openSet := fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvB⟩)
          simp [hvNO]
      · intro p hpC hpNot
        have hpNO : p ∉ st.openSet := fun h => hpNot (Finset.mem_inter.mpr ⟨h, hpC⟩)
        refine Finset.sum_eq_zero fun v _ => by simp [hpNO]
    · intro w _ hwNot; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun v _ => by simp [hwNot]
  have hS1 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) =
      ∑ p ∈ aff₁, (band3CollinearPairs RB2 p (st.openSet ∩ B) (st.openSet ∩ C₂) : ℝ) := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hSub1 : aff₁ ⊆ C₁ := fun p hp => (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2
    rw [← Finset.sum_subset hSub1]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hEquiv : ∀ w ∈ C₂, ∀ v ∈ B,
          (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ↔
          (p ≠ v ∧ p ≠ w ∧ v ≠ w ∧ Collinear (toZ p) (toZ v) (toZ w) ∧
            RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (p.1.1 : ℤ), (v.2.1 : ℤ) - (p.2.1 : ℤ)))) := fun w _ v _ => by
        constructor
        · rintro ⟨hvp, hvw, hpw, hCol, hR⟩
          have hCol' : Collinear (toZ p) (toZ v) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hvp.symm) (sub_toZ_ne_zero_th hvp) (by unfold det2; ring)
          exact ⟨hvp.symm, hpw, hvw, hCol', by rw [← hEq]; exact hR⟩
        · rintro ⟨hpv, hpw, hvw, hCol, hR⟩
          have hCol' : Collinear (toZ v) (toZ p) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hpv.symm) (sub_toZ_ne_zero_th hpv) (by unfold det2; ring)
          exact ⟨hpv.symm, hvw, hpw, hCol', by rw [← hEq]; exact hR⟩
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      simp only [Nat.cast_one]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ B ⊆ B)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₂ ⊆ C₂)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          simp only [hp, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hv).1, and_self, ↓reduceIte]
          by_cases h : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
          · rw [if_pos h, if_pos ((hEquiv w (Finset.mem_inter.mp hw).2 v (Finset.mem_inter.mp hv).2).mp h)]
          · rw [if_neg h, if_neg (mt (hEquiv w (Finset.mem_inter.mp hw).2 v (Finset.mem_inter.mp hv).2).mpr h)]
        · intro w hwC hwNot
          have hwNO : w ∉ st.openSet := fun h => hwNot (Finset.mem_inter.mpr ⟨h, hwC⟩)
          simp [hwNO]
      · intro v hvB hvNot
        have hvNO : v ∉ st.openSet := fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvB⟩)
        refine Finset.sum_eq_zero fun w _ => by simp [hvNO]
    · intro p _ hpNot; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => by simp [hpNot]
  -- Combine all 3 terms and use `aff₃ ⊆ cellAffectedSet st st' (cellPts B₃.cell)`!
  have hAff3Sub : (aff₃.card : ℝ) ≤ ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (cellAffectedSet_mono st st' (microSubCellPts_subset_cell hn R0 M_dir hm B₃))
  calc |∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, _|
      ≤ ∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, |_ - _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) +
        (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 ∈ st.openSet ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) +
        (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 ∈ aff₁ ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hPtLe
    _ = (∑ v ∈ aff₃, (band3CollinearPairs RB2 v (st.openSet ∩ C₁) (st.openSet ∩ C₂) : ℝ)) +
        (∑ w ∈ aff₂, (band3CollinearPairs RB2 w (st.openSet ∩ C₁) (st.openSet ∩ B) : ℝ)) +
        (∑ p ∈ aff₁, (band3CollinearPairs RB2 p (st.openSet ∩ B) (st.openSet ∩ C₂) : ℝ)) := by
          rw [hS3, hS2, hS1]
    _ ≤ (aff₃.card : ℝ) * M_v + (aff₂.card : ℝ) * M_w + (aff₁.card : ℝ) * M_p := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · calc _ ≤ ∑ _v ∈ aff₃, M_v := Finset.sum_le_sum fun v hv => hV v (Finset.mem_filter.mp hv).1
              _ = (aff₃.card : ℝ) * M_v := by rw [Finset.sum_const, nsmul_eq_mul]
          · calc _ ≤ ∑ _w ∈ aff₂, M_w := Finset.sum_le_sum fun w hw => hW w (Finset.mem_filter.mp hw).1
              _ = (aff₂.card : ℝ) * M_w := by rw [Finset.sum_const, nsmul_eq_mul]
          · calc _ ≤ ∑ _p ∈ aff₁, M_p := Finset.sum_le_sum fun p hp => hP p (Finset.mem_filter.mp hp).1
              _ = (aff₁.card : ℝ) * M_p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) * M_v +
        (aff₂.card : ℝ) * M_w + (aff₁.card : ℝ) * M_p :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAff3Sub hMv0) le_rfl) le_rfl

/-- **POLYMORPHIC `S_k / Ŝ_k` ONE-STEP INCREMENT BOUND IN TERMS OF `cellAffectedSet` & `w_pick`**:
    For ANY `st, st'` with `st'.openSet ⊆ st.openSet` and `st'.placed = insert w_pick st.placed`,
    bounds `|egloSOpenWt wt st' σ - egloSOpenWt wt st σ|` via the newly placed site `w_pick` plus
    the two affected sets `aff₂, aff₃`! -/
lemma egloSOpenWt_step_diff_le_of_affected {n R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (w_pick : Fin n × Fin n)
    (hSubOpen : st'.openSet ⊆ st.openSet) (hPlacedEq : st'.placed = insert w_pick st.placed)
    (hPickO : w_pick ∈ st.openSet)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    {M_create M_v M_w : ℝ} (hMc0 : 0 ≤ M_create) (hMv0 : 0 ≤ M_v) (hMw0 : 0 ≤ M_w)
    (hCreate : w_pick ∈ paperRefinedCellPts hn R0 M_dir c₁ →
      (band3CollinearPairs RB2 w_pick
        (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ M_create)
    (hV : ∀ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
      (band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤ M_v)
    (hW : ∀ w ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂,
      (band3CollinearPairs RB2 w
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
        (st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃) : ℝ) ≤ M_w)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    |egloSOpenWt hn R0 M_dir RB2 hm wt st' c₁ c₂ B₃ σ -
     egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤
      M_create +
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) * M_v +
      ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir c₂)).card : ℝ) * M_w := by
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set aff₂ := cellAffectedSet st st' C₂
  set aff₃ := cellAffectedSet st st' B
  rw [egloSOpenWt_eq_sum_triples, egloSOpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
  have hPtLe : ∀ t ∈ band3TripleFinset RB2 C₁ C₂ B,
      |wt t.2.2 * (if t.1 ∈ st'.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st'.openSet ∧
            ∀ d, siteStateSig st' (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
       wt t.2.2 * (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
            ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0)| ≤
      (if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) +
      (if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) +
      (if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) := by
    intro t ht
    have ht2 : t.2.1 ∈ C₂ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1
    have ht3 : t.2.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2
    rw [← mul_sub, abs_mul]
    set P' : Prop := t.1 ∈ st'.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st'.openSet ∧
      ∀ d, siteStateSig st' (![t.2.1, t.2.2] i) d = σ (i, d)
    set P : Prop := t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
      ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d)
    have hDiffLe1 : |(if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hL1 : |wt t.2.2| * |(if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0)| ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (hwt t.2.2) hDiffLe1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    by_cases hOpen23 : t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
    · by_cases hwEq : t.1 = w_pick
      · have hIf : (if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) = 1 :=
          if_pos ⟨hwEq, hOpen23.1, hOpen23.2⟩
        have a0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hPl : t.1 ∈ st.placed
        · by_cases hAny : t.2.2 ∈ aff₃ ∨ t.2.1 ∈ aff₂
          · rcases hAny with h3 | h2
            · have hIf : (if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) = 1 :=
                if_pos ⟨hPl, hOpen23.1, h3⟩
              have a0 : 0 ≤ if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              linarith
            · have hIf : (if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) = 1 :=
                if_pos ⟨hPl, h2, hOpen23.2⟩
              have a0 : 0 ≤ if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              linarith
          · push Not at hAny
            have hNotAff : ∀ u C', u ∈ st.openSet → u ∈ C' → u ∉ cellAffectedSet st st' C' →
                u ∈ st'.openSet ∧ siteStateSig st' u = siteStateSig st u := fun u C' huO huC hNot => by
              by_contra hNeg; push Not at hNeg
              apply hNot; refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, huC⟩, ?_⟩
              by_cases hO' : u ∈ st'.openSet
              · exact Or.inr (hNeg hO')
              · exact Or.inl hO'
            have h2 := hNotAff t.2.1 C₂ hOpen23.1 ht2 hAny.2
            have h3 := hNotAff t.2.2 B hOpen23.2 ht3 hAny.1
            have hPl' : t.1 ∈ st'.placed := by rw [hPlacedEq]; exact Finset.mem_insert_of_mem hPl
            have hIff : P' ↔ P := by
              constructor
              · intro h; refine ⟨hPl, fun i => ?_⟩; fin_cases i
                · exact ⟨hOpen23.1, fun d => (congrFun h2.2 d).symm.trans ((h.2 0).2 d)⟩
                · exact ⟨hOpen23.2, fun d => (congrFun h3.2 d).symm.trans ((h.2 1).2 d)⟩
              · intro h; refine ⟨hPl', fun i => ?_⟩; fin_cases i
                · exact ⟨h2.1, fun d => (congrFun h2.2 d).trans ((h.2 0).2 d)⟩
                · exact ⟨h3.1, fun d => (congrFun h3.2 d).trans ((h.2 1).2 d)⟩
            have hEq0 : (if P' then (1 : ℝ) else 0) - (if P then (1 : ℝ) else 0) = 0 := by
              by_cases hp : P <;> simp [hp, hIff.mpr, hIff]
            rw [hEq0, abs_zero, mul_zero]
            have a0 : 0 ≤ if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            have c0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            linarith
        · have hNotPl' : t.1 ∉ st'.placed := by rw [hPlacedEq, Finset.mem_insert]; push Not; exact ⟨hwEq, hPl⟩
          rw [if_neg (fun h => hNotPl' h.1), if_neg (fun h => hPl h.1), sub_self, abs_zero, mul_zero]
          have a0 : 0 ≤ if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have c0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
    · have hNP : ¬ P := fun h => hOpen23 ⟨(h.2 0).1, (h.2 1).1⟩
      have hNP' : ¬ P' := fun h => hOpen23 ⟨hSubOpen (h.2 0).1, hSubOpen (h.2 1).1⟩
      rw [if_neg hNP', if_neg hNP, sub_self, abs_zero, mul_zero]
      have a0 : 0 ≤ if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have b0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have c0 : 0 ≤ if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
  -- Evaluate the 3 sums over `band3TripleFinset`!
  have hS1 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) ≤ M_create := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    by_cases hwC1 : w_pick ∈ C₁
    · rw [Finset.sum_eq_single w_pick]
      · have hEqC : (∑ w ∈ C₂, ∑ v ∈ B,
              if (v ≠ w_pick ∧ v ≠ w ∧ w_pick ≠ w ∧ Collinear (toZ v) (toZ w_pick) (toZ w) ∧
                  RB2 < rInfVec (primVec ((w_pick.1.1 : ℤ) - (v.1.1 : ℤ), (w_pick.2.1 : ℤ) - (v.2.1 : ℤ))))
              then (if w_pick = w_pick ∧ w ∈ st.openSet ∧ v ∈ st.openSet then (1 : ℝ) else 0) else 0) =
            (band3CollinearPairs RB2 w_pick (st.openSet ∩ B) (st.openSet ∩ C₂) : ℝ) := by
          have hEquiv : ∀ w ∈ C₂, ∀ v ∈ B,
              (v ≠ w_pick ∧ v ≠ w ∧ w_pick ≠ w ∧ Collinear (toZ v) (toZ w_pick) (toZ w) ∧
                RB2 < rInfVec (primVec ((w_pick.1.1 : ℤ) - (v.1.1 : ℤ), (w_pick.2.1 : ℤ) - (v.2.1 : ℤ)))) ↔
              (w_pick ≠ v ∧ w_pick ≠ w ∧ v ≠ w ∧ Collinear (toZ w_pick) (toZ v) (toZ w) ∧
                RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (w_pick.1.1 : ℤ), (v.2.1 : ℤ) - (w_pick.2.1 : ℤ)))) := fun w _ v _ => by
            constructor
            · rintro ⟨hvp, hvw, hpw, hCol, hR⟩
              have hCol' : Collinear (toZ w_pick) (toZ v) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
              have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hvp.symm) (sub_toZ_ne_zero_th hvp) (by unfold det2; ring)
              exact ⟨hvp.symm, hpw, hvw, hCol', by rw [← hEq]; exact hR⟩
            · rintro ⟨hpv, hpw, hvw, hCol, hR⟩
              have hCol' : Collinear (toZ v) (toZ w_pick) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
              have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hpv.symm) (sub_toZ_ne_zero_th hpv) (by unfold det2; ring)
              exact ⟨hpv.symm, hvw, hpw, hCol', by rw [← hEq]; exact hR⟩
          unfold band3CollinearPairs
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
          simp only [Nat.cast_one]
          rw [Finset.sum_comm]
          rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ B ⊆ B)]
          · refine Finset.sum_congr rfl fun v hv => ?_
            rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₂ ⊆ C₂)]
            · refine Finset.sum_congr rfl fun w hw => ?_
              simp only [true_and, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hv).1, and_self, ↓reduceIte]
              by_cases h : v ≠ w_pick ∧ v ≠ w ∧ w_pick ≠ w ∧ Collinear (toZ v) (toZ w_pick) (toZ w) ∧
                  RB2 < rInfVec (primVec ((w_pick.1.1 : ℤ) - (v.1.1 : ℤ), (w_pick.2.1 : ℤ) - (v.2.1 : ℤ)))
              · rw [if_pos h, if_pos ((hEquiv w (Finset.mem_inter.mp hw).2 v (Finset.mem_inter.mp hv).2).mp h)]
              · rw [if_neg h, if_neg (mt (hEquiv w (Finset.mem_inter.mp hw).2 v (Finset.mem_inter.mp hv).2).mpr h)]
            · intro w hwC hwNot
              have hwNO : w ∉ st.openSet := fun h => hwNot (Finset.mem_inter.mpr ⟨h, hwC⟩)
              simp [hwNO]
          · intro v hvB hvNot
            have hvNO : v ∉ st.openSet := fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvB⟩)
            refine Finset.sum_eq_zero fun w _ => by simp [hvNO]
        rw [hEqC]; exact hCreate hwC1
      · intro p _ hpNe; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => by simp [hpNe]
      · intro h; exact absurd hwC1 h
    · have hZ : (∑ p ∈ C₁, ∑ w ∈ C₂, ∑ v ∈ B,
            if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
                RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
            then (if p = w_pick ∧ w ∈ st.openSet ∧ v ∈ st.openSet then (1 : ℝ) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => by
          have hpNe : p ≠ w_pick := fun h => hwC1 (h ▸ hp)
          simp [hpNe]
      rw [hZ]; exact hMc0
  have hS3 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) =
      ∑ v ∈ aff₃, (band3CollinearPairs RB2 v (st.placed ∩ C₁) (st.openSet ∩ C₂) : ℝ) := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    have hSw : ∀ w ∈ C₂, (∑ p ∈ C₁, ∑ v ∈ B,
          if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
          then (if p ∈ st.placed ∧ w ∈ st.openSet ∧ v ∈ aff₃ then (1 : ℝ) else 0) else 0) =
        ∑ v ∈ B, ∑ p ∈ C₁,
          if (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))))
          then (if p ∈ st.placed ∧ w ∈ st.openSet ∧ v ∈ aff₃ then (1 : ℝ) else 0) else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
    have hSub3 : aff₃ ⊆ B := fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
    rw [← Finset.sum_subset hSub3]
    · refine Finset.sum_congr rfl fun v hv => ?_
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      simp only [Nat.cast_one]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.inter_subset_right : st.placed ∩ C₁ ⊆ C₁)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ C₂ ⊆ C₂)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          simp only [(Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hw).1, hv, and_self, ↓reduceIte]
        · intro w hwC hwNot
          have hwNO : w ∉ st.openSet := fun h => hwNot (Finset.mem_inter.mpr ⟨h, hwC⟩)
          simp [hwNO]
      · intro p hpC hpNot
        have hpNP : p ∉ st.placed := fun h => hpNot (Finset.mem_inter.mpr ⟨h, hpC⟩)
        refine Finset.sum_eq_zero fun w _ => by simp [hpNP]
    · intro v _ hvNot; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => by simp [hvNot]
  have hS2 : (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B,
        if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) =
      ∑ w ∈ aff₂, (band3CollinearPairs RB2 w (st.placed ∩ C₁) (st.openSet ∩ B) : ℝ) := by
    unfold band3TripleFinset
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    have hSub2 : aff₂ ⊆ C₂ := fun w hw => (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    rw [← Finset.sum_subset hSub2]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hEquiv : ∀ p ∈ C₁, ∀ v ∈ B,
          (v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))) ↔
          (w ≠ p ∧ w ≠ v ∧ p ≠ v ∧ Collinear (toZ w) (toZ p) (toZ v) ∧
            RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)))) := fun p _ v _ => by
        constructor
        · rintro ⟨hvp, hvw, hpw, hCol, hR⟩
          have hCol' : Collinear (toZ w) (toZ p) (toZ v) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hvp.symm) (sub_toZ_ne_zero_th hpw)
            (by unfold Collinear Process.toZ at hCol; unfold det2; linarith)
          exact ⟨hpw.symm, hvw.symm, hvp.symm, hCol', by rw [← hEq]; exact hR⟩
        · rintro ⟨hwp, hwv, hpv, hCol, hR⟩
          have hCol' : Collinear (toZ v) (toZ p) (toZ w) := by unfold Collinear Process.toZ at hCol ⊢; linarith
          have hEq := primVec_rInf_eq_of_det2_zero (sub_toZ_ne_zero_th hpv) (sub_toZ_ne_zero_th hwp.symm)
            (by unfold Collinear Process.toZ at hCol; unfold det2; linarith)
          exact ⟨hpv.symm, hwv.symm, hwp.symm, hCol', by rw [hEq]; exact hR⟩
      unfold band3CollinearPairs
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      simp only [Nat.cast_one]
      rw [← Finset.sum_subset (Finset.inter_subset_right : st.placed ∩ C₁ ⊆ C₁)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_subset (Finset.inter_subset_right : st.openSet ∩ B ⊆ B)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          simp only [(Finset.mem_inter.mp hp).1, hw, (Finset.mem_inter.mp hv).1, and_self, ↓reduceIte]
          by_cases h : v ≠ p ∧ v ≠ w ∧ p ≠ w ∧ Collinear (toZ v) (toZ p) (toZ w) ∧
              RB2 < rInfVec (primVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)))
          · rw [if_pos h, if_pos ((hEquiv p (Finset.mem_inter.mp hp).2 v (Finset.mem_inter.mp hv).2).mp h)]
          · rw [if_neg h, if_neg (mt (hEquiv p (Finset.mem_inter.mp hp).2 v (Finset.mem_inter.mp hv).2).mpr h)]
        · intro v hvB hvNot
          have hvNO : v ∉ st.openSet := fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvB⟩)
          simp [hvNO]
      · intro p hpC hpNot
        have hpNP : p ∉ st.placed := fun h => hpNot (Finset.mem_inter.mpr ⟨h, hpC⟩)
        refine Finset.sum_eq_zero fun v _ => by simp [hpNP]
    · intro w _ hwNot; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun v _ => by simp [hwNot]
  have hAff3Sub : (aff₃.card : ℝ) ≤ ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (cellAffectedSet_mono st st' (microSubCellPts_subset_cell hn R0 M_dir hm B₃))
  calc |∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, _|
      ≤ ∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, |_ - _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 = w_pick ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) +
        (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 ∈ st.placed ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ aff₃ then (1 : ℝ) else 0) +
        (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t.1 ∈ st.placed ∧ t.2.1 ∈ aff₂ ∧ t.2.2 ∈ st.openSet then (1 : ℝ) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hPtLe
    _ ≤ M_create +
        (∑ v ∈ aff₃, (band3CollinearPairs RB2 v (st.placed ∩ C₁) (st.openSet ∩ C₂) : ℝ)) +
        (∑ w ∈ aff₂, (band3CollinearPairs RB2 w (st.placed ∩ C₁) (st.openSet ∩ B) : ℝ)) := by
          rw [hS3, hS2]; linarith
    _ ≤ M_create + (aff₃.card : ℝ) * M_v + (aff₂.card : ℝ) * M_w := by
          refine add_le_add (add_le_add le_rfl ?_) ?_
          · calc _ ≤ ∑ _v ∈ aff₃, M_v := Finset.sum_le_sum fun v hv => hV v (Finset.mem_filter.mp hv).1
              _ = (aff₃.card : ℝ) * M_v := by rw [Finset.sum_const, nsmul_eq_mul]
          · calc _ ≤ ∑ _w ∈ aff₂, M_w := Finset.sum_le_sum fun w hw => hW w (Finset.mem_filter.mp hw).1
              _ = (aff₂.card : ℝ) * M_w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M_create + ((cellAffectedSet st st' (paperRefinedCellPts hn R0 M_dir B₃.cell)).card : ℝ) * M_v +
        (aff₂.card : ℝ) * M_w :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAff3Sub hMv0)) le_rfl

/-- Exact one-step increment bound for `weightedStateOpenCount wt` in terms of `|cellAffectedSet st st' A|`. -/
lemma weightedStateOpenCount_step_diff_le_affected {n R0 : ℕ}
    (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) (hSubOpen : st'.openSet ⊆ st.openSet)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    |weightedStateOpenCount wt st' A σ - weightedStateOpenCount wt st A σ| ≤
      ((cellAffectedSet st st' A).card : ℝ) := by
  have hEq : ∀ s : FullProcessState n (PaperBand1LineIdx n R0),
      weightedStateOpenCount wt s A σ =
      ∑ u ∈ A, wt u * (if u ∈ s.openSet ∧ siteStateSig s u = σ then (1 : ℝ) else 0) := fun s => by
    unfold weightedStateOpenCount stateLabeledOpenSet
    have hSub : ((s.openSet ∩ A).filter fun u => siteStateSig s u = σ) ⊆ A :=
      fun u hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2
    rw [← Finset.sum_subset hSub]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rcases Finset.mem_filter.mp hu with ⟨huOA, hSig⟩
      rw [if_pos ⟨(Finset.mem_inter.mp huOA).1, hSig⟩, mul_one]
    · intro u huA huNot
      have hNeg : ¬ (u ∈ s.openSet ∧ siteStateSig s u = σ) := fun h =>
        huNot (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h.1, huA⟩, h.2⟩)
      rw [if_neg hNeg, mul_zero]
  rw [hEq st', hEq st, ← Finset.sum_sub_distrib]
  have hPt : ∀ u ∈ A,
      |wt u * (if u ∈ st'.openSet ∧ siteStateSig st' u = σ then (1 : ℝ) else 0) -
       wt u * (if u ∈ st.openSet ∧ siteStateSig st u = σ then (1 : ℝ) else 0)| ≤
      if u ∈ cellAffectedSet st st' A then (1 : ℝ) else 0 := fun u huA => by
    rw [← mul_sub, abs_mul]
    by_cases hAff : u ∈ cellAffectedSet st st' A
    · rw [if_pos hAff]
      have hD : |(if u ∈ st'.openSet ∧ siteStateSig st' u = σ then (1 : ℝ) else 0) -
          (if u ∈ st.openSet ∧ siteStateSig st u = σ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      calc _ ≤ 1 * 1 := mul_le_mul (hwt u) hD (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [if_neg hAff]
      by_cases huO : u ∈ st.openSet
      · have hKeep : u ∈ st'.openSet ∧ siteStateSig st' u = siteStateSig st u := by
          by_contra hNeg; push Not at hNeg
          apply hAff; refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huO, huA⟩, ?_⟩
          by_cases hO' : u ∈ st'.openSet
          · exact Or.inr (hNeg hO')
          · exact Or.inl hO'
        rw [if_congr (show (u ∈ st'.openSet ∧ siteStateSig st' u = σ) ↔ (u ∈ st.openSet ∧ siteStateSig st u = σ) by
          simp [huO, hKeep.1, hKeep.2]) rfl rfl, sub_self, abs_zero, mul_zero]
      · have huO' : u ∉ st'.openSet := fun h => huO (hSubOpen h)
        simp [huO, huO']
  calc |∑ u ∈ A, _| ≤ ∑ u ∈ A, |_ - _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ A, if u ∈ cellAffectedSet st st' A then (1 : ℝ) else 0 := Finset.sum_le_sum hPt
    _ = ((cellAffectedSet st st' A).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact congrArg (fun S : Finset _ => (S.card : ℝ))
            (by ext u; simp only [Finset.mem_filter, cellAffectedSet, Finset.mem_inter]; tauto)

lemma band3TripleFinset_card_eq_sum_collinearPairs {n : ℕ} (RB2 : ℕ)
    (A B C : Finset (Fin n × Fin n)) :
    ((band3TripleFinset RB2 A B C).card : ℝ) =
      ∑ v ∈ C, (band3CollinearPairs RB2 v A B : ℝ) := by
  unfold band3TripleFinset
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold band3CollinearPairs
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]

lemma oneStepPickProb_eq_on_cell {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (c₁ : PaperRefinedCell R0) (u : Fin n × Fin n)
    (hu : u ∈ st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    oneStepPickProb spec k st u =
      if c₁ ∈ spec.A_cur k then
        spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ)
      else 0 := by
  intro spec
  unfold oneStepPickProb
  have hOnly : ∀ c' ∈ spec.A_cur k, c' ≠ c₁ →
      (if u ∈ st.openSet ∩ spec.cellPts c' then
        spec.pCell k c' / ((st.openSet ∩ spec.cellPts c').card : ℝ) else 0) = 0 := by
    intro c' _ hne
    rw [if_neg]; intro hIn
    exact Finset.disjoint_left.mp (paperRefinedCellPts_disjoint hn R0 M_dir hne)
      (Finset.mem_inter.mp hIn).2 (Finset.mem_inter.mp hu).2
  by_cases hA : c₁ ∈ spec.A_cur k
  · rw [if_pos hA, Finset.sum_eq_single c₁ (fun c' hc' hne => hOnly c' hc' hne) (fun h => absurd hA h)]
    exact if_pos hu
  · rw [if_neg hA]
    exact Finset.sum_eq_zero fun c' hc' => hOnly c' hc' (fun heq => hA (heq ▸ hc'))

/-- **EXACT ONE-STEP EXPECTED `|egloROpenWt(st') - egloROpenWt(st)|` BOUND (`A_step` FOR `R_k / R̂_k`)**:
    Bounds `E[|Rwt(st') - Rwt(st)| | ℱ_k] ≤ 3 * (D * R1_max + H_sl_max + P_thin_max) * openTripCard`! -/
lemma egloROpenWt_condExp_abs_diff_le {n N k R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    (C0 uMax eta1 : ℝ) (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₁ ∨ u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨
       u ∈ microSubCellPts hn R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (σ : Fin 3 × PaperBand1DirIdx R0 → Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    μ.condExp ℱ k (fun ω' =>
      |egloROpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
       egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ|) ω ≤
      3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * openTripCard := by
  intro spec μ ℱ st openTripCard
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hDisj := ((fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le).2.1
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => |egloROpenWt hn R0 M_dir RB2 hm wt s' c₁ c₂ B₃ σ - egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ|)
    ω hFib hNotAb hNonempty]
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set T_open := band3TripleFinset RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  have hCardT : (T_open.card : ℝ) = openTripCard :=
    band3TripleFinset_card_eq_sum_collinearPairs RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  -- Pointwise per outcome `s`, `|Rwt(st') - Rwt(st)| ≤ ∑ t ∈ T_open, (1_{t.1 aff} + 1_{t.2.1 aff} + 1_{t.2.2 aff})`!
  let isAff : OneStepOutcome n (PaperBand1LineIdx n R0) → (Fin n × Fin n) → Prop := fun s u =>
    u ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∨
    siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) u ≠ siteStateSig st u
  have hStepPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      |egloROpenWt hn R0 M_dir RB2 hm wt (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) c₁ c₂ B₃ σ -
       egloROpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤
      ∑ t ∈ T_open, ((if isAff s t.1 then (1 : ℝ) else 0) + (if isAff s t.2.1 then (1 : ℝ) else 0) +
        (if isAff s t.2.2 then (1 : ℝ) else 0)) := by
    intro s
    set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
    have hSubOpen : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2
    rw [egloROpenWt_eq_sum_triples, egloROpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
    have hSubT : T_open ⊆ band3TripleFinset RB2 C₁ C₂ B := by
      intro t ht; dsimp only [T_open] at ht; unfold band3TripleFinset at ht ⊢
      rcases Finset.mem_filter.mp ht with ⟨hP, hG⟩
      rcases Finset.mem_product.mp hP with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h1).2,
        Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h2).2, (Finset.mem_inter.mp h3).2⟩⟩, hG⟩
    have hZeroOut : ∀ t ∈ band3TripleFinset RB2 C₁ C₂ B, t ∉ T_open →
        wt t.2.2 * (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st'.openSet ∧
            ∀ d, siteStateSig st' (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
        wt t.2.2 * (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
            ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) = 0 := by
      intro t ht hNot
      have hNotAll : ¬ (t.1 ∈ st.openSet ∧ t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet) := by
        intro hAll; apply hNot
        rcases Finset.mem_filter.mp ht with ⟨hP, hG⟩
        rcases Finset.mem_product.mp hP with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hAll.1, h1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hAll.2.1, h2⟩, Finset.mem_inter.mpr ⟨hAll.2.2, h3⟩⟩⟩, hG⟩
      rw [if_neg (fun h => hNotAll ⟨hSubOpen (h 0).1, hSubOpen (h 1).1, hSubOpen (h 2).1⟩),
          if_neg (fun h => hNotAll ⟨(h 0).1, (h 1).1, (h 2).1⟩), mul_zero, sub_self]
    rw [← Finset.sum_subset hSubT hZeroOut]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t ht => ?_)
    rw [← mul_sub, abs_mul]
    have hD1 : |(if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st'.openSet ∧
          ∀ d, siteStateSig st' (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
        (if ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧
          ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hL1 := (mul_le_mul (hwt t.2.2) hD1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    by_cases hA : isAff s t.1 ∨ isAff s t.2.1 ∨ isAff s t.2.2
    · rcases hA with h1 | h2 | h3
      · have hIf : (if isAff s t.1 then (1 : ℝ) else 0) = 1 := if_pos h1
        have a : 0 ≤ if isAff s t.2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have b : 0 ≤ if isAff s t.2.2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have hIf : (if isAff s t.2.1 then (1 : ℝ) else 0) = 1 := if_pos h2
        have a : 0 ≤ if isAff s t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have b : 0 ≤ if isAff s t.2.2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have hIf : (if isAff s t.2.2 then (1 : ℝ) else 0) = 1 := if_pos h3
        have a : 0 ≤ if isAff s t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have b : 0 ≤ if isAff s t.2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    · dsimp only [isAff] at hA; push Not at hA
      rcases Finset.mem_filter.mp ht with ⟨hP, _⟩
      rcases Finset.mem_product.mp hP with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      have h1O := (Finset.mem_inter.mp h1).1; have h2O := (Finset.mem_inter.mp h2).1; have h3O := (Finset.mem_inter.mp h3).1
      have h1' : t.1 ∈ st'.openSet ∧ siteStateSig st' t.1 = siteStateSig st t.1 := ⟨hA.1.1, hA.1.2⟩
      have h2' : t.2.1 ∈ st'.openSet ∧ siteStateSig st' t.2.1 = siteStateSig st t.2.1 := ⟨hA.2.1.1, hA.2.1.2⟩
      have h3' : t.2.2 ∈ st'.openSet ∧ siteStateSig st' t.2.2 = siteStateSig st t.2.2 := ⟨hA.2.2.1, hA.2.2.2⟩
      have hIff : (∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st'.openSet ∧ ∀ d, siteStateSig st' (![t.1, t.2.1, t.2.2] i) d = σ (i, d)) ↔
          (∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i) ∈ st.openSet ∧ ∀ d, siteStateSig st (![t.1, t.2.1, t.2.2] i) d = σ (i, d)) := by
        constructor <;> (intro h i; fin_cases i)
        · exact ⟨h1O, fun d => (congrFun h1'.2 d).symm.trans ((h 0).2 d)⟩
        · exact ⟨h2O, fun d => (congrFun h2'.2 d).symm.trans ((h 1).2 d)⟩
        · exact ⟨h3O, fun d => (congrFun h3'.2 d).symm.trans ((h 2).2 d)⟩
        · exact ⟨h1'.1, fun d => (congrFun h1'.2 d).trans ((h 0).2 d)⟩
        · exact ⟨h2'.1, fun d => (congrFun h2'.2 d).trans ((h 1).2 d)⟩
        · exact ⟨h3'.1, fun d => (congrFun h3'.2 d).trans ((h 2).2 d)⟩
      rw [if_congr hIff rfl rfl, sub_self, abs_zero, mul_zero]
      have a : 0 ≤ if isAff s t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have b : 0 ≤ if isAff s t.2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have c : 0 ≤ if isAff s t.2.2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
  calc ∑ s, oneStepWeight spec k st s * _
      ≤ ∑ s, oneStepWeight spec k st s *
          ∑ t ∈ T_open, ((if isAff s t.1 then (1 : ℝ) else 0) + (if isAff s t.2.1 then (1 : ℝ) else 0) +
            (if isAff s t.2.2 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hStepPt s) (oneStepWeight_nonneg spec k st s)
    _ = ∑ t ∈ T_open,
          ((∑ s, if isAff s t.1 then oneStepWeight spec k st s else 0) +
           (∑ s, if isAff s t.2.1 then oneStepWeight spec k st s else 0) +
           (∑ s, if isAff s t.2.2 then oneStepWeight spec k st s else 0)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1 <;> [congr 1; skip] <;> (refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring)
    _ ≤ ∑ _t ∈ T_open, (3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_filter.mp ht with ⟨hP, _⟩
          rcases Finset.mem_product.mp hP with ⟨h1, h23⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          have hB1 := oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj hNonempty hSlackAll
            t.1 (Finset.mem_inter.mp h1).1 (fun d => hR1 _)
            (hSl t.1 (Finset.mem_inter.mp h1).1 (Or.inl (Finset.mem_inter.mp h1).2)).1
            (hSl t.1 (Finset.mem_inter.mp h1).1 (Or.inl (Finset.mem_inter.mp h1).2)).2
          have hB2 := oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj hNonempty hSlackAll
            t.2.1 (Finset.mem_inter.mp h2).1 (fun d => hR1 _)
            (hSl t.2.1 (Finset.mem_inter.mp h2).1 (Or.inr (Or.inl (Finset.mem_inter.mp h2).2))).1
            (hSl t.2.1 (Finset.mem_inter.mp h2).1 (Or.inr (Or.inl (Finset.mem_inter.mp h2).2))).2
          have hB3 := oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj hNonempty hSlackAll
            t.2.2 (Finset.mem_inter.mp h3).1 (fun d => hR1 _)
            (hSl t.2.2 (Finset.mem_inter.mp h3).1 (Or.inr (Or.inr (Finset.mem_inter.mp h3).2))).1
            (hSl t.2.2 (Finset.mem_inter.mp h3).1 (Or.inr (Or.inr (Finset.mem_inter.mp h3).2))).2
          linarith
    _ = 3 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * openTripCard := by
          rw [Finset.sum_const, nsmul_eq_mul, hCardT, mul_comm]

/-- **EXACT ONE-STEP EXPECTED `|egloSOpenWt(st') - egloSOpenWt(st)|` BOUND (`A_step` FOR `S_k / Ŝ_k`)**:
    Bounds `E[|Swt(st') - Swt(st)| | ℱ_k] ≤ pickC1 * openTripCard + 2 * (D * R1_max + H_sl_max + P_thin_max) * placedTripCard`! -/
lemma egloSOpenWt_condExp_abs_diff_le {n N k R0 M_dir RB2 m : ℕ} (hn : 0 < n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hm : 0 < m) (hk : k < N)
    (C0 uMax eta1 : ℝ) (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet,
      (u ∈ paperRefinedCellPts hn R0 M_dir c₂ ∨ u ∈ microSubCellPts hn R0 M_dir hm B₃) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (σ : Fin 2 × PaperBand1DirIdx R0 → Bool) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k then spec.pCell k c₁ / ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁).card : ℝ) else 0
    let openTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    let placedTripCard : ℝ :=
      ∑ v ∈ st.openSet ∩ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v
          (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁)
          (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
    μ.condExp ℱ k (fun ω' =>
      |egloSOpenWt hn R0 M_dir RB2 hm wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) c₁ c₂ B₃ σ -
       egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ|) ω ≤
      pickC1 * openTripCard +
      2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * placedTripCard := by
  intro spec μ ℱ st pickC1 openTripCard placedTripCard
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hDisj := ((fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le).2.1
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => |egloSOpenWt hn R0 M_dir RB2 hm wt s' c₁ c₂ B₃ σ - egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ|)
    ω hFib hNotAb hNonempty]
  set C₁ := paperRefinedCellPts hn R0 M_dir c₁
  set C₂ := paperRefinedCellPts hn R0 M_dir c₂
  set B := microSubCellPts hn R0 M_dir hm B₃
  set T_op := band3TripleFinset RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  set T_pl := band3TripleFinset RB2 (st.placed ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  have hCardOp : (T_op.card : ℝ) = openTripCard :=
    band3TripleFinset_card_eq_sum_collinearPairs RB2 (st.openSet ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  have hCardPl : (T_pl.card : ℝ) = placedTripCard :=
    band3TripleFinset_card_eq_sum_collinearPairs RB2 (st.placed ∩ C₁) (st.openSet ∩ C₂) (st.openSet ∩ B)
  let isAff : OneStepOutcome n (PaperBand1LineIdx n R0) → (Fin n × Fin n) → Prop := fun s u =>
    u ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∨
    siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) u ≠ siteStateSig st u
  have hStepPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      oneStepWeight spec k st s *
        |egloSOpenWt hn R0 M_dir RB2 hm wt (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) c₁ c₂ B₃ σ -
         egloSOpenWt hn R0 M_dir RB2 hm wt st c₁ c₂ B₃ σ| ≤
      oneStepWeight spec k st s *
        ((∑ t ∈ T_op, if s.1 = t.1 then (1 : ℝ) else 0) +
         ∑ t ∈ T_pl, ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0))) := by
    intro s
    have hwNN : 0 ≤ oneStepWeight spec k st s := oneStepWeight_nonneg spec k st s
    by_cases hPickO : s.1 ∈ st.openSet
    · refine mul_le_mul_of_nonneg_left ?_ hwNN
      set st' := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
      have hSubOpen : st'.openSet ⊆ st.openSet := stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2
      rw [egloSOpenWt_eq_sum_triples, egloSOpenWt_eq_sum_triples, ← Finset.sum_sub_distrib]
      -- Split `band3TripleFinset RB2 C₁ C₂ B` into `T_op` (contributing if `s.1 = t.1`) and `T_pl` (contributing if `t.2.1` or `t.2.2` aff)!
      have hPt : ∀ t ∈ band3TripleFinset RB2 C₁ C₂ B,
          |wt t.2.2 * (if t.1 ∈ st'.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st'.openSet ∧
                ∀ d, siteStateSig st' (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
           wt t.2.2 * (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
                ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0)| ≤
          (if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0) +
          (if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨hP, hG⟩
        rcases Finset.mem_product.mp hP with ⟨ht1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨ht2, ht3⟩
        rw [← mul_sub, abs_mul]
        have hD1 : |(if t.1 ∈ st'.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st'.openSet ∧
              ∀ d, siteStateSig st' (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0) -
            (if t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧
              ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d) then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have hL1 := (mul_le_mul (hwt t.2.2) hD1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
        by_cases hO23 : t.2.1 ∈ st.openSet ∧ t.2.2 ∈ st.openSet
        · by_cases hEq1 : s.1 = t.1
          · have htOp : t ∈ T_op := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hEq1 ▸ hPickO, ht1⟩,
              Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hO23.1, ht2⟩, Finset.mem_inter.mpr ⟨hO23.2, ht3⟩⟩⟩, hG⟩
            have hIf : (if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0) = 1 := if_pos ⟨htOp, hEq1⟩
            have a0 : 0 ≤ if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0 := by
              split_ifs <;> norm_num
            linarith
          · by_cases hPl : t.1 ∈ st.placed
            · have htPl : t ∈ T_pl := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hPl, ht1⟩,
                Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hO23.1, ht2⟩, Finset.mem_inter.mpr ⟨hO23.2, ht3⟩⟩⟩, hG⟩
              have hIfPl : (if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0) =
                  (if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0) := if_pos htPl
              by_cases hA : isAff s t.2.1 ∨ isAff s t.2.2
              · rcases hA with h2 | h3
                · have hIf2 : (if isAff s t.2.1 then (1 : ℝ) else 0) = 1 := if_pos h2
                  have a0 : 0 ≤ if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  have b0 : 0 ≤ if isAff s t.2.2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  linarith
                · have hIf3 : (if isAff s t.2.2 then (1 : ℝ) else 0) = 1 := if_pos h3
                  have a0 : 0 ≤ if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  have b0 : 0 ≤ if isAff s t.2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  linarith
              · dsimp only [isAff] at hA; push Not at hA
                have h2' : t.2.1 ∈ st'.openSet ∧ siteStateSig st' t.2.1 = siteStateSig st t.2.1 := ⟨hA.1.1, hA.1.2⟩
                have h3' : t.2.2 ∈ st'.openSet ∧ siteStateSig st' t.2.2 = siteStateSig st t.2.2 := ⟨hA.2.1, hA.2.2⟩
                have hPl' : t.1 ∈ st'.placed := Finset.mem_insert_of_mem hPl
                have hIff : (t.1 ∈ st'.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st'.openSet ∧ ∀ d, siteStateSig st' (![t.2.1, t.2.2] i) d = σ (i, d)) ↔
                    (t.1 ∈ st.placed ∧ ∀ i : Fin 2, (![t.2.1, t.2.2] i) ∈ st.openSet ∧ ∀ d, siteStateSig st (![t.2.1, t.2.2] i) d = σ (i, d)) := by
                  constructor
                  · intro h; refine ⟨hPl, fun i => ?_⟩; fin_cases i
                    · exact ⟨hO23.1, fun d => (congrFun h2'.2 d).symm.trans ((h.2 0).2 d)⟩
                    · exact ⟨hO23.2, fun d => (congrFun h3'.2 d).symm.trans ((h.2 1).2 d)⟩
                  · intro h; refine ⟨hPl', fun i => ?_⟩; fin_cases i
                    · exact ⟨h2'.1, fun d => (congrFun h2'.2 d).trans ((h.2 0).2 d)⟩
                    · exact ⟨h3'.1, fun d => (congrFun h3'.2 d).trans ((h.2 1).2 d)⟩
                rw [if_congr hIff rfl rfl, sub_self, abs_zero, mul_zero]
                have a0 : 0 ≤ if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                have b0 : 0 ≤ if isAff s t.2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                have c0 : 0 ≤ if isAff s t.2.2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                linarith
            · have hNPl' : t.1 ∉ st'.placed := by
                change t.1 ∉ insert s.1 st.placed; rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hEq1, hPl⟩
              rw [if_neg (fun h => hNPl' h.1), if_neg (fun h => hPl h.1), sub_self, abs_zero, mul_zero]
              have a0 : 0 ≤ if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              have b0 : 0 ≤ if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0 := by
                split_ifs <;> norm_num
              linarith
        · rw [if_neg (fun h => hO23 ⟨hSubOpen (h.2 0).1, hSubOpen (h.2 1).1⟩),
              if_neg (fun h => hO23 ⟨(h.2 0).1, (h.2 1).1⟩), sub_self, abs_zero, mul_zero]
          have a0 : 0 ≤ if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have b0 : 0 ≤ if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0 := by
            split_ifs <;> norm_num
          linarith
      have hSubOp : T_op ⊆ band3TripleFinset RB2 C₁ C₂ B := fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨hP, hG⟩; rcases Finset.mem_product.mp hP with ⟨h1, h23⟩; rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h1).2,
          Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h2).2, (Finset.mem_inter.mp h3).2⟩⟩, hG⟩
      have hSubPl : T_pl ⊆ band3TripleFinset RB2 C₁ C₂ B := fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨hP, hG⟩; rcases Finset.mem_product.mp hP with ⟨h1, h23⟩; rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h1).2,
          Finset.mem_product.mpr ⟨(Finset.mem_inter.mp h2).2, (Finset.mem_inter.mp h3).2⟩⟩, hG⟩
      calc |∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, _|
          ≤ ∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, |_ - _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t ∈ T_op ∧ s.1 = t.1 then (1 : ℝ) else 0) +
            (∑ t ∈ band3TripleFinset RB2 C₁ C₂ B, if t ∈ T_pl then ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) else 0) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hPt
        _ = (∑ t ∈ T_op, if s.1 = t.1 then (1 : ℝ) else 0) +
            ∑ t ∈ T_pl, ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0)) := by
              congr 1
              · rw [← Finset.sum_subset hSubOp]
                · refine Finset.sum_congr rfl fun t ht => by simp [ht]
                · intro t _ hNot; simp [hNot]
              · rw [← Finset.sum_subset hSubPl]
                · refine Finset.sum_congr rfl fun t ht => by simp [ht]
                · intro t _ hNot; simp [hNot]
    · have hPickZero : oneStepPickProb spec k st s.1 = 0 := by
        unfold oneStepPickProb
        exact Finset.sum_eq_zero fun c' _ => by rw [if_neg (fun h => hPickO (Finset.mem_inter.mp h).1)]
      have hw0 : oneStepWeight spec k st s = 0 := by unfold oneStepWeight; rw [hPickZero, zero_mul, zero_mul]
      rw [hw0, zero_mul, zero_mul]
  -- Sum over `s : OneStepOutcome`!
  calc ∑ s, oneStepWeight spec k st s * _
      ≤ ∑ s, oneStepWeight spec k st s *
          ((∑ t ∈ T_op, if s.1 = t.1 then (1 : ℝ) else 0) +
           ∑ t ∈ T_pl, ((if isAff s t.2.1 then (1 : ℝ) else 0) + (if isAff s t.2.2 then (1 : ℝ) else 0))) :=
        Finset.sum_le_sum fun s _ => hStepPt s
    _ = (∑ t ∈ T_op, ∑ s, if s.1 ∈ ({t.1} : Finset (Fin n × Fin n)) then oneStepWeight spec k st s else 0) +
        (∑ t ∈ T_pl, ((∑ s, if isAff s t.2.1 then oneStepWeight spec k st s else 0) +
          (∑ s, if isAff s t.2.2 then oneStepWeight spec k st s else 0))) := by
          rw [Finset.sum_congr rfl (fun s _ => mul_add _ _ _), Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
              by_cases hEq : s.1 = t.1 <;> simp [hEq]
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1 <;> (refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring)
    _ ≤ pickC1 * openTripCard +
        2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * placedTripCard := by
          refine add_le_add (le_of_eq ?_) ?_
          · calc _ = ∑ t ∈ T_op, oneStepPickProb spec k st t.1 := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [oneStepWeight_realHit spec k st {t.1}, ← oneStepPickProb_sum_subset spec k st {t.1}]
                    simp only [Finset.mem_singleton, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              _ = ∑ _t ∈ T_op, pickC1 := by
                    refine Finset.sum_congr rfl fun t ht => ?_
                    have ht1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
                    exact oneStepPickProb_eq_on_cell hn C0 uMax eta1 k st c₁ t.1 ht1
              _ = pickC1 * openTripCard := by rw [Finset.sum_const, nsmul_eq_mul, hCardOp, mul_comm]
          · calc _ ≤ ∑ _t ∈ T_pl, (2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max)) := by
                    refine Finset.sum_le_sum fun t ht => ?_
                    rcases Finset.mem_filter.mp ht with ⟨hP, _⟩
                    rcases Finset.mem_product.mp hP with ⟨_, h23⟩
                    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
                    have hB2 := oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj hNonempty hSlackAll
                      t.2.1 (Finset.mem_inter.mp h2).1 (fun d => hR1 _)
                      (hSl t.2.1 (Finset.mem_inter.mp h2).1 (Or.inl (Finset.mem_inter.mp h2).2)).1
                      (hSl t.2.1 (Finset.mem_inter.mp h2).1 (Or.inl (Finset.mem_inter.mp h2).2)).2
                    have hB3 := oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj hNonempty hSlackAll
                      t.2.2 (Finset.mem_inter.mp h3).1 (fun d => hR1 _)
                      (hSl t.2.2 (Finset.mem_inter.mp h3).1 (Or.inr (Finset.mem_inter.mp h3).2)).1
                      (hSl t.2.2 (Finset.mem_inter.mp h3).1 (Or.inr (Finset.mem_inter.mp h3).2)).2
                    linarith
              _ = 2 * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * placedTripCard := by
                    rw [Finset.sum_const, nsmul_eq_mul, hCardPl, mul_comm]

/-- Exact one-step expected `|weightedStateOpenCount(st') - weightedStateOpenCount(st)|` bound! -/
lemma weightedStateOpenCount_condExp_abs_diff_le {n N k R0 M_dir RB2 : ℕ} (hn : 0 < n) (hR0 : 0 < R0)
    (hR0RB2 : R0 ≤ RB2) (hk : k < N)
    (C0 uMax eta1 : ℝ) (wt : (Fin n × Fin n) → ℝ) (hwt : ∀ v, |wt v| ≤ 1)
    (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (hR1 : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1_max)
    (hSl : ∀ u ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ A,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st u + band3DelProb spec k st u ≤ H_sl_max ∧
      pThinOfState spec k st u ≤ P_thin_max)
    (σ : Band1StateSig R0) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    μ.condExp ℱ k (fun ω' =>
      |weightedStateOpenCount wt (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) A σ -
       weightedStateOpenCount wt st A σ|) ω ≤
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * ((st.openSet ∩ A).card : ℝ) := by
  intro spec μ ℱ st
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hT : μ.prob ω = if ℱ.hist k ω = ℱ.hist k ω then μ.prob ω else 0 := by simp
      rw [hT]; exact Finset.single_le_sum (f := fun ω' => if ℱ.hist k ω' = ℱ.hist k ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hDisj := ((fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 k hk.le).2.1
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk
    (fun s' => |weightedStateOpenCount wt s' A σ - weightedStateOpenCount wt st A σ|) ω hFib hNotAb hNonempty]
  let isAff : OneStepOutcome n (PaperBand1LineIdx n R0) → (Fin n × Fin n) → Prop := fun s u =>
    u ∉ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet ∨
    siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) u ≠ siteStateSig st u
  calc ∑ s, oneStepWeight spec k st s * _
      ≤ ∑ s, oneStepWeight spec k st s *
          ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) A).card : ℝ) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (weightedStateOpenCount_step_diff_le_affected wt hwt st _ (stepFromCoins_openSet_subset _ _ _ _ _) A σ)
          (oneStepWeight_nonneg spec k st s)
    _ = ∑ u ∈ st.openSet ∩ A, ∑ s, if isAff s u then oneStepWeight spec k st s else 0 := by
          have hCardEq : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              ((cellAffectedSet st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) A).card : ℝ) =
              ∑ u ∈ st.openSet ∩ A, if isAff s u then (1 : ℝ) else 0 := fun s => by
            unfold cellAffectedSet; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp only [Nat.cast_one]; rfl
          simp_rw [hCardEq, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    _ ≤ ∑ _u ∈ st.openSet ∩ A, ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) :=
          Finset.sum_le_sum fun u hu => oneStepWeight_siteAffected_le hn hR0 hR0RB2 C0 uMax eta1 st hInv hDisj
            hNonempty hSlackAll u (Finset.mem_inter.mp hu).1 (fun d => hR1 _) (hSl u hu).1 (hSl u hu).2
    _ = ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * R1_max + H_sl_max + P_thin_max) * ((st.openSet ∩ A).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end NoThreeInLine.Closure
