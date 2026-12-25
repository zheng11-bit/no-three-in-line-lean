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
import NoThreeInLine.Closure.ConcreteStkDevInitial
import NoThreeInLine.Closure.ConcreteStkDevCenter
import NoThreeInLine.Closure.ConcreteStkDevMeans
import NoThreeInLine.Closure.ConcreteStkDevGrid

namespace NoThreeInLine.Closure

set_option maxHeartbeats 3200000

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

/-- **UNIFIED 3-REGIME STRONG-INDUCTION EXTRACTION (`stkTrackAt_and_init_of_not_devWin_and_post`)**:
    Along ANY positive-probability prefix `pref` at tick `k ≤ N`, if for ALL `j ≤ k`:
    - `¬ ruleStkResDevWinActual j (restrict pref j)`, AND
    - post-activation tracking `hPost` holds at `j` (`k_act < j → |stkResDev| ≤ stkResBarrierExact`), AND
    - `PreExtBoundAt` holds at `pref 0`,
    then simultaneously:
    1. `∀ j (hj : j ≤ k), StkTrackAt q ... j (pref ⟨j, _⟩)` (ALL 3 regimes, ALL depths `1 ≤ m ≤ M_stk`!), AND
    2. For EVERY `IsGoodStkIdx r` with `k_act := stkResKAct q r ≤ k` and EVERY `sgn : Bool`:
       `stkResPostZProc q ... r sgn ⟨k_act, _⟩ (restrict pref k_act) ≤ -stkResWCrit q ... r k_act`
       (the EXACT Freedman initial condition `hInit`!). -/
theorem stkTrackAt_and_init_of_not_devWin_and_post
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D) :

    ∃ N_tr : ℕ, 100 ≤ N_tr ∧ ∀ n ≥ N_tr, ∀ (hn : 0 < n),
      let N := Nat.floor (certMass * (n : ℝ))
      let m_micro := egloMicroGridM certScheduleBaseActual n
      let hm : 0 < m_micro := egloMicroGridM_pos certScheduleBaseActual n
      let RB2 := Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1)
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
      ∀ (D₀ : ℕ) (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)),
        0 < prefixFiberProb μ k pref →
        PreExtBoundAt hn M_dir RB2 0 (pref 0) →
        (∀ c : PaperRefinedCell certScheduleBaseActual.R0, paperRefinedCellIsLive certScheduleBaseActual.R0 c →
          0 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
          (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 0 c) →
        (∀ j : Fin (N + 1), (hj : j ≤ k) →
          ¬ ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q j
            (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
        (∀ j : Fin (N + 1), (hj : j ≤ k) →
          ∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk, IsGoodStkIdx r →
            stkResKAct (N := N) q r < j.1 → ¬ stkResRetired r j.1 (pref ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩) →
            |stkResDev hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j.1 (pref ⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)⟩)| ≤
              stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j.1) →
        (∀ (j : ℕ) (hj : j ≤ k.1),
          StkTrackAt q hn M_dir RB2 m_micro D₀ hm j (pref ⟨j, Nat.lt_succ_of_le hj⟩)) ∧
        (∀ r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk, IsGoodStkIdx r →
          ∀ (hActLe : stkResKAct (N := N) q r ≤ k.1) (sgn : Bool),
            stkResPostZProc q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r sgn
              ⟨stkResKAct (N := N) q r, Nat.lt_succ_of_le (le_trans hActLe (Nat.le_of_lt_succ k.2))⟩
              (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) hActLe)⟩) ≤
              -stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r (stkResKAct (N := N) q r)) := by
  let p := certScheduleBaseActual
  obtain ⟨_, _, N_cal4, _, _, _, _, hCal4⟩ := exists_N_phase4_calibrations hM hDiv80k hMSize q
  obtain ⟨N_ctr, _, hCtr⟩ := stkRes_rawCenter_sub_tvCenter_le hM hDiv80k hMSize q hQD
  obtain ⟨N_pre, _, hPre⟩ := stkResDev_le_k0_or_ineligible_bound hM hDiv80k hMSize q hQD
  refine ⟨max (max 100 N_cal4) (max N_ctr N_pre), by omega,
    fun n hnGe hn => ?_⟩
  intro N m_micro hm RB2 spec μ D₀ k pref hPos hPre0 hQSl0 hNotWin hPost
  have hn3 : 3 ≤ n := by omega
  have hnCal : N_cal4 ≤ n := by omega
  have hnCtr : N_ctr ≤ n := by omega
  have hnPre : N_pre ≤ n := by omega
  have hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ) :=
    (hCal4 n hnCal hn).2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Extract a positive-probability trajectory `ω` extending `pref`:
  have hExW : ∃ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0), pathPrefix ω k = pref ∧ 0 < μ.prob ω := by
    unfold prefixFiberProb at hPos; by_contra hNone; push Not at hNone
    have hZ : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω k = pref), μ.prob ω = 0 :=
      Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
    exact (ne_of_gt hPos) hZ
  rcases hExW with ⟨ω, hPrefEq, hWPos⟩
  have hωEq : ∀ (j : ℕ) (hj : j ≤ k.1), ω ⟨j, Nat.lt_succ_of_le (le_trans hj (Nat.le_of_lt_succ k.2))⟩ = pref ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj => by
    exact congrFun hPrefEq ⟨j, Nat.lt_succ_of_le hj⟩
  have hPre0ω : PreExtBoundAt hn M_dir RB2 0 (ω 0) := by
    exact (hωEq 0 (Nat.zero_le k.val)).symm ▸ hPre0
  -- Strong induction on `j ≤ k.1` proving BOTH:
  -- (1) `StkTrackAt ... j (pref j)`, AND
  -- (2) for `j ≤ k_act`, the tighter `|stkResDev r j (pref j)| ≤ stkResBarrierExact - stkResWCrit`!
  have hStrong : ∀ j : ℕ, (hj : j ≤ k.1) →
      (∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
        ¬ stkResRetired r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) →
        j ≤ stkResKAct (N := N) q r →
        |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩)| ≤
          stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j -
            stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j) ∧
      StkTrackAt q hn M_dir RB2 m_micro D₀ hm j (pref ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hjN : j ≤ N := le_trans hj (Nat.le_of_lt_succ k.2)
      let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hjN⟩
      have hLeK : jFin ≤ k := Fin.le_iff_val_le_val.mpr hj
      have hTight : ∀ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk, IsGoodStkIdx r →
          ¬ stkResRetired r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) →
          j ≤ stkResKAct (N := N) q r →
          |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩)| ≤
            stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j -
              stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j := fun r hGood hNotRet hjLeAct => by
        have hWC := stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hjN r
        have hBarSub : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j - stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j =
            stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j +
              stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j := by unfold stkResBarrierExact; ring
        have hFVV0 : 0 ≤ stkResFV q n r.pathLen j * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j :=
          mul_nonneg (mul_nonneg (stkCV_pos q (n := n) (by omega) r.pathLen).le (egloEClock_pos p n j).le)
            (by
              unfold stkResVScaleExact stkResVScaleFull stkBeta0Prod
              exact mul_nonneg (mul_nonneg (mul_nonneg (stkResVScale_nonneg _ _ _ _ _ _ _ _)
                (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg j _))
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _))
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        by_cases hInWin : StkResDevEligible r ∧ stkResK0 r < j
        · -- Active window `stkResK0 r < j ≤ stkResKAct q r`: combine `¬ ruleStkResRawWinActual`, `¬ ruleStkResTVWinActual`, and `stkRes_rawCenter_sub_tvCenter_le`!
          have hk0Lt : stkResK0 r < j := hInWin.2
          have hk0LeK : stkResK0 r ≤ k.1 := le_trans hk0Lt.le hj
          have hTrack0 : StkTrackAt q hn M_dir RB2 m_micro D₀ hm (stkResK0 r) (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩) :=
            (ih (stkResK0 r) hk0Lt hk0LeK).2
          have hNotRet0 : ¬ stkResRetired r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩) := fun hR => by
            apply hNotRet; rcases hR with hRoot | hOp
            · left; rw [← hωEq j hj]; rw [← hωEq (stkResK0 r) hk0LeK] at hRoot
              exact fullThreeBandKernel_placed_mono_fin_of_prob_pos spec ω hWPos (Fin.le_iff_val_le_val.mpr hk0Lt.le) hRoot
            · right; exact hOp
          have hCtrBd := hCtr n hnCtr hn D₀ r hInWin.1 j hk0Lt hjLeAct (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩) hNotRet0 hTrack0
          let rk : StkResDevWinIdx n M_dir m_micro D₀ q := ⟨(r, jFin), hInWin.1, hk0Lt, hjLeAct⟩
          have hNW := hNotWin jFin hLeK
          have hRawBd : |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
              stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)| ≤
              (1 / 4 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r j := by
            by_contra hGt; push Not at hGt
            exact hNW (Or.inl ⟨rk, rfl, hNotRet, hGt⟩)
          have hTVBd : |stkResTV hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
              stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)| ≤
              (1 / 4 : ℝ) * stkResGVVScaleFull q hn M_dir RB2 hm D₀ p.Mstk r j := by
            by_cases hLen : 1 ≤ r.len.1
            · by_contra hGt; push Not at hGt
              exact hNW (Or.inr ⟨⟨rk, hLen⟩, rfl, hNotRet, hGt⟩)
            · have hLen0 : r.len.1 = 0 := by omega
              rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0]
              unfold stkResTVWinCenter; dsimp only
              simp only [dif_neg hLen, ite_self, sub_self, abs_zero]
              exact (abs_nonneg _).trans hRawBd
          have hSplit : stkResDev hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) =
              (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
                stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)) +
              (stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩) -
                stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)) -
              (stkResTV hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
                stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)) := by
            unfold stkResDev; ring
          rw [hSplit, hBarSub]
          have hTri : ∀ a b c : ℝ, |(a + b) - c| ≤ |a| + |b| + |c| := fun a b c =>
            le_trans (abs_sub (a + b) c) (add_le_add (abs_add_le a b) (le_refl |c|))
          linarith only [hTri
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
              stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩))
            (stkResRawWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩) -
              stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩))
            (stkResTV hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨j, Nat.lt_succ_of_le hj⟩) -
              stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r j (pref ⟨stkResK0 r, Nat.lt_succ_of_le hk0LeK⟩)),
            hRawBd, hCtrBd, hTVBd, hWC.1, hWC.2.1]
        · -- Pre-window (`j ≤ stkResK0 r`) OR ineligible (`¬ StkResDevEligible r`):
          have hOr : ¬ StkResDevEligible r ∨ jFin.1 ≤ stkResK0 r := by
            by_cases hE : StkResDevEligible r; exact Or.inr (not_lt.mp fun hLt => hInWin ⟨hE, hLt⟩); exact Or.inl hE
          have hNRet : ¬ stkResRetired r jFin.1 (ω jFin) := by
            change ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hjN⟩)
            rw [hωEq j hj]; exact hNotRet
          have hPreBd := hPre n hnPre hn D₀ ω hWPos hPre0ω hQSl0 r hGood jFin hNRet hOr (Or.inl hjLeAct)
          dsimp only [jFin] at hPreBd
          rw [hωEq j hj] at hPreBd; rw [hBarSub]; linarith only [hPreBd, hFVV0, hWC.1]
      refine ⟨hTight, fun r hGood hNotRet => ?_⟩
      by_cases hjLeAct : j ≤ stkResKAct (N := N) q r
      · have hWC := stkResWCrit_compare_full (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hm hjN r
        linarith only [hTight r hGood hNotRet hjLeAct, hWC.1]
      · exact hPost jFin hLeK r hGood (not_le.mp hjLeAct) hNotRet
  refine ⟨fun j hj => (hStrong j hj).2, fun r hGood hActLe sgn => ?_⟩
  set k_act := stkResKAct (N := N) q r
  have hkActN : k_act ≤ N := le_trans hActLe (Nat.le_of_lt_succ k.2)
  unfold stkResPostZProc; dsimp only
  rw [dif_pos le_rfl]
  split_ifs with hRet
  · exact le_rfl
  · -- `retiredFrozenPrefProc k_act ... k_act = 0`!
    have hZeroFro : retiredFrozenPrefProc k_act (stkResFullRetireRule (N := N) r)
        (fun j pj => stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j.1 (pj (Fin.last j.1)))
        ⟨k_act, Nat.lt_succ_of_le hkActN⟩
        (fun i => pref ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) hActLe)⟩) = 0 := by
      unfold retiredFrozenPrefProc
      exact Finset.sum_eq_zero fun i _ => if_neg (fun h => not_le_of_gt i.2 h.1)
    rw [hZeroFro, add_zero]; unfold stkResPostRawG
    have hT := (hStrong k_act hActLe).1 r hGood hRet le_rfl
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      linarith only [(abs_le.mp hT).1, (abs_le.mp hT).2]

end NoThreeInLine.Closure
