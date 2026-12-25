import NoThreeInLine.Closure.ConcreteStkDriftTail
import NoThreeInLine.Closure.ConcreteStkDriftPin
import NoThreeInLine.Closure.ConcreteStkDriftLip
import NoThreeInLine.Closure.ConcreteStkDriftThin

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

set_option maxHeartbeats 14500000 in
/-- Helper: for ANY `IsGoodStkIdx r'` unretired at `j`, on a good step (`w ∈ st.openSet ∩ cellPts c_pick`,
    `c_pick ∈ spec.A_cur j`, `w ≠ r'.root`, `¬ conBadBand1Lines`, `¬ stkBadThinSingle r'`), the symmetric difference
    of `stkResValidSet r'` between `st` and `st'` is bounded by `C_rawJ * ((ln n)² * m_micro / RB2) * stkResVScale r' j`! -/
private lemma stkRes_oneStep_symmDiff_good_le
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmLeRB2 : m_micro ≤ RB2) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hMicro2RB2SqEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll1 : 1 ≤ C_stk_all) (hPthinNN : 0 ≤ P_thin_max)
    (hThinRB2 : P_thin_max ≤ (m_micro : ℝ) / (RB2 : ℝ))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInvSt : StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).toProcessState)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r'' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r'' → ¬ stkResRetired r'' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r'' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r'' j)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood' : IsGoodStkIdx r') (hNotRet' : ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    {c_pick : PaperRefinedCell certScheduleBaseActual.R0}
    (hcPick : c_pick ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j)
    {w : Fin n × Fin n}
    (hwIn : w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c_pick)
    (hwNeRoot : w ≠ r'.root)
    {v : PaperBand1LineIdx n certScheduleBaseActual.R0 → Bool} {t : (Fin n × Fin n) → Bool}
    (hSt'Eq : ω ⟨j + 1, Nat.succ_lt_succ hj⟩ = stepFromCoins
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).linePts
      (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) w v t)
    (hGoodB1 : ¬ conBadBand1Lines j hj ω)
    (hGoodThin : ¬ stkBadThinSingle (RB2 := RB2) (by omega) hm C_stk1 C_stk_all P_thin_max r' j hj ω) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gb_stk : ℝ := (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_rawJ : ℝ :=
      (p.Mstk : ℝ) * (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk) +
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)) +
      (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_gb_stk) +
      (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk))
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
        (if IsStkStateValidRes r'.template st' f then (1 : ℝ) else 0) ≠
        (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ≤
      C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by
  intro p hn st st' D K_ref K_op C_w C_gbT C_gb_stk C_pt_stk C_rawJ
  have hCstkAll : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll1
  set spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  change st' = stepFromCoins spec.linePts st w v t at hSt'Eq
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j
  have hwO : w ∈ st.openSet := (Finset.mem_inter.mp hwIn).1
  have hwCell : w ∈ paperRefinedCellPts hn p.R0 M_dir c_pick := (Finset.mem_inter.mp hwIn).2
  have hwNotPl : w ∉ st.placed := Finset.disjoint_left.mp hDisj hwO
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hVS0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r' j
  have hMicro2RB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
    have hR1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
    exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by decide : 2 ≠ 0)) (sq_nonneg _)) hMicro2RB2SqEps
  have hOpLe : (r'.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have ht : r'.len.1 < p.Mstk := r'.len.2; dsimp only [K_op]; omega)
  have hCardS : ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * K_op) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
    rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by have ht : r'.len.1 < p.Mstk := r'.len.2; dsimp only [K_op]; omega))
  -- Decompose changed realizations into 4 observable pieces (`F_cre`, `chgLines.biUnion F_b1`, `F_gb`, `obsThinnedSites.biUnion F_thin`)!
  let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
    (∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet)
  let P_old : Finset (Fin (r'.len.1 + 1)) := Finset.univ.filter fun u => r'.template.midPlaced u = true
  let chgLines := Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => st'.lineState l ≠ st.lineState l
  let F_cre (j_mid : Fin (r'.len.1 + 1)) := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
    (∀ i ∈ r'.template.nonRootPlacedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
    (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet) ∧ f (midSlot j_mid) = w
  let F_b1 (l : PaperBand1LineIdx n p.R0) := F_pl.filter fun f =>
    ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept
  let F_gb := F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed w
  let F_thin (u : Fin n × Fin n) := F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u
  have hSubFpl : F_pl ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0 =>
      stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
    refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · exact hfG
    · intro i hi0 hP; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
    · intro i hi0 hO; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩), rfl⟩
  have hDiffSub : (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter (fun f =>
        (if IsStkStateValidRes r'.template st' f then (1 : ℝ) else 0) ≠
        (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)) ⊆
      P_old.biUnion F_cre ∪ chgLines.biUnion F_b1 ∪ F_gb ∪ (obsThinnedSites st st').biUnion F_thin := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hNe⟩
    have hInj := (Finset.mem_filter.mp hfG).2.1
    by_cases hInPl : f ∈ F_pl
    · have hAllOp := (Finset.mem_filter.mp hInPl).2.2
      have hSomeChg : (∃ i ∈ r'.template.nonRootOpenSlots, f i ∉ st'.openSet) ∨
          ∃ i ∈ r'.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0, st'.lineState (band1LineOfPtDir d (f i)) ≠ st.lineState (band1LineOfPtDir d (f i)) := by
        by_contra hNone; push Not at hNone
        apply hNe; refine if_congr ?_ rfl rfl; constructor
        · intro hV'; refine ⟨fun i hi0 hPl => (Finset.mem_filter.mp hInPl).2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩), fun i hi0 hOp => ?_⟩
          have hiM : i ∈ r'.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hi0⟩
          refine ⟨hAllOp i hiM, funext fun d => ?_⟩
          have hS := congrFun (hV'.2 i hi0 hOp).2 d; unfold siteStateSig at hS ⊢; rwa [hNone.2 i hiM d] at hS
        · intro hV; refine ⟨fun i hi0 hPl => by rw [hSt'Eq]; exact Finset.mem_insert_of_mem (hV.1 i hi0 hPl), fun i hi0 hOp => ?_⟩
          have hiM : i ∈ r'.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hi0⟩
          refine ⟨hNone.1 i hiM, funext fun d => ?_⟩
          have hS := congrFun (hV.2 i hi0 hOp).2 d; unfold siteStateSig at hS ⊢; rwa [hNone.2 i hiM d]
      rcases hSomeChg with ⟨i, hi, hiOut⟩ | ⟨i, hi, d, hdNe⟩
      · by_cases hGB : f i ∈ geometricBlocked st.placed w
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInPl, i, hi, hGB⟩))
        · by_cases hL : ∃ d : PaperBand1DirIdx p.R0, st'.lineState (band1LineOfPtDir d (f i)) ≠ st.lineState (band1LineOfPtDir d (f i))
          · rcases hL with ⟨d, hd⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
                Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
          · push Not at hL
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hAllOp i hi, hiOut⟩, fun w' hw' => ?_, hL⟩, Finset.mem_filter.mpr ⟨hInPl, i, hi, rfl⟩⟩)
            have hw'Eq : w' = w := by rcases Finset.mem_sdiff.mp hw' with ⟨hIn, hNot⟩; rw [hSt'Eq] at hIn; exact (Finset.mem_insert.mp hIn).resolve_right hNot
            rwa [hw'Eq]
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdNe⟩,
            Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
    · have hSt0 : ¬ IsStkStateValidRes r'.template st f := fun hV => hInPl
        (Finset.mem_filter.mpr ⟨hfG, fun i hi => hV.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
          fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩)
      have hVal' : IsStkStateValidRes r'.template st' f := by by_contra hN; rw [if_neg hN, if_neg hSt0] at hNe; exact hNe rfl
      have hAllOp : ∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet := fun i hi => by
        rw [hSt'Eq] at hVal'
        exact stk_stepFromCoins_openSet_subset spec.linePts st w v t (hVal'.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
      have hNotAllPl : ¬ ∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed := fun hPl => hInPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
      push Not at hNotAllPl; rcases hNotAllPl with ⟨i₀, hi₀Pl, hi₀Not⟩
      have hN := hVal'.1 i₀ (Finset.mem_filter.mp hi₀Pl).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
      rw [hSt'Eq] at hN; have hfi₀W : f i₀ = w := (Finset.mem_insert.mp hN).resolve_right hi₀Not
      have hP0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
      have hi₀Odd : i₀.1 % 2 = 1 := by unfold Band3PathTemplateRes.isPlaced at hP0; split_ifs at hP0 with hO; exact hO
      let j_mid : Fin (r'.len.1 + 1) := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
      have hi₀Eq : i₀ = midSlot j_mid := Fin.ext (by dsimp [j_mid, midSlot]; omega)
      have hjMidPl : j_mid ∈ P_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi₀Eq, Band3PathTemplateRes.isPlaced_midSlot] at hP0⟩
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j_mid, hjMidPl, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hAllOp, hi₀Eq ▸ hfi₀W⟩⟩)))
      have hiN := hVal'.1 i (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).1).2
      rw [hSt'Eq] at hiN
      exact (Finset.mem_insert.mp hiN).resolve_left fun hEq => (Finset.mem_erase.mp hi).1 (hInj (hEq.trans (hi₀Eq ▸ hfi₀W).symm))
  -- Piece 1 (`P_old.biUnion F_cre`): via `stkRes_sharp_cre_pin_le` (only `c₀ = c_pick` can be nonempty)!
  have hP1 : ((P_old.biUnion F_cre).card : ℝ) ≤
      (p.Mstk : ℝ) * (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hD1AllSig : ∀ σ : Fin 3 → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
          ((stkResDepth1Prefix r').withTemplate ⟨(stkResDepth1Prefix r').template.midPlaced, (stkResDepth1Prefix r').template.region, σ⟩) st ≤
        C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResDepth1Prefix r') j := fun σ => by
      have hG0 : IsGoodStkIdx ((stkResDepth1Prefix r').withTemplate ⟨(stkResDepth1Prefix r').template.midPlaced, (stkResDepth1Prefix r').template.region, σ⟩) :=
        ⟨fun x hx => by have hx3 : x.val < 3 := x.isLt; omega,
         by simpa [stkResDepth1Prefix, StkResIdx.withTemplate] using hGood'.2⟩
      have hNR0 : ¬ stkResRetired ((stkResDepth1Prefix r').withTemplate ⟨(stkResDepth1Prefix r').template.midPlaced, (stkResDepth1Prefix r').template.region, σ⟩) j st := by
        rintro (h1 | ⟨x, hx, hBad⟩); · exact hNotRet' (Or.inl h1)
        · refine hNotRet' (Or.inr ⟨⟨x.1, by have hx3 : x.val < 3 := x.isLt; omega⟩, ?_, hBad⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hx).2⟩
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact (stkCre_isPlaced r' x).symm.trans hO
      exact hStkAll _ hG0 hNR0
    have hEach : ∀ j_mid ∈ P_old, ((F_cre j_mid).card : ℝ) ≤
        64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := fun j_mid hjM => by
      by_cases hEqC : band3RegionResCell (r'.template.region (midSlot j_mid)) = c_pick
      · have hProp := paperRefinedCell_active_properties hj hcPick
        rw [← hEqC] at hProp
        exact stkRes_sharp_cre_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCstkAll1
          hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r' hGood' hNotRet' hD1AllSig j_mid (Finset.mem_filter.mp hjM).2
          ⟨hProp.2.2.1, hProp.2.2.2⟩ w hwO
      · have hEmp : F_cre j_mid = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfG, _, _, hfw⟩
          have hwInC0 := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j_mid) (by simp [midSlot]))
          rw [hfw] at hwInC0
          exact hEqC ((Finset.mem_filter.mp hwInC0).2.symm.trans (Finset.mem_filter.mp hwCell).2)
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _); positivity
    have hPLe : (P_old.card : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r'.len.2)
    calc ((P_old.biUnion F_cre).card : ℝ) ≤ ∑ _j ∈ P_old, (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) :=
          le_trans (by exact_mod_cast Finset.card_biUnion_le) (Finset.sum_le_sum hEach)
      _ = (P_old.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
          have := mul_le_mul_of_nonneg_right hPLe (show 0 ≤ 64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 by positivity)
          exact this.trans_eq (by ring)
  -- Piece 2 (`chgLines.biUnion F_b1`): via `stkRes_sharp_band1_pin_le` + `¬ conBadBand1Lines`!
  have hP2 : ((chgLines.biUnion F_b1).card : ℝ) ≤
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)) *
        ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
    have hChgLe : (chgLines.card : ℝ) ≤ ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (Real.log (n : ℝ)) ^ 2 := by
      have hG : (chgLines.card : ℝ) ≤ (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 := not_lt.mp hGoodB1
      have h0 : 0 ≤ (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) := by have := p.Cdir_pos; positivity
      nlinarith
    have hEachL : ∀ l : PaperBand1LineIdx n p.R0, ((F_b1 l).card : ℝ) ≤
        (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := fun l => by
      have hSub : F_b1 l ⊆ (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          r'.template.nonRootOpenSlots.biUnion fun i =>
            (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
              f i ∈ latticeLinePts l.dir l.toLatticeIntercept := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfL⟩
        rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
        exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfL⟩⟩⟩
      have hU : ((F_b1 l).card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r'.template.nonRootOpenSlots,
          (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
            f i ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) := by
        exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      calc ((F_b1 l).card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r'.template.nonRootOpenSlots,
              (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0) :=
            le_trans hU (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i hi =>
              stkRes_sharp_band1_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicro2RB2Eps hCstk1
                hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) hNotRet' i hi l)
        _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
              ((r'.template.nonRootOpenSlots.card : ℝ) * (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (D * K_op) * ((K_op : ℝ) * (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0)) := by
            have h0 : 0 ≤ C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0 := by have : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _); positivity
            exact mul_le_mul hCardS (mul_le_mul_of_nonneg_right hOpLe h0) (by positivity) (by positivity)
        _ = _ := by ring
    calc ((chgLines.biUnion F_b1).card : ℝ) ≤ ∑ _l ∈ chgLines, ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0) :=
          le_trans (by exact_mod_cast Finset.card_biUnion_le) (Finset.sum_le_sum fun l _ => hEachL l)
      _ = (chgLines.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have : (0 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
          have := mul_le_mul_of_nonneg_right hChgLe (show 0 ≤ (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 by positivity)
          exact this.trans_eq (by ring)
  -- Piece 3 (`F_gb`): via `stkRes_sharp_geomBlocked_le` (since `w ≠ r'.root` and `w ∉ st.placed`)!
  have hP3 : (F_gb.card : ℝ) ≤ (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_gb_stk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hSub : F_gb ⊆ (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
        r'.template.nonRootOpenSlots.biUnion fun i =>
          (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
            f i ∈ geometricBlocked st.placed w := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfGB⟩
      rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
      exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfGB⟩⟩⟩
    have hU : (F_gb.card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r'.template.nonRootOpenSlots,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
          f i ∈ geometricBlocked st.placed w).card : ℝ) := by
      exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc (F_gb.card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r'.template.nonRootOpenSlots,
            (C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) :=
          le_trans hU (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i hi => by
            let r_σ := r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩
            have hD1G : IsGoodStkIdx (stkResDepth1Prefix r_σ) := ⟨fun x hx => by have hx3 : x.val < 3 := x.isLt; omega,
              by simpa [stkResDepth1Prefix, r_σ, StkResIdx.withTemplate] using hGood'.2⟩
            have hD1NR : ¬ stkResRetired (stkResDepth1Prefix r_σ) j st := by
              rintro (h1 | ⟨x, hx, hBad⟩); · exact hNotRet' (Or.inl h1)
              · refine hNotRet' (Or.inr ⟨⟨x.1, by have hx3 : x.val < 3 := x.isLt; omega⟩, ?_, hBad⟩)
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hx).2⟩
                have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                exact (stkCre_isPlaced r_σ x).symm.trans hO
            exact stkRes_sharp_geomBlocked_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps hj.le
              hCstk1 hCstkAll (pref := pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hInvSt hDisj hHS hStk1 hPreExt hNotHaz
              hQSlLo hMomMicro hMomBdy r_σ hGood' hNotRet' (hStkAll _ hD1G hD1NR) i hi w hwNeRoot hwNotPl)
      _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
            ((r'.template.nonRootOpenSlots.card : ℝ) * (C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * K_op) * ((K_op : ℝ) * (C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
          have h0 : 0 ≤ C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
            dsimp [C_gb_stk, C_gbT, C_w]; have := p.C0_pos; have := p.eta1_pos; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
          exact mul_le_mul hCardS (mul_le_mul_of_nonneg_right hOpLe h0) (by positivity) (by positivity)
      _ = _ := by ring
  -- Piece 4 (`obsThinnedSites.biUnion F_thin`): directly from `¬ stkBadThinSingle r'`!
  have hP4 : (((obsThinnedSites st st').biUnion F_thin).card : ℝ) ≤
      (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk)) *
        ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hU : (((obsThinnedSites st st').biUnion F_thin).card : ℝ) ≤ ∑ u ∈ obsThinnedSites st st', ((F_thin u).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hGT : (∑ u ∈ obsThinnedSites st st', ((F_thin u).card : ℝ)) ≤
        2 * ((r'.template.nonRootOpenSlots.card : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)) +
        (((r'.template.nonRootOpenSlots.card : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (Real.log (n : ℝ)) ^ 2 :=
      not_lt.mp hGoodThin
    have hPR : P_thin_max ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) := by
      calc P_thin_max ≤ (m_micro : ℝ) / (RB2 : ℝ) := hThinRB2
        _ ≤ (Real.log (n : ℝ)) ^ 2 * ((m_micro : ℝ) / (RB2 : ℝ)) := le_mul_of_one_le_left (by positivity) hLogSq1
        _ = _ := by ring
    have hT1 : 2 * ((r'.template.nonRootOpenSlots.card : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)) ≤
        2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
      have h1 := mul_le_mul hOpLe hPR hPthinNN (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0)
      convert h2 using 1 <;> ring
    have hT2 : (((r'.template.nonRootOpenSlots.card : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (Real.log (n : ℝ)) ^ 2 ≤
        ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
      have h0 : 0 ≤ ((2 : ℝ) ^ (D * K_op) * C_pt_stk) * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
        dsimp [C_pt_stk, C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
      have h1 := mul_le_mul_of_nonneg_right (add_le_add hOpLe (le_refl (1 : ℝ))) h0
      convert h1 using 1 <;> ring
    linarith
  -- Combine all 4 pieces via `card_union_le` and lift `1 / RB2`, `(ln n)² / RB2`, `m_micro / RB2` to `(ln n)² * m_micro / RB2`!
  have hCardLe : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
        (if IsStkStateValidRes r'.template st' f then (1 : ℝ) else 0) ≠
        (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ≤
      ((P_old.biUnion F_cre).card : ℝ) + ((chgLines.biUnion F_b1).card : ℝ) + (F_gb.card : ℝ) +
        (((obsThinnedSites st st').biUnion F_thin).card : ℝ) := by
    have h1 := Finset.card_le_card hDiffSub
    have h2 := le_trans h1 (Finset.card_union_le _ _)
    have h3 := le_trans h2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h4 := le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
    exact_mod_cast h4
  have h1Le : 1 / (RB2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg RB2)
  have hSqLe : (Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg RB2)
  have hMicLe : (m_micro : ℝ) / (RB2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg RB2)
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgb0 : 0 ≤ C_gb_stk := by dsimp [C_gb_stk, C_gbT]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hP1' := le_trans hP1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicLe (by positivity)) hVS0.le)
  have hP2' := le_trans hP2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqLe (by have := p.Cdir_pos; positivity)) hVS0.le)
  have hP3' := le_trans hP3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMicLe (by positivity)) hVS0.le)
  dsimp only [C_rawJ]; linarith

set_option maxHeartbeats 14500000 in
/-- **ONE-STEP JUMP CAP ON GOOD EVENTS (`stkResPostZProc_jump_cap_on_good`)**:
    For ALL `k_act ≤ k' ≤ j < N`, on any positive-probability path `ω` with `¬ conBadBand1Lines j`
    and `¬ stkBadThinStep r j`, proves
    `Z(j + 1) ω - Z(j) ω ≤ C_J * ((ln n)² * m_micro / RB2) * stkResVScale r k'`! -/
theorem stkResPostZProc_jump_cap_on_good (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ k' j : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hK1Sm : conK1Post q * (certScheduleBaseActual.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hK2Sm : (certScheduleBaseActual.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmLeRB2 : m_micro ≤ RB2) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hMicro2RB2SqEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (sgn : Bool) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r)
    (hkActLe : stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r ≤ k')
    (hk'j : k' ≤ j) (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll1 : 1 ≤ C_stk_all) (hPthinNN : 0 ≤ P_thin_max)
    (hThinRB2 : P_thin_max ≤ (m_micro : ℝ) / (RB2 : ℝ))
    (hDetRate : (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r'' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r'' → ¬ stkResRetired r'' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r'' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r'' j)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hGoodB1 : ¬ conBadBand1Lines j hj ω)
    (hGoodThin : ¬ stkBadThinStep (RB2 := RB2) (by omega) hm C_stk1 C_stk_all P_thin_max r j hj ω) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gb_stk : ℝ := (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
    let C_rawJ : ℝ :=
      (p.Mstk : ℝ) * (64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk) +
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * ((K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)) +
      (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_gb_stk) +
      (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) + ((K_op : ℝ) + 1) * ((2 : ℝ) ^ (D * K_op) * C_pt_stk))
    let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
    let C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref +
      C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W)
    let C_J : ℝ := (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) * C_rawJ + C_det
    let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn
    liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω ≤
      C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k' := by
  intro p hn D K_ref K_op C_w C_gbT C_gb_stk C_pt_stk C_rawJ C_ex C_cv C_deltaQ C_lip_ref C_lip_W C_det C_J Z
  have hCstkAll : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll1
  let N := Nat.floor (certMass * (n : ℝ))
  set spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  set k_act := stkResKAct (N := N) q r
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j
  have hZId := stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn
  rw [hZId.2.2 j hj ω (le_trans hkActLe hk'j)]
  have hVS0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hAnti := stkResVScale_anti (RB2 := RB2) hn3 hm r hk'j
  have hCJ0 : 0 ≤ C_J := by
    dsimp [C_J, C_rawJ, C_det, C_lip_ref, C_lip_W, C_deltaQ, C_gb_stk, C_pt_stk, C_gbT, C_w, C_ex, C_cv]
    unfold certAlphaDiscStepLip
    have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
    have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _)
    have := p.C0_pos; have := p.eta1_pos; have := p.c0_pos; have := p.Cdir_pos; have := p.huMax_ge1
    have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
  split_ifs with hRun
  swap
  · exact mul_nonneg (mul_nonneg hCJ0 (by positivity)) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k').le
  have hNotRetJ : ¬ stkResRetired r j st :=
    not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω hRun.2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (Nat.le_succ j)
  have hNotRetJ1 : ¬ stkResRetired r (j + 1) st' :=
    not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω hRun.2 ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
  -- Extract step coins `(c_pick, w, v, t)` from `0 < μ.prob ω`!
  have hStepPos : 0 < fullThreeBandTrans spec j st st' := by
    by_contra hLe
    have h0 : fullThreeBandTrans spec j st st' = 0 := le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg j _ _)
    have hP0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
    have hProb0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω = 0 := by
      unfold markovPathSpace pathWeight fullThreeBandKernel; dsimp only; rw [hP0, mul_zero]
    linarith
  have hExStep : ∃ c ∈ spec.A_cur j, ∃ w ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c, ∃ v t, st' = stepFromCoins spec.linePts st w v t := by
    by_contra hNo; push Not at hNo
    have hZero : fullThreeBandTrans spec j st st' = 0 := by
      unfold fullThreeBandTrans; rw [if_neg (by rw [hNotAb]; decide)]
      refine Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ ?_
      have hNEc : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
      dsimp only; rw [if_neg hNEc]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun v _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (if_neg (hNo c hc w hw v t))))
    linarith
  rcases hExStep with ⟨c_pick, hcPick, w, hwIn, v, t, hSt'Eq⟩
  have hwNeRoot : w ≠ r.root := fun hEq => hNotRetJ1 (Or.inl (by rw [hSt'Eq, hEq]; unfold stepFromCoins; exact Finset.mem_insert_self _ _))
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  -- Bound `|stkResRawCount r st' - stkResRawCount r st|`:
  have hRawR : |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st' - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| ≤
      C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hLeSymm : |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st' - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| ≤
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
            (if IsStkStateValidRes r.template st' f then (1 : ℝ) else 0) ≠
            (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) := by
      unfold stkResRawCount; rw [← Finset.sum_sub_distrib]
      calc |∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
              ((if IsStkStateValidRes r.template st' f then (1 : ℝ) else 0) - (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0))|
          ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
              |(if IsStkStateValidRes r.template st' f then (1 : ℝ) else 0) - (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
              if (if IsStkStateValidRes r.template st' f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun f _ => by by_cases h1 : IsStkStateValidRes r.template st' f <;> by_cases h2 : IsStkStateValidRes r.template st f <;> simp [h1, h2]
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_trans hLeSymm (stkRes_oneStep_symmDiff_good_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps hj
      hCstk1 hCstkAll1 hPthinNN hThinRB2 ω hInvSt hDisj hHS hStk1 hStkAll hPreExt hNotHaz hQSlLo hMomMicro hMomBdy
      r hGood hNotRetJ hcPick hwIn hwNeRoot hSt'Eq hGoodB1 (fun h => hGoodThin (Or.inl h)))
  -- Bound `|stkResTV r (j + 1) st' - stkResTV r j st|` (both `r.len.1 = 0` and `1 ≤ r.len.1`)!
  have hLGe1 : (1 : ℝ) ≤ (egloL n) ^ 15 := one_le_pow₀ (egloL_ge_one (by omega))
  have hLogRate : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) hLGe1) hDetRate
  have hTVDiff : |stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) st' - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| ≤
      25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 +
      (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hLip0 : 0 ≤ C_lip_ref := by dsimp [C_lip_ref, C_deltaQ]; unfold certAlphaDiscStepLip; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
    have hRawJ0 : 0 ≤ C_rawJ := by
      dsimp [C_rawJ, C_gb_stk, C_pt_stk, C_gbT, C_w]; have := p.C0_pos; have := p.eta1_pos; have := p.Cdir_pos
      have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
    by_cases hLen : 1 ≤ r.len.1
    · let r_pre := stkResPrefix r hLen
      have hGood_pre : IsGoodStkIdx r_pre := stkResPrefix_isGood hLen hGood
      have hNR_pre : ¬ stkResRetired r_pre j st := by
        rintro (h1 | ⟨i, hi, hBad⟩); · exact hNotRetJ (Or.inl h1)
        · refine hNotRetJ (Or.inr ⟨⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, ?_, hBad⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2⟩
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp [r_pre, stkResPrefix] at hO; split_ifs at hO ⊢ <;> exact hO
      let last_j : Fin (r.len.1 + 1) := ⟨r.len.1, by omega⟩
      let tailFac : ℝ := (if r.template.midPlaced last_j = true then (1 : ℝ) / (n : ℝ) else 1) *
        (if r.template.midPlaced last_j = false then concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
        concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
      have hTF0 : 0 ≤ tailFac := by dsimp [tailFac]; refine mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> [exact (Real.exp_pos _).le; norm_num])) (Real.exp_pos _).le
      have hPrefSc := stkResPrefix_scale_bounds hn3 hR0RB2 hRB2 hm j hj.le r hLen
      let M_tail : ℝ := 25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac
      let M_lip : ℝ := 25 * C_lip_ref * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac * (Real.log (n : ℝ) / (n : ℝ))
      have hTailBd : ∀ y : Fin n × Fin n,
          0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) ∧
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) ≤ M_tail ∧
          |stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) -
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) j| ≤ M_lip := fun y => by
        let U := stkResTail1 r hLen y
        have hVS := stkResTail1_vScale_le (j := j) hn3 hR0RB2 hRB2 hm r hLen hGood y
        have hRef1 := stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk U (j + 1)
        have hEx1 := (stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm U (Nat.succ_le_of_lt hj)).1
        have hAntiU := stkResVScale_anti (RB2 := RB2) hn3 hm U (Nat.le_succ j)
        have hLipU := (stkResVRef_and_barrier_oneStep_lip (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm hm hj U).1
        refine ⟨hRef1.1, le_trans (le_trans hRef1.2 hEx1) (by
          have := mul_le_mul_of_nonneg_left (le_trans hAntiU hVS) (by positivity : 0 ≤ C_ex); dsimp [M_tail]; linarith only [this]),
          le_trans hLipU (by
            have := mul_le_mul_of_nonneg_left hVS (show 0 ≤ C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
            dsimp [M_lip]; linarith only [this])⟩
      unfold stkResTV; rw [dif_pos hLen, dif_pos hLen]
      set A := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st'
      set B := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st
      set φ1 : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun g => stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (g (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1)
      set φ0 : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun g => stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (g (Fin.last (2 * (r_pre.len.1 + 1))))) j
      have hSplit : (∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ0 g) = ((∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)) + ∑ g ∈ B, (φ1 g - φ0 g) := by
        rw [Finset.sum_sub_distrib]; ring
      have hSymmDiff : |(∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)| ≤ M_tail *
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
            (if IsStkStateValidRes r_pre.template st' f then (1 : ℝ) else 0) ≠
            (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) := by
        have hEqSD : (∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g) = (∑ g ∈ A \ B, φ1 g) - (∑ g ∈ B \ A, φ1 g) := by
          have hA : ∑ g ∈ A, φ1 g = (∑ g ∈ A \ B, φ1 g) + ∑ g ∈ A ∩ B, φ1 g := (Finset.sum_inter_add_sum_sdiff A B φ1).symm.trans (add_comm _ _)
          have hB : ∑ g ∈ B, φ1 g = (∑ g ∈ B \ A, φ1 g) + ∑ g ∈ B ∩ A, φ1 g := (Finset.sum_inter_add_sum_sdiff B A φ1).symm.trans (add_comm _ _)
          rw [hA, hB, Finset.inter_comm B A]; ring
        have hDisjSD : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have hSubSD : (A \ B) ∪ (B \ A) ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
            (if IsStkStateValidRes r_pre.template st' f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0) := by
          intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
          · rcases Finset.mem_sdiff.mp h1 with ⟨hA, hNB⟩; rcases Finset.mem_filter.mp hA with ⟨hG, hV'⟩
            have hNV : ¬ IsStkStateValidRes r_pre.template st g := fun hV => hNB (Finset.mem_filter.mpr ⟨hG, hV⟩)
            exact Finset.mem_filter.mpr ⟨hG, by simp [hV', hNV]⟩
          · rcases Finset.mem_sdiff.mp h2 with ⟨hB, hNA⟩; rcases Finset.mem_filter.mp hB with ⟨hG, hV⟩
            have hNV' : ¬ IsStkStateValidRes r_pre.template st' g := fun hV' => hNA (Finset.mem_filter.mpr ⟨hG, hV'⟩)
            exact Finset.mem_filter.mpr ⟨hG, by simp [hV, hNV']⟩
        have hMT0 : 0 ≤ M_tail := by dsimp [M_tail]; positivity
        rw [hEqSD]
        calc |(∑ g ∈ A \ B, φ1 g) - (∑ g ∈ B \ A, φ1 g)|
            ≤ |∑ g ∈ A \ B, φ1 g| + |∑ g ∈ B \ A, φ1 g| := abs_sub _ _
          _ ≤ (∑ g ∈ A \ B, M_tail) + (∑ g ∈ B \ A, M_tail) :=
              add_le_add (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => by rw [abs_of_nonneg (hTailBd _).1]; exact (hTailBd _).2.1))
                (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => by rw [abs_of_nonneg (hTailBd _).1]; exact (hTailBd _).2.1))
          _ = M_tail * (((A \ B) ∪ (B \ A)).card : ℝ) := by
              rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_union_of_disjoint hDisjSD, Nat.cast_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hSubSD)) hMT0
      have hPreSymm := stkRes_oneStep_symmDiff_good_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps hj
        hCstk1 hCstkAll1 hPthinNN hThinRB2 ω hInvSt hDisj hHS hStk1 hStkAll hPreExt hNotHaz hQSlLo hMomMicro hMomBdy
        r_pre hGood_pre hNR_pre hcPick hwIn hwNeRoot hSt'Eq hGoodB1 (fun h => hGoodThin (Or.inr ⟨hLen, h⟩))
      have hTerm1 : |(∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)| ≤
          25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
        have hMT0 : 0 ≤ M_tail := by dsimp [M_tail]; positivity
        calc _ ≤ M_tail * (C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) :=
              le_trans hSymmDiff (mul_le_mul_of_nonneg_left hPreSymm hMT0)
          _ = 25 * C_ex * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ) * tailFac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) := by dsimp [M_tail]; ring
          _ ≤ 25 * C_ex * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * (((24 : ℝ) ^ p.Mstk + 1) * vSc0) :=
              mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hPrefSc.2.2) (by positivity)
          _ = _ := by ring
      have hTerm2 : |∑ g ∈ B, (φ1 g - φ0 g)| ≤
          25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
        have hBCard : (B.card : ℝ) ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
          have := hStkAll r_pre hGood_pre hNR_pre; rwa [stkResRawCount_eq_card_validSet] at this
        have hML0 : 0 ≤ M_lip := by dsimp [M_lip]; positivity
        calc |∑ g ∈ B, (φ1 g - φ0 g)| ≤ ∑ g ∈ B, |φ1 g - φ0 g| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _g ∈ B, M_lip := Finset.sum_le_sum fun g _ => (hTailBd _).2.2
          _ = (B.card : ℝ) * M_lip := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * M_lip := mul_le_mul_of_nonneg_right hBCard hML0
          _ = 25 * C_stk_all * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ) * tailFac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) := by dsimp [M_lip]; ring
          _ ≤ 25 * C_stk_all * C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * (((24 : ℝ) ^ p.Mstk + 1) * vSc0) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hLogRate (by positivity)) (by rw [mul_comm]; exact hPrefSc.2.2)
                (mul_nonneg (by positivity) (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r_pre j).le) (by positivity)
          _ = _ := by ring
      rw [hSplit]
      have hExtra : 0 ≤ C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by positivity
      linarith [abs_add_le ((∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)) (∑ g ∈ B, (φ1 g - φ0 g))]
    · have hLen0 : r.len.1 = 0 := by omega
      rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0, stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0]
      have hLip0R := (stkResVRef_and_barrier_oneStep_lip (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm hm hj r).1
      have h1 : C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 ≤ C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogRate hLip0) hVS0.le
      have hEx1 : 0 ≤ 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by positivity
      have hEx2 : 0 ≤ 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by positivity
      linarith
  -- Bound `|stkResBarrierExact q r (j + 1) - stkResBarrierExact q r j|`!
  have hBarDiff : |stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j| ≤
      C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hB := (stkResVRef_and_barrier_oneStep_lip (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm hm hj r).2
    have hK0 : 0 ≤ C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) := by
      dsimp [C_cv, C_lip_ref, C_lip_W, C_deltaQ]; unfold certAlphaDiscStepLip
      have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
      have := p.c0_pos; have := p.huMax_ge1; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
    calc _ ≤ C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) * vSc0 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDetRate hK0) hVS0.le
  -- Combine `|ΔG| ≤ |ΔRaw| + |ΔTV| + |ΔBarrier|` and apply `stkResVScale_anti`!
  have hDeltaG : stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) st' - stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st ≤
      |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st' - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| +
      |stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) st' - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| +
      |stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j| := by
    unfold stkResPostRawG stkResDev
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith [neg_le_abs (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st' - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st),
                le_abs_self (stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) st' - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st),
                neg_le_abs (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)]
    · linarith [le_abs_self (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st' - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st),
                neg_le_abs (stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) st' - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st),
                neg_le_abs (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)]
  have hAtJ : stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) st' - stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st ≤
      C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by
    have hDist : C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 +
        (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * C_rawJ * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 +
         (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0) +
        C_cv * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 =
        C_J * ((Real.log (n : ℝ)) ^ 2 * (m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by dsimp [C_J, C_det]; ring
    linarith
  exact le_trans hAtJ (mul_le_mul_of_nonneg_left hAnti (mul_nonneg hCJ0 (by positivity)))


end NoThreeInLine.Closure
