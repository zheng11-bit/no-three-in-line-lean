import NoThreeInLine.Closure.ConcreteStkDriftTail
import NoThreeInLine.Closure.ConcreteStkDriftPin
import NoThreeInLine.Closure.ConcreteStkDriftLip

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen


set_option maxHeartbeats 2800000

set_option maxHeartbeats 19200000 in
/-- Helper: conditional second-moment bound for the one-step symmetric difference of `stkResValidSet r'` on `s.1 ≠ r'.root`! -/
private lemma stkRes_oneStep_symmDiff_sq_exp_le (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmLeRB2 : m_micro ≤ RB2) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hMicro2RB2SqEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all R1_max H_sl_max P_thin_max c_Q ε_area C_rate : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll1 : 1 ≤ C_stk_all) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCrate1 : 1 ≤ C_rate)
    (hRatesLe : R1_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ H_sl_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ P_thin_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)))
    (hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ))
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hErrPickLe : 2 * ε_area + (6 / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 / 10)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInvSt : StateInvariant j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).toProcessState)
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧ pThinOfState spec j st u ≤ P_thin_max)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l)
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
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood' : IsGoodStkIdx r') (hNotRet' : ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all
    let C_cre_pin : ℝ := 64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk
    let C_b1 : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)
    let C_gb : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_pt : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_rawQ : ℝ := 5 * (
      ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) +
      (C_pt * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2))
    (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
      (if s.1 ≠ r'.root then
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
            (if IsStkStateValidRes r'.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
            (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2
       else 0)) ≤
      C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j) ^ 2 := by
  intro p hn spec st D K_ref K_op c_beta C_w C_gbT C_Fpl C_cre_pin C_b1 C_gb C_pt C_rawQ
  have hCstkAll : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll1
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j
  let N := Nat.floor (certMass * (n : ℝ))
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hVS0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r' j
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgbT0 : 0 ≤ C_gbT := by dsimp [C_gbT]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hMicro2RB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
    have hR1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
    exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by decide : 2 ≠ 0)) (sq_nonneg _)) hMicro2RB2SqEps
  have hOpLe : (r'.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have ht : r'.len.1 < p.Mstk := r'.len.2; dsimp only [K_op]; omega)
  have hCardS : ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * K_op) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
    rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by have ht : r'.len.1 < p.Mstk := r'.len.2; dsimp only [K_op]; omega))
  -- Setup the 5 stochastic components:
  let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
    (∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet)
  let P_old : Finset (Fin (r'.len.1 + 1)) := Finset.univ.filter fun u => r'.template.midPlaced u = true
  let F_cre (j_mid : Fin (r'.len.1 + 1)) (w : Fin n × Fin n) := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
    (∀ i ∈ r'.template.nonRootPlacedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
    (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet) ∧ f (midSlot j_mid) = w
  let F_b1 (l : PaperBand1LineIdx n p.R0) := F_pl.filter fun f =>
    ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept
  let F_gb (w : Fin n × Fin n) := F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed w
  let N_l : PaperBand1LineIdx n p.R0 → ℝ := fun l => ((F_b1 l).card : ℝ)
  let N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u).card : ℝ)
  let X_cre : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ j_mid ∈ P_old, ((F_cre j_mid s.1).card : ℝ)
  let X_b1r : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ l : PaperBand1LineIdx n p.R0, if s.1 ∈ spec.linePts l then N_l l else 0
  let X_b1v : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then N_l l else 0
  let X_gb : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => if s.1 ≠ r'.root then ((F_gb s.1).card : ℝ) else 0
  let X_th : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0
  have hSubFpl : F_pl ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0 =>
      stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
    refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · exact hfG
    · intro i hi0 hP; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
    · intro i hi0 hO; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩), rfl⟩
  have hFplCard : (F_pl.card : ℝ) ≤ C_Fpl * vSc0 := by
    have hSum : (F_pl.card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st := by
      simp_rw [stkResRawCount_eq_card_validSet]; exact_mod_cast le_trans (Finset.card_le_card hSubFpl) Finset.card_biUnion_le
    calc (F_pl.card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, C_stk_all * vSc0 :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hStkAll (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) hGood' hNotRet')
      _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_stk_all * vSc0) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by dsimp only [C_Fpl]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll hVS0.le)
  -- Pointwise decomposition on `s.1 ∈ st.openSet` and `s.1 ≠ r'.root`:
  have hPtBound : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet → s.1 ≠ r'.root →
      (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
          (if IsStkStateValidRes r'.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
          (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ≤
      X_cre s + X_b1r s + X_b1v s + X_gb s + X_th s := fun s hwO hwNeR => by
    set next := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
    have hSub : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
          (if IsStkStateValidRes r'.template next f then (1 : ℝ) else 0) ≠
          (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)) ⊆
        P_old.biUnion (fun j_mid => F_cre j_mid s.1) ∪
        ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).biUnion F_b1) ∪
        ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true).biUnion F_b1) ∪
        F_gb s.1 ∪
        ((Finset.univ.filter fun u : Fin n × Fin n => s.2.2 u = true).biUnion fun u =>
          F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u) := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hNe⟩
      have hInj := (Finset.mem_filter.mp hfG).2.1
      by_cases hInPl : f ∈ F_pl
      · have hAllOp := (Finset.mem_filter.mp hInPl).2.2
        have hSome : (∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed s.1) ∨
            (∃ i ∈ r'.template.nonRootOpenSlots, s.2.2 (f i) = true) ∨
            (∃ i ∈ r'.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0,
              s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) := by
          by_contra hNo; push Not at hNo; rcases hNo with ⟨hNoGB, hNoTh, hNoB1⟩
          apply hNe; refine if_congr ?_ rfl rfl; constructor
          · intro hV'; refine ⟨fun i hi0 hPl => (Finset.mem_filter.mp hInPl).2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩), fun i hi0 hOp => ?_⟩
            have hiM : i ∈ r'.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hi0⟩
            refine ⟨hAllOp i hiM, funext fun d => ?_⟩
            have hS := congrFun (hV'.2 i hi0 hOp).2 d
            have hNoL : ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) := fun h => h.elim (hNoB1 i hiM d).1 (hNoB1 i hiM d).2
            cases hSt0 : siteStateSig st (f i) d
            · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i hiM) s.1 s.2.1 s.2.2 d hSt0, decide_eq_false hNoL] at hS; exact hS
            · rw [stepFromCoins_site_sig_stay_true spec.linePts st (f i) s.1 s.2.1 s.2.2 d hSt0 hNoL] at hS; exact hS
          · intro hV; refine ⟨fun i hi0 hPl => Finset.mem_insert_of_mem (hV.1 i hi0 hPl), fun i hi0 hOp => ?_⟩
            have hiM : i ∈ r'.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hi0⟩
            have hNoL : ∀ d : PaperBand1DirIdx p.R0, ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) :=
              fun d h => h.elim (hNoB1 i hiM d).1 (hNoB1 i hiM d).2
            have hOpN : f i ∈ next.openSet := (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1 (hAllOp i hiM) hwO s.2.1 s.2.2).mpr
              ⟨fun hB23 => hNoGB i hiM (by
                have hSub := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st (f i) hB23)).2
                rcases (Finset.mem_filter.mp hSub).2 with hEq | ⟨p₀, hpPl, hCol⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩),
               Bool.eq_false_iff.mpr (hNoTh i hiM), fun d _ => hNoL d⟩
            refine ⟨hOpN, funext fun d => ?_⟩
            have hS := congrFun (hV.2 i hi0 hOp).2 d
            cases hSt0 : siteStateSig st (f i) d
            · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i hiM) s.1 s.2.1 s.2.2 d hSt0, decide_eq_false (hNoL d), ← hSt0]; exact hS
            · rw [stepFromCoins_site_sig_stay_true spec.linePts st (f i) s.1 s.2.1 s.2.2 d hSt0 (hNoL d), ← hSt0]; exact hS
        rcases hSome with ⟨i, hi, hGB⟩ | ⟨i, hi, hTh⟩ | ⟨i, hi, d, hR | hV⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInPl, i, hi, hGB⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTh⟩, Finset.mem_filter.mpr ⟨hInPl, i, hi, rfl⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩,
              Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,
              Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
      · have hSt0 : ¬ IsStkStateValidRes r'.template st f := fun hV => hInPl
          (Finset.mem_filter.mpr ⟨hfG, fun i hi => hV.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
            fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩)
        have hVal' : IsStkStateValidRes r'.template next f := by by_contra hN; rw [if_neg hN, if_neg hSt0] at hNe; exact hNe rfl
        have hAllOp : ∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet := fun i hi =>
          stk_stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2 (hVal'.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
        have hNotAllPl : ¬ ∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed := fun hPl => hInPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
        push Not at hNotAllPl; rcases hNotAllPl with ⟨i₀, hi₀Pl, hi₀Not⟩
        have hN := hVal'.1 i₀ (Finset.mem_filter.mp hi₀Pl).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
        have hfi₀W : f i₀ = s.1 := (Finset.mem_insert.mp hN).resolve_right hi₀Not
        have hP0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
        have hi₀Odd : i₀.1 % 2 = 1 := by unfold Band3PathTemplateRes.isPlaced at hP0; split_ifs at hP0 with hO; exact hO
        let j_mid : Fin (r'.len.1 + 1) := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
        have hi₀Eq : i₀ = midSlot j_mid := Fin.ext (by dsimp [j_mid, midSlot]; omega)
        have hjMidPl : j_mid ∈ P_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi₀Eq, Band3PathTemplateRes.isPlaced_midSlot] at hP0⟩
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨j_mid, hjMidPl, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hAllOp, hi₀Eq ▸ hfi₀W⟩⟩))))
        have hiN := hVal'.1 i (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).1).2
        exact (Finset.mem_insert.mp hiN).resolve_left fun hEq => (Finset.mem_erase.mp hi).1 (hInj (hEq.trans (hi₀Eq ▸ hfi₀W).symm))
    have h1 := Finset.card_le_card hSub
    have h2 : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
          (if IsStkStateValidRes r'.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ≤
        ((P_old.biUnion fun j_mid => F_cre j_mid s.1).card : ℝ) +
        (((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).biUnion F_b1).card : ℝ) +
        (((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true).biUnion F_b1).card : ℝ) +
        ((F_gb s.1).card : ℝ) +
        (((Finset.univ.filter fun u : Fin n × Fin n => s.2.2 u = true).biUnion fun u => F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u).card : ℝ) := by
      have hU := le_trans h1 (Finset.card_union_le _ _)
      have hU2 := le_trans hU (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hU3 := le_trans hU2 (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
      have hU4 := le_trans hU3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _)
      exact_mod_cast hU4
    have hC1 : ((P_old.biUnion fun j_mid => F_cre j_mid s.1).card : ℝ) ≤ X_cre s := by dsimp only [X_cre]; exact_mod_cast Finset.card_biUnion_le
    have hC2 : (((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).biUnion F_b1).card : ℝ) ≤ X_b1r s := by
      dsimp only [X_b1r, N_l]; rw [← Finset.sum_filter]; exact_mod_cast Finset.card_biUnion_le
    have hC3 : (((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true).biUnion F_b1).card : ℝ) ≤ X_b1v s := by
      dsimp only [X_b1v, N_l]; rw [← Finset.sum_filter]; exact_mod_cast Finset.card_biUnion_le
    have hC4 : ((F_gb s.1).card : ℝ) = X_gb s := by dsimp [X_gb]; rw [if_pos hwNeR]
    have hC5 : (((Finset.univ.filter fun u : Fin n × Fin n => s.2.2 u = true).biUnion fun u => F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u).card : ℝ) ≤ X_th s := by
      dsimp only [X_th, N_u]; rw [← Finset.sum_filter]; exact_mod_cast Finset.card_biUnion_le
    linarith
  -- Per-line and per-site weight caps:
  have hNlLe : ∀ l : PaperBand1LineIdx n p.R0, 0 ≤ N_l l ∧ N_l l ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 := fun l => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hSub : F_b1 l ⊆ (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
        r'.template.nonRootOpenSlots.biUnion fun i =>
          (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
            f i ∈ latticeLinePts l.dir l.toLatticeIntercept := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfL⟩
      rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
      exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfL⟩⟩⟩
    have hU : N_l l ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r'.template.nonRootOpenSlots,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
          f i ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) := by
      dsimp only [N_l]; exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc N_l l ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r'.template.nonRootOpenSlots, (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0) :=
          le_trans hU (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i hi =>
            stkRes_sharp_band1_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicro2RB2Eps hCstk1
              hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) hNotRet' i hi l)
      _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * ((r'.template.nonRootOpenSlots.card : ℝ) * (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * K_op) * ((K_op : ℝ) * (C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * vSc0)) :=
          mul_le_mul hCardS (mul_le_mul_of_nonneg_right hOpLe (by positivity)) (by positivity) (by positivity)
      _ = C_b1 * (1 / (RB2 : ℝ)) * vSc0 := by dsimp [C_b1]; ring
  have hNuLe : ∀ u : Fin n × Fin n, 0 ≤ N_u u ∧ N_u u ≤ C_pt * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := fun u => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hSub : (F_pl.filter fun f => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u) ⊆
        (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          r'.template.nonRootOpenSlots.biUnion fun i =>
            (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f => f i = u := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfu⟩
      rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
      exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfu⟩⟩⟩
    have hU : N_u u ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r'.template.nonRootOpenSlots,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f => f i = u).card : ℝ) := by
      dsimp only [N_u]; exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc N_u u ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r'.template.nonRootOpenSlots,
            (64 * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) :=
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
            exact stkRes_sharp_point_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hCstk1 hCstkAll
              hInvSt hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r_σ hGood' hNotRet' (hStkAll _ hD1G hD1NR) i (Finset.mem_filter.mp hi).2 u)
      _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
            ((r'.template.nonRootOpenSlots.card : ℝ) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * K_op) * ((K_op : ℝ) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) :=
          mul_le_mul hCardS (mul_le_mul_of_nonneg_right hOpLe (by positivity)) (by positivity) (by positivity)
      _ = C_pt * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by dsimp [C_pt]; ring
  -- Helper: zero weight outside `st.openSet`:
  have hWZOfNotOpen : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∉ st.openSet → oneStepWeight spec j st s = 0 := fun s hwO => by
    unfold oneStepWeight oneStepPickProb
    have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
    rw [hP0, zero_mul, zero_mul]
  -- Helper: rate lifting `1 / (n * RB2)` and `ln n / (n * RB2)` to `ln n * m_micro / (n * RB2)`:
  have hRate1 : Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hmGe1) (by positivity)
  have hRate0 : (1 / (RB2 : ℝ)) * (1 / (n : ℝ)) ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
    rw [show (1 / (RB2 : ℝ)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) * (RB2 : ℝ)) by ring]
    exact le_trans (div_le_div_of_nonneg_right hLogGe1 (by positivity)) hRate1
  -- (1) `E[X_cre^2]`:
  have hQ1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_cre s) ^ 2) ≤
      ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) *
        (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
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
    have hPoldLe : (P_old.card : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r'.len.2)
    have hMaxOnSupp : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), 0 < oneStepWeight spec j st s →
        0 ≤ X_cre s ∧ X_cre s ≤ (p.Mstk : ℝ) * C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := fun s hWPos => by
      have hExC : ∃ c ∈ spec.A_cur j, s.1 ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c := by
        by_contra hNo; push Not at hNo
        have hP0 : oneStepPickProb spec j st s.1 = 0 := Finset.sum_eq_zero fun c hc => if_neg (hNo c hc)
        unfold oneStepWeight at hWPos; rw [hP0, zero_mul, zero_mul] at hWPos; exact lt_irrefl 0 hWPos
      rcases hExC with ⟨c_pick, hcPick, hwIn⟩
      have hwO := (Finset.mem_inter.mp hwIn).1; have hwCell := (Finset.mem_inter.mp hwIn).2
      refine ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
      calc X_cre s ≤ ∑ _j ∈ P_old, (C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) := Finset.sum_le_sum fun j_mid hjM => by
            by_cases hEqC : band3RegionResCell (r'.template.region (midSlot j_mid)) = c_pick
            · have hProp := paperRefinedCell_active_properties hj hcPick; rw [← hEqC] at hProp
              exact stkRes_sharp_cre_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCstkAll1
                hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r' hGood' hNotRet' hD1AllSig j_mid (Finset.mem_filter.mp hjM).2
                ⟨hProp.2.2.1, hProp.2.2.2⟩ s.1 hwO
            · have hEmp : F_cre j_mid s.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
                rcases Finset.mem_filter.mp hf with ⟨hfG, _, _, hfw⟩
                have hwInC0 := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hfG).2.2.2.1 (midSlot j_mid) (by simp [midSlot]))
                rw [hfw] at hwInC0; exact hEqC ((Finset.mem_filter.mp hwInC0).2.symm.trans (Finset.mem_filter.mp hwCell).2)
              rw [hEmp, Finset.card_empty, Nat.cast_zero]; dsimp [C_cre_pin]; positivity
        _ = (P_old.card : ℝ) * (C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hPoldLe (show 0 ≤ C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 by dsimp [C_cre_pin]; positivity)
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_cre s) ≤
        ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0 := by
      have hSwap : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_cre s) =
          ∑ j_mid ∈ P_old, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ) := by
        dsimp only [X_cre]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hSwap]
      have hEachJ : ∀ j_mid ∈ P_old,
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) ≤
          (2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0 := fun j_mid hjM => by
        set i₀ := midSlot j_mid; set c₀ := band3RegionResCell (r'.template.region i₀)
        have hPlJ : r'.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
        by_cases hAct : c₀ ∈ spec.A_cur j
        · have hPropC0 := paperRefinedCell_active_properties hj hAct
          have hC0NE : (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0 := fun h0 => hNonempty c₀ hAct (by rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty])
          have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
          have hBetaTotGe : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₀.band1Band d) := by
            dsimp only [c_beta]
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
            have hΛ0 : 0 ≤ band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
            have hCap : band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) ≤ 2 - 0.45 * certEpsDir := by
              have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c₀.band1Band d)
              have hMono : band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c₀.band1Band d) := by
                unfold band1CumLoadStep band1CumLoadStepGen
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le) fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
              have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
              rw [h45] at hEnd; exact le_trans hMono hEnd
            exact betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0 hCap
          have hPM := (pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
            ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) hBetaTotGe hC0NE).1 hAct
          set pickC0 := spec.pCell j c₀ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀).card : ℝ)
          have hPickNN : 0 ≤ pickC0 := div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
          have hPickScale : pickC0 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) ≤ (2 * p.uMax / c_beta) * (1 / (n : ℝ)) := by
            have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀ ≤ p.uMax :=
              unifiedStageCellVel_le_uMax _ _
            have h1 := hPM.2; rw [if_pos hAct] at h1
            have hErr : 2 * ε_area + 6 / c_beta * c_Q * egloEClock p n j ^ ((6 : ℝ) / 5) ≤ 1 / 10 := hErrPickLe
            have h2 := mul_le_mul (by linarith only [hErr] : 1 + (2 * ε_area + 6 / c_beta * c_Q * egloEClock p n j ^ ((6 : ℝ) / 5)) ≤ 2)
              (div_le_div_of_nonneg_right huLe (mul_nonneg hnPos.le hcBetaPos.le)) (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (mul_nonneg hnPos.le hcBetaPos.le)) (by norm_num)
            have hEq : 2 * (p.uMax / ((n : ℝ) * c_beta)) = (2 * p.uMax / c_beta) * (1 / (n : ℝ)) := by ring
            exact le_trans h1 (h2.trans_eq hEq)
          let F_new := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
            (∀ i ∈ r'.template.nonRootPlacedSlots.erase i₀, f i ∈ st.placed) ∧ (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet) ∧ f i₀ ∈ st.openSet
          have hSumEq : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) = pickC0 * (F_new.card : ℝ) := by
            have hF1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ) =
                ∑ f ∈ F_new, if s.1 = f i₀ then oneStepWeight spec j st s else 0 := fun s => by
              by_cases hwO : s.1 ∈ st.openSet
              · have hCard : ((F_cre j_mid s.1).card : ℝ) = ∑ f ∈ F_new, if s.1 = f i₀ then (1 : ℝ) else 0 := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; apply congrArg (fun t : Finset _ => (t.card : ℝ))
                  ext f; simp only [F_cre, F_new, Finset.mem_filter]; constructor
                  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3, h4.symm ▸ hwO⟩, h4.symm⟩
                  · rintro ⟨⟨h1, h2, h3, _⟩, h4⟩; exact ⟨h1, h2, h3, h4.symm⟩
                rw [hCard, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
              · simp [hWZOfNotOpen s hwO]
            simp_rw [hF1]; rw [Finset.sum_comm]
            have hEachF : ∀ f ∈ F_new, (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = f i₀ then oneStepWeight spec j st s else 0) = pickC0 := fun f hf => by
              have hS : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = f i₀ then oneStepWeight spec j st s else 0) =
                  ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ ({f i₀} : Finset _) then oneStepWeight spec j st s else 0 := Finset.sum_congr rfl fun _ _ => by simp
              rw [hS, oneStepWeight_realHit, ← oneStepPickProb_sum_subset]
              have hIn : f i₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ := Finset.mem_inter.mpr
                ⟨(Finset.mem_filter.mp hf).2.2.2, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 i₀ (by simp [i₀, midSlot]))⟩
              simp only [Finset.mem_singleton, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              exact (oneStepPickProb_eq_on_cell (RB2 := RB2) hn p.C0 p.uMax p.eta1 j st c₀ (f i₀) hIn).trans (if_pos hAct)
            rw [Finset.sum_congr rfl hEachF, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hFnewCard : (F_new.card : ℝ) ≤ C_Fpl * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0 := by
            let r0 := stkResUnplace r' j_mid (fun _ => false)
            have hP0 := stkResUnplace_props (RB2 := RB2) q hn hm r' j_mid hPlJ (fun _ => false) j
            have hSub : F_new ⊆ (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
                stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ⟩) st := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp, hfMidO⟩
              refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
              · exact hfG
              · intro i hi0 hP'
                have hiM : i ∈ r'.template.nonRootPlacedSlots.erase i₀ := by rw [← hP0.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩, hi0⟩
                exact hfPl i hiM
              · intro i hi0 hO'
                have hiM : i ∈ insert i₀ r'.template.nonRootOpenSlots := by rw [← hP0.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO'⟩, hi0⟩
                rcases Finset.mem_insert.mp hiM with rfl | hiO
                · exact ⟨hfMidO, rfl⟩
                · exact ⟨hfOp i hiO, rfl⟩
            have hSum : (F_new.card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
                stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ⟩) st := by
              simp_rw [stkResRawCount_eq_card_validSet]; exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
            have hEach : ∀ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
                stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ⟩) st ≤
                C_stk_all * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0) := fun σ => by
              let r_σ := r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ⟩
              have hGσ : IsGoodStkIdx r_σ := ⟨hGood'.1, by
                dsimp [r_σ, StkResIdx.withTemplate]; by_cases h0 : (0 : Fin (r'.len.1 + 1)) = j_mid
                · simp [h0]
                · rw [Function.update_of_ne h0]; exact hGood'.2⟩
              have hNRσ : ¬ stkResRetired r_σ j st := by
                rintro (h1 | ⟨x, hx, hBad⟩); · exact hNotRet' (Or.inl h1)
                · have hxM : x ∈ insert i₀ r'.template.nonRootOpenSlots := by rw [← hP0.2.2.1]; exact hx
                  rcases Finset.mem_insert.mp hxM with rfl | hxO
                  · rcases hBad with hNL | hEx
                    · exact hNL hPropC0.2.2.1
                    · exact (not_lt.mpr hPropC0.2.2.2) hEx
                  · exact hNotRet' (Or.inr ⟨x, hxO, hBad⟩)
              have hVSEq : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_σ j = stkResVScale hn M_dir RB2 hm D₀ p.Mstk r0 j := rfl
              rw [← hP0.2.2.2.2.1, ← hVSEq]; exact hStkAll r_σ hGσ hNRσ
            calc (F_new.card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, _ := le_trans hSum (Finset.sum_le_sum fun σ _ => hEach σ)
              _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ ≤ _ := by dsimp only [C_Fpl]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll (mul_nonneg (mul_nonneg hnPos.le (show 0 ≤ concreteQSlCell hn M_dir RB2 j c₀ from (Real.exp_pos _).le)) hVS0.le))
          rw [hSumEq]
          calc pickC0 * (F_new.card : ℝ) ≤ pickC0 * (C_Fpl * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0) := mul_le_mul_of_nonneg_left hFnewCard hPickNN
            _ = (pickC0 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀)) * (C_Fpl * vSc0) := by ring
            _ ≤ ((2 * p.uMax / c_beta) * (1 / (n : ℝ))) * (C_Fpl * vSc0) := mul_le_mul_of_nonneg_right hPickScale (by dsimp [C_Fpl]; positivity)
            _ = _ := by ring
        · have hZ : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            by_cases hE : (F_cre j_mid s.1).Nonempty
            · rcases hE with ⟨f, hf⟩
              have hCell : s.1 ∈ paperRefinedCellPts hn p.R0 M_dir c₀ := by
                rw [← (Finset.mem_filter.mp hf).2.2.2]
                exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 i₀ (by simp [i₀, midSlot]))
              by_cases hwO : s.1 ∈ st.openSet
              · have hW0 : oneStepWeight spec j st s = 0 := by
                  unfold oneStepWeight; rw [oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ s.1 (Finset.mem_inter.mpr ⟨hwO, hCell⟩), if_neg hAct, zero_mul, zero_mul]
                rw [hW0, zero_mul]
              · rw [hWZOfNotOpen s hwO, zero_mul]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, Nat.cast_zero, mul_zero]
          rw [hZ]; dsimp [C_Fpl, c_beta]; unfold certEpsDir; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; positivity
      calc _ ≤ ∑ _j ∈ P_old, ((2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0) := Finset.sum_le_sum hEachJ
        _ = (P_old.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ (2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0 := by dsimp [C_Fpl, c_beta]; unfold certEpsDir; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; positivity
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hPoldLe h0
    calc (∑ s, oneStepWeight spec j st s * (X_cre s) ^ 2)
        ≤ ∑ s, oneStepWeight spec j st s * (((p.Mstk : ℝ) * C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * X_cre s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rcases lt_or_eq_of_le (oneStepWeight_nonneg spec j st s) with hPos | hEq0
          · refine mul_le_mul_of_nonneg_left ?_ hPos.le
            rw [sq]; exact mul_le_mul_of_nonneg_right (hMaxOnSupp s hPos).2 (hMaxOnSupp s hPos).1
          · rw [← hEq0, zero_mul, zero_mul]
      _ = ((p.Mstk : ℝ) * C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_cre s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((p.Mstk : ℝ) * C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (by dsimp [C_cre_pin]; positivity)
      _ ≤ _ := by
          have h0 : 0 ≤ ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2 := by
            dsimp [C_cre_pin, C_Fpl, c_beta]; unfold certEpsDir; have := lt_of_lt_of_le zero_lt_one p.huMax_ge1; positivity
          have hRateCre : (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) ≤
              Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hLogGe1) (by positivity)
          have hM := mul_le_mul_of_nonneg_left hRateCre h0
          have hEqL : ((p.Mstk : ℝ) * C_cre_pin * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0) =
              (((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2) * ((m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
          have hEqR : ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 =
              (((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
          rw [hEqL, hEqR]; exact hM
  -- Shared `∑ l, N_l l ≤ K_op * D * C_Fpl * vSc0`:
  have hSumNl : (∑ l : PaperBand1LineIdx n p.R0, N_l l) ≤ (K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0 := by
    have hSwap : (∑ l : PaperBand1LineIdx n p.R0, N_l l) = ∑ f ∈ F_pl, ∑ l : PaperBand1LineIdx n p.R0,
        if ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept then (1 : ℝ) else 0 := by
      have h1 : ∀ l : PaperBand1LineIdx n p.R0, N_l l =
          ∑ f ∈ F_pl, if ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept then (1 : ℝ) else 0 := fun l => by
        dsimp only [N_l, F_b1]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [h1]; exact Finset.sum_comm
    rw [hSwap]
    calc _ ≤ ∑ _f ∈ F_pl, ((r'.template.nonRootOpenSlots.card : ℝ) * (D : ℝ)) := Finset.sum_le_sum fun f _ => by
          have hSub : (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept) ⊆
              (r'.template.nonRootOpenSlots ×ˢ (Finset.univ : Finset (PaperBand1DirIdx p.R0))).image fun id => band1LineOfPtDir id.2 (f id.1) := fun l hl => by
            rcases (Finset.mem_filter.mp hl).2 with ⟨i, hi, hfL⟩
            exact Finset.mem_image.mpr ⟨(i, l.dirIdx), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hfL).symm⟩
          have hC : ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
              (r'.template.nonRootOpenSlots.card : ℝ) * (D : ℝ) := by
            have := le_trans (Finset.card_le_card hSub) Finset.card_image_le; rw [Finset.card_product, Finset.card_univ] at this; exact_mod_cast this
          rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (F_pl.card : ℝ) * ((r'.template.nonRootOpenSlots.card : ℝ) * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_Fpl * vSc0) * ((K_op : ℝ) * (D : ℝ)) := mul_le_mul hFplCard (mul_le_mul_of_nonneg_right hOpLe (Nat.cast_nonneg D)) (by positivity) (by dsimp [C_Fpl]; positivity)
      _ = _ := by ring
  -- (2) `E[X_b1r^2]`:
  have hQ2 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1r s) ^ 2) ≤
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) *
        (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMax : ∀ s, 0 ≤ X_b1r s ∧ X_b1r s ≤ (D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0 := fun s => by
      refine ⟨Finset.sum_nonneg fun l _ => by split_ifs <;> [exact (hNlLe l).1; exact le_rfl], ?_⟩
      have hSub : (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l) ⊆
          (Finset.univ : Finset (PaperBand1DirIdx p.R0)).image fun d => band1LineOfPtDir d s.1 := fun l hl =>
        Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l s.1).mp (Finset.mem_filter.mp hl).2).symm⟩
      have hCard : ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
      dsimp only [X_b1r]; rw [← Finset.sum_filter]
      calc _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l), (C_b1 * (1 / (RB2 : ℝ)) * vSc0) :=
            Finset.sum_le_sum fun l _ => (hNlLe l).2
        _ = ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCard (show 0 ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 by dsimp [C_b1]; positivity)
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_b1r s) ≤
        ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      have hSwap : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_b1r s) =
          ∑ l : PaperBand1LineIdx n p.R0, N_l l * (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ spec.linePts l then oneStepWeight spec j st s else 0) := by
        dsimp only [X_b1r]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hSwap]
      have hEach : ∀ l : PaperBand1LineIdx n p.R0, N_l l * (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ spec.linePts l then oneStepWeight spec j st s else 0) ≤
          N_l l * R1_max := fun l => by
        by_cases hNE : (F_b1 l).Nonempty
        · rcases hNE with ⟨f, hf⟩; rcases Finset.mem_filter.mp hf with ⟨hfPl, i, hi, hfL⟩
          have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hfL
          have hLt2 : (st.lineState l).1 < 2 := by rw [hlEq]; exact open_site_band1Line_lt_two spec (fun _ => rfl) st hInv1 ((Finset.mem_filter.mp hfPl).2.2 i hi) l.dirIdx
          rw [oneStepWeight_realHit]; exact mul_le_mul_of_nonneg_left (le_trans (hSlackAll l hLt2) (hR1Le l)) (hNlLe l).1
        · have h0 : N_l l = 0 := by dsimp [N_l]; rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]
          rw [h0, zero_mul, zero_mul]
      calc _ ≤ ∑ l : PaperBand1LineIdx n p.R0, N_l l * R1_max := Finset.sum_le_sum fun l _ => hEach l
        _ = (∑ l, N_l l) * R1_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) := mul_le_mul hSumNl hRatesLe.1 hR1NN (by dsimp [C_Fpl]; positivity)
        _ = _ := by ring
    calc _ ≤ ∑ s, oneStepWeight spec j st s * (((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * X_b1r s) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right (hMax s).2 (hMax s).1) (oneStepWeight_nonneg spec j st s)
      _ = ((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_b1r s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (by dsimp [C_b1]; positivity)
      _ ≤ _ := by
          have h0 : 0 ≤ ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2 := by dsimp [C_b1, C_Fpl]; positivity
          have hM := mul_le_mul_of_nonneg_left hRate1 h0
          have hEqL : ((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) =
              (((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
          have hEqR : ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 =
              (((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
          rw [hEqL, hEqR]; exact hM
  -- (3) `E[X_b1v^2]` via `weighted_bern_secondMoment_le`:
  have hQ3 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1v s) ^ 2) ≤
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) *
        (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMarg : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1v s) ^ 2) =
        ∑ v : PaperBand1LineIdx n p.R0 → Bool, bernWeight (pVirtOfState spec j st) v * (∑ l, if v l = true then N_l l else 0) ^ 2 :=
      stk_sum_oneStepWeight_virt spec j st hNonempty (fun v => (∑ l, if v l = true then N_l l else 0) ^ 2)
    rw [hMarg]
    have hSM := weighted_bern_secondMoment_le (pVirtOfState spec j st) N_l (fun l => (pVirtOfState_bounds spec j st l).1) hNlLe
    have hE : (∑ l : PaperBand1LineIdx n p.R0, N_l l * pVirtOfState spec j st l) ≤ ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      calc _ ≤ ∑ l, N_l l * R1_max := Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (le_trans (pVirtOfState_le_targetRate spec j st l (band1BlockTargetRate_nonneg _ _ _ _ _)) (hR1Le l)) (hNlLe l).1
        _ = (∑ l, N_l l) * R1_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) := mul_le_mul hSumNl hRatesLe.1 hR1NN (by dsimp [C_Fpl]; positivity)
        _ = _ := by ring
    have hE0 : 0 ≤ ∑ l, N_l l * pVirtOfState spec j st l := Finset.sum_nonneg fun l _ =>
      mul_nonneg (hNlLe l).1 (pVirtOfState_bounds spec j st l).1
    have hRateSq : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
      rw [sq]; refine le_trans (mul_le_mul_of_nonneg_left hLogNRB2 (by positivity)) (le_trans (by ring_nf; exact le_rfl) hRate1)
    have hSq : (∑ l, N_l l * pVirtOfState spec j st l) ^ 2 ≤ ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hE0 hE 2
      have h2 := mul_le_mul_of_nonneg_left hRateSq (mul_nonneg (sq_nonneg ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl)) (sq_nonneg vSc0))
      have hEq1 : (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) ^ 2 =
          (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
      have hEq2 : (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) =
          ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEq1] at h1; rw [hEq2] at h2; exact le_trans h1 h2
    have hLin : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (∑ l, N_l l * pVirtOfState spec j st l) ≤
        (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 by dsimp [C_b1]; positivity)
      have h2 := mul_le_mul_of_nonneg_left hRate1 (show 0 ≤ C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2 by dsimp [C_b1, C_Fpl]; positivity)
      have hEq1 : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) =
          (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
      have hEq2 : (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) =
          (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEq1] at h1; rw [hEq2] at h2; exact le_trans h1 h2
    rw [add_mul, add_mul]; linarith
  -- (4) `E[X_gb^2]`:
  have hQ4 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_gb s) ^ 2) ≤
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMax : ∀ s, s.1 ∈ st.openSet → 0 ≤ X_gb s ∧ X_gb s ≤ C_gb * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := fun s hwO => by
      dsimp only [X_gb]; split_ifs with hwNeR
      · refine ⟨Nat.cast_nonneg _, ?_⟩
        have hwNotPl : s.1 ∉ st.placed := Finset.disjoint_left.mp hDisj hwO
        have hSub : F_gb s.1 ⊆ (Finset.univ : Finset (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
            r'.template.nonRootOpenSlots.biUnion fun i =>
              (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
                f i ∈ geometricBlocked st.placed s.1 := by
          intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, hfGB⟩
          rcases Finset.mem_biUnion.mp (hSubFpl hfP) with ⟨σ, hσ, hfV⟩
          exact Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hfV, hfGB⟩⟩⟩
        have hU : ((F_gb s.1).card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ i ∈ r'.template.nonRootOpenSlots,
            (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st).filter fun f =>
              f i ∈ geometricBlocked st.placed s.1).card : ℝ) := by
          exact_mod_cast le_trans (le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        calc ((F_gb s.1).card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0, ∑ _i ∈ r'.template.nonRootOpenSlots,
                ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) :=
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
                  hQSlLo hMomMicro hMomBdy r_σ hGood' hNotRet' (hStkAll _ hD1G hD1NR) i hi s.1 hwNeR hwNotPl)
          _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
                ((r'.template.nonRootOpenSlots.card : ℝ) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (D * K_op) * ((K_op : ℝ) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0)) :=
              mul_le_mul hCardS (mul_le_mul_of_nonneg_right hOpLe (by positivity)) (by positivity) (by positivity)
          _ = C_gb * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 := by dsimp [C_gb]; ring
      · exact ⟨le_rfl, by dsimp [C_gb]; positivity⟩
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_gb s) ≤
        ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      have hDrop : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_gb s) ≤
          ∑ f ∈ F_pl, ∑ i ∈ r'.template.nonRootOpenSlots,
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 := by
        have hPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_gb s ≤
            ∑ f ∈ F_pl, ∑ i ∈ r'.template.nonRootOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 := fun s => by
          by_cases hwO : s.1 ∈ st.openSet
          · have h1 : X_gb s ≤ ∑ f ∈ F_pl, ∑ i ∈ r'.template.nonRootOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then (1 : ℝ) else 0 := by
              have hLeCard : X_gb s ≤ ((F_gb s.1).card : ℝ) := by dsimp only [X_gb]; split_ifs <;> first | exact le_rfl | exact Nat.cast_nonneg _
              refine le_trans hLeCard ?_
              have hC : (∑ f ∈ F_pl, if ∃ i ∈ r'.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed s.1 then (1 : ℝ) else 0) = ((F_gb s.1).card : ℝ) := by
                dsimp only [F_gb]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [← hC]
              refine Finset.sum_le_sum fun f _ => ?_
              split_ifs with hEx
              · rcases hEx with ⟨i, hi, hGB⟩
                have hSym : s.1 ∈ geometricBlocked st.placed (f i) := by
                  rcases (Finset.mem_filter.mp hGB).2 with hEq | ⟨p₀, hpPl, hCol⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
                refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hi)
                rw [if_pos (Finset.mem_inter.mpr ⟨hwO, hSym⟩)]
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hM := mul_le_mul_of_nonneg_left h1 (oneStepWeight_nonneg spec j st s)
            rw [Finset.mul_sum] at hM; refine le_trans hM (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          · simp [hWZOfNotOpen s hwO]
        calc _ ≤ ∑ s, ∑ f ∈ F_pl, ∑ i ∈ r'.template.nonRootOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 :=
              Finset.sum_le_sum fun s _ => hPt s
          _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
      have hHitGB : ∀ u ∈ st.openSet, (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ st.openSet ∩ geometricBlocked st.placed u then oneStepWeight spec j st s else 0) ≤
          H_sl_max + (D : ℝ) * R1_max := fun u huO => by
        have hSub : st.openSet ∩ geometricBlocked st.placed u ⊆
            band23KillerSet spec st u ∪ (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u) := fun w hw => by
          rcases Finset.mem_inter.mp hw with ⟨hwO', hwGB⟩
          by_cases hB2 : w ∈ band2KillerSet spec st u
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB2)
          · by_cases hB1 : ∃ l ∈ band1CloseSet spec st u, w ∈ spec.linePts l
            · rcases hB1 with ⟨l, hlC, hwL⟩
              have hlEq : l = band1LineOfPtDir l.dirIdx u := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp (Finset.mem_filter.mp hlC).2.2
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, hlEq ▸ hwL⟩)
            · push Not at hB1
              have hSym : u ∈ geometricBlocked st.placed w := by
                rcases (Finset.mem_filter.mp hwGB).2 with hEq | ⟨p₀, hpPl, hCol⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_band3KillerSet_iff spec st u w).mpr ⟨hwO', hSym, hB2, hB1⟩))
        have hAdd : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ st.openSet ∩ geometricBlocked st.placed u then oneStepWeight spec j st s else 0) ≤
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) +
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
              ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u)) := by
          rw [← oneStepWeight_realHit, ← oneStepWeight_realHit, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s _ => ?_
          have hNN := oneStepWeight_nonneg spec j st s
          by_cases hs : s.1 ∈ st.openSet ∩ geometricBlocked st.placed u
          · rw [if_pos hs]
            rcases Finset.mem_union.mp (hSub hs) with hA | hB
            · rw [if_pos hA]; split_ifs <;> linarith
            · rw [if_pos hB]; split_ifs <;> linarith
          · rw [if_neg hs]; split_ifs <;> linarith
        have hK : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) ≤ H_sl_max := by
          rw [realHitProb_band23KillerSet_eq]; exact (hSlAll u huO).1
        have hB1 : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u)) ≤ (D : ℝ) * R1_max := by
          rw [← oneStepWeight_realHit]
          calc _ ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), ∑ d : PaperBand1DirIdx p.R0,
                  if s.1 ∈ spec.linePts (band1LineOfPtDir d u) then oneStepWeight spec j st s else 0 := Finset.sum_le_sum fun s _ => by
                split_ifs with hIn
                · rcases Finset.mem_biUnion.mp hIn with ⟨d, _, hd⟩
                  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> [exact oneStepWeight_nonneg spec j st s; exact le_rfl]) (Finset.mem_univ d)); rw [if_pos hd]
                · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact oneStepWeight_nonneg spec j st s; exact le_rfl]
            _ = ∑ d : PaperBand1DirIdx p.R0, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                  if s.1 ∈ spec.linePts (band1LineOfPtDir d u) then oneStepWeight spec j st s else 0 := Finset.sum_comm
            _ ≤ ∑ _d : PaperBand1DirIdx p.R0, R1_max := Finset.sum_le_sum fun d _ => by
                rw [oneStepWeight_realHit]; exact le_trans (hSlackAll _ (open_site_band1Line_lt_two spec (fun _ => rfl) st hInv1 huO d)) (hR1Le _)
            _ = (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      calc _ ≤ ∑ f ∈ F_pl, ∑ _i ∈ r'.template.nonRootOpenSlots, (H_sl_max + (D : ℝ) * R1_max) :=
            le_trans hDrop (Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun i hi => hHitGB (f i) ((Finset.mem_filter.mp hf).2.2 i hi))
        _ = (F_pl.card : ℝ) * ((r'.template.nonRootOpenSlots.card : ℝ) * (H_sl_max + (D : ℝ) * R1_max)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_Fpl * vSc0) * ((K_op : ℝ) * (((D : ℝ) + 1) * C_rate * (Real.log (n : ℝ) / (n : ℝ)))) := by
            refine mul_le_mul hFplCard (mul_le_mul hOpLe ?_ (by positivity) (by positivity)) (by positivity) (by dsimp [C_Fpl]; positivity)
            have h1 := mul_le_mul_of_nonneg_left hRatesLe.1 (Nat.cast_nonneg D); have hD : ((D : ℝ) + 1) * C_rate * (Real.log (n : ℝ) / (n : ℝ)) = (D : ℝ) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) + C_rate * (Real.log (n : ℝ) / (n : ℝ)) := by ring
            linarith only [h1, hRatesLe.2.1, hD]
        _ = _ := by ring
    calc _ ≤ ∑ s, oneStepWeight spec j st s * ((C_gb * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * X_gb s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hwO : s.1 ∈ st.openSet
          · exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right (hMax s hwO).2 (hMax s hwO).1) (oneStepWeight_nonneg spec j st s)
          · simp [hWZOfNotOpen s hwO]
      _ = (C_gb * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_gb s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (C_gb * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (by dsimp [C_gb]; positivity)
      _ = _ := by ring
  -- (5) `E[X_th^2]` via `weighted_bern_secondMoment_le`:
  have hQ5 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_th s) ^ 2) ≤
      (C_pt * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2) *
        (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMarg : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_th s) ^ 2) =
        ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) t * (∑ u, if t u = true then N_u u else 0) ^ 2 :=
      stk_sum_oneStepWeight_thin spec j st hNonempty (fun t => (∑ u, if t u = true then N_u u else 0) ^ 2)
    rw [hMarg]
    have hSM := weighted_bern_secondMoment_le (pThinOfState spec j st) N_u (fun u => (pThinOfState_bounds spec j st u).1) hNuLe
    have hSumNu : (∑ u : Fin n × Fin n, N_u u) ≤ (K_op : ℝ) * C_Fpl * vSc0 := by
      have hSwap : (∑ u : Fin n × Fin n, N_u u) = ∑ f ∈ F_pl, ∑ u : Fin n × Fin n, if ∃ i ∈ r'.template.nonRootOpenSlots, f i = u then (1 : ℝ) else 0 := by
        have h1 : ∀ u : Fin n × Fin n, N_u u =
            ∑ f ∈ F_pl, if ∃ i ∈ r'.template.nonRootOpenSlots, f i = u then (1 : ℝ) else 0 := fun u => by
          dsimp only [N_u]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [h1]; exact Finset.sum_comm
      rw [hSwap]
      calc _ ≤ ∑ _f ∈ F_pl, (r'.template.nonRootOpenSlots.card : ℝ) := Finset.sum_le_sum fun f _ => by
            have hSub : (Finset.univ.filter fun u => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u) ⊆ r'.template.nonRootOpenSlots.image f := fun u hu => by
              rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, rfl⟩; exact Finset.mem_image_of_mem f hi
            have hC : ((Finset.univ.filter fun u => ∃ i ∈ r'.template.nonRootOpenSlots, f i = u).card : ℝ) ≤ (r'.template.nonRootOpenSlots.card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_image_le
            rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (F_pl.card : ℝ) * (r'.template.nonRootOpenSlots.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_Fpl * vSc0) * (K_op : ℝ) := mul_le_mul hFplCard hOpLe (Nat.cast_nonneg _) (by dsimp [C_Fpl]; positivity)
        _ = _ := by ring
    have hE : (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) ≤ ((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      calc _ ≤ ∑ u, N_u u * P_thin_max := Finset.sum_le_sum fun u _ => by
              by_cases hu : u ∈ st.openSet
              · exact mul_le_mul_of_nonneg_left (hSlAll u hu).2 (hNuLe u).1
              · have h0 : N_u u = 0 := by
                  dsimp [N_u]; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  rintro f hf ⟨i, hi, rfl⟩; exact hu ((Finset.mem_filter.mp hf).2.2 i hi)
                rw [h0, zero_mul, zero_mul]
        _ = (∑ u, N_u u) * P_thin_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) := mul_le_mul hSumNu hRatesLe.2.2 hPthinNN (by dsimp [C_Fpl]; positivity)
        _ = _ := by ring
    have hE0 : 0 ≤ ∑ u, N_u u * pThinOfState spec j st u := Finset.sum_nonneg fun u _ =>
      mul_nonneg (hNuLe u).1 (pThinOfState_bounds spec j st u).1
    have hRateSq : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
      rw [sq]; refine le_trans (mul_le_mul_of_nonneg_left hLogNRB2 (by positivity)) (le_trans (by ring_nf; exact le_rfl) hRate1)
    have hSq : (∑ u, N_u u * pThinOfState spec j st u) ^ 2 ≤ ((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hE0 hE 2
      have h2 := mul_le_mul_of_nonneg_left hRateSq (mul_nonneg (sq_nonneg ((K_op : ℝ) * C_rate * C_Fpl)) (sq_nonneg vSc0))
      have hEq1 : (((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) ^ 2 =
          (((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
      have hEq2 : (((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) =
          ((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEq1] at h1; rw [hEq2] at h2; exact le_trans h1 h2
    have hLin : (C_pt * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (∑ u, N_u u * pThinOfState spec j st u) ≤
        (C_pt * ((K_op : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ C_pt * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0 by dsimp [C_pt]; positivity)
      have hEqR : (C_pt * ((m_micro : ℝ) / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) =
          (C_pt * ((K_op : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEqR] at h1; exact h1
    rw [add_mul, add_mul]; linarith
  -- Combine all 5 components via `(a + b + c + d + e)^2 ≤ 5 * (a^2 + b^2 + c^2 + d^2 + e^2)`!
  have h5Sq := stk_sum5_sq_le
  have hSum5 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if s.1 ≠ r'.root then
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
              (if IsStkStateValidRes r'.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
              (if IsStkStateValidRes r'.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 else 0)) ≤
      5 * ((∑ s, oneStepWeight spec j st s * (X_cre s) ^ 2) + (∑ s, oneStepWeight spec j st s * (X_b1r s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_b1v s) ^ 2) + (∑ s, oneStepWeight spec j st s * (X_gb s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_th s) ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hW0 := oneStepWeight_nonneg spec j st s
    by_cases hwO : s.1 ∈ st.openSet
    · split_ifs with hwNeR
      · have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hPtBound s hwO hwNeR) 2
        have hM := mul_le_mul_of_nonneg_left (le_trans hSq (h5Sq (X_cre s) (X_b1r s) (X_b1v s) (X_gb s) (X_th s))) hW0
        linarith
      · rw [mul_zero]; refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hW0 (sq_nonneg _)) (mul_nonneg hW0 (sq_nonneg _))) (mul_nonneg hW0 (sq_nonneg _)))
          (mul_nonneg hW0 (sq_nonneg _))) (mul_nonneg hW0 (sq_nonneg _)))
    · simp [hWZOfNotOpen s hwO]
  have hDist5 : ∀ a1 a2 a3 a4 a5 r v : ℝ,
      5 * (a1 + a2 + a3 + a4 + a5) * r * v =
      5 * (a1 * r * v + a2 * r * v + a3 * r * v + a4 * r * v + a5 * r * v) :=
    fun _ _ _ _ _ _ _ => by ring
  dsimp only [C_rawQ]; rw [hDist5]; linarith [hSum5, hQ1, hQ2, hQ3, hQ4, hQ5]

set_option maxHeartbeats 19200000 in
/-- **ONE-STEP CONDITIONAL QUADRATIC VARIATION BOUND (`stkResPostZProc_quadVar_step_le`)**:
    For ALL `k_act ≤ k' ≤ j < N`, on any good positive-probability path `ω`, proves
    `E[(Z(j + 1) - Z(j))² | ℱ_j](ω) ≤ C_Q * (ln n * m_micro / (n * RB2)) * (stkResVScale r k')²`! -/
theorem stkResPostZProc_quadVar_step_le (q : certScheduleBaseActual.DEMParams)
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
    {C_stk1 C_stk_all R1_max H_sl_max P_thin_max c_Q ε_area C_rate : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll1 : 1 ≤ C_stk_all) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCrate1 : 1 ≤ C_rate)
    (hRatesLe : R1_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ H_sl_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ P_thin_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)))
    (hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ))
    (hDetQV : ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)))
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hErrPickLe : 2 * ε_area + (6 / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 / 10)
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
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧ pThinOfState spec j st u ≤ P_thin_max)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l)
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
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all
    let C_cre_pin : ℝ := 64 * (2 : ℝ) ^ (3 * D) * C_stk_all * C_w ^ p.Mstk
    let C_b1 : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_w ^ p.Mstk)
    let C_gb : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * ((4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_pt : ℝ := (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * (64 * (C_stk_all + 1) * C_w ^ p.Mstk))
    let C_rawQ : ℝ := 5 * (
      ((p.Mstk : ℝ) * C_cre_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) +
      (C_pt * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2))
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
    let C_Q : ℝ := 3 * ((1 + (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2) * C_rawQ + C_det ^ 2)
    let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn
    μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
      C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2 := by
  intro p hn N spec μ ℱ D K_ref K_op c_beta C_w C_gbT C_Fpl C_cre_pin C_b1 C_gb C_pt C_rawQ C_ex C_cv C_deltaQ C_lip_ref C_lip_W C_det C_Q Z
  have hCstkAll : 0 ≤ C_stk_all := zero_le_one.trans hCstkAll1
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set k_act := stkResKAct (N := N) q r
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j
  have hVS0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hAnti := stkResVScale_anti (RB2 := RB2) hn3 hm r hk'j
  have hZId := stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn
  have hCQ0 : 0 ≤ C_Q := by
    dsimp [C_Q, C_rawQ, C_det, C_lip_ref, C_lip_W, C_deltaQ, C_Fpl, C_cre_pin, C_b1, C_gb, C_pt, C_gbT, C_w, C_ex, C_cv, c_beta]
    unfold certEpsDir certAlphaDiscStepLip
    have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
    have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _)
    have := p.C0_pos; have := p.eta1_pos; have := p.c0_pos; have := p.huMax_ge1; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
  by_cases hAlreadyRet : stkResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) ∨
      ¬ (j < prefixStop (stkResFullRetireRule (N := N) r) ω)
  · have hZero : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' (le_trans hkActLe hk'j), if_neg]
      · norm_num
      · rintro ⟨hNR, hLt⟩
        rcases hAlreadyRet with hR0' | hNotLt
        · apply hNR; rw [agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩ (le_trans hkActLe hk'j)]; exact hR0'
        · apply hNotLt; exact (decide_eq_decide.mp (prefixStop_gt_isMeasurable hj.le (stkResFullRetireRule (N := N) r) ω ω' hH.symm)).mpr (Nat.lt_of_succ_lt hLt)
    rw [hZero]; exact mul_nonneg (mul_nonneg hCQ0 (by positivity)) (sq_nonneg _)
  push Not at hAlreadyRet; rcases hAlreadyRet with ⟨hNotRetAct, hjLtStop⟩
  have hNotRetJ : ¬ stkResRetired r j st :=
    not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω hjLtStop ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  have hCondSq : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if s.1 ≠ r.root then
          (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0) := by
    have hLeFib : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
        μ.condExp ℱ j (fun ω' =>
          if ¬ stkResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then
            (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
             stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0) ω := by
      rw [← sub_nonpos, ← stk_condExp_sub μ ℱ j]
      unfold FinProbSpace.condExp; rw [if_neg hFib]
      refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω' _ => ?_) (by unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
      split_ifs with hH
      · refine mul_nonpos_of_nonneg_of_nonpos (μ.prob_nonneg ω') ?_
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        dsimp only [Z]
        rw [hZId.2.2 j hj ω' (le_trans hkActLe hk'j), hAtJ]
        by_cases hC : ¬ stkResRetired r k_act (ω' ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) ∧ j + 1 < prefixStop (stkResFullRetireRule (N := N) r) ω'
        · have hNR1 : ¬ stkResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω' hC.2 ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
          rw [if_pos hC, if_pos hNR1, sub_self]
        · rw [if_neg hC]; split_ifs <;> simp [sq_nonneg]
      · exact le_rfl
    refine le_trans hLeFib (le_trans (le_of_eq (fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
      (fun s => if ¬ stkResRetired r (j + 1) s then (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) s - stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0) ω hFib hNotAb hNonempty)) ?_)
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
    by_cases hNR : ¬ stkResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
    · rw [if_pos hNR]
      by_cases hNe : s.1 ≠ r.root
      · rw [if_pos hNe]
      · exfalso; push Not at hNe; exact hNR (Or.inl (by rw [hNe]; unfold stepFromCoins; exact Finset.mem_insert_self _ _))
    · rw [if_neg hNR]
      by_cases hNe : s.1 ≠ r.root
      · rw [if_pos hNe]; exact sq_nonneg _
      · rw [if_neg hNe]
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hLGe1 : (1 : ℝ) ≤ (egloL n) ^ 15 := one_le_pow₀ (egloL_ge_one (by omega))
  have hRawQ_r := stkRes_oneStep_symmDiff_sq_exp_le q hn3 hM hDiv80k hMSize hnSize hR0RB2 hRB2 hRB2LeR hRLeN
    hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps hj hCstk1 hCstkAll1 hR1NN hHslNN hPthinNN hcQ0 hε0 hεHalf hCrate1
    hRatesLe hLogNRB2 hTolHalf hErrPickLe ω hInvSt hInv1 hDisj hNonempty hR1Le hSlAll hSlackAll hHS hStk1 hStkAll hPreExt
    hNotHaz hNotQ hScaleSum hAreaAll hQSlLo hMomMicro hMomBdy r hGood hNotRetJ
  have hLipR := stkResVRef_and_barrier_oneStep_lip (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm hm hj r
  set X_det : ℝ := C_det * ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) * vSc0
  have h3Sq := stk_sum3_sq_le
  have hAtJ : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if s.1 ≠ r.root then
          (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0)) ≤
      C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hDet0 : 0 ≤ C_det := by
      dsimp [C_det, C_lip_ref, C_lip_W, C_deltaQ, C_cv]; unfold certAlphaDiscStepLip
      have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
      have := p.c0_pos; have := p.huMax_ge1; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
    have hRawQ0 : 0 ≤ C_rawQ := by
      dsimp [C_rawQ, C_Fpl, C_cre_pin, C_b1, C_gb, C_pt, C_gbT, C_w, c_beta]; unfold certEpsDir
      have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _)
      have := p.C0_pos; have := p.eta1_pos; have := p.huMax_ge1; positivity
    have hSumW1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_det ^ 2) = X_det ^ 2 := by
      rw [← Finset.sum_mul, oneStepWeight_sum_one spec j st hNonempty, one_mul]
    have hDetSq : X_det ^ 2 ≤ C_det ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      dsimp only [X_det]
      have h1 := mul_le_mul_of_nonneg_left hDetQV (show 0 ≤ C_det ^ 2 * vSc0 ^ 2 by positivity)
      linarith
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
      have hMT0 : 0 ≤ M_tail := by dsimp [M_tail]; positivity
      have hLip0 : 0 ≤ C_lip_ref := by dsimp [C_lip_ref, C_deltaQ]; unfold certAlphaDiscStepLip; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
      have hRawQ_pre := stkRes_oneStep_symmDiff_sq_exp_le q hn3 hM hDiv80k hMSize hnSize hR0RB2 hRB2 hRB2LeR hRLeN
        hm hmLeRB2 hmRB2LeN hMicroRB2Eps hMicro2RB2SqEps hj hCstk1 hCstkAll1 hR1NN hHslNN hPthinNN hcQ0 hε0 hεHalf hCrate1
        hRatesLe hLogNRB2 hTolHalf hErrPickLe ω hInvSt hInv1 hDisj hNonempty hR1Le hSlAll hSlackAll hHS hStk1 hStkAll hPreExt
        hNotHaz hNotQ hScaleSum hAreaAll hQSlLo hMomMicro hMomBdy r_pre hGood_pre hNR_pre
      have hPt3 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ≠ r.root →
          |stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st| ≤
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
              (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
              (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) +
          M_tail * (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
              (if IsStkStateValidRes r_pre.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
              (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) +
          X_det := fun s _ => by
        set next := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
        have hRaw1 : |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| ≤
            (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
              (if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) := by
          unfold stkResRawCount; rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                  |(if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) - (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                  if (if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0) then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun f _ => by by_cases h1 : IsStkStateValidRes r.template next f <;> by_cases h2 : IsStkStateValidRes r.template st f <;> simp [h1, h2]
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hTailBd : ∀ y : Fin n × Fin n,
            0 ≤ stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) ∧
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) ≤ M_tail ∧
            |stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) j| ≤ M_lip := fun y => by
          let U := stkResTail1 r hLen y
          have hVS := stkResTail1_vScale_le (j := j) hn3 hR0RB2 hRB2 hm r hLen hGood y
          have hRef1 := stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk U (j + 1)
          have hEx1 := (stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm U (Nat.succ_le_of_lt hj)).1
          have hAntiU := stkResVScale_anti (RB2 := RB2) hn3 hm U (Nat.le_succ j)
          have hLipU := (stkResVRef_and_barrier_oneStep_lip (RB2 := RB2) q hQD hn3 hM hDiv80k hMSize hnSize hK1Sm hK2Sm hm hj U).1
          refine ⟨hRef1.1, le_trans (le_trans hRef1.2 hEx1) (by have := mul_le_mul_of_nonneg_left (le_trans hAntiU hVS) (by positivity : 0 ≤ C_ex); dsimp [M_tail]; linarith only [this]),
            le_trans hLipU (by have := mul_le_mul_of_nonneg_left hVS (show 0 ≤ C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) by positivity); dsimp [M_lip]; linarith only [this])⟩
        have hTV1 : |stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| ≤
            M_tail * (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
              (if IsStkStateValidRes r_pre.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) +
            25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
          unfold stkResTV; rw [dif_pos hLen, dif_pos hLen]
          set A := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre next
          set B := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st
          set φ1 : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun g => stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (g (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1)
          set φ0 : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun g => stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (g (Fin.last (2 * (r_pre.len.1 + 1))))) j
          have hSplit : (∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ0 g) = ((∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)) + ∑ g ∈ B, (φ1 g - φ0 g) := by rw [Finset.sum_sub_distrib]; ring
          have hSD : |(∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)| ≤ M_tail *
              (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
                (if IsStkStateValidRes r_pre.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) := by
            have hEqSD : (∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g) = (∑ g ∈ A \ B, φ1 g) - (∑ g ∈ B \ A, φ1 g) := by
              rw [(Finset.sum_inter_add_sum_sdiff A B φ1).symm, (Finset.sum_inter_add_sum_sdiff B A φ1).symm, Finset.inter_comm B A]; ring
            have hDisjSD : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
            have hSubSD : (A \ B) ∪ (B \ A) ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
                (if IsStkStateValidRes r_pre.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0) := by
              intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
              · rcases Finset.mem_sdiff.mp h1 with ⟨hA, hNB⟩; rcases Finset.mem_filter.mp hA with ⟨hG, hV'⟩
                have hNV : ¬ IsStkStateValidRes r_pre.template st g := fun hV => hNB (Finset.mem_filter.mpr ⟨hG, hV⟩)
                exact Finset.mem_filter.mpr ⟨hG, by simp [hV', hNV]⟩
              · rcases Finset.mem_sdiff.mp h2 with ⟨hB, hNA⟩; rcases Finset.mem_filter.mp hB with ⟨hG, hV⟩
                have hNV' : ¬ IsStkStateValidRes r_pre.template next g := fun hV' => hNA (Finset.mem_filter.mpr ⟨hG, hV'⟩)
                exact Finset.mem_filter.mpr ⟨hG, by simp [hV, hNV']⟩
            rw [hEqSD]
            calc |(∑ g ∈ A \ B, φ1 g) - (∑ g ∈ B \ A, φ1 g)| ≤ |∑ g ∈ A \ B, φ1 g| + |∑ g ∈ B \ A, φ1 g| := abs_sub _ _
              _ ≤ (∑ _g ∈ A \ B, M_tail) + (∑ _g ∈ B \ A, M_tail) :=
                  add_le_add (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => by rw [abs_of_nonneg (hTailBd _).1]; exact (hTailBd _).2.1))
                    (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => by rw [abs_of_nonneg (hTailBd _).1]; exact (hTailBd _).2.1))
              _ = M_tail * (((A \ B) ∪ (B \ A)).card : ℝ) := by rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_union_of_disjoint hDisjSD, Nat.cast_add]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hSubSD)) hMT0
          have hT2 : |∑ g ∈ B, (φ1 g - φ0 g)| ≤ 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
            have hBCard : (B.card : ℝ) ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
              have := hStkAll r_pre hGood_pre hNR_pre; rwa [stkResRawCount_eq_card_validSet] at this
            calc |∑ g ∈ B, (φ1 g - φ0 g)| ≤ ∑ _g ∈ B, M_lip := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => (hTailBd _).2.2)
              _ = (B.card : ℝ) * M_lip := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * M_lip := mul_le_mul_of_nonneg_right hBCard (by dsimp [M_lip]; positivity)
              _ = 25 * C_stk_all * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) *
                    (((n : ℝ) ^ 2 * Real.log (n : ℝ) * tailFac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) := by dsimp [M_lip]; ring
              _ ≤ 25 * C_stk_all * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * (((24 : ℝ) ^ p.Mstk + 1) * vSc0) :=
                  mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hPrefSc.2.2) (by positivity)
              _ = _ := by ring
          rw [hSplit]; linarith [abs_add_le ((∑ g ∈ A, φ1 g) - (∑ g ∈ B, φ1 g)) (∑ g ∈ B, (φ1 g - φ0 g))]
        have hGLe : |stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) next - stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st| ≤
            |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| +
            |stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| +
            |stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j| := by
          unfold stkResPostRawG stkResDev
          have hDev : |(if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next)) -
                (if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st))| ≤
              |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| +
              |stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| := by
            cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rw [show -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next) -
                  -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) =
                  -((stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) -
                    (stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st)) by ring, abs_neg]
              exact abs_sub _ _
            · rw [show (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next) -
                  (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) =
                  (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) -
                  (stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) by ring]
              exact abs_sub _ _
          have hSub : ((if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next)) -
                stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
              ((if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st)) -
                stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) =
              ((if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next)) -
                (if sgn then stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st
                  else -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st))) -
              (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) := by ring
          rw [hSub]; exact (abs_sub _ _).trans (add_le_add hDev le_rfl)
        have hDetLift : 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 +
            ((egloL n) ^ 15 * C_cv) * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 ≤ X_det := by
          have h1 : 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 ≤
              (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref * ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) * vSc0 := by
            have hA : 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * C_lip_ref ≤ (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
            have hB : Real.log (n : ℝ) / (n : ℝ) ≤ (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) := le_mul_of_one_le_left (by positivity) hLGe1
            exact mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity) (by positivity)) hVS0.le
          dsimp only [X_det, C_det]; linarith only [h1]
        linarith [hLipR.2]
      have hMtailVS : M_tail * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j ≤ 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * vSc0 := by
        dsimp only [M_tail]; rw [show 25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j =
            25 * C_ex * (((n : ℝ) ^ 2 * Real.log (n : ℝ) * tailFac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) by ring]
        rw [mul_assoc (25 * C_ex) ((24 : ℝ) ^ p.Mstk + 1) vSc0]
        exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hPrefSc.2.2) (by positivity)
      have hPreSq : M_tail ^ 2 * (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (if s.1 ≠ r_pre.root then (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
                (if IsStkStateValidRes r_pre.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 else 0)) ≤
          (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2 * C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hRawQ_pre (sq_nonneg M_tail)
        have h2 : M_tail ^ 2 * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) ^ 2 ≤ (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * vSc0) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hMT0 (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r_pre j).le) hMtailVS 2
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) by positivity)
        have hEq1 : M_tail ^ 2 * (C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) ^ 2) =
            (C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)))) * (M_tail ^ 2 * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) ^ 2) := by ring
        have hEq2 : (C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ)))) * (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1) * vSc0) ^ 2 =
            (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2 * C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
        exact h1.trans ((le_of_eq hEq1).trans (h3.trans_eq hEq2))
      have hSum3 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (if s.1 ≠ r.root then (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
             stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0)) ≤
          3 * ((∑ s, oneStepWeight spec j st s * (if s.1 ≠ r.root then (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
                (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 else 0)) +
              M_tail ^ 2 * (∑ s, oneStepWeight spec j st s * (if s.1 ≠ r_pre.root then (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
                (if IsStkStateValidRes r_pre.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 else 0)) +
              (∑ s, oneStepWeight spec j st s * X_det ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hW0 := oneStepWeight_nonneg spec j st s
        have hRtEq : r_pre.root = r.root := rfl
        rw [hRtEq]
        split_ifs with hwNeR
        · have hSq : (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
              stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 ≤
              3 * ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
                  (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                  (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 +
                (M_tail * (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).filter fun f =>
                  (if IsStkStateValidRes r_pre.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                  (if IsStkStateValidRes r_pre.template st f then (1 : ℝ) else 0)).card : ℝ)) ^ 2 + X_det ^ 2) := by
            rw [← sq_abs]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (hPt3 s hwNeR) 2) (h3Sq _ _ _)
          have hM := mul_le_mul_of_nonneg_left hSq hW0
          rw [mul_pow M_tail] at hM
          exact hM.trans_eq (by ring)
        · simp only [mul_zero, zero_add]; exact mul_nonneg (by norm_num) (mul_nonneg hW0 (sq_nonneg _))
      rw [hSumW1] at hSum3
      have hDist : 3 * (C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 +
          (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2 * C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 +
          C_det ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2) =
          C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by dsimp [C_Q]; ring
      exact hSum3.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hRawQ_r hPreSq) hDetSq) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq hDist)
    · -- `r.len.1 = 0`: `stkResTV = stkResVRef` is 100% deterministic!
      have hLen0 : r.len.1 = 0 := by omega
      have hLip0 : 0 ≤ C_lip_ref := by dsimp [C_lip_ref, C_deltaQ]; unfold certAlphaDiscStepLip; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
      have hPt2 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ≠ r.root →
          |stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st| ≤
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
              (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
              (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) + X_det := fun s _ => by
        set next := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
        have hRaw1 : |stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st| ≤
            (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
              (if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) := by
          unfold stkResRawCount; rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                  |(if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) - (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r,
                  if (if IsStkStateValidRes r.template next f then (1 : ℝ) else 0) ≠ (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0) then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun f _ => by by_cases h1 : IsStkStateValidRes r.template next f <;> by_cases h2 : IsStkStateValidRes r.template st f <;> simp [h1, h2]
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hDetLift : C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 +
            ((egloL n) ^ 15 * C_cv) * ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 ≤ X_det := by
          have h1 : C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 ≤
              (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref * ((egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ))) * vSc0 := by
            have hA : C_lip_ref ≤ (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * C_lip_ref := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
            have hB : Real.log (n : ℝ) / (n : ℝ) ≤ (egloL n) ^ 15 * (Real.log (n : ℝ) / (n : ℝ)) := le_mul_of_one_le_left (by positivity) hLGe1
            exact mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity) (by positivity)) hVS0.le
          dsimp only [X_det, C_det]; linarith only [h1]
        unfold stkResPostRawG stkResDev
        rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0, stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0]
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hEq : (-(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
            (-(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) =
            -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) +
            ((stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
             (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)) := by ring
          rw [hEq]
          have hT := abs_add_le (-(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st))
            ((stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
             (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j))
          rw [abs_neg] at hT
          linarith [abs_sub (stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j)
            (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j), hLipR.1, hLipR.2]
        · have hEq : ((stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1)) -
            ((stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) =
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) -
            ((stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) +
             (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)) := by ring
          rw [hEq]
          have hT := abs_sub (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next - stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st)
            ((stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) +
             (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j))
          linarith [abs_add_le (stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j)
            (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j), hLipR.1, hLipR.2]
      have hSum2 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (if s.1 ≠ r.root then (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
             stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 else 0)) ≤
          3 * ((∑ s, oneStepWeight spec j st s * (if s.1 ≠ r.root then (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
                (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 else 0)) +
              (∑ s, oneStepWeight spec j st s * X_det ^ 2)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
        have hW0 := oneStepWeight_nonneg spec j st s
        split_ifs with hwNeR
        · have hSq : (stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
              stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn j st) ^ 2 ≤
              3 * ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
                  (if IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f then (1 : ℝ) else 0) ≠
                  (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0)).card : ℝ) ^ 2 + X_det ^ 2) := by
            rw [← sq_abs]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hPt2 s hwNeR) 2
            exact le_trans h1 (stk_sum2_sq_le_3 _ _)
          linarith [mul_le_mul_of_nonneg_left hSq hW0]
        · rw [mul_zero, zero_add]; exact mul_nonneg (by norm_num) (mul_nonneg hW0 (sq_nonneg _))
      rw [hSumW1] at hSum2
      have hEx0 : 0 ≤ 3 * ((25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2 * C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2) := by positivity
      have hDist : 3 * (C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 +
          C_det ^ 2 * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2) +
          3 * ((25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) ^ 2 * C_rawQ * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2) =
          C_Q * (Real.log (n : ℝ) * (m_micro : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by dsimp [C_Q]; ring
      exact hSum2.trans ((mul_le_mul_of_nonneg_left (add_le_add hRawQ_r hDetSq)
        (by norm_num : (0 : ℝ) ≤ 3)).trans ((le_add_of_nonneg_right hEx0).trans_eq hDist))
  have hSqAnti : vSc0 ^ 2 ≤ (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k') ^ 2 := pow_le_pow_left₀ hVS0.le hAnti 2
  exact le_trans (le_trans hCondSq hAtJ) (mul_le_mul_of_nonneg_left hSqAnti (mul_nonneg hCQ0 (by positivity)))


end NoThreeInLine.Closure
