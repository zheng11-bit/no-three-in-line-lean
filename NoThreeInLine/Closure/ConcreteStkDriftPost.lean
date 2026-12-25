import NoThreeInLine.Closure.ConcreteStkDriftFactors
import NoThreeInLine.Closure.ConcreteStkDriftTail

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 2800000

set_option maxHeartbeats 32000000 in
/-- **MASTER POST-ACTIVATION CRITICAL-WINDOW SUPERMARTINGALE DRIFT FOR `I_stk` (`condExp_stkResPostZProc_le_zero`)**:
    Unified for ALL depths `1 ≤ r.pathLen ≤ p.Mstk` (both simple leaves via `stkResDev_simple_leaf_b3Res_le`
    and outer leaves `r.pathLen = p.Mstk` via `stkResDev_outer_leaf_b3Res_le`) and both signs `sgn ∈ {true, false}`!
    On ANY critical-window step `k_act < j < N` with `-W_crit(r, j) < Z(j, ω) < 0`, proves
    `E[Z(j + 1) - Z(j) | ℱ_j](ω) ≤ 0`! -/
theorem condExp_stkResPostZProc_le_zero (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hCdeltaQ : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hmEq : m_micro = egloMicroGridM certScheduleBaseActual n)
    (hMicro2RB2CubeEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (sgn : Bool) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hkActLt : stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < j)
    {C_stk1 C_stk_all Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max δ_B3_max c_Q ε_area C_step leafExtra : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max) (hδB3NN : 0 ≤ δ_B3_max)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCstep0 : 0 ≤ C_step) (hLeafExtra0 : 0 ≤ leafExtra)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQGe : ∀ c ∈ (concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → ((allFourCycleMidpoints certScheduleBaseActual.R0 (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
      pThinOfState spec j st u ≤ P_thin_max)
    (hB3Pt : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      |band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_B3_max)
    (hHS : HighSlopeLineResBoundAt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hStkTrack : StkTrackAt q (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (paperRefinedCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    -- Leaf Band-3 residual bound (from `stkResDev_simple_leaf_b3Res_le` or `stkResDev_outer_leaf_b3Res_le`!):
    (hLeafB3 :
      let hn : 0 < n := (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      |∑ f ∈ stkResValidSet hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r st,
        ∑ i ∈ stkTailOpenSlots r,
          (band3DelProb spec j st (f i) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn certScheduleBaseActual.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        (1 / 16 : ℝ) * certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
          stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j +
        leafExtra * stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j)
    -- Step bounds from `stkResBarrierExact_and_vRef_step_bounds`:
    (hStepBounds :
      let hn : 0 < n := (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
      let hExit := stkResHExit hn M_dir RB2 r j
      let hCre := stkResCreateLin r j
      let hPro := stkResPromoLin r j
      let vRef0 := stkResVRef hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
      let vRef1 := stkResVRef hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r (j + 1)
      let vSc0 := stkResVScale hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
      let vScEx0 := stkResVScaleExact hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
      let fV0 := stkResFV q n r.pathLen j
      let W0 := stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j
      (∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
        r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
      |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ∧
      ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
        (20 * (q.Mfac : ℝ) * (conPsiEff + certScheduleBaseActual.uMax + certScheduleBaseActual.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
         ((r.template.nonRootOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * stkResPostGV q r j) ≤
           0.25 * certScheduleBaseActual.c0 * fV0) ∧
        (certScheduleBaseActual.c0 * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
          (2 * (certScheduleBaseActual.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q -
                (r.template.nonRootState1Count : ℝ) * certScheduleBaseActual.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
          stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r (j + 1) -
            stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j)
    -- Clean scalar smallness hypotheses:
    (hTolHalf :
      let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta)
    (hErrPickLe :
      let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      2 * ε_area + (6 / c_beta) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 / 10)
    (hSmallRemW :
      let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let D_R : ℝ := (D : ℝ)
      let K_ref := (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card
      let K_op : ℕ := 2 * certScheduleBaseActual.Mstk + 1
      let K_tot : ℕ := 3 * certScheduleBaseActual.Mstk + 1
      let c_cap : ℝ := 0.45 * certEpsDir
      let L_b1 : ℝ := certScheduleBaseActual.uMax + 1
      let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
      let C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
      let C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
      let C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
      let C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
      let C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
      let C_bStep : ℝ := max (160000 : ℝ) (D_R * certScheduleBaseActual.Cdir + C_metz)
      let C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
      let C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad + ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
      let C_lin : ℝ := ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)
      let C_w : ℝ := max 64 C_stk1
      let C_gbAll : ℝ := 4096 + 64 * D_R + 27 * certScheduleBaseActual.C0 * certScheduleBaseActual.eta1 + 7 * (K_ref : ℝ)
      let C_self : ℝ := ((certScheduleBaseActual.Mstk : ℝ) * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
        ((certScheduleBaseActual.Mstk : ℝ) ^ 2 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1)) * 4096) * C_w ^ certScheduleBaseActual.Mstk
      let C_join : ℝ := ((2 * certScheduleBaseActual.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (certScheduleBaseActual.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1)
      let C_bar1 : ℝ := (q.Bstk : ℝ) ^ (certScheduleBaseActual.Mstk - 1) * (8 : ℝ) ^ 2 +
        2 * conBeta0Inv * (q.Bstk : ℝ) ^ (certScheduleBaseActual.Mstk - 1) * Real.exp (conK2Post q * certScheduleBaseActual.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let Dm_max : ℕ := K_op * D + K_op
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5)
      let H_max : ℝ := (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ))
      let prefFac : ℝ := 1 + 7680000 * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1) * (1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)))
      let stayErr : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
        ((K_op : ℝ) ^ 2 * (27 * C_w ^ certScheduleBaseActual.Mstk) * (1 / (RB2 : ℝ))) *
          (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))
      let creErr : ℝ := (certScheduleBaseActual.Mstk : ℝ) * ((1 + errPick) * (certScheduleBaseActual.uMax / ((n : ℝ) * c_beta))) *
        ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
          (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
      let crossLinErr : ℝ := (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1)) *
        ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
          (certScheduleBaseActual.Mstk : ℝ) * ((1 + errPick) * (certScheduleBaseActual.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))
      let pickErr : ℝ := (certScheduleBaseActual.uMax / (n : ℝ)) * errPick * (6 ^ (2 * certScheduleBaseActual.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1))
      let detErr : ℝ := C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1))
      let quadB3Err : ℝ := (K_op : ℝ) * δ_B3_max *
        (C_bar1 * (egloL n) ^ 15 * egloEClock certScheduleBaseActual n j * 25 * C_stk_all * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1) +
          C_join * (1 / (RB2 : ℝ)))
      let C_ex : ℝ := (320000 : ℝ) ^ certScheduleBaseActual.Mstk
      let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
      let C_cv : ℝ := (q.Bstk : ℝ) ^ certScheduleBaseActual.Mstk
      let C_root : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ certScheduleBaseActual.Mstk + 1)) +
        C_ex + 3 * ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W)
      let L_e : ℝ := (egloL n) ^ (3 * q.Mfac) / egloEClock certScheduleBaseActual n j
      (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
        leafExtra + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
        (certScheduleBaseActual.Mstk : ℝ) * (certScheduleBaseActual.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
        conK2Post q / (n : ℝ))
    -- Critical-window hypotheses at `j`:
    (hZLo :
      let hn : 0 < n := (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
      let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r sgn
      (-(stkResWCrit q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j)) < liftPrefixProc Z () j ω)
    (hZHi :
      let hn : 0 < n := (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
      let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r sgn
      liftPrefixProc Z () j ω < 0) :
    let hn : 0 < n := (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) N
    let Z := fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r sgn
    μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω ≤ 0 := by
  intro hn N spec μ ℱ Z
  let p := certScheduleBaseActual
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set k_act := stkResKAct (N := N) q r
  set G := fun k s => stkResPostRawG q hn M_dir RB2 hm D₀ p.Mstk r sgn k s
  have hZId := stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  -- Case 1: Already retired at `k_act` or at/before `j` → `ΔZ_j ≡ 0` on the `ℱ_j`-fiber!
  by_cases hAlreadyRet : stkResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) ∨
      ¬ (j < prefixStop (stkResFullRetireRule (N := N) r) ω)
  · have hZero : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le, if_neg]
      rintro ⟨hNR, hLt⟩
      rcases hAlreadyRet with hR0 | hNotLt
      · apply hNR
        have hEq := agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩ hkActLt.le
        rwa [hEq]
      · apply hNotLt
        have hEqStop : j < prefixStop (stkResFullRetireRule (N := N) r) ω ↔ j < prefixStop (stkResFullRetireRule (N := N) r) ω' :=
          decide_eq_decide.mp (prefixStop_gt_isMeasurable hj.le (stkResFullRetireRule (N := N) r) ω ω' hH.symm)
        exact hEqStop.mpr (Nat.lt_of_succ_lt hLt)
    rw [hZero]
  push Not at hAlreadyRet
  rcases hAlreadyRet with ⟨hNotRetAct, hjLtStop⟩
  have hAllNotRetJ : ∀ m : Fin (j + 1), ¬ stkResRetired r m.1 (ω ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩) := by
    intro m
    have hBad := not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω hjLtStop
      ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩ (Nat.le_of_lt_succ m.2)
    simpa [stkResFullRetireRule, pathPrefix] using hBad
  have hNotRetJ : ¬ stkResRetired r j st := hAllNotRetJ (Fin.last j)
  have hZEqG : liftPrefixProc Z () j ω = G j st := by
    unfold liftPrefixProc Z; rw [dif_pos hj.le]
    exact hZId.2.1 ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hkActLt.le (fun m => hAllNotRetJ m)
  -- Case 2: Some open slot exits strictly before `j + 1` → deterministic retirement at `j + 1` → `ΔZ_j ≡ 0`!
  by_cases hExNext : ∀ i ∈ r.template.nonRootOpenSlots, j + 1 ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i))
  swap
  · push Not at hExNext; rcases hExNext with ⟨i₁, hi₁, hExLt⟩
    have hZero : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le, if_neg]
      rintro ⟨_, hLt⟩
      have hNR := not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω' hLt ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
      apply hNR; unfold stkResFullRetireRule stkResRetired
      exact Or.inr ⟨i₁, hi₁, Or.inr hExLt⟩
    rw [hZero]
  -- Active fiber: `¬ stkResRetired r (j + 1) (stepFromCoins ...) ↔ s.1 ≠ r.root`!
  have hOpenLiveJ : ∀ i ∈ r.template.nonRootOpenSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hNL; exact hNotRetJ (Or.inr ⟨i, hi, Or.inl hNL⟩)
  have hRootNotPl : r.root ∉ st.placed := fun hPl => hNotRetJ (Or.inl hPl)
  have hRetNextIff : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
      stkResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ↔ s.1 = r.root := fun s => by
    unfold stkResRetired stepFromCoins; dsimp only
    constructor
    · rintro (hIn | ⟨i, hi, hNL | hEx⟩)
      · exact ((Finset.mem_insert.mp hIn).resolve_right hRootNotPl).symm
      · exact absurd (hOpenLiveJ i hi) hNL
      · exact absurd hEx (not_lt_of_ge (hExNext i hi))
    · intro h; exact Or.inl (Finset.mem_insert.mpr (Or.inl h.symm))
  have hCondZ_eq : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω =
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        oneStepWeight spec j st s *
          (if s.1 ≠ r.root then G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st else 0) := by
    have hEqFib : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω =
        μ.condExp ℱ j (fun ω' =>
          if ¬ stkResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st
          else 0) ω := by
      rw [← sub_eq_zero, ← stk_condExp_sub μ ℱ j]
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le]
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      have hAtAct : ω' ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩ = ω ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩ :=
        agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩ hkActLt.le
      have hPreNR : ∀ m : Fin (j + 1), ¬ stkResRetired r m.1 (ω' ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩) := fun m => by
        rw [agree_of_pathFiltration_eq hj.le hH ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩ (Nat.le_of_lt_succ m.2)]
        exact hAllNotRetJ m
      have hIff : (¬ stkResRetired r k_act (ω' ⟨k_act, Nat.lt_succ_of_le (stkResKAct_le_N q r)⟩) ∧
            j + 1 < prefixStop (stkResFullRetireRule (N := N) r) ω') ↔
          ¬ stkResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
        rw [hAtAct]; constructor
        · rintro ⟨_, hLt⟩; exact not_rule_of_lt_prefixStop (stkResFullRetireRule (N := N) r) ω' hLt ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
        · intro hNR1; refine ⟨hNotRetAct, lt_prefixStop_of_all_not_rule (stkResFullRetireRule (N := N) r) ω' (j + 1) (Nat.succ_le_of_lt hj) fun m hm => ?_⟩
          by_cases hmJ : m.1 ≤ j
          · exact hPreNR ⟨m.1, Nat.lt_succ_of_le hmJ⟩
          · rw [show m = ⟨j + 1, Nat.succ_lt_succ hj⟩ from Fin.ext (by change m.val = j + 1; omega)]; exact hNR1
      rw [hAtJ]; by_cases hC : ¬ stkResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
      · rw [if_pos (hIff.mpr hC), if_pos hC, sub_self]
      · rw [if_neg (fun h => hC (hIff.mp h)), if_neg hC, sub_self]
    rw [hEqFib, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
      (fun s => if ¬ stkResRetired r (j + 1) s then G (j + 1) s - G j st else 0) ω hFib hNotAb hNonempty]
    refine Finset.sum_congr rfl fun s _ => by congr 1; exact if_congr (not_congr (hRetNextIff s)) rfl rfl
  -- Set up shared constants matching `stkResDev_oneStep_cancel_drift` and `hSmallRemW`!
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set D_R : ℝ := (D : ℝ)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set K_op : ℕ := 2 * p.Mstk + 1
  set K_tot : ℕ := 3 * p.Mstk + 1
  set c_cap : ℝ := 0.45 * certEpsDir
  set L_b1 : ℝ := p.uMax + 1
  set C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
  set C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
  set C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
  set C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
  set C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
  set C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
  set C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
  set C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
  set C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad + ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
  set C_lin : ℝ := ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)
  set C_w : ℝ := max 64 C_stk1
  set C_gbAll : ℝ := 4096 + 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  set C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
    ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
  set C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
  set C_bar1 : ℝ := (q.Bstk : ℝ) ^ (p.Mstk - 1) * (8 : ℝ) ^ 2 +
    2 * conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
  set pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
  set Dm_max : ℕ := K_op * D + K_op
  set c_beta : ℝ := (0.225 * certEpsDir) ^ D
  set errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
  set H_max : ℝ := (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ))
  set prefFac : ℝ := 1 + 7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)))
  set stayErr : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
    ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
      (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))
  set creErr : ℝ := (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
    ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
      (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
  set crossLinErr : ℝ := (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
    ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
      (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))
  set pickErr : ℝ := (p.uMax / (n : ℝ)) * errPick * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
  set detErr : ℝ := C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
  set quadB3Err : ℝ := (K_op : ℝ) * δ_B3_max *
    (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) +
      C_join * (1 / (RB2 : ℝ)))
  set C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
  set C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
  set C_cv : ℝ := (q.Bstk : ℝ) ^ p.Mstk
  set C_root : ℝ := (2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) +
    C_ex + 3 * ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W)
  set L_e : ℝ := (egloL n) ^ (3 * q.Mfac) / egloEClock p n j
  set hExit := stkResHExit hn M_dir RB2 r j
  set hCre := stkResCreateLin r j
  set hPro := stkResPromoLin r j
  set vSc0 := stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j
  set vScEx0 := stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r j
  set fV0 := stkResFV q n r.pathLen j
  set W0 := stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r j
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hVS0 : 0 < vSc0 := stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j
  have hVStoW : vSc0 ≤ L_e * W0 := stkResVScale_le_wCrit_div_eClock (RB2 := RB2) q hn3 hM hDiv80k hMSize hnSize hm hj.le r
  have hLePos : 0 < L_e := div_pos (pow_pos (egloL_pos (by omega : 2 ≤ n)) _) (egloEClock_pos p n j)
  have hW0Pos : 0 < W0 := pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hVStoW) hLePos.le
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  have hBetaAll : ∀ c : PaperRefinedCell p.R0, c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c.band1Band d) := fun c => by
    dsimp only [c_beta]
    rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
    have hΛ0 : 0 ≤ band1CumLoadStep M_dir n j d.1 (c.band1Band d) := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hCap : band1CumLoadStep M_dir n j d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir := by
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c.band1Band d)
      have hMono : band1CumLoadStep M_dir n j d.1 (c.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le) fun _ _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
      rw [h45] at hEnd; exact le_trans hMono hEnd
    exact betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0 hCap
  -- Step 1: Bound the root-pick truncation difference `E[1_{s.1 = r.root} * |G(j+1) - G(j)| | ℱ_j] ≤ (1 / Q_min) * C_root * vSc0`!
  have hB0 := stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm r hj.le
  have hB1 := stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm r (Nat.succ_le_of_lt hj)
  have hVS1Le : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r (j + 1) ≤ vSc0 := stkResVScale_anti (RB2 := RB2) hn3 hm r (Nat.le_succ j)
  have hRootPickBound : ∀ (r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
      IsGoodStkIdx r' → ¬ stkResRetired r' j st → r'.root = r.root →
      ∀ (virt : PaperBand1LineIdx n p.R0 → Bool) (thin : (Fin n × Fin n) → Bool),
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r' (stepFromCoins spec.linePts st r.root virt thin) ≤
        (2 : ℝ) ^ (D * K_op) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := fun r' hG' hNR' hRtEq virt thin => by
    rw [← hRtEq]
    have h1 := stkResRawCount_next_le_of_pick_root (RB2 := RB2) hn hm r' st virt thin spec.linePts
    let F_pl' := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
      (∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet)
    have hSub : F_pl' ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0 =>
        stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
      refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [r'.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk ⟨r'.template.midPlaced, r'.template.region, fun i => siteStateSig st (f i)⟩ rfl]; exact hfG
      · intro i hi0 hP; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
      · intro i hi0 hO; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩), rfl⟩
    have hSum : (F_pl'.card : ℝ) ≤ ∑ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st := by
      simp_rw [stkResRawCount_eq_card_validSet]
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hCardS : ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * K_op) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
      rw [hSig, ← pow_mul]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by have hr : r'.len.val < p.Mstk := r'.len.2; dsimp only [K_op]; omega))
    have hFplBd : (F_pl'.card : ℝ) ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by
      calc (F_pl'.card : ℝ) ≤ ∑ _σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
              C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j :=
            le_trans hSum (Finset.sum_le_sum fun σ _ => by exact hStkAll (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) hG' hNR')
        _ = ((Fintype.card (Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
              (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r' j)); exact this.trans_eq (mul_assoc _ _ _).symm
    exact le_trans h1 hFplBd
  have hAbsRootDeltaG : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 = r.root →
      |G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st| ≤ C_root * vSc0 := fun s hs => by
    set next := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
    have hRawNext0 : 0 ≤ stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next := by
      rw [stkResRawCount_eq_card_validSet]; exact Nat.cast_nonneg _
    have hRawNextLe : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r next ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all * vSc0 := by
      dsimp only [next]; rw [hs]; exact hRootPickBound r hGood hNotRetJ rfl s.2.1 s.2.2
    have hTVNext : 0 ≤ stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next ∧
        stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next ≤
          ((2 : ℝ) ^ (D * K_op) * C_stk_all * (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex) * vSc0 := by
      by_cases hLen : 1 ≤ r.len.1
      · let r_pre := stkResPrefix r hLen
        have hGood_pre : IsGoodStkIdx r_pre := stkResPrefix_isGood hLen hGood
        have hNR_pre : ¬ stkResRetired r_pre j st := by
          rintro (hRt | ⟨i, hi, hBad⟩); · exact hNotRetJ (Or.inl hRt)
          · refine hNotRetJ (Or.inr ⟨⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, ?_, hBad⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2⟩
            have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp [r_pre, stkResPrefix] at hO; split_ifs at hO ⊢ <;> exact hO
        have hPreNext : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre next ≤
            (2 : ℝ) ^ (D * K_op) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
          dsimp only [next]; rw [hs]; exact hRootPickBound r_pre hGood_pre hNR_pre rfl s.2.1 s.2.2
        let last_j : Fin (r.len.1 + 1) := ⟨r.len.1, by omega⟩
        let tailFac : ℝ := (if r.template.midPlaced last_j = true then (1 : ℝ) / (n : ℝ) else 1) *
          (if r.template.midPlaced last_j = false then concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
        have hPrefSc := stkResPrefix_scale_bounds hn3 hR0RB2 hRB2 hm j hj.le r hLen
        have hTailRefLe : ∀ y : Fin n × Fin n,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) (j + 1) ≤
              25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun y => by
          let U := stkResTail1 r hLen y
          have hRef1 := (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk U (j + 1)).2
          have hEx1 := (stkResBarrierExact_le_const_vScale (RB2 := RB2) q hQD hn3 hm U (Nat.succ_le_of_lt hj)).1
          have hAnti := stkResVScale_anti (RB2 := RB2) hn3 hm U (Nat.le_succ j)
          have hVSj : stkResVScale hn M_dir RB2 hm D₀ p.Mstk U j ≤ 25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac :=
            stkResTail1_vScale_le (j := j) hn3 hR0RB2 hRB2 hm r hLen hGood y
          calc stkResVRef hn M_dir RB2 hm D₀ p.Mstk U (j + 1)
              ≤ C_ex * stkResVScale hn M_dir RB2 hm D₀ p.Mstk U (j + 1) := le_trans hRef1 hEx1
            _ ≤ C_ex * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := mul_le_mul_of_nonneg_left (le_trans hAnti hVSj) (by positivity)
            _ = _ := by ring
        unfold stkResTV; rw [dif_pos hLen]
        refine ⟨Finset.sum_nonneg fun g _ => (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk _ (j + 1)).1, ?_⟩
        calc ∑ g ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre next,
                stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (g (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1)
            ≤ ∑ _g ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre next,
                (25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := Finset.sum_le_sum fun g _ => hTailRefLe _
          _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre next * (25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
                rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
          _ ≤ ((2 : ℝ) ^ (D * K_op) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) *
                (25 * C_ex * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
                have hTF0 : 0 ≤ tailFac := by dsimp [tailFac]; refine mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> [exact (Real.exp_pos _).le; norm_num])) (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_right hPreNext (by positivity)
          _ = (2 : ℝ) ^ (D * K_op) * C_stk_all * (25 * C_ex) *
                (((n : ℝ) ^ 2 * Real.log (n : ℝ) * tailFac) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) := by ring
          _ ≤ (2 : ℝ) ^ (D * K_op) * C_stk_all * (25 * C_ex) * (((24 : ℝ) ^ p.Mstk + 1) * vSc0) := by
                exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hPrefSc.2.2) (by positivity)
          _ ≤ ((2 : ℝ) ^ (D * K_op) * C_stk_all * (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex) * vSc0 := by
                have : 0 ≤ C_ex * vSc0 := by positivity
                linarith
      · have hLen0 : r.len.1 = 0 := by omega
        rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0]
        have hRef1 := stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)
        refine ⟨hRef1.1, ?_⟩
        have h1 : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) ≤ C_ex * vSc0 :=
          le_trans (le_trans hRef1.2 hB1.1) (mul_le_mul_of_nonneg_left hVS1Le (by positivity))
        have hExtra : 0 ≤ ((2 : ℝ) ^ (D * K_op) * C_stk_all * (25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1))) * vSc0 := by positivity
        linarith
    have hDevNext : |stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next| ≤
        ((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex) * vSc0 := by
      unfold stkResDev
      exact abs_le.mpr ⟨by linarith [hRawNext0, hTVNext.2], by linarith [hRawNextLe, hTVNext.1]⟩
    have hDevSt : |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st| ≤
        ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W) * vSc0 :=
      le_trans (hStkTrack r hGood hNotRetJ) hB0.2.2
    have hBar0NN : 0 ≤ stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := le_trans (abs_nonneg _) (hStkTrack r hGood hNotRetJ)
    have hBar1NN : 0 ≤ stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) := by
      unfold stkResBarrierExact stkResFV stkCV
      have hB1Pos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
      have hEx1NN : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r (j + 1) :=
        le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)).2
      have hW1Pos : 0 < stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) := by
        have hL1 := stkResVScale_le_wCrit_div_eClock (RB2 := RB2) q hn3 hM hDiv80k hMSize hnSize hm (Nat.succ_le_of_lt hj) r
        exact pos_of_mul_pos_right (lt_of_lt_of_le (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r (j + 1)) hL1)
          (div_nonneg (pow_nonneg (egloL_pos (by omega : 2 ≤ n)).le _) (egloEClock_pos p n (j + 1)).le)
      have := egloEClock_pos p n (j + 1); have := egloL_pos (by omega : 2 ≤ n); positivity
    have hBar1Le : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) ≤
        ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W) * vSc0 :=
      le_trans hB1.2.2 (mul_le_mul_of_nonneg_left hVS1Le (by change 0 ≤ ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W); dsimp [C_cv, C_ex, C_W]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); have := conBeta0Inv_pos; have := egloL_pos (by omega : 2 ≤ n); positivity))
    have hG1 : |G (j + 1) next| ≤
        ((2 : ℝ) ^ (D * K_op) * C_stk_all * (1 + 25 * C_ex * ((24 : ℝ) ^ p.Mstk + 1)) + C_ex +
          ((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W)) * vSc0 := by
      dsimp only [G]; unfold stkResPostRawG
      have hAbsSgn : |(if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next)| =
          |stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next| := by cases sgn <;> simp
      have hT := abs_sub (if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) next)
        (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1))
      rw [hAbsSgn, abs_of_nonneg hBar1NN] at hT; linarith
    have hG0 : |G j st| ≤ 2 * (((egloL n) ^ 15 * C_cv) * (C_ex + 2 * C_W) * vSc0) := by
      dsimp only [G]; unfold stkResPostRawG
      have hAbsSgn : |(if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st)| =
          |stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st| := by cases sgn <;> simp
      have hT := abs_sub (if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st)
        (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)
      rw [hAbsSgn, abs_of_nonneg hBar0NN] at hT; linarith [hB0.2.2]
    dsimp only [C_root]; linarith [abs_sub (G (j + 1) next) (G j st)]
  have hRetProbLe : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if s.1 = r.root then oneStepWeight spec j st s else 0) ≤ 1 / Q_min := by
    refine le_trans (stkRes_oneStep_retire_prob_le hn r st) ?_
    split_ifs with hAct
    · have hP1 : spec.pCell j (paperRefinedCellOfPt hn p.R0 M_dir r.root) ≤ 1 := by
        rw [← spec.hpSum j]
        exact Finset.single_le_sum (fun c hc => spec.hp0 j c hc) hAct
      exact div_le_div₀ zero_le_one hP1 hQPos (hQGe _ hAct)
    · positivity
  have hCondZ_le_G : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω ≤
      μ.condExp ℱ j (fun ω' => G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) ω + (1 / Q_min) * C_root * vSc0 := by
    rw [hCondZ_eq, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj (fun s => G (j + 1) s - G j st) ω hFib hNotAb hNonempty]
    have hDiff : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (if s.1 ≠ r.root then G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st else 0)) -
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st)) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if s.1 = r.root then -(oneStepWeight spec j st s * (G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st)) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by by_cases h : s.1 = r.root <;> simp [h]
    have hBoundDiff : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if s.1 = r.root then -(oneStepWeight spec j st s * (G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st)) else 0) ≤
        (1 / Q_min) * C_root * vSc0 := by
      calc _ ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                if s.1 = r.root then oneStepWeight spec j st s * (C_root * vSc0) else 0 := by
              refine Finset.sum_le_sum fun s _ => ?_
              split_ifs with hs
              · have h1 := (abs_le.mp (hAbsRootDeltaG s hs)).1
                have h2 := mul_le_mul_of_nonneg_left (by linarith : -(G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st) ≤ C_root * vSc0)
                  (oneStepWeight_nonneg spec j st s)
                linarith
              · exact le_rfl
        _ = (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = r.root then oneStepWeight spec j st s else 0) * (C_root * vSc0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        _ ≤ (1 / Q_min) * (C_root * vSc0) :=
              mul_le_mul_of_nonneg_right hRetProbLe (mul_nonneg (by dsimp [C_root, C_cv, C_ex, C_W]; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); have := conBeta0Inv_pos; have := egloL_pos (by omega : 2 ≤ n); positivity) hVS0.le)
        _ = _ := by ring
    linarith
  -- Step 2: Pull `hStepBounds` and `stkResDev_oneStep_cancel_drift`!
  rcases hStepBounds with ⟨hRhoPos, hBetaPos, _, θLogDeriv, hθ0, hRegime, hBarStep⟩
  have hHExitB := stkResHExit_bounds (RB2 := RB2) hn3 hM hDiv80k hMSize hnSize hj.le r
  have hCancel := stkResDev_oneStep_cancel_drift q hM hDiv80k hMSize hn3 hR0RB2 hRB2 hRB2LeR hRLeN
    hm hmRB2LeN hmEq hMicro2RB2CubeEps hRB2Bound hCdeltaQ hnSize hj
    hCstk1 hCstkAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hδB3NN hcQ0 hcBetaPos hε0 hεHalf
    hTolHalf hScaleSum hAreaAll hBetaAll ω hProb hNotAb hDisj hNonempty hNotQ hQGe hColHit hM4 hCone
    hSlackAll hR1Le hSlAll hB3Pt hHS hStk1 hStkAll hStkTrack hPreExt hNotHaz hQSlLo hMomMicro hMomBdy
    r hGood hNotRetJ hkActLt hRhoPos hBetaPos
  -- Step 3: Bound `promoDev` via `stkResDemoteSig_props` + `hStkTrack`!
  let placedMids : Finset (Fin (r.len.1 + 1)) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
  let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
    if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
  let promoDev : ℝ := ∑ i ∈ r.template.nonRootOpenSlots,
    ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
      band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
        stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st
  let creDev : ℝ := ∑ j_mid ∈ placedMids,
    let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
    pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st
  let leafB3Res : ℝ := ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
    ∑ i ∈ stkTailOpenSlots r,
      (band3DelProb spec j st (f i) -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))
  have hPromoBound : |promoDev| ≤ hPro * (fV0 * vScEx0) + 2 * ((r.template.nonRootState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0 := by
    have hProB1 : hPro * (fV0 * vScEx0) = ∑ i ∈ r.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            (fV0 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j) := by
      dsimp only [hPro]; unfold stkResPromoLin; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hD := stkResDemoteSig_props (RB2 := RB2) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j
      rw [(hD.2.2.2.1 (hBetaPos i hi d (Finset.mem_filter.mp hd).2)).2]; ring
    have hEach : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        |stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st| ≤
          fV0 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j + 2 * W0 := fun i hi d hd => by
      have hD := stkResDemoteSig_props (RB2 := RB2) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j
      have hG' : IsGoodStkIdx (stkResDemoteSig r i d) := stkResDemoteSig_isGood hGood i d
      have hNR' : ¬ stkResRetired (stkResDemoteSig r i d) j st := by
        rintro (h1 | ⟨x, hx, hBad⟩); · exact hNotRetJ (Or.inl h1)
        · rw [hD.2.1] at hx; exact hNotRetJ (Or.inr ⟨x, hx, hBad⟩)
      have hTr := hStkTrack (stkResDemoteSig r i d) hG' hNR'
      have hWLe : stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j ≤ W0 := by
        rw [hD.2.2.2.2]
        have hB0Le1 : band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
        have hDen1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) :=
          real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteBeta1Cell_nonneg M_dir n j _ _)).1
            (by linarith [concreteBeta1Cell_nonneg M_dir n j (band3RegionResCell (r.template.region i)) d])
        have hRat1 : band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) /
            (localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) ≤ 1 :=
          (div_le_one (lt_of_lt_of_le zero_lt_one hDen1)).mpr (le_trans hB0Le1 hDen1)
        exact mul_le_of_le_one_left hW0Pos.le hRat1
      unfold stkResBarrierExact at hTr; change |stkResDev _ _ _ _ _ _ _ _ _| ≤ fV0 * _ + 2 * _ at hTr
      linarith
    have hWPart : (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) * (2 * W0)) ≤
        2 * ((r.template.nonRootState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0 := by
      calc _ ≤ ∑ i ∈ r.template.nonRootOpenSlots, ∑ _d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              ((p.Cdir / (n : ℝ)) * (2 * W0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_right (band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hj.le d _) (by positivity)
        _ = (r.template.nonRootState1Count : ℝ) * ((p.Cdir / (n : ℝ)) * (2 * W0)) := by
            unfold Band3PathTemplateRes.nonRootState1Count; simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul]; push_cast; rfl
        _ = _ := by ring
    calc |promoDev| ≤ ∑ i ∈ r.template.nonRootOpenSlots,
            ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
                |stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => by
              rw [abs_mul, abs_of_nonneg (band1BlockTargetRate_nonneg _ _ _ _ _)]))
      _ ≤ ∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              (fV0 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j + 2 * W0) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun d hd =>
            mul_le_mul_of_nonneg_left (hEach i hi d hd) (band1BlockTargetRate_nonneg _ _ _ _ _)
      _ = hPro * (fV0 * vScEx0) +
            ∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) * (2 * W0) := by
          rw [hProB1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ _ := by linarith
  -- Step 4: Bound `creDev` via `stkResUnplace_props` + `hStkTrack` + `conCstatePost` cancellation!
  have hStateWtSum : ∀ c : PaperRefinedCell p.R0,
      (∑ σ : Band1StateSig p.R0,
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) * (concreteBeta1Cell M_dir n j c d + 1)) *
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          band1Beta0Step M_dir n j d.1 (c.band1Band d))) ≤
      (3 * Real.exp (conK1Post q)) ^ D := fun c => by
    let g : PaperBand1DirIdx p.R0 → Bool → ℝ := fun d b =>
      if b = true then localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) * (concreteBeta1Cell M_dir n j c d + 1)
      else band1Beta0Step M_dir n j d.1 (c.band1Band d)
    have hEqProd : ∀ σ : Band1StateSig p.R0,
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) * (concreteBeta1Cell M_dir n j c d + 1)) *
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          band1Beta0Step M_dir n j d.1 (c.band1Band d)) = ∏ d : PaperBand1DirIdx p.R0, g d (σ d) := fun σ => by
      have hPart : (Finset.univ : Finset (PaperBand1DirIdx p.R0)) =
          (Finset.univ.filter fun d => σ d = true) ∪ (Finset.univ.filter fun d => σ d = false) := by
        ext d; simp
      have hDisjS : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = true)
          (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = false) :=
        Finset.disjoint_left.mpr fun d h1 h2 =>
          Bool.noConfusion ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hPart]
      rw [Finset.prod_union hDisjS]; congr 1
      · refine Finset.prod_congr rfl fun d hd => by dsimp [g]; rw [if_pos (Finset.mem_filter.mp hd).2]
      · refine Finset.prod_congr rfl fun d hd => by dsimp [g]; rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]
    simp_rw [hEqProd, ← Fintype.prod_sum]
    rw [show (3 * Real.exp (conK1Post q)) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (3 * Real.exp (conK1Post q)) by rw [Finset.prod_const, Finset.card_univ]]
    refine Finset.prod_le_prod₀ (fun d _ => Finset.sum_nonneg fun b _ => by
      dsimp [g]; split_ifs
      · exact mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteBeta1Cell_nonneg M_dir n j c d])
      · exact (Real.exp_pos _).le) fun d _ => ?_
    rw [Fintype.sum_bool]; dsimp [g]
    have hB1NN : 0 ≤ concreteBeta1Cell M_dir n j c d := concreteBeta1Cell_nonneg M_dir n j c d
    have hB1Le1 : concreteBeta1Cell M_dir n j c d ≤ 1 := by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of
      exact stk_mul_exp_neg_le_one _
    have hB0Le1 : band1Beta0Step M_dir n j d.1 (c.band1Band d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
    have hAmpLe := (localAmp_bounds (conK1Post_pos q).le hLogPos hB1NN).2
    have hExpGe1 : 1 ≤ Real.exp (conK1Post q) := Real.one_le_exp (conK1Post_pos q).le
    have hProdLe : localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) *
        (concreteBeta1Cell M_dir n j c d + 1) ≤ Real.exp (conK1Post q) * 2 :=
      mul_le_mul hAmpLe (by linarith) (by linarith) (Real.exp_pos _).le
    linarith [hProdLe, hB0Le1, hExpGe1]
  have hCstateCancel : (1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta) ≤ conCstatePost q := by
    have hDPos : 1 ≤ D := by
      have h10 : ((1 : ℤ), (0 : ℤ)) ∈ paperBand1DirFinset p.R0 := by
        unfold paperBand1DirFinset
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨(1, 0), h10⟩⟩
    have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hBase1 : 1 ≤ 4 * Real.exp (conK1Post q) / (0.22 * p.epsDir) := by
      have hEq : p.epsDir = certEpsDir := rfl; rw [hEq, one_le_div (by positivity)]
      have : certEpsDir ≤ 1 := by unfold certEpsDir; norm_num
      linarith [Real.one_le_exp (conK1Post_pos q).le]
    have hRat : (1 + errPick) * (3 / 0.225) ^ D ≤ (4 / 0.22) ^ D := by
      have h1 : 1 + errPick ≤ (4 / 0.22) / (3 / 0.225) := by dsimp only [errPick, c_beta, D, p]; linarith [hErrPickLe]
      have hPow : ((4 / 0.22 : ℝ) / (3 / 0.225)) ^ 1 ≤ ((4 / 0.22 : ℝ) / (3 / 0.225)) ^ D := pow_le_pow_right₀ (by norm_num) hDPos
      rw [pow_one, div_pow] at hPow; exact (le_div_iff₀ (by positivity)).mp (le_trans h1 hPow)
    calc (1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta)
        = ((1 + errPick) * (3 / 0.225) ^ D) * (Real.exp (conK1Post q) / certEpsDir) ^ D := by dsimp [c_beta]; rw [mul_pow, mul_pow, div_pow]; ring
      _ ≤ (4 / 0.22) ^ D * (Real.exp (conK1Post q) / certEpsDir) ^ D := mul_le_mul_of_nonneg_right hRat (by positivity)
      _ = (4 * Real.exp (conK1Post q) / (0.22 * p.epsDir)) ^ D := by have hEq : p.epsDir = certEpsDir := rfl; rw [hEq, ← mul_pow]; congr 1; ring
      _ ≤ (4 * Real.exp (conK1Post q) / (0.22 * p.epsDir)) ^ q.D := pow_le_pow_right₀ hBase1 hQD
  have hCreBound : |creDev| ≤ hCre * (fV0 * vScEx0) +
      2 * ((r.template.nonRootPlacedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 +
      (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 := by
    have hCreBi : ∀ g : Fin (2 * (r.len.1 + 1) + 1) → ℝ, ∑ i ∈ r.template.nonRootPlacedSlots, g i = ∑ j_mid ∈ placedMids, g (midSlot j_mid) := fun g =>
      (Finset.sum_bij (fun j_mid _ => midSlot j_mid)
        (fun j_mid hjM => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩, by dsimp [midSlot]; omega⟩)
        (fun j₁ _ j₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))
        (fun i hi => by
          have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hOdd : i.1 % 2 = 1 := by unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hO; exact hO
          refine ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          rwa [show i = midSlot ⟨i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp [midSlot]; omega), Band3PathTemplateRes.isPlaced_midSlot] at hP)
        (fun _ _ => rfl)).symm
    have hCreEq : hCre = ∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀ /
          ((n : ℝ) * concreteRhoCell n j c₀) := hCreBi _
    have hCardPl : placedMids.card = r.template.nonRootPlacedSlots.card := by
      have := hCreBi (fun _ => (1 : ℝ)); simp at this; exact_mod_cast this.symm
    have hPlLeM : (placedMids.card : ℝ) ≤ (p.Mstk : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r.len.2)
    have hEachJ : ∀ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        let ρ₀ := concreteRhoCell n j c₀
        |pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st| ≤
          (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0) +
          2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 +
          (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 := by
      intro j_mid hjM
      set i₀ := midSlot j_mid
      intro c₀ u₀ ρ₀

      set qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
      have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
      have hi₀Pl : i₀ ∈ r.template.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩, by dsimp [i₀, midSlot]; omega⟩
      have hρ0Pos : 0 < ρ₀ := hRhoPos i₀ hi₀Pl
      have hu0NN : 0 ≤ u₀ := unifiedStageCellVelGen_nonneg _ _ _ _ _
      have hu0Le : u₀ ≤ p.uMax := unifiedStageCellVel_le_uMax _ _
      have hErrPickNN : 0 ≤ errPick := by dsimp [errPick]; have := Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5); positivity
      have hFV0NN : 0 ≤ fV0 := by
        dsimp [fV0]; unfold stkResFV stkCV
        have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
        have := egloL_pos (by omega : 2 ≤ n); have := egloEClock_pos p n j; positivity
      have hVScEx0NN : 0 ≤ vScEx0 := le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).2
      by_cases hAct : c₀ ∈ spec.A_cur j
      · have hPropC0 := paperRefinedCell_active_properties hj hAct
        have hC0NE : (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0 := fun h0 =>
          hNonempty c₀ hAct (by rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty])
        have hPickNN : 0 ≤ pickC c₀ := by dsimp [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
        have hPM := (pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
          ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) (hBetaAll c₀) hC0NE).1 hAct
        have hChildTrack : ∀ σ : Band1StateSig p.R0,
            |stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st| ≤
              stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j := fun σ => by
          have hG' : IsGoodStkIdx (stkResUnplace r j_mid σ) := stkResUnplace_isGood hGood j_mid σ
          have hP := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j
          have hNR' : ¬ stkResRetired (stkResUnplace r j_mid σ) j st := by
            rintro (h1 | ⟨x, hx, hxBad⟩); · exact hNotRetJ (Or.inl h1)
            · rw [hP.2.2.1] at hx; rcases Finset.mem_insert.mp hx with rfl | hxO
              · rcases hxBad with hNL | hEx
                · exact hNL hPropC0.2.2.1
                · exact absurd hEx (not_lt_of_ge hPropC0.2.2.2)
              · exact hNotRetJ (Or.inr ⟨x, hxO, hxBad⟩)
          exact hStkTrack _ hG' hNR'
        have hSumVSc : (∑ σ : Band1StateSig p.R0, fV0 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j) =
            ((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0) := by
          have h1 : ∀ σ, fV0 * stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j =
              band1SigProbStep M_dir n j c₀ σ * (((n : ℝ) / ρ₀) * concreteQSlCell hn M_dir RB2 j c₀ * (fV0 * vScEx0)) := fun σ => by
            rw [((stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.1 hρ0Pos).2]; ring
          simp_rw [h1, ← Finset.sum_mul, sum_band1SigProbStep_eq_prod]
          dsimp only [qHat₀]; unfold concreteQHatGen concreteQSlCell band1BetaTotStep; ring
        have hSumW : pickC c₀ * (∑ σ : Band1StateSig p.R0, 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j) ≤
            2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 := by
          have hAmp1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1) :=
            real_one_le_mul_stk (localAmp_bounds (conK1Post_pos q).le hLogPos hρ0Pos.le).1 (by linarith)
          have hEachW : ∀ σ, stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j =
              ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0 := fun σ =>
            (stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.2
          simp_rw [hEachW]
          have hFact : pickC c₀ * (∑ σ : Band1StateSig p.R0, 2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0)) =
              2 * (pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀)) *
                ((∑ σ : Band1StateSig p.R0,
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0 := by
            have hPull : ∀ σ : Band1StateSig p.R0,
                2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                  (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                    (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                      band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                    (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0) =
                (2 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * W0 /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) *
                ((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) := fun σ => by ring
            simp_rw [hPull, ← Finset.mul_sum]; ring
          rw [hFact]
          have hDiv1 : (∑ σ : Band1StateSig p.R0, _) / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1)) ≤
              (3 * Real.exp (conK1Post q)) ^ D :=
            le_trans (div_le_self (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n j c₀ d) zero_le_one))
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hAmp1) (hStateWtSum c₀)
          have hM1 := mul_le_mul hPM.2 hDiv1
            (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun d _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteBeta1Cell_nonneg M_dir n j c₀ d) zero_le_one))
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (zero_le_one.trans hAmp1))
            (mul_nonneg (add_nonneg zero_le_one hErrPickNN) (div_nonneg hu0NN (mul_nonneg hnPos.le hcBetaPos.le)))
          have hM2 : ((1 + errPick) * (u₀ / ((n : ℝ) * c_beta))) * (3 * Real.exp (conK1Post q)) ^ D ≤
              conCstatePost q * p.uMax / (n : ℝ) := by
            have hEq : ((1 + errPick) * (u₀ / ((n : ℝ) * c_beta))) * (3 * Real.exp (conK1Post q)) ^ D =
                ((1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta)) * (u₀ / (n : ℝ)) := by ring
            rw [hEq]
            calc _ ≤ conCstatePost q * (p.uMax / (n : ℝ)) :=
                  mul_le_mul hCstateCancel (div_le_div_of_nonneg_right hu0Le hnPos.le) (by positivity) (conCstatePost_pos q).le
              _ = conCstatePost q * p.uMax / (n : ℝ) := by ring
          have hM12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hM1 hM2) (by norm_num : (0 : ℝ) ≤ 2)) hW0Pos.le
          simp only [mul_assoc] at hM12 ⊢
          exact hM12
        have hPickErr : |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0)| ≤
            (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 := by
          have hInvR := inv_rho_mul_stkResVScaleExact_le_wCrit (RB2 := RB2) q hn3 hm r i₀ hi₀Pl hρ0Pos
          have hFVLe : fV0 * L_e ≤ (egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac) := by
            dsimp only [fV0, L_e, C_cv]; unfold stkResFV stkCV
            have hEPos := egloEClock_pos p n j
            have hB1 : (1 : ℝ) ≤ (q.Bstk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp q.Bstk_pos)
            have hPow : (q.Bstk : ℝ) ^ (p.Mstk - r.pathLen) ≤ (q.Bstk : ℝ) ^ p.Mstk := pow_le_pow_right₀ hB1 (Nat.sub_le _ _)
            rw [mul_assoc _ (egloEClock p n j) _, mul_div_cancel₀ _ hEPos.ne']
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (pow_nonneg (egloL_pos (le_trans (by decide : 2 ≤ 3) hn3)).le 15)) (pow_nonneg (egloL_pos (le_trans (by decide : 2 ≤ 3) hn3)).le (3 * q.Mfac))
            exact hM
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hnPos.le hρ0Pos.le), abs_of_nonneg (mul_nonneg hFV0NN hVScEx0NN)]
          calc |pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)| * ((n : ℝ) / ρ₀) * (fV0 * vScEx0)
              ≤ ((u₀ / ((n : ℝ) ^ 2)) * errPick) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPM.1 (div_nonneg hnPos.le hρ0Pos.le)) (mul_nonneg hFV0NN hVScEx0NN)
            _ = (u₀ / (n : ℝ)) * errPick * fV0 * ((1 / ρ₀) * vScEx0) := by field_simp [hnPos.ne', hρ0Pos.ne'] <;> ring
            _ ≤ (p.uMax / (n : ℝ)) * errPick * fV0 * (L_e * W0) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu0Le hnPos.le) hErrPickNN) hFV0NN)
                  hInvR (mul_nonneg (div_nonneg zero_le_one hρ0Pos.le) hVScEx0NN)
                    (mul_nonneg (mul_nonneg (div_nonneg (zero_le_one.trans p.huMax_ge1) hnPos.le) hErrPickNN) hFV0NN)
            _ = (p.uMax / (n : ℝ)) * errPick * (fV0 * L_e) * W0 := by ring
            _ ≤ (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFVLe (mul_nonneg (div_nonneg (zero_le_one.trans p.huMax_ge1) hnPos.le) hErrPickNN)) hW0Pos.le
        have hId : pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0)) - (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0) =
            (pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0) := by field_simp [hnPos.ne', hρ0Pos.ne'] <;> ring
        calc |pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st|
            ≤ pickC c₀ * ∑ σ : Band1StateSig p.R0, |stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st| := by
              rw [abs_mul, abs_of_nonneg hPickNN]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hPickNN
          _ ≤ pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hChildTrack σ) hPickNN
          _ = pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0)) +
              pickC c₀ * ∑ σ : Band1StateSig p.R0, 2 * stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j := by
              rw [← hSumVSc, ← mul_add, ← Finset.sum_add_distrib]; rfl
          _ ≤ _ := by linarith only [(abs_le.mp hPickErr).2, hId, hSumW]
      · have hP0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
        rw [hP0, zero_mul, abs_zero]
        have hBPos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
        have hCst := conCstatePost_pos q; have huP : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
        have hLP := egloL_pos (by omega : 2 ≤ n); positivity
    calc |creDev| ≤ ∑ j_mid ∈ placedMids,
            |pickC (band3RegionResCell (r.template.region (midSlot j_mid))) *
              ∑ σ : Band1StateSig p.R0, stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j_mid ∈ placedMids,
            ((unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j)
                (band3RegionResCell (r.template.region (midSlot j_mid))) /
                ((n : ℝ) * concreteRhoCell n j (band3RegionResCell (r.template.region (midSlot j_mid))))) * (fV0 * vScEx0) +
              2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 +
              (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0) :=
          Finset.sum_le_sum hEachJ
      _ = hCre * (fV0 * vScEx0) +
          (placedMids.card : ℝ) * (2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0) +
          (placedMids.card : ℝ) * ((p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hCreEq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ hCre * (fV0 * vScEx0) +
          2 * ((r.template.nonRootPlacedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 +
          (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 := by
          rw [hCardPl]
          have hErrPickNN : 0 ≤ errPick := by dsimp [errPick]; have := Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5); positivity
          have hBPos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
          have hM3 := mul_le_mul_of_nonneg_right hPlLeM
            (show 0 ≤ (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 by
              have : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have := egloL_pos (by omega : 2 ≤ n); positivity)
          rw [hCardPl] at hM3
          have hEqA : (r.template.nonRootPlacedSlots.card : ℝ) * (2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0) =
              2 * ((r.template.nonRootPlacedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 := by ring
          have hEqB : (p.Mstk : ℝ) * ((p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0) =
              (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 := by ring
          linarith [hM3, hEqA, hEqB]
  -- Step 5: Assemble `E[ΔG | ℱ_j]`, apply critical-window `-hExit * ΔV`, absorb `(1/8)*p.c0*(ln n/n)*W0` into `2*p.c0*(ln n/n)*W0`, and close with `stkRes_two_regime_drift_nonpos`!!
  set ΔV : ℝ := if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st
  have hCritΔV : fV0 * vScEx0 + W0 < ΔV := by
    have hGeq : liftPrefixProc Z () j ω = ΔV - (fV0 * vScEx0 + 2 * W0) := by
      rw [hZEqG]; dsimp only [G, ΔV, fV0, vScEx0, W0]; unfold stkResPostRawG stkResBarrierExact; rfl
    linarith [hZLo]
  have hExitNeg : (-hExit) * ΔV ≤ -(hExit * (fV0 * vScEx0)) - hExit * W0 := by
    have hM := mul_le_mul_of_nonneg_left hCritΔV.le hHExitB.1
    have hEq : hExit * (fV0 * vScEx0 + W0) = hExit * (fV0 * vScEx0) + hExit * W0 := by ring
    have hEq2 : (-hExit) * ΔV = -(hExit * ΔV) := by ring
    linarith [hM, hEq, hEq2]
  have hExitW : hExit * W0 ≤ ((r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0 := by
    have h1 := mul_le_mul_of_nonneg_right hHExitB.2 hW0Pos.le
    have hEq : (r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) * W0 =
        ((r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0 := by ring
    linarith
  have hCondG : μ.condExp ℱ j (fun ω' => G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) ω =
      (if sgn then μ.condExp ℱ j (fun ω' => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω
        else -(μ.condExp ℱ j (fun ω' => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω)) -
      (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) := by
    have hC := μ.condExp_const ℱ j (-(stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j)) ω hFib
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) =
          fun ω' => (-1 : ℝ) * (stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) +
            -(stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) := by
        funext ω'; dsimp only [G]; unfold stkResPostRawG; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rw [hFun, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, hC]; ring
    · simp only [↓reduceIte]
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) =
          fun ω' => (stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) +
            -(stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j) := by
        funext ω'; dsimp only [G]; unfold stkResPostRawG; simp only [↓reduceIte]; ring
      rw [hFun, μ.condExp_add ℱ j, hC]; ring
  have hSignedCancel :
      (if sgn then μ.condExp ℱ j (fun ω' => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω
        else -(μ.condExp ℱ j (fun ω' => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω)) ≤
      -hExit * ΔV + |promoDev| + |creDev| + |leafB3Res| +
        (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) * vSc0 := by
    have hCancel' : |μ.condExp ℱ j (fun ω' =>
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω -
        (-hExit * stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st + promoDev + creDev - leafB3Res)| ≤
        (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) * vSc0 := hCancel
    have hAbs := abs_le.mp hCancel'
    have hProA := abs_le.mp (le_refl |promoDev|); have hCreA := abs_le.mp (le_refl |creDev|); have hLeafA := abs_le.mp (le_refl |leafB3Res|)
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, ΔV] <;>
      linarith only [hAbs.1, hAbs.2, hProA.1, hProA.2, hCreA.1, hCreA.2, hLeafA.1, hLeafA.2]
  have hW0Eq : W0 = (conBeta0Inv * stkResPostGV q r j) * vScEx0 := by
    dsimp only [W0, vScEx0]; unfold stkResWCrit
    rw [stkResPostGVVScaleExact_eq_mul q hn M_dir RB2 hm D₀ p.Mstk r j hRhoPos hBetaPos]; ring
  have hDrift := stkRes_two_regime_drift_nonpos q
    (eV := r.template.nonRootPlacedSlots.card) (oV := r.template.nonRootOpenSlots.card) (s1V := r.template.nonRootState1Count)
    (stkRes_fac_le_Mfac q hQD r).1 (stkRes_fac_le_Mfac q hQD r).2
    (fV := fV0) (vScaleExact := vScEx0) (gEff := conBeta0Inv * stkResPostGV q r j)
    (ln_n := Real.log (n : ℝ)) (θLogDeriv := θLogDeriv)
    (remF := (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0)
    (remW := (conK2Post q / (n : ℝ)) * W0)
    (nR := (n : ℝ)) hnPos
    (by dsimp [fV0]; unfold stkResFV stkCV; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); have := egloL_pos (by omega : 2 ≤ n); have := egloEClock_pos p n j; positivity)
    (le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).2)
    (mul_nonneg conBeta0Inv_pos.le (by
      unfold stkResPostGV stkCV
      have : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
      have hL := egloL_pos (by omega : 2 ≤ n); have hE := egloEClock_pos p n j
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hE.le) (Real.rpow_nonneg hL.le _)) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg zero_le_one (div_nonneg zero_le_one (hRhoPos i hi).le))))
        (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg zero_le_one (div_nonneg zero_le_one (hBetaPos i hi d (Finset.mem_filter.mp hd).2).le)))))
    hLogGe1 hθ0
    (by
      have hNN : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 := by
        have hf0 : 0 ≤ fV0 := by dsimp [fV0]; unfold stkResFV stkCV; have : (0 : ℝ) < (q.Bstk : ℝ) := (by exact_mod_cast q.Bstk_pos); have := egloL_pos (by omega : 2 ≤ n); have := egloEClock_pos p n j; positivity
        have hv0 := le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).2
        have := p.c0_pos; positivity
      linarith)
    (by rw [← hW0Eq]) hRegime
  -- Convert all `vSc0` remainders to `L_e * W0` and match `hSmallRemW`!
  have hCoeffNN : 0 ≤ prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
      leafExtra + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root := by
    have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hErrPickNN : 0 ≤ errPick := by dsimp [errPick]; have := Real.rpow_nonneg (egloEClock_pos p n j).le ((6 : ℝ) / 5); positivity
    have hBPos : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
    have hPsi : 0 ≤ conPsiEff := by linarith [conPsiEff_ge_two]
    have hLip : 0 ≤ certAlphaDiscStepLip := by unfold certAlphaDiscStepLip; norm_num
    have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
    have huPos := lt_of_lt_of_le zero_lt_one p.huMax_ge1; have hC0Pos := p.C0_pos; have hEtaPos := p.eta1_pos
    have hCdirPos := p.Cdir_pos; have hLPos := egloL_pos (by omega : 2 ≤ n); have hEPos := egloEClock_pos p n j
    have hB0I := conBeta0Inv_pos
    have hPref0 : 0 ≤ prefFac := by dsimp [prefFac, C_lin, C_bStep, C_metz, C_stepB, C_e1, L_b1, c_cap, C_deltaQ]; positivity
    have hStay0 : 0 ≤ stayErr := by dsimp [stayErr, pairCap, H_max]; positivity
    have hCre0 : 0 ≤ creErr := by dsimp [creErr, C_self, C_gbAll]; positivity
    have hCross0 : 0 ≤ crossLinErr := by dsimp [crossLinErr, C_lin, C_bStep, C_metz, C_stepB, C_e1, L_b1, c_cap, C_deltaQ, H_max]; positivity
    have hPick0 : 0 ≤ pickErr := by dsimp [pickErr]; positivity
    have hDet0 : 0 ≤ detErr := by dsimp [detErr, C_PQB, C_Qquad, C_Q1, C_Bquad, C_bStep, C_metz, C_stepB, C_e1, L_b1, c_cap, C_deltaQ]; positivity
    have hQuad0 : 0 ≤ quadB3Err := by dsimp [quadB3Err, C_bar1, C_join]; positivity
    have hRoot0 : 0 ≤ C_root := by dsimp [C_root, C_cv, C_ex, C_W]; positivity
    positivity
  have hRemWBound :
      (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
        leafExtra + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * vSc0 +
      (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) * W0 +
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0 ≤
      (conK2Post q / (n : ℝ)) * W0 := by
    have h1 := mul_le_mul_of_nonneg_left hVStoW hCoeffNN
    have hSmallRemW' :
        (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
          leafExtra + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * L_e +
          (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ 15 * C_cv * (egloL n) ^ (3 * q.Mfac)) +
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
        conK2Post q / (n : ℝ) := hSmallRemW
    have h2 := mul_le_mul_of_nonneg_right hSmallRemW' hW0Pos.le
    have hDistW : ∀ a l b c w : ℝ, (a * l + b + c) * w = a * (l * w) + b * w + c * w := fun _ _ _ _ _ => by ring
    rw [hDistW] at h2; linarith [h1, h2]
  -- Note the `2 * p.c0 * (ln n / n) * W0` in `hBarStep` absorbs `(1/8) * p.c0 * (ln n / n) * W0` from `hLeafB3`!
  have hLeafWAbsorb : (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W0) ≤
      2 * (p.c0 * Real.log (n : ℝ)) / (n : ℝ) * W0 := by
    have h0 : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * W0 := by have := p.c0_pos; positivity
    have hEq1 : (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W0) = (1 / 8 : ℝ) * (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * W0) := by ring
    have hEq2 : 2 * (p.c0 * Real.log (n : ℝ)) / (n : ℝ) * W0 = 2 * (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * W0) := by ring
    rw [hEq1, hEq2]; linarith
  have hLeafSplit : |leafB3Res| ≤
      (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 +
      (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W0) +
      leafExtra * vSc0 := by
    have h1 : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j = fV0 * vScEx0 + 2 * W0 := rfl
    have hLeafB3' : |leafB3Res| ≤ (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) *
        stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j + leafExtra * vSc0 := hLeafB3
    rw [h1] at hLeafB3'
    have hDistL : (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (fV0 * vScEx0 + 2 * W0) =
        (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 +
        (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * (2 * W0) := by ring
    linarith [hLeafB3', hDistL]
  have hBarSplit :
      (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
        (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) =
      p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 - hExit * (fV0 * vScEx0) +
        hCre * (fV0 * vScEx0) + hPro * (fV0 * vScEx0) +
        2 * (p.c0 * Real.log (n : ℝ)) / (n : ℝ) * W0 +
        (2 * θLogDeriv / (n : ℝ)) * W0 +
        ((2 * conK2Post q - 2 * (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ)) * W0 -
        2 * (hExit * W0) -
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 -
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0 := by ring
  have hDriftSplit :
      -(p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0) +
        (((r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ))
          - 2 * θLogDeriv / (n : ℝ)
          - (2 * conK2Post q - 2 * (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ)
          + 2 * ((r.template.nonRootPlacedSlots.card : ℝ) * conCstatePost q * p.uMax +
              (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ)) * W0 +
        (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 +
        (conK2Post q / (n : ℝ)) * W0 =
      -(p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0) +
        ((r.template.nonRootOpenSlots.card : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0 -
        (2 * θLogDeriv / (n : ℝ)) * W0 -
        ((2 * conK2Post q - 2 * (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ)) * W0 +
        2 * ((r.template.nonRootPlacedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 +
        2 * ((r.template.nonRootState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0 +
        (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0 +
        (conK2Post q / (n : ℝ)) * W0 := by ring
  have hRemSplit :
      (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err +
        leafExtra + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) + (1 / Q_min) * C_root) * vSc0 =
      (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) * vSc0 +
        leafExtra * vSc0 + C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 +
        (1 / Q_min) * C_root * vSc0 := by ring
  have hBarStep' :
      (p.c0 * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
        (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.template.nonRootState1Count : ℝ) * p.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
      stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := hBarStep
  rw [hBarSplit] at hBarStep'
  rw [← hW0Eq] at hDrift
  dsimp only at hDrift
  erw [hDriftSplit] at hDrift
  rw [hRemSplit] at hRemWBound
  linarith only [hCondZ_le_G, hCondG, hSignedCancel, hExitNeg, hExitW, hPromoBound, hCreBound, hLeafSplit, hLeafWAbsorb, hBarStep', hRemWBound, hDrift]

end NoThreeInLine.Closure
