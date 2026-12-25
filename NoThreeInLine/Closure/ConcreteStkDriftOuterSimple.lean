import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 10500000 in
/-- **SIMPLE-LEAF FAR-END BAND-3 RESIDUAL BOUND (`stkRes_lastSlot_b3Res_simple_le`)**:
    For ANY `IsGoodStkIdx r` with `r.len.1 + 1 < p.Mstk` and `¬ stkResRetired r j st`, bounds
    `|∑ f ∈ Valid(r, st), Δ_B3(f (Fin.last _))|` by `(1 / 32) * p.c0 * (ln n / n) * stkResBarrierExact q r j`
    plus negligible `selfHit + refErr + BadJoin_ext` errors! -/
theorem stkRes_lastSlot_b3Res_simple_le
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hNumCells : (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card ≤ q.numCells)
    {n RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all c_Q ε_area : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2)
    (hErrLe1 : 2 * ε_area + (6 / (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) *
      c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1)
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      (1 / 2 : ℝ) * (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
    (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir u ∈
      paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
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
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref (Fin.last j)))
    (hInvSt : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q ⟨j, Nat.lt_succ_of_le hj.le⟩ pref)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (pref (Fin.last j)) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (pref (Fin.last j)) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hStkTrack : StkTrackAt q (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLt : r.len.1 + 1 < certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (pref (Fin.last j))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
    let C_w : ℝ := max 64 C_stk1
    let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
    let simpleErr : ℝ :=
      C_stk_all * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
        errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) +
      (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))
    |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
      (band3DelProb spec j st (f (Fin.last (2 * (r.len.1 + 1)))) -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (Fin.last (2 * (r.len.1 + 1)))) *
          (Real.log (n : ℝ) / (n : ℝ)))| ≤
      (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j +
        simpleErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn spec st D K_ref c_beta errPick C_w C_join simpleErr
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcBetaPos : 0 < c_beta := by dsimp [c_beta]; unfold certEpsDir; positivity
  have hErrPick0 : 0 ≤ errPick := by dsimp [errPick]; have := egloEClock_pos p n j; positivity
  have hBetaLo : ∀ c₂ : PaperRefinedCell p.R0, c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₂.band1Band d) := fun c₂ => by
    dsimp [c_beta]; rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
    exact Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => (band1BetaTotStep_bounds_all hn hM hDiv80k hMSize hnSize hj.le d _).1
  let pickC : PaperRefinedCell p.R0 → ℝ := fun c₂ =>
    if c₂ ∈ spec.A_cur j then spec.pCell j c₂ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ) else 0
  have hActiveFin : spec.A_cur j ⊆ paperRefinedCellFinset p.R0 M_dir := fun c₂ hc₂ => (paperRefinedCell_active_properties hj hc₂).1
  have hPickProps : ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
      0 ≤ pickC c₂ ∧
      pickC c₂ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₂) ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) ∧
      (c₂ ∈ spec.A_cur j → (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 →
        |pickC c₂ * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
            hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂ -
          unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ / ((n : ℝ) ^ 2)| ≤
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ / ((n : ℝ) ^ 2)) * errPick) ∧
      (c₂ ∉ spec.A_cur j → (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0 →
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ = 0) := fun c₂ hc₂Fin => by
    by_cases hNE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0
    · have hP := pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
        ⟨j, Nat.lt_succ_of_le hj.le⟩ hj pref hNotQ hTolHalf c₂ (hAreaAll c₂) (hBetaLo c₂) hNE
      refine ⟨by dsimp [pickC]; split_ifs with hA <;> [exact div_nonneg (spec.hp0 j c₂ hA) (Nat.cast_nonneg _); exact le_rfl],
        ?_, fun hAct _ => (hP.1 hAct).1, fun hNAct _ => (hP.2 hNAct hc₂Fin).2⟩
      by_cases hAct : c₂ ∈ spec.A_cur j
      · have hULe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ ≤ p.uMax :=
          unifiedStageCellVel_le_uMax _ _
        have hErr1 : errPick ≤ 1 := hErrLe1
        exact le_trans (hP.1 hAct).2 (mul_le_mul (by linarith) (div_le_div_of_nonneg_right hULe (by positivity))
          (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (by positivity)) (by norm_num))
      · have hP0 : pickC c₂ = 0 := by dsimp [pickC]; rw [if_neg hAct]
        rw [hP0, zero_mul]; have := p.huMax_ge1; positivity
    · push Not at hNE
      have hP0 : pickC c₂ = 0 := by
        dsimp only [pickC]; split_ifs with hA
        · have hEmp : paperRefinedCellPts hn p.R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hNE
          rw [hEmp, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, div_zero]
        · rfl
      refine ⟨by rw [hP0], by rw [hP0, zero_mul]; have := p.huMax_ge1; positivity,
        fun _ hN => absurd hNE hN, fun _ hN => absurd hNE hN⟩
  -- For EVERY `f ∈ Valid(r, st)`, `y := f (Fin.last _) ∈ st.openSet`: decompose `Δ_B3(y)` into `selfHit(y) + childDiff(y) + refErr(y)`!
  let yOf : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → Fin n × Fin n := fun f => f (Fin.last (2 * (r.len.1 + 1)))
  have hyOpen : ∀ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, yOf f ∈ st.openSet := fun f hf => by
    have hL0 : (Fin.last (2 * (r.len.1 + 1))).1 ≠ 0 := by dsimp [Fin.last]; omega
    have hEv : r.template.isPlaced (Fin.last (2 * (r.len.1 + 1))) = false := by unfold Band3PathTemplateRes.isPlaced; simp [Fin.last]
    exact ((Finset.mem_filter.mp hf).2.2 _ hL0 hEv).1
  let selfHit : Fin n × Fin n → ℝ := fun y =>
    ∑ c₂ ∈ spec.A_cur j, pickC c₂ * (if y ∈ band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0)
  let r1Of : Fin n × Fin n → {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir} →
      {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir} → Band1StateSig p.R0 →
      StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk := fun y c₁ c₂ σ₂ =>
    stkResDepth1PlacedIdx (M_stk := p.Mstk) (by have := p.Mstk_ge_20; omega) y c₁ (Sum.inl c₂, none) σ₂
  let refErr : Fin n × Fin n → ℝ := fun y =>
    (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
      ∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) -
    concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j y * (Real.log (n : ℝ) / (n : ℝ))
  have hDecompPt : ∀ y ∈ st.openSet,
      (band3DelProb spec j st y -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j y * (Real.log (n : ℝ) / (n : ℝ))) =
      selfHit y +
      (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
        ∑ σ₂ : Band1StateSig p.R0,
          (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
           stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) +
      refErr y := fun y hyO => by
    have hB3Eq : band3DelProb spec j st y =
        ∑ c₂ ∈ spec.A_cur j, pickC c₂ * ((band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) := by
      unfold band3DelProb realHitProb; refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      dsimp only [pickC]; rw [if_pos hc₂]
      change (if (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card = 0 then 0
        else spec.pCell j c₂ * (((band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) /
          ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂).card : ℝ))) = _
      split_ifs with h0
      · rw [h0, Nat.cast_zero, div_zero, zero_mul]
      · ring
    have hPerAct : ∀ (c₂ : PaperRefinedCell p.R0) (hc₂ : c₂ ∈ spec.A_cur j),
        ((band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂)).card : ℝ) =
        (if y ∈ band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0) +
        ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂, hActiveFin hc₂⟩ σ₂) st := fun c₂ hc₂ => by
      have hK := band3KillerSet_card_eq_self_add_sum_stkY hn p.R0 M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)
        p.C0 p.uMax p.eta1 st hInv1 hInvSt hCover hyO ⟨c₂, hActiveFin hc₂⟩
      rw [hK]; congr 1; refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [stkRawCount_depth1_eq_band3CollinearPairs, stkResRawCount_depth1Placed_eq_band3CollinearPairs hn p.R0 M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)]; rfl
    have hB3Split : band3DelProb spec j st y = selfHit y +
        ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st := by
      rw [hB3Eq, ← Finset.sum_attach (spec.A_cur j)]
      have h1 : ∀ c₂ ∈ (spec.A_cur j).attach,
          pickC c₂.1 * ((band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂.1)).card : ℝ) =
          pickC c₂.1 * (if y ∈ band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂.1) then (1 : ℝ) else 0) +
          pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st := fun c₂ _ => by
        rw [hPerAct c₂.1 c₂.2, mul_add]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]; congr 1
      exact Finset.sum_attach (spec.A_cur j) (fun c₂ => pickC c₂ * (if y ∈ band3KillerSet spec st y ∩ (st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₂) then (1 : ℝ) else 0))
    have hDiffS : (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) =
        (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st) -
        (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          ∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [hB3Split, hDiffS]; dsimp only [refErr]; ring
  -- Pointwise bounds on `|selfHit y|` and `|refErr y|`:
  have hSelfPt : ∀ y, |selfHit y| ≤ (2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := fun y => by
    have hNN : 0 ≤ selfHit y := Finset.sum_nonneg fun c₂ hc₂ => mul_nonneg (hPickProps c₂ (hActiveFin hc₂)).1 (by split_ifs <;> norm_num)
    rw [abs_of_nonneg hNN]; let c_y := paperRefinedCellOfPt hn p.R0 M_dir y
    have hLe : selfHit y ≤ if c_y ∈ spec.A_cur j then pickC c_y else 0 := by
      by_cases hIn : c_y ∈ spec.A_cur j
      · rw [if_pos hIn]
        calc selfHit y ≤ ∑ c₂ ∈ spec.A_cur j, if c₂ = c_y then pickC c₂ else 0 := Finset.sum_le_sum fun c₂ hc₂ => by
              split_ifs with h1 h2 h2
              · linarith
              · exact absurd ((Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2).2.symm) h2
              · linarith [(hPickProps c₂ (hActiveFin hc₂)).1]
              · linarith
          _ = pickC c_y := by rw [Finset.sum_ite_eq', if_pos hIn]
      · rw [if_neg hIn]; exact le_of_eq (Finset.sum_eq_zero fun c₂ hc₂ => by
          rw [if_neg, mul_zero]; intro h1
          have hEqC : c₂ = c_y := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2).2.symm
          exact hIn (hEqC ▸ hc₂))
    refine le_trans hLe ?_; split_ifs with hIn
    · have hProp := paperRefinedCell_active_properties hj hIn
      have hPQ := (hPickProps c_y hProp.1).2.1
      have hQLo := hQSlLo c_y hProp.2.2.1 hProp.2.2.2
      have hDenGe : (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j c_y := by
        have hEq : (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + -(1 - (96 / 100 : ℝ) * certEps0)) := (Real.rpow_add hnPos _ _).symm
            _ = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by congr 1; ring
        exact hEq ▸ mul_le_mul_of_nonneg_left hQLo hnPos.le
      calc pickC c_y ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) / ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c_y) :=
            (le_div_iff₀ (mul_pos hnPos (Real.exp_pos _))).mpr hPQ
        _ ≤ 2 * (p.uMax / ((n : ℝ) * c_beta)) / (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
            div_le_div_of_nonneg_left (by have := p.huMax_ge1; positivity) (Real.rpow_pos_of_pos hnPos _) hDenGe
        _ = (2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) := by
            rw [Real.rpow_neg hnPos.le, Real.rpow_add hnPos, Real.rpow_one]; field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
    · have := p.huMax_ge1; positivity
  have hRefPt : ∀ y, |refErr y| ≤ errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) := fun y => by
    have hRefEq : ∀ c₂ : {c // c ∈ spec.A_cur j},
        (∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) =
        concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
            hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) := fun c₂ => by
      have hEachC1 : ∀ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
          (∑ σ₂ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) =
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
              hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 *
            ((concreteRhoCell n j c₁.1 / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁.1) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun c₁ => by
        have hV : ∀ σ₂, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j =
            band1SigProbStep M_dir n j c₂.1 σ₂ * (concreteQSlCell hn M_dir RB2 j c₂.1 * (concreteRhoCell n j c₁.1 / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁.1) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun σ₂ => by
          dsimp only [r1Of]
          rw [stkResVRef_depth1Placed_eq hn M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)]
          simp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell]; ring
        have hQEq : (∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₂.1.band1Band d)) *
              concreteQSlCell hn M_dir RB2 j c₂.1 =
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
              hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 := rfl
        simp_rw [hV]; rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod, ← hQEq]; ring
      simp_rw [hEachC1, ← Finset.mul_sum]; congr 1
      exact Finset.sum_coe_sort (paperRefinedCellFinset p.R0 M_dir) (fun c₁ => (concreteRhoCell n j c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ))
    have hAlphaEq : concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j y * (Real.log (n : ℝ) / (n : ℝ)) =
        ∑ c₂ ∈ (spec.A_cur j).attach,
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂.1 / ((n : ℝ) ^ 2)) *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ) := by
      rw [Finset.sum_attach (spec.A_cur j) (fun c₂ =>
        (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ / ((n : ℝ) ^ 2)) *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ))]
      have hCol := concreteAlphaDiscDerivGen_mul_log_div_eq (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 2 ≤ n) p.R0 M_dir RB2 j y
      rw [hCol, Finset.mul_sum]
      have hEach : ∀ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
          (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ *
            concreteRhoCell n j c₁ * (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ)) =
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ / ((n : ℝ) ^ 2)) *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) := fun c₂ _ => by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [show (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ) =
            (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂) : ℝ) by
          exact_mod_cast band3CollinearPairs_symm RB2 y _ _]; ring
      change (∑ c₂ ∈ paperRefinedCellFinset p.R0 M_dir,
          (1 / ((n : ℝ) ^ 3)) * (∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir,
            unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂ *
            concreteRhoCell n j c₁ * (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₂) (paperRefinedCellPts hn p.R0 M_dir c₁) : ℝ))) = _
      rw [Finset.sum_congr rfl hEach]; symm; refine Finset.sum_subset hActiveFin fun c₂ hc₂Fin hc₂NotAct => ?_
      by_cases hNE : (paperRefinedCellPts hn p.R0 M_dir c₂).card ≠ 0
      · rw [(hPickProps c₂ hc₂Fin).2.2.2 hc₂NotAct hNE]; simp
      · push Not at hNE; rw [Finset.card_eq_zero.mp hNE]; simp [band3CollinearPairs]
    have hSumRef : (∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) =
        ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
              hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) :=
      Finset.sum_congr rfl fun c₂ _ => by rw [hRefEq c₂]
    dsimp only [refErr]; rw [hSumRef, hAlphaEq, ← Finset.sum_sub_distrib]
    have hPerC2 : ∀ c₂ ∈ (spec.A_cur j).attach,
        |pickC c₂.1 * (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
              hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) -
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂.1 / ((n : ℝ) ^ 2)) *
            ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
              (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)| ≤
        errPick * ((unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂.1 / ((n : ℝ) ^ 2)) *
          ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
            (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)) := fun c₂ _ => by
      set S := ∑ c₁ ∈ paperRefinedCellFinset p.R0 M_dir, (concreteRhoCell n j c₁ / (n : ℝ)) *
        (band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) : ℝ)
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun c₁ _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le) (Nat.cast_nonneg _)
      have hEq : pickC c₂.1 * (concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
            hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 * S) -
          (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂.1 / ((n : ℝ) ^ 2)) * S =
          (pickC c₂.1 * concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n)
            hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₂.1 -
           unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₂.1 / ((n : ℝ) ^ 2)) * S := by ring
      rw [hEq, abs_mul, abs_of_nonneg hS0]
      by_cases hCNE : (paperRefinedCellPts hn p.R0 M_dir c₂.1).card ≠ 0
      · have h1 := mul_le_mul_of_nonneg_right ((hPickProps c₂.1 (hActiveFin c₂.2)).2.2.1 c₂.2 hCNE) hS0; linarith
      · push Not at hCNE
        have hSZero : S = 0 := Finset.sum_eq_zero fun c₁ _ => by
          have hEmp : paperRefinedCellPts hn p.R0 M_dir c₂.1 = ∅ := Finset.card_eq_zero.mp hCNE
          have hB0 : band3CollinearPairs RB2 y (paperRefinedCellPts hn p.R0 M_dir c₁) (paperRefinedCellPts hn p.R0 M_dir c₂.1) = 0 := by
            rw [hEmp]; unfold band3CollinearPairs; simp
          rw [hB0, Nat.cast_zero, mul_zero]
        rw [hSZero, mul_zero, mul_zero, mul_zero]
    calc _ ≤ ∑ c₂ ∈ (spec.A_cur j).attach, _ := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerC2)
      _ = errPick * (concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j y * (Real.log (n : ℝ) / (n : ℝ))) := by rw [← Finset.mul_sum, ← hAlphaEq]
      _ ≤ errPick * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (concreteAlphaDiscDerivGen_le_const hn3 p.R0 M_dir RB2 hj.le y) (by positivity)) hErrPick0
      _ = _ := by ring
  -- Main child-stacking term: swap sum over `f ∈ Valid(r, st)` inside `(c₂, c₁, σ₂)` and link to `stkResExtendChild`!
  have hChildSumBd : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
        ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)| ≤
      (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j +
      ((K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hExtP := stkResExtendChild_props q hQD hCgeo hn3 hM hDiv80k hMSize hnSize hNumCells hRB2 hR0RB2 hm hj.le r hLt
    have hSwap : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
            ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
              (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
               stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) =
        ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
              (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
               stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    rw [hSwap]
    -- For each `(c₂, c₁, σ₂)`, link the inner `f`-sum directly to `r_ext := stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂`!
    have hPerChild : ∀ c₂ ∈ (spec.A_cur j).attach,
        ∀ (c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}) (σ₂ : Band1StateSig p.R0),
        let c₂' : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir} := ⟨c₂.1, hActiveFin c₂.2⟩
        let r_ext := stkResExtendChild r hLt c₁ c₂' σ₂
        |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ c₂' σ₂) st -
           stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ c₂' σ₂) j)| ≤
        stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r_ext j +
        C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_ext j := fun c₂ _ c₁ σ₂ => by
      intro c₂' r_ext
      have hLenExt : 1 ≤ r_ext.len.1 := by dsimp [r_ext, stkResExtendChild]; omega
      have hPreExtEq : stkResPrefix r_ext hLenExt = r := by
        dsimp only [r_ext]
        cases r with
        | mk rt ln tm =>
          unfold stkResPrefix stkResExtendChild; dsimp only
          congr 1; congr 1
          · funext x; exact dif_pos x.2
          · funext x; exact dif_pos x.2
          · funext x; exact dif_pos x.2
      have hTailEqRaw : ∀ y, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ c₂' σ₂) st =
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt y) st := fun y => by
        have hGeo : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ c₂' σ₂) =
            stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt y) := by
          ext g
          have hRegEq : ∀ x : Fin 3, x.1 ≠ 0 → (r1Of y c₁ c₂' σ₂).template.region x = (stkResTail1 r_ext hLenExt y).template.region x := fun x hx0 => by
            have hx3 : x.1 < 3 := x.2
            rcases (by omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
            · simp [r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h1]
            · simp [r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h2]
          refine ⟨fun hg => stkP3_mem_stkGeoRealizationsRes_iff.mpr ?_, fun hg => stkP3_mem_stkGeoRealizationsRes_iff.mpr ?_⟩
          · rcases stkP3_mem_stkGeoRealizationsRes_iff.mp hg with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, fun x hx0 => (congrArg (fun R => g x ∈ band3RegionResPts hn p.R0 M_dir hm D₀ R) (hRegEq ⟨x.1, x.2⟩ hx0)).mp (h3 x hx0), h4, h5, h6⟩
          · rcases stkP3_mem_stkGeoRealizationsRes_iff.mp hg with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, fun x hx0 => (congrArg (fun R => g x ∈ band3RegionResPts hn p.R0 M_dir hm D₀ R) (hRegEq ⟨x.1, x.2⟩ hx0)).mpr (h3 x hx0), h4, h5, h6⟩
        unfold stkResRawCount; rw [hGeo]; refine Finset.sum_congr rfl fun g _ => if_congr ?_ rfl rfl
        have hPl : ∀ x : Fin 3, x.1 ≠ 0 → (r1Of y c₁ c₂' σ₂).template.isPlaced x = (stkResTail1 r_ext hLenExt y).template.isPlaced x := fun x hx0 => by
          have hx3 : x.1 < 3 := x.2
          rcases (by omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
          · simp [Band3PathTemplateRes.isPlaced, r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h1]
          · simp [Band3PathTemplateRes.isPlaced, r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h2]
        have hSig : ∀ x : Fin 3, x.1 ≠ 0 → (r1Of y c₁ c₂' σ₂).template.sig x = (stkResTail1 r_ext hLenExt y).template.sig x := fun x hx0 => by
          have hx3 : x.1 < 3 := x.2
          rcases (by omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
          · simp [r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h1]
          · simp [r1Of, stkResDepth1PlacedIdx, stkResTail1, r_ext, stkResExtendChild, h2]
        unfold IsStkStateValidRes; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun x hx0 hP => h1 x hx0 ?_, fun x hx0 hO => ?_⟩
        · rwa [hPl x hx0]
        · have h := h2 x hx0 (by rwa [hPl x hx0]); exact ⟨h.1, by rw [← hSig x hx0]; exact h.2⟩
        · rwa [← hPl x hx0]
        · have h := h2 x hx0 (by rwa [← hPl x hx0]); exact ⟨h.1, by rw [hSig x hx0]; exact h.2⟩
      have hTailEqVRef : ∀ y, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of y c₁ c₂' σ₂) j =
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt y) j := fun y => by
        dsimp only [r1Of]
        rw [stkResVRef_depth1Placed_eq hn M_dir RB2 hR0RB2 hm (by have := p.Mstk_ge_20; omega)]
        unfold stkResVRef
        have hCard := stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm (stkResTail1 r_ext hLenExt y) rfl
        have hPl : (stkResTail1 r_ext hLenExt y).template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin 3)) := by
          ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hx3 : x.1 < 3 := x.2
          rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
          · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp
          · rw [show x = ⟨1, by omega⟩ from Fin.ext h1]; simp [Band3PathTemplateRes.isPlaced, stkResTail1, r_ext, stkResExtendChild]
          · rw [show x = ⟨2, by omega⟩ from Fin.ext h2]; simp [Band3PathTemplateRes.isPlaced]
        have hOp : (stkResTail1 r_ext hLenExt y).template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin 3)) := by
          ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hx3 : x.1 < 3 := x.2
          rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
          · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp
          · rw [show x = ⟨1, by omega⟩ from Fin.ext h1]; simp [Band3PathTemplateRes.isPlaced, stkResTail1, r_ext, stkResExtendChild]
          · rw [show x = ⟨2, by omega⟩ from Fin.ext h2]; simp [Band3PathTemplateRes.isPlaced]
        have hR1 : (stkResTail1 r_ext hLenExt y).template.region ⟨1, by omega⟩ = (Sum.inl c₁, none) := by
          simp [stkResTail1, r_ext, stkResExtendChild]
        have hR2 : (stkResTail1 r_ext hLenExt y).template.region ⟨2, by omega⟩ = (Sum.inl c₂', none) := by
          simp [stkResTail1, r_ext, stkResExtendChild]
        have hS2 : (stkResTail1 r_ext hLenExt y).template.sig ⟨2, by omega⟩ = σ₂ := by
          simp [stkResTail1, r_ext, stkResExtendChild]
        rw [hCard, hPl, Finset.prod_singleton, hOp, Finset.prod_singleton]
        change _ = (band3CollinearPairs RB2 y
            (band3RegionResPts hn p.R0 M_dir hm D₀ ((stkResTail1 r_ext hLenExt y).template.region ⟨1, by omega⟩))
            (band3RegionResPts hn p.R0 M_dir hm D₀ ((stkResTail1 r_ext hLenExt y).template.region ⟨2, by omega⟩)) : ℝ) *
          (concreteRhoCell n j (band3RegionResCell ((stkResTail1 r_ext hLenExt y).template.region ⟨1, by omega⟩)) / (n : ℝ)) *
          (band1SigProbStep M_dir n j (band3RegionResCell ((stkResTail1 r_ext hLenExt y).template.region ⟨2, by omega⟩))
            ((stkResTail1 r_ext hLenExt y).template.sig ⟨2, by omega⟩) *
           concreteQSlCell hn M_dir RB2 j (band3RegionResCell ((stkResTail1 r_ext hLenExt y).template.region ⟨2, by omega⟩)))
        rw [hR1, hR2, hS2]
        simp only [band3RegionResPts, band3RegionPts, band3RegionResCell, band3RegionCell]; ring
      have hTVEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ c₂' σ₂) j) =
          stkResTV hn M_dir RB2 hm D₀ p.Mstk r_ext j st := by
        unfold stkResTV; rw [dif_pos hLenExt, hPreExtEq]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hTailEqVRef]
      have hRawSumEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ c₂' σ₂) st) =
          ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r_ext hLenExt) st,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt (f (Fin.last (2 * ((stkResPrefix r_ext hLenExt).len.1 + 1))))) st := by
        rw [hPreExtEq]; exact Finset.sum_congr rfl fun f _ => hTailEqRaw (yOf f)
      have hGoodExt : IsGoodStkIdx r_ext := stkResExtendChild_isGood hLt hGood c₁ c₂' σ₂
      have hPropC2 := paperRefinedCell_active_properties hj c₂.2
      have hNotRetExt : ¬ stkResRetired r_ext j st := by
        rintro (hRt | ⟨i, hi, hBad⟩)
        · exact hNotRet (Or.inl hRt)
        · by_cases hOld : i.1 < 2 * (r.len.1 + 1) + 1
          · have hiR : (⟨i.1, hOld⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2⟩
              have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
              unfold Band3PathTemplateRes.isPlaced at hO ⊢
              by_cases hOdd : i.1 % 2 = 1
              · have hDivLt : i.1 / 2 < r.len.1 + 1 := by omega
                rw [dif_pos hOdd] at hO
                dsimp only; rw [dif_pos hOdd]
                change (if h : i.1 / 2 < r.len.1 + 1 then r.template.midPlaced ⟨i.1 / 2, h⟩ else true) = false at hO
                rw [dif_pos hDivLt] at hO; exact hO
              · dsimp only; rw [dif_neg hOdd]
            have hRegE : r_ext.template.region i = r.template.region ⟨i.1, hOld⟩ := by dsimp [r_ext, stkResExtendChild]; rw [dif_pos hOld]
            rw [hRegE] at hBad; exact hNotRet (Or.inr ⟨⟨i.1, hOld⟩, hiR, hBad⟩)
          · have hi2 : i.1 = 2 * (r.len.1 + 1) + 2 := by
              have hLtI := i.2; dsimp [r_ext, stkResExtendChild] at hLtI
              by_contra hNe2; have hi1 : i.1 = 2 * (r.len.1 + 1) + 1 := by omega
              have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
              unfold Band3PathTemplateRes.isPlaced at hO; rw [dif_pos (by omega)] at hO
              simp only [r_ext, stkResExtendChild] at hO; rw [dif_neg (by omega)] at hO; cases hO
            have hRegE : band3RegionResCell (r_ext.template.region i) = c₂.1 := by
              dsimp [r_ext, stkResExtendChild]; rw [dif_neg hOld, if_neg (by omega)]; rfl
            rw [hRegE] at hBad; rcases hBad with hNL | hEx
            · exact hNL hPropC2.2.2.1
            · exact absurd hEx (not_lt_of_ge hPropC2.2.2.2)
      have hDevExt := hStkTrack r_ext hGoodExt hNotRetExt
      have hBJExt := stkRes_badJoin_card_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps hj.le hCstk1 hCstkAll
        hInvSt hInvSt.2.1 hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r_ext hLenExt hGoodExt hNotRetExt
        (by rw [hPreExtEq]; exact hStkAll r hGood hNotRet)
      rw [Finset.sum_sub_distrib, hTVEq, hRawSumEq]
      have hId : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r_ext hLenExt) st,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt (f (Fin.last (2 * ((stkResPrefix r_ext hLenExt).len.1 + 1))))) st) -
          stkResTV hn M_dir RB2 hm D₀ p.Mstk r_ext j st =
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r_ext j st +
          ((∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r_ext hLenExt) st,
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r_ext hLenExt (f (Fin.last (2 * ((stkResPrefix r_ext hLenExt).len.1 + 1))))) st) -
           stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_ext st) := by unfold stkResDev; ring
      rw [hId]; refine le_trans (abs_add_le _ _) (add_le_add hDevExt ?_)
      rw [abs_of_nonneg hBJExt.1]; exact hBJExt.2
    have hAbsSum : |∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
              (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
               stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)| ≤
        (∑ c₂ ∈ (spec.A_cur j).attach, ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          pickC c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) +
        (∑ c₂ ∈ (spec.A_cur j).attach, ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          pickC c₂.1 * (C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) := by
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₂ hc₂ => ?_)
      rw [abs_mul, abs_of_nonneg (hPickProps c₂.1 (hActiveFin c₂.2)).1, ← Finset.sum_add_distrib]
      calc _ ≤ pickC c₂.1 * ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
              (stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j +
               C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c₁ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ₂ _ => hPerChild c₂ hc₂ c₁ σ₂)))
              (hPickProps c₂.1 (hActiveFin c₂.2)).1
        _ = _ := by simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hBarSum : (∑ c₂ ∈ (spec.A_cur j).attach, ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          pickC c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) ≤
        (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hSub : (∑ c₂ ∈ (spec.A_cur j).attach, ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            pickC c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) ≤
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir},
            ∑ c₂ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
              pickC c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) j := by
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun c₁ _ => ?_
        let inj : {c // c ∈ spec.A_cur j} → {c // c ∈ paperRefinedCellFinset p.R0 M_dir} := fun c₂ => ⟨c₂.1, hActiveFin c₂.2⟩
        have hInj : Function.Injective inj := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
        calc _ = ∑ c₂ ∈ (spec.A_cur j).attach.image inj, ∑ σ₂ : Band1StateSig p.R0,
                pickC c₂.1 * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) j := by
              rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c₂ _ _ =>
              Finset.sum_nonneg fun σ₂ _ => mul_nonneg (hPickProps c₂.1 c₂.2).1 (by
                unfold stkResBarrierExact stkResFV stkResWCrit stkResPostGVVScaleExact
                have := stkCV_pos q (by omega : 2 ≤ n) (stkResExtendChild r hLt c₁ c₂ σ₂).pathLen
                have := egloEClock_pos p n j; have := conBeta0Inv_pos
                have := stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) j
                have hVSEx0 : 0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ c₂ σ₂) j :=
                  le_trans (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk _ j).1 (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk _ j).2
                have hB0NN : 0 ≤ stkBeta0Prod (stkResExtendChild r hLt c₁ c₂ σ₂) j := by unfold stkBeta0Prod; exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
                have hP1NN : 0 ≤ ∏ i ∈ (stkResExtendChild r hLt c₁ c₂ σ₂).template.nonRootPlacedSlots,
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell ((stkResExtendChild r hLt c₁ c₂ σ₂).template.region i))) *
                    (concreteRhoCell n j (band3RegionResCell ((stkResExtendChild r hLt c₁ c₂ σ₂).template.region i)) + 1) :=
                  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one)
                have hP2NN : 0 ≤ ∏ i ∈ (stkResExtendChild r hLt c₁ c₂ σ₂).template.nonRootOpenSlots,
                    ∏ d ∈ Finset.univ.filter (fun d => (stkResExtendChild r hLt c₁ c₂ σ₂).template.sig i d = true),
                      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell ((stkResExtendChild r hLt c₁ c₂ σ₂).template.region i)) d) *
                      (concreteBeta1Cell M_dir n j (band3RegionResCell ((stkResExtendChild r hLt c₁ c₂ σ₂).template.region i)) d + 1) :=
                  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)
                have hLN : 0 ≤ (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := Real.rpow_nonneg (egloL_ge_one (by omega : 3 ≤ n) |>.trans' zero_le_one) _
                positivity)
      exact le_trans hSub (hExtP.2 pickC fun c₂ hc₂ => ⟨(hPickProps c₂ hc₂).1, (hPickProps c₂ hc₂).2.1⟩)
    have hBJSum : (∑ c₂ ∈ (spec.A_cur j).attach, ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
          pickC c₂.1 * (C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) ≤
        ((K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hCJ0 : 0 ≤ C_join * (1 / (RB2 : ℝ)) := by dsimp [C_join]; have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity
      have hEach : ∀ c₂ ∈ (spec.A_cur j).attach,
          ∀ (c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}) (σ₂ : Band1StateSig p.R0),
          pickC c₂.1 * (C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResExtendChild r hLt c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j) ≤
          (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := fun c₂ _ c₁ σ₂ => by
        have hSc := (hExtP.1 c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂).1
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSc hCJ0) (hPickProps c₂.1 (hActiveFin c₂.2)).1
        have h2 := mul_le_mul_of_nonneg_right (hPickProps c₂.1 (hActiveFin c₂.2)).2.1
          (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 25 * Real.log (n : ℝ)) hCJ0) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))
        have hEqL : pickC c₂.1 * (C_join * (1 / (RB2 : ℝ)) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
              concreteQSlCell hn M_dir RB2 j c₂.1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j)) =
            (pickC c₂.1 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₂.1)) *
              ((25 * Real.log (n : ℝ)) * (C_join * (1 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
          field_simp [hnPos.ne'] <;> ring
        have hEqR : 2 * (p.uMax / ((n : ℝ) * c_beta)) * ((25 * Real.log (n : ℝ)) * (C_join * (1 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) =
            (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
          field_simp [hnPos.ne', hcBetaPos.ne'] <;> ring
        linarith [h1, h2, hEqL, hEqR]
      have hCardSig : ((Fintype.card (Band1StateSig p.R0) : ℕ) : ℝ) = (2 : ℝ) ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
      have hCardC1 : ((Fintype.card {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir} : ℕ) : ℝ) = (K_ref : ℝ) := by
        rw [Fintype.card_coe]
      have hCardA : (((spec.A_cur j).attach.card : ℕ) : ℝ) ≤ (K_ref : ℝ) := by
        rw [Finset.card_attach]; exact_mod_cast Finset.card_le_card hActiveFin
      calc _ ≤ ∑ _c₂ ∈ (spec.A_cur j).attach, ∑ _c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ _σ₂ : Band1StateSig p.R0, _ :=
            Finset.sum_le_sum fun c₂ hc₂ => Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun σ₂ _ => hEach c₂ hc₂ c₁ σ₂
        _ = (((spec.A_cur j).attach.card : ℕ) : ℝ) * ((K_ref : ℝ) * ((2 : ℝ) ^ D * ((2 * p.uMax / c_beta) * 25 * C_join *
              (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j))) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardSig, hCardC1]
        _ ≤ (K_ref : ℝ) * ((K_ref : ℝ) * ((2 : ℝ) ^ D * ((2 * p.uMax / c_beta) * 25 * C_join *
              (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j))) :=
            mul_le_mul_of_nonneg_right hCardA (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
              (mul_nonneg (by have := p.huMax_ge1; positivity) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))))
        _ = _ := by ring
    linarith
  -- Combine `selfHit + childSum + refErr` over `f ∈ Valid(r, st)`!
  have hTotalEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
        (band3DelProb spec j st (yOf f) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (yOf f) * (Real.log (n : ℝ) / (n : ℝ)))) =
      (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, selfHit (yOf f)) +
      (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
        ∑ c₂ ∈ (spec.A_cur j).attach, pickC c₂.1 *
          ∑ c₁ : {c : PaperRefinedCell p.R0 // c ∈ paperRefinedCellFinset p.R0 M_dir}, ∑ σ₂ : Band1StateSig p.R0,
            (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) st -
             stkResVRef hn M_dir RB2 hm D₀ p.Mstk (r1Of (yOf f) c₁ ⟨c₂.1, hActiveFin c₂.2⟩ σ₂) j)) +
      (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, refErr (yOf f)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f hf => hDecompPt (yOf f) (hyOpen f hf)
  have hSelfSum : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, selfHit (yOf f)| ≤
      C_stk_all * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    calc _ ≤ ∑ _f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
            ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ => hSelfPt (yOf f))
      _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) := by
          rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
      _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0))) :=
          mul_le_mul_of_nonneg_right (hStkAll r hGood hNotRet) (by have := p.huMax_ge1; positivity)
      _ = _ := by ring
  have hRefSum : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, refErr (yOf f)| ≤
      C_stk_all * (errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    calc _ ≤ ∑ _f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
            (errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ => hRefPt (yOf f))
      _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st * (errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
      _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) * (errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (hStkAll r hGood hNotRet) (by unfold certAlphaDiscDerivMax; positivity)
      _ = _ := by ring
  change |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, _| ≤ _
  rw [hTotalEq]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  dsimp only [simpleErr]; linarith

set_option maxHeartbeats 10500000 in
/-- **FULL SIMPLE-LEAF `leafB3Res` BOUND (`stkResDev_simple_leaf_b3Res_le`, `r.pathLen < p.Mstk`)**:
    Applies `stkRes_lastSlot_b3Res_simple_le` to `Fin.last _` AND (when `midPlaced last = false`) to
    `stkResSwapLastTwo r`, yielding `|leafB3Res| ≤ (1/16) * p.c0 * (ln n / n) * stkResBarrierExact q r j + 2 * simpleErr * stkResVScale r j`! -/
theorem stkResDev_simple_leaf_b3Res_le
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hNumCells : (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card ≤ q.numCells)
    {n RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all c_Q ε_area : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2)
    (hErrLe1 : 2 * ε_area + (6 / (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)) *
      c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1)
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤
      (1 / 2 : ℝ) * (0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))
    (hCover : ∀ u : Fin n × Fin n, paperRefinedCellOfPt (by omega : 0 < n) certScheduleBaseActual.R0 M_dir u ∈
      paperRefinedCellFinset certScheduleBaseActual.R0 M_dir)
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
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1) (pref (Fin.last j)))
    (hInvSt : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q ⟨j, Nat.lt_succ_of_le hj.le⟩ pref)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (pref (Fin.last j)) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (pref (Fin.last j)) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hStkTrack : StkTrackAt q (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLt : r.len.1 + 1 < certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (pref (Fin.last j))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
    let C_w : ℝ := max 64 C_stk1
    let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
    let simpleErr : ℝ :=
      C_stk_all * ((2 * p.uMax / c_beta) * (n : ℝ) ^ (-(1 + (96 / 100 : ℝ) * certEps0)) +
        errPick * certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ))) +
      (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 25 * C_join * (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ))
    |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
      ∑ i ∈ stkTailOpenSlots r,
        (band3DelProb spec j st (f i) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      (1 / 16 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j +
        2 * simpleErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn spec st D K_ref c_beta errPick C_w C_join simpleErr
  let δPt : Fin n × Fin n → ℝ := fun u =>
    band3DelProb spec j st u - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))
  have hEnd : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, δPt (f (Fin.last (2 * (r.len.1 + 1))))| ≤
      (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j +
        simpleErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
    stkRes_lastSlot_b3Res_simple_le q hQD hCgeo hM hDiv80k hMSize hNumCells hn3 hR0RB2 hRB2 hRB2LeR hRLeN
      hm hmRB2LeN hMicroRB2Eps hRB2Eps hnSize hj hCstk1 hCstkAll hcQ0 hε0 hεHalf hErrLe1 hTolHalf hCover hScaleSum
      hAreaAll hInv1 hInvSt hNotQ hHS hStk1 hStkAll hStkTrack hPreExt hQSlLo hMomMicro hMomBdy r hLt hGood hNotRet
  cases hMid : r.template.midPlaced ⟨r.len.1, by omega⟩ with
  | true =>
    have hSing : stkTailOpenSlots r = {Fin.last (2 * (r.len.1 + 1))} := by
      ext i; simp only [stkTailOpenSlots, Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hO, _⟩, hGt⟩
        have hi : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2 := by have := i.2; omega
        rcases hi with h1 | h2
        · exfalso; unfold Band3PathTemplateRes.isPlaced at hO; rw [dif_pos (by omega)] at hO
          have hE : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hE, hMid] at hO; cases hO
        · exact Fin.ext (by dsimp [Fin.last]; omega)
      · rintro rfl; refine ⟨⟨?_, by dsimp [Fin.last]; omega⟩, by dsimp [Fin.last]; omega⟩
        unfold Band3PathTemplateRes.isPlaced; simp [Fin.last]
    rw [hSing]; simp_rw [Finset.sum_singleton]
    have hBar0 : 0 ≤ stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := by
      have h1 := hStkTrack r hGood hNotRet; exact le_trans (abs_nonneg _) h1
    have hS0 : 0 ≤ simpleErr := by
      dsimp only [simpleErr, C_join, errPick, c_beta]; have : (64 : ℝ) ≤ C_w := le_max_left _ _
      have := p.huMax_ge1; have := egloEClock_pos p n j; have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h2D0 : (0 : ℝ) ≤ (2 : ℝ) ^ D := pow_nonneg (by norm_num) D
      have h24M0 : (0 : ℝ) ≤ (24 : ℝ) ^ p.Mstk + 1 := add_nonneg (pow_nonneg (by norm_num) _) zero_le_one
      have hcB0 : 0 < (0.225 * certEpsDir) ^ D := pow_pos (by unfold certEpsDir; norm_num) D
      unfold certAlphaDiscDerivMax; positivity
    have hV0 := stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j
    have hLog0 : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := by have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n); positivity
    have hC0 := p.c0_pos
    linarith [hEnd, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32) hC0.le) hLog0) hBar0, mul_nonneg hS0 hV0]
  | false =>
    have hNe : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ Fin.last (2 * (r.len.1 + 1)) := by
      intro h; have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
    have hPair : stkTailOpenSlots r = {⟨2 * r.len.1 + 1, by omega⟩, Fin.last (2 * (r.len.1 + 1))} := by
      ext i; simp only [stkTailOpenSlots, Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, _⟩, hGt⟩
        rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext (by dsimp [Fin.last]; omega))
      · rintro (rfl | rfl)
        · refine ⟨⟨?_, by dsimp; omega⟩, by dsimp; omega⟩
          unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (by dsimp; omega)]
          have hE : (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hE, hMid]
        · refine ⟨⟨by unfold Band3PathTemplateRes.isPlaced; simp [Fin.last], by dsimp [Fin.last]; omega⟩, by dsimp [Fin.last]; omega⟩
    rw [hPair]; simp_rw [Finset.sum_pair hNe, Finset.sum_add_distrib]
    -- Apply `stkRes_lastSlot_b3Res_simple_le` to `r_sw := stkResSwapLastTwo r`!
    let r_sw := stkResSwapLastTwo r
    have hrsw : r_sw.len.1 = r.len.1 := rfl
    have hSwInv : ∀ i, swapLastTwoFin r.len.1 (swapLastTwoFin r.len.1 i) = i := fun i => Equiv.swap_apply_self _ _ i
    have hSwProps := stkResSwapLastTwo_props q hn M_dir RB2 hm D₀ p.Mstk r hMid j st
    have hSwGood := stkResSwapLastTwo_isGood hMid hGood
    have hSwNR : ¬ stkResRetired r_sw j st := fun h => hNotRet (hSwProps.1.mp h)
    have hMidEnd : |∑ g ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_sw st, δPt (g (Fin.last (2 * (r_sw.len.1 + 1))))| ≤
        (1 / 32 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) * stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r_sw j +
          simpleErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_sw j :=
      stkRes_lastSlot_b3Res_simple_le q hQD hCgeo hM hDiv80k hMSize hNumCells hn3 hR0RB2 hRB2 hRB2LeR hRLeN
        hm hmRB2LeN hMicroRB2Eps hRB2Eps hnSize hj hCstk1 hCstkAll hcQ0 hε0 hεHalf hErrLe1 hTolHalf hCover hScaleSum
        hAreaAll hInv1 hInvSt hNotQ hHS hStk1 hStkAll hStkTrack hPreExt hQSlLo hMomMicro hMomBdy r_sw hLt hSwGood hSwNR
    -- Biject `Valid(r, st) ↔ Valid(r_sw, st)` via `f ↦ f ∘ swapLastTwoFin r.len.1`!
    have hMidSumEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, δPt (f ⟨2 * r.len.1 + 1, by omega⟩)) =
        ∑ g ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_sw st, δPt (g (Fin.last (2 * (r_sw.len.1 + 1)))) := by
      have hEqMid : midSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)) = ⟨2 * r.len.1 + 1, by omega⟩ := Fin.ext (by dsimp only [midSlot])
      have hEqEnd : spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2 * r.len.1 + 2, by omega⟩ := Fin.ext (by dsimp [spineSlot]; omega)
      refine Finset.sum_bij (fun f _ i => f (swapLastTwoFin r.len.1 i)) ?_ ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hR0, hTri, hDist⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b h => (swapLastTwoFin r.len.1).injective (hInj h),
          by dsimp only; rw [show spineSlot (0 : Fin (r_sw.len.1 + 2)) = ⟨0, by omega⟩ from rfl, swapLastTwoFin_apply_of_lt (by dsimp; omega)]; exact hRoot,
          fun i hi0 => hReg (swapLastTwoFin r.len.1 i) (by
            intro h0; apply hi0; by_cases hlt : i.1 < 2 * r.len.1 + 1
            · rw [swapLastTwoFin_apply_of_lt hlt] at h0; exact h0
            · have hi2 : i.1 < 2 * (r.len.1 + 1) + 1 := i.2
              rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid] at h0; dsimp at h0; omega
              · rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end] at h0; dsimp at h0; omega),
          fun a b hne => hR0 _ _ (fun h => hne ((swapLastTwoFin r.len.1).injective h)),
          fun t => by
            dsimp only
            by_cases ht : t.1 < r.len.1
            · rw [swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), swapLastTwoFin_apply_of_lt (by simp only [midSlot]; omega), swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]; exact hTri t
            · have htL : t = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have ht2 : t.1 < r.len.1 + 1 := t.2; dsimp only; omega)
              rw [htL, swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), hEqMid, swapLastTwoFin_apply_mid, hEqEnd, swapLastTwoFin_apply_end]
              have hT := hTri ⟨r.len.1, by omega⟩
              have hCol' : Collinear (toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (f ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (f ⟨2 * r.len.1 + 2, by omega⟩)) := by
                have h0 := hT.1; rwa [hEqMid, hEqEnd] at h0
              refine ⟨(collinear_symm_123 hCol').2.1, ?_⟩
              have hEqH : bdyLineHeight (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc), f ⟨2 * r.len.1 + 1, by omega⟩) =
                  bdyLineHeight (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc), f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).succ)) := by
                unfold bdyLineHeight
                exact primVec_rInfVec_eq_of_collinear
                  (fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                  (fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                  (by rw [hEqEnd]; exact hCol')
              rw [hEqH]; exact hT.2,
          fun t₁ t₂ hne => by
            dsimp only
            have hSameLine : ∀ (t : Fin (r.len.1 + 1)) (u : Fin n × Fin n),
                Collinear (toZ (f (swapLastTwoFin r.len.1 (spineSlot t.castSucc)))) (toZ (f (swapLastTwoFin r.len.1 (spineSlot t.succ)))) (toZ u) ↔
                Collinear (toZ (f (spineSlot t.castSucc))) (toZ (f (spineSlot t.succ))) (toZ u) := fun t u => by
              by_cases ht : t.1 < r.len.1
              · rw [swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]
              · have htL : t = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have := t.2; dsimp only; omega)
                rw [htL, swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), hEqEnd, swapLastTwoFin_apply_end]
                have hCol0' : Collinear (toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (f ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (f ⟨2 * r.len.1 + 2, by omega⟩)) := by
                  have h0 := (hTri ⟨r.len.1, by omega⟩).1; rwa [hEqMid, hEqEnd] at h0
                have hNe1 : toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (f ⟨2 * r.len.1 + 1, by omega⟩) := fun h => by
                  have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
                have hNe2 : toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (f ⟨2 * r.len.1 + 2, by omega⟩) := fun h => by
                  have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
                constructor
                · intro hC; exact collinear_trans_of_ne hNe1 hCol0' hC
                · intro hC; exact collinear_trans_of_ne hNe2 (collinear_symm_123 hCol0').2.1 hC
            have hT := hDist t₁ t₂ hne
            have hPts : ∀ (t : Fin (r.len.1 + 1)) (u v : Fin n × Fin n), toZ u ≠ toZ v →
                (¬ Collinear (toZ u) (toZ v) (toZ (f (spineSlot t.castSucc))) ∨ ¬ Collinear (toZ u) (toZ v) (toZ (f (spineSlot t.succ)))) →
                (¬ Collinear (toZ u) (toZ v) (toZ (f (swapLastTwoFin r.len.1 (spineSlot t.castSucc)))) ∨ ¬ Collinear (toZ u) (toZ v) (toZ (f (swapLastTwoFin r.len.1 (spineSlot t.succ))))) := fun t u v huv hN => by
              by_cases ht : t.1 < r.len.1
              · rwa [swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]
              · have htL : t = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have := t.2; dsimp only; omega)
                rw [htL, swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), hEqEnd, swapLastTwoFin_apply_end]
                by_contra hBoth; push Not at hBoth
                have hCol0 : Collinear (toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (f ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (f ⟨2 * r.len.1 + 2, by omega⟩)) := by
                  have h0 := (hTri ⟨r.len.1, by omega⟩).1; rwa [hEqMid, hEqEnd] at h0
                have hNeM : toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (f ⟨2 * r.len.1 + 1, by omega⟩) := fun h => by
                  have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
                have h1 : Collinear (toZ u) (toZ v) (toZ (f (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).succ))) := by
                  rw [hEqEnd]; exact stkP3_stk_collinear_replace_end huv hNeM hBoth.1 hBoth.2 hCol0
                rw [htL] at hN
                rcases hN with hN1 | hN2
                · exact hN1 hBoth.1
                · exact hN2 h1
            have hT' : ¬ Collinear (toZ (f (swapLastTwoFin r.len.1 (spineSlot t₁.castSucc)))) (toZ (f (swapLastTwoFin r.len.1 (spineSlot t₁.succ)))) (toZ (f (spineSlot t₂.castSucc))) ∨
                ¬ Collinear (toZ (f (swapLastTwoFin r.len.1 (spineSlot t₁.castSucc)))) (toZ (f (swapLastTwoFin r.len.1 (spineSlot t₁.succ)))) (toZ (f (spineSlot t₂.succ))) := by
              rcases hT with h1 | h2
              · exact Or.inl fun h => h1 ((hSameLine t₁ _).mp h)
              · exact Or.inr fun h => h2 ((hSameLine t₁ _).mp h)
            refine hPts t₂ _ _ (fun h => by
              have := (swapLastTwoFin r.len.1).injective (hInj (toZ_injective h))
              have := congrArg Fin.val this; dsimp [spineSlot] at this; omega) hT'⟩,
          fun i hi0 hP => by
            dsimp only
            have hlt : i.1 < 2 * r.len.1 + 1 := by
              have hi2 : i.1 < 2 * (r.len.1 + 1) + 1 := i.2
              by_contra hGe; rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · unfold Band3PathTemplateRes.isPlaced at hP; rw [dif_pos (by omega)] at hP
                have hE : (⟨i.1 / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
                simp [r_sw, stkResSwapLastTwo, StkResIdx.withTemplate, hE, hMid] at hP
              · unfold Band3PathTemplateRes.isPlaced at hP; rw [dif_neg (by omega)] at hP; cases hP
            rw [swapLastTwoFin_apply_of_lt hlt]; exact hfPl i hi0 hP,
          fun i hi0 hO => by
            dsimp only
            have hi2 : i.1 < 2 * (r.len.1 + 1) + 1 := i.2
            have hi0' : (swapLastTwoFin r.len.1 i).1 ≠ 0 := by
              by_cases hlt : i.1 < 2 * r.len.1 + 1; · rw [swapLastTwoFin_apply_of_lt hlt]; exact hi0
              · rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2 <;>
                [ (rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid]; dsimp; omega);
                  (rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end]; dsimp; omega) ]
            have hO' : r.template.isPlaced (swapLastTwoFin r.len.1 i) = false := by
              by_cases hlt : i.1 < 2 * r.len.1 + 1; · rw [swapLastTwoFin_apply_of_lt hlt]; exact hO
              · rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
                · rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid]; unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by dsimp; omega)]
                · rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end]; unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (by dsimp; omega)]
                  have hE : (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hE, hMid]
            exact hfOp (swapLastTwoFin r.len.1 i) hi0' hO'⟩
      · intro f₁ _ f₂ _ hEq; funext i; have := congrFun hEq (swapLastTwoFin r.len.1 i)
        rwa [hSwInv] at this
      · intro g hg
        refine ⟨fun i => g (swapLastTwoFin r.len.1 i), ?_, funext fun i => by dsimp only; rw [hSwInv]⟩
        rcases Finset.mem_filter.mp hg with ⟨hgG, hgPl, hgOp⟩
        rcases (Finset.mem_filter.mp hgG).2 with ⟨hInj, hRoot, hReg, hR0, hTri, hDist⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b h => (swapLastTwoFin r.len.1).injective (hInj h),
          by dsimp only; rw [show spineSlot (0 : Fin (r.len.1 + 2)) = ⟨0, by omega⟩ from rfl, swapLastTwoFin_apply_of_lt (by dsimp; omega)]; exact hRoot,
          fun i hi0 => by
            dsimp only
            have hi2 := i.2
            have := hReg (swapLastTwoFin r.len.1 i) (by
              by_cases hlt : i.1 < 2 * r.len.1 + 1; · rw [swapLastTwoFin_apply_of_lt hlt]; exact hi0
              · rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2 <;>
                [ (rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid]; dsimp; omega);
                  (rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end]; dsimp; omega) ])
            simpa [r_sw, stkResSwapLastTwo, StkResIdx.withTemplate, hSwInv] using this,
          fun a b hne => hR0 _ _ (fun h => hne ((swapLastTwoFin r.len.1).injective h)),
          fun t => by
            dsimp only
            by_cases ht : t.1 < r.len.1
            · rw [swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), swapLastTwoFin_apply_of_lt (by simp only [midSlot]; omega), swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]; exact hTri t
            · have htL : t = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have := t.2; dsimp only; omega)
              rw [htL, swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), hEqMid, swapLastTwoFin_apply_mid, hEqEnd, swapLastTwoFin_apply_end]
              have hT := hTri ⟨r.len.1, by omega⟩
              have hCol' : Collinear (toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (g ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (g ⟨2 * r.len.1 + 2, by omega⟩)) := by
                have h0 := hT.1; rwa [hEqMid, hEqEnd] at h0
              refine ⟨(collinear_symm_123 hCol').2.1, ?_⟩
              have hEqH : bdyLineHeight (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc), g ⟨2 * r.len.1 + 1, by omega⟩) =
                  bdyLineHeight (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc), g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).succ)) := by
                unfold bdyLineHeight
                exact primVec_rInfVec_eq_of_collinear
                  (fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                  (fun h => by have := congrArg Fin.val (hInj h); dsimp [spineSlot] at this; omega)
                  (by rw [hEqEnd]; exact hCol')
              rw [hEqH]; exact hT.2,
          fun t₁ t₂ hne => by
            dsimp only
            have hSameLine : ∀ (t : Fin (r.len.1 + 1)) (u : Fin n × Fin n),
                Collinear (toZ (g (swapLastTwoFin r.len.1 (spineSlot t.castSucc)))) (toZ (g (swapLastTwoFin r.len.1 (spineSlot t.succ)))) (toZ u) ↔
                Collinear (toZ (g (spineSlot t.castSucc))) (toZ (g (spineSlot t.succ))) (toZ u) := fun t u => by
              by_cases ht : t.1 < r.len.1
              · rw [swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]
              · have htL : t = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have := t.2; dsimp only; omega)
                rw [htL, swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega), hEqEnd, swapLastTwoFin_apply_end]
                have hCol0 : Collinear (toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (g ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (g ⟨2 * r.len.1 + 2, by omega⟩)) := by
                  have h0 := (hTri ⟨r.len.1, by omega⟩).1; rwa [hEqMid, hEqEnd] at h0
                have hNe1 : toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (g ⟨2 * r.len.1 + 1, by omega⟩) := fun h => by
                  have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
                have hNe2 : toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (g ⟨2 * r.len.1 + 2, by omega⟩) := fun h => by
                  have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
                constructor
                · intro hC; exact collinear_trans_of_ne hNe1 hCol0 hC
                · intro hC; exact collinear_trans_of_ne hNe2 (collinear_symm_123 hCol0).2.1 hC
            have hT := hDist t₁ t₂ hne
            have hT' : ¬ Collinear (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.castSucc)))) (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.succ)))) (toZ (g (spineSlot t₂.castSucc))) ∨
                ¬ Collinear (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.castSucc)))) (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.succ)))) (toZ (g (spineSlot t₂.succ))) := by
              rcases hT with h1 | h2
              · exact Or.inl fun h => h1 ((hSameLine t₁ _).mp h)
              · exact Or.inr fun h => h2 ((hSameLine t₁ _).mp h)
            by_cases ht2 : t₂.1 < r.len.1
            · rw [show swapLastTwoFin r.len.1 (spineSlot t₂.castSucc) = spineSlot t₂.castSucc from
                    swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega),
                  show swapLastTwoFin r.len.1 (spineSlot t₂.succ) = spineSlot t₂.succ from
                    swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_succ]; omega)]
              exact hT'
            · have htL : t₂ = ⟨r.len.1, Nat.lt_succ_self _⟩ := Fin.ext (by have := t₂.2; dsimp only; omega)
              rw [htL] at hT' ⊢
              rw [show swapLastTwoFin r.len.1 (spineSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)).castSucc) =
                    spineSlot (⟨r.len.1, Nat.lt_succ_self _⟩ : Fin (r.len.1 + 1)).castSucc from
                    swapLastTwoFin_apply_of_lt (by simp only [spineSlot, Fin.val_castSucc]; omega),
                  hEqEnd, swapLastTwoFin_apply_end]
              by_contra hBoth; push Not at hBoth
              have hCol0 : Collinear (toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc))) (toZ (g ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (g ⟨2 * r.len.1 + 2, by omega⟩)) := by
                have h0 := (hTri ⟨r.len.1, by omega⟩).1; rwa [hEqMid, hEqEnd] at h0
              have hNeM : toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).castSucc)) ≠ toZ (g ⟨2 * r.len.1 + 1, by omega⟩) := fun h => by
                have := congrArg Fin.val (hInj (toZ_injective h)); dsimp [spineSlot] at this; omega
              have h1 : Collinear (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.castSucc)))) (toZ (g (swapLastTwoFin r.len.1 (spineSlot t₁.succ)))) (toZ (g (spineSlot (⟨r.len.1, by omega⟩ : Fin (r.len.1 + 1)).succ))) := by
                rw [hEqEnd]
                exact stkP3_stk_collinear_replace_end (fun h => by
                  have := (swapLastTwoFin r.len.1).injective (hInj (toZ_injective h))
                  have := congrArg Fin.val this; dsimp [spineSlot] at this; omega) hNeM hBoth.1 hBoth.2 hCol0
              rcases hT' with hN1 | hN2 <;> [exact hN1 hBoth.1; exact hN2 h1]⟩,
          fun i hi0 hP => by
            dsimp only
            have hlt : i.1 < 2 * r.len.1 + 1 := by
              have hi2 := i.2
              by_contra hGe; rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · unfold Band3PathTemplateRes.isPlaced at hP; rw [dif_pos (by omega)] at hP
                have hE : (⟨i.1 / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hE, hMid] at hP; cases hP
              · unfold Band3PathTemplateRes.isPlaced at hP; rw [dif_neg (by omega)] at hP; cases hP
            rw [swapLastTwoFin_apply_of_lt hlt]; exact hgPl i hi0 hP,
          fun i hi0 hO => by
            dsimp only
            have hi2 := i.2
            have hi0' : (swapLastTwoFin r.len.1 i).1 ≠ 0 := by
              by_cases hlt : i.1 < 2 * r.len.1 + 1; · rw [swapLastTwoFin_apply_of_lt hlt]; exact hi0
              · rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2 <;>
                [ (rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid]; dsimp; omega);
                  (rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end]; dsimp; omega) ]
            have hO' : r_sw.template.isPlaced (swapLastTwoFin r.len.1 i) = false := by
              by_cases hlt : i.1 < 2 * r.len.1 + 1; · rw [swapLastTwoFin_apply_of_lt hlt]; exact hO
              · rcases (by omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
                · rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1, swapLastTwoFin_apply_mid]; unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by dsimp; omega)]
                · rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2, swapLastTwoFin_apply_end]; unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (by dsimp; omega)]
                  have hE : (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
                  simp [r_sw, stkResSwapLastTwo, StkResIdx.withTemplate, hE, hMid]
            have h2 := hgOp (swapLastTwoFin r.len.1 i) hi0' hO'
            exact ⟨h2.1, by simpa [r_sw, stkResSwapLastTwo, StkResIdx.withTemplate, hSwInv] using h2.2⟩⟩
      · intro f _; dsimp only
        rw [show Fin.last (2 * (r_sw.len.1 + 1)) = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext (by dsimp [Fin.last, r_sw, stkResSwapLastTwo, StkResIdx.withTemplate]; omega),
            swapLastTwoFin_apply_end]
    rw [hMidSumEq]
    have hBarEq : stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r_sw j = stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r j := hSwProps.2.2.2.2.2.2.1
    have hVScEq : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_sw j = stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := hSwProps.2.2.2.1
    rw [hBarEq, hVScEq] at hMidEnd
    exact le_trans (abs_add_le _ _) (by linarith [hEnd, hMidEnd])

end NoThreeInLine.Closure
