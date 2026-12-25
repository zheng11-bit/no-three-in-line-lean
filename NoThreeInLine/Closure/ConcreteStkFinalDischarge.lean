import NoThreeInLine.Closure.ConcreteStkDevWinDischarge
import NoThreeInLine.Closure.ConcreteStkPostCross
namespace NoThreeInLine.Closure

set_option maxRecDepth 131072
attribute [local implicit_reducible] StkResIdx.pathLen

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM


set_option maxHeartbeats 2600000

/-! ### 5. Master `ruleStkFullActual` Tail Bound & Complete `I_stk` First-Failure Discharge -/

/-- Explicit vanishing tail bound for the COMPLETE actual `I_stk` stopping rule `ruleStkFullActual`! -/
noncomputable def stkFullActualTailBound (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) (n : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let C_stk_idx : ℝ := (p.Mstk : ℝ) *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  stkResDevWinActualTailBound M_dir D₀ q n +
  (16 * C_stk_idx) * ((n : ℝ) ^ (4 : ℕ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) +
  charEnergyTailBound M_dir D₀ n

/-- `stkFullActualTailBound M_dir D₀ q n → 0` as `n → ∞`! -/
theorem stkFullActualTailBound_tendsto_zero (M_dir D₀ : ℕ) (q : certScheduleBaseActual.DEMParams) :
    Tendsto (stkFullActualTailBound M_dir D₀ q) atTop (nhds 0) := by
  unfold stkFullActualTailBound
  dsimp only
  have h1 := stkResDevWinActualTailBound_tendsto_zero M_dir D₀ q
  have h2 := tendsto_poly_mul_exp_neg_sq_log_zero
    (16 * ((certScheduleBaseActual.Mstk : ℝ) *
      ((2 : ℝ) ^ certScheduleBaseActual.Mstk * (((paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card : ℝ) *
        (1 + (D₀ : ℝ) ^ 2) * (Fintype.card (Band1StateSig certScheduleBaseActual.R0) : ℝ)) ^ (2 * certScheduleBaseActual.Mstk + 1)) *
      (5 : ℝ) ^ (2 * certScheduleBaseActual.Mstk + 1))) 4
  have h3 := tendsto_charEnergyTailBound_zero M_dir D₀
  simpa only [add_zero] using (h1.add h2).add h3

set_option maxHeartbeats 18000000 in
/-- **MASTER COMPLETE ACTUAL `I_stk` FIRST-FAILURE TAIL (`concretePaperSpecFull_stkFullActual_tail_discharged`)**:
    Discharges ALL FOUR components of `ruleStkFullActual`:
    1. `ruleStkResDevWinActual` (prefix-centered activation-window tracking, via `ConcreteStkDevWinDischarge`),
    2. `ruleStkResPostActual` (post-activation two-sided supermartingale tracking across ALL depths `1 ≤ m ≤ p.Mstk`,
       via `probOf_stkResPost_single_cross_le` + `card_stkResIdx_le`),
    3. `ruleStkCharIntFrozen` (stage-wise `2^D`-state `L²` character-energy rule, via `ConcreteStkCharEnergyDischarge`),
    4. `ruleZeroProbPrefix μ` (measure-zero prefix-fiber guard: probability identically `0`),
    with explicit vanishing tail bound `stkFullActualTailBound M_dir D₀ q n → 0`! -/
theorem concretePaperSpecFull_stkFullActual_tail_discharged
    {M_dir D₀ N_arith : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hD₀ : 0 < D₀)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    (hCgeo : stkCgeoMin q.D q.hD_pos ≤ q.Cgeo)
    (hNumCells : (paperRefinedCellFinset certScheduleBaseActual.R0 M_dir).card ≤ q.numCells)
    {ε_arith : ℝ} (hε0 : 0 ≤ ε_arith) (hεLe : ε_arith ≤ stkOuterEpsArithMax q M_dir)
    (hP18All : ∀ n ≥ N_arith,
      ∀ (c_v : Fin 17 → PaperRefinedCell certScheduleBaseActual.R0)
        (c_m : Fin 18 → PaperRefinedCell certScheduleBaseActual.R0),
        (∀ j, c_v j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
        (∀ j, c_m j ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir) →
      ∀ (x z z' : Fin n × Fin n), x ≠ z → x ≠ z' →
        (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z'.1.1 : ℤ) → (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z'.2.1 : ℤ) →
        |(((z.1.1 : ℤ) - (z'.1.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
        |(((z.2.1 : ℤ) - (z'.2.1 : ℤ) : ℤ) : ℝ)| ≤ 4 * (n : ℝ) ^ (1 - certScheduleBaseActual.eta1 / 3) →
      |stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z -
        stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1)
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_v j))
          (fun j => paperRefinedStripPoly certScheduleBaseActual.R0 M_dir hM (c_m j)) x z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2))
    {N_qSl : ℕ} (hNqSl3 : 3 ≤ N_qSl)
    (hQSlExit : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let p := certScheduleBaseActual
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c) :
    let p := certScheduleBaseActual
    let γ : ℝ := p.eta1 / (16 * (q.Mfac : ℝ))
    ∃ N_stk : ℕ, 100 ≤ N_stk ∧ ∀ n ≥ N_stk, ∀ (hn3 : 3 ≤ n),
      let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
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
        (∀ k pref, ¬ rStop k pref → ¬ ruleStkFullActual hn M_dir RB2 D₀ q k pref) →
        (∀ k pref, ¬ rStop k pref →
          ¬ ruleExtBand1LineEarlyLower p.R0 γ k pref ∧
          HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k.1 (pref (Fin.last k.1)) ∧
          PreExtBoundAt hn M_dir RB2 k.1 (pref (Fin.last k.1))) →
        μ.probOf (fun ω =>
            prefixStop (ruleStkFullActual hn M_dir RB2 D₀ q) ω ≤ N ∧
            prefixStop (ruleStkFullActual hn M_dir RB2 D₀ q) ω ≤ prefixStop rStop ω) ≤
          stkFullActualTailBound M_dir D₀ q n := by
  intro p γ
  have hQSlLive : ∀ n ≥ N_qSl, ∀ (hn : 0 < n),
      let RB2 : ℕ := Nat.floor ((n : ℝ) ^ p.eta1)
      ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
        ∀ k ≤ Nat.floor (certMass * (n : ℝ)), k ≤ paperRefinedCellExitTick n p.R0 c →
          Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) ≤
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c :=
    fun n hnGe hn c hcL k _ hkEx => hQSlExit n hnGe hn c hcL k hkEx
  obtain ⟨N_det, _, hDet⟩ := exists_N_gloFull_deterministic (D₀ := D₀) hM hDiv80k hMSize q hNqSl3 hQSlLive
  obtain ⟨N_win, _, hWin⟩ := concretePaperSpecFull_stkResDevWinActual_tail_discharged hM hDiv80k hMSize q hQD D₀
  obtain ⟨N_post, _, hPost⟩ := probOf_stkResPost_single_cross_le hM hDiv80k hD₀ hMSize q hQD hCgeo hNumCells hε0 hεLe hP18All hNqSl3 hQSlLive
  obtain ⟨N_eglo, _, hEglo⟩ := egloRSDepth1StkBound_of_not_stkFullActual hM hDiv80k hMSize q hQD hNqSl3 hQSlLive
  obtain ⟨N_ch, _, hCh⟩ := concretePaperSpecFull_charEnergyInt_tail_discharged hM hDiv80k hD₀ hMSize q hNqSl3 hQSlLive
    (stkDepth1EgloConst M_dir q) (stkDepth1EgloConst_nonneg M_dir q) 8
  let N_stk : ℕ := max (max (max 100 N_qSl) (max N_det N_win)) (max N_post (max N_eglo N_ch))
  refine ⟨N_stk, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hnGe hn3 hn N m_micro hm RB2 R_bdy spec μ
      rExtExtra rStop hCovGlo hCovExt hCovCon hCovStk hCovAux
  have hLeft := max_le_iff.mp (max_le_iff.mp hnGe).1
  have hRight := max_le_iff.mp (max_le_iff.mp hnGe).2
  have hnQSl : N_qSl ≤ n := (max_le_iff.mp hLeft.1).2
  have hnDet : N_det ≤ n := (max_le_iff.mp hLeft.2).1
  have hnWin : N_win ≤ n := (max_le_iff.mp hLeft.2).2
  have hnPost : N_post ≤ n := hRight.1
  have hnEglo : N_eglo ≤ n := (max_le_iff.mp hRight.2).1
  have hnCh : N_ch ≤ n := (max_le_iff.mp hRight.2).2
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn : 1 ≤ n)
  have hQSlLo : ∀ c : PaperRefinedCell p.R0, paperRefinedCellIsLive p.R0 c →
      ∀ k ≤ paperRefinedCellExitTick n p.R0 c,
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c := fun c hcL k hkEx => by
    have h1 := hQSlExit n hnQSl hn c hcL k hkEx
    have hEq : (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) =
        Real.exp (-((1 - (96 / 100 : ℝ) * certEps0) * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hnPos]; congr 1; ring
    rw [hEq]; exact h1
  -- Decompose `ruleStkFullActual`:
  set rWin := ruleStkResDevWinActual hn M_dir RB2 m_micro D₀ hm q
  set rPost := ruleStkResPostActual hn M_dir RB2 m_micro D₀ hm q
  set rCh := ruleStkCharIntFrozen hn p.R0 M_dir RB2 D₀ hm p.C0 p.uMax p.eta1 (charEnergyPhiSq M_dir D₀ q n)
  set rZ := ruleZeroProbPrefix μ
  have hUnion4 :
      μ.probOf (fun ω => prefixStop (ruleStkFullActual hn M_dir RB2 D₀ q) ω ≤ N ∧
          prefixStop (ruleStkFullActual hn M_dir RB2 D₀ q) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rCh ω ≤ N ∧ prefixStop rCh ω ≤ prefixStop rStop ω) +
      μ.probOf (fun ω => prefixStop rZ ω ≤ N ∧ prefixStop rZ ω ≤ prefixStop rStop ω) := by
    have h1 := probOf_prefixStop_or_firstFailure_le μ rWin (orFailureRule rPost (orFailureRule rCh rZ)) rStop
    have h2 := probOf_prefixStop_or_firstFailure_le μ rPost (orFailureRule rCh rZ) rStop
    have h3 := probOf_prefixStop_or_firstFailure_le μ rCh rZ rStop
    exact h1.trans ((add_le_add le_rfl (h2.trans (add_le_add le_rfl h3))).trans_eq (by ring))
  -- (1) `rWin` tail via `concretePaperSpecFull_stkResDevWinActual_tail_discharged`:
  have hT1 : μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      stkResDevWinActualTailBound M_dir D₀ q n := by
    exact hWin n hnWin hn rStop hQSlLo
      (fun j pref hNS => by
        have hG := hCovGlo j pref hNS
        exact ⟨(hDet n hnDet hn j pref hG).1,
          fun h => hG (Or.inl (Or.inr (Or.inr (Or.inl h)))),
          fun h => hG (Or.inl (Or.inr (Or.inl h)))⟩)
      (fun j pref hNS => by
        have hA := hCovAux j pref hNS
        have hE := hCovExt j pref hNS
        exact ⟨hA.1, fun h => hE (Or.inr (Or.inr (Or.inl h))),
          fun h => hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [p, certScheduleBaseActual_uMax] using h))))))),
          fun h => hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [p, certScheduleBaseActual_uMax] using h)))))),
          hA.2.1, hA.2.2⟩)
      (fun j pref hNS r hGood hkAct hNR => by
        have hNStk := hCovStk j pref hNS
        have hNe0 : prefixFiberProb μ j pref ≠ 0 := fun h0 => hNStk (Or.inr (Or.inr (Or.inr h0)))
        have hPos : 0 < prefixFiberProb μ j pref :=
          lt_of_le_of_ne (by unfold prefixFiberProb; exact Finset.sum_nonneg fun _ _ => μ.prob_nonneg _) hNe0.symm
        have hEx : ∃ ω, pathPrefix ω j = pref ∧ 0 < μ.prob ω := by
          unfold prefixFiberProb prefixFiber at hPos; by_contra hNone; push Not at hNone
          have hZ0 : ∑ ω ∈ Finset.univ.filter (fun ω => pathPrefix ω j = pref), μ.prob ω = 0 :=
            Finset.sum_eq_zero fun ω hω => le_antisymm (hNone ω (Finset.mem_filter.mp hω).2) (μ.prob_nonneg ω)
          exact hPos.ne' hZ0
        rcases hEx with ⟨ω, hPrefEq, hProb⟩
        have hωJ : ω j = pref (Fin.last j.1) := by have h := congrFun hPrefEq (Fin.last j.1); simpa [pathPrefix] using h
        rw [← hωJ]
        exact stkResPost_barrier_of_not_post hn3 hm q r hGood j hkAct ω hProb (hωJ.symm ▸ hNR)
          (fun hP => hNStk (Or.inr (Or.inl (hPrefEq ▸ hP)))))
  -- (2) `rPost` tail by union bound over `(r, sgn) : StkResIdx × Bool`:
  set C_stk_idx : ℝ := (p.Mstk : ℝ) *
    ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
      (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
    (5 : ℝ) ^ (2 * p.Mstk + 1)
  have hT2 : μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) ≤
      (16 * C_stk_idx) * ((n : ℝ) ^ (4 : ℕ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hSub : μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) ≤
        μ.probOf (fun ω => ∃ rs ∈ (Finset.univ : Finset (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Bool)),
          (IsGoodStkIdx rs.1 ∧
            ∀ i ∈ rs.1.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
          ∃ k ≤ N, stkResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk rs.1 rs.2) () k ω) := by
      refine μ.probOf_mono fun ω ⟨hLeN, hLeStop⟩ => ?_
      let tFin : Fin (N + 1) := ⟨prefixStop rPost ω, Nat.lt_succ_of_le hLeN⟩
      have hFire : rPost tFin (pathPrefix ω tFin) :=
        ((firstFailure_eq_iff (fun k => rPost k (pathPrefix ω k)) tFin).mp rfl).1
      rcases hFire with ⟨r, sgn, hGood, hLive, hActLt, hZGe⟩
      refine ⟨(r, sgn), Finset.mem_univ _, ⟨hGood, hLive⟩, prefixStop rPost ω, hLeN, hActLt, hLeStop, ?_⟩
      unfold liftPrefixProc; rw [dif_pos hLeN]; exact hZGe
    have hSum := le_trans hSub (μ.probOf_exists_le _ _)
    have hEach : ∀ rs ∈ (Finset.univ : Finset (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Bool)),
        μ.probOf (fun ω =>
          (IsGoodStkIdx rs.1 ∧
            ∀ i ∈ rs.1.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
          ∃ k ≤ N, stkResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
            0 ≤ liftPrefixProc (fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk rs.1 rs.2) () k ω) ≤
        4 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := fun rs _ => by
      by_cases hCond : IsGoodStkIdx rs.1 ∧
          ∀ i ∈ rs.1.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))
      · refine le_trans (μ.probOf_mono fun ω h => h.2) ?_
        exact hPost n hnPost hn3 rExtExtra rStop hCovGlo hCovExt hCovCon hCovStk
          (fun k pref hNS => let hA := hCovAux k pref hNS; ⟨hA.2.1, hA.2.2⟩) rs.1 rs.2 hCond.1 hCond.2
      · have hZ0 : μ.probOf (fun ω =>
            (IsGoodStkIdx rs.1 ∧
              ∀ i ∈ rs.1.template.nonRootPlacedSlots, paperRefinedCellIsLive p.R0 (band3RegionResCell (rs.1.template.region i))) ∧
            ∃ k ≤ N, stkResKAct (N := N) q rs.1 < k ∧ k ≤ prefixStop rStop ω ∧
              0 ≤ liftPrefixProc (fun (_ : Unit) => stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk rs.1 rs.2) () k ω) = 0 := by
          unfold FinProbSpace.probOf; exact Finset.sum_eq_zero fun ω _ => if_neg (fun h => hCond h.1)
        rw [hZ0]; positivity
    have hMicroLe : (m_micro : ℝ) ≤ 2 * (n : ℝ) ^ (p.eta1 / 3) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
      have hC := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (p.eta1 / 3) by positivity)).le
      dsimp [m_micro]; unfold egloMicroGridM
      by_cases hM1 : 1 ≤ Nat.ceil ((n : ℝ) ^ (p.eta1 / 3))
      · rw [max_eq_right hM1]; linarith only [hC,h1]
      · rw [max_eq_left (lt_of_not_ge hM1).le]; push_cast; linarith only [h1]
    have hPowMicro : ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1) ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by
      have hOneM : (1 : ℝ) + (m_micro : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
        have hSq : (m_micro : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMicroLe 2
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p.eta1 / 3)) 2, ← Real.rpow_mul hnPos.le,
              show p.eta1 / 3 * (2 : ℕ) = (2 / 3 : ℝ) * p.eta1 by push_cast; ring] at h1
          linarith only [h1]
        have hGe1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1) := Real.one_le_rpow hn1 (by have := p.eta1_pos; positivity)
        linarith only [hSq,hGe1]
      have hExpLe1 : ((2 / 3 : ℝ) * p.eta1) * ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ 1 := by
        have hC3 := p.C3_mul_Vmax_sq_mul_eta1_le
        have hC3Ge := p.C3_ge_400
        have hEps1 := p.heps0_lt1
        have hVGe : ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) ^ 2 := by
          have h1 : 2 * p.Mstk + 1 ≤ p.Vmax := by
            unfold ScheduleBase.Vmax
            exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (by decide)
          have h2 : (1 : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 86) p.Vmax_ge_86)
          have h3 : ((2 * p.Mstk + 1 : ℕ) : ℝ) ≤ (p.Vmax : ℝ) := by exact_mod_cast h1
          exact h3.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) h2).trans_eq (sq _).symm)
        have h400 : 400 * ((p.Vmax : ℝ) ^ 2 * p.eta1) ≤ 0.01 * p.eps0 := by
          have := mul_le_mul_of_nonneg_right hC3Ge (mul_nonneg (sq_nonneg (p.Vmax : ℝ)) p.eta1_pos.le)
          linarith only [this,hC3]
        have hM1 := mul_le_mul_of_nonneg_right hVGe p.eta1_pos.le
        linarith only [hM1,h400,hEps1]
      calc ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1)
          = (1 + (m_micro : ℝ) ^ 2) ^ (2 * p.Mstk + 1) := by push_cast; rfl
        _ ≤ (5 * (n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) ^ (2 * p.Mstk + 1) := pow_le_pow_left₀ (by positivity) hOneM _
        _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (((2 / 3 : ℝ) * p.eta1) * ((2 * p.Mstk + 1 : ℕ) : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 / 3 : ℝ) * p.eta1)) (2 * p.Mstk + 1), ← Real.rpow_mul hnPos.le]
        _ ≤ (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hExpLe1) (by positivity)
        _ = (5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ) := by rw [Real.rpow_one]
    have hCardIdx : (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Bool) : ℝ) ≤
        2 * C_stk_idx * (n : ℝ) ^ 3 := by
      have h1 : (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) : ℝ) ≤
          (n : ℝ) ^ 2 * (p.Mstk : ℝ) *
            ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
              (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
            ((1 + m_micro ^ 2 : ℕ) : ℝ) ^ (2 * p.Mstk + 1) := by
        exact_mod_cast card_stkResIdx_le n p.R0 M_dir m_micro D₀ p.Mstk
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
      calc 2 * (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk) : ℝ)
          ≤ 2 * ((n : ℝ) ^ 2 * (p.Mstk : ℝ) *
              ((2 : ℝ) ^ p.Mstk * (((paperRefinedCellFinset p.R0 M_dir).card : ℝ) * (1 + (D₀ : ℝ) ^ 2) *
                (Fintype.card (Band1StateSig p.R0) : ℝ)) ^ (2 * p.Mstk + 1)) *
              ((5 : ℝ) ^ (2 * p.Mstk + 1) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hPowMicro (by positivity))) (by norm_num)
        _ = 2 * C_stk_idx * (n : ℝ) ^ 3 := by dsimp [C_stk_idx]; ring
    have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) :=
      le_trans (Nat.floor_le (by unfold certMass; positivity))
        (mul_le_mul_of_nonneg_right (by unfold certMass; norm_num) hnPos.le)
    calc _ ≤ ∑ _rs ∈ (Finset.univ : Finset (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Bool)),
              4 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := le_trans hSum (Finset.sum_le_sum hEach)
      _ = (Fintype.card (StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk × Bool) : ℝ) *
            (4 * (N : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * C_stk_idx * (n : ℝ) ^ 3) * (4 * (2 * (n : ℝ)) * Real.exp (-((Real.log (n : ℝ)) ^ 2))) :=
          mul_le_mul hCardIdx (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNLe2n (by norm_num)) (Real.exp_pos _).le)
            (by positivity) (by dsimp [C_stk_idx]; positivity)
      _ = _ := by ring
  -- (3) `rCh` tail via `concretePaperSpecFull_charEnergyInt_tail_discharged`:
  have hStkEglo := hEglo n hnEglo hn3 D₀ rStop hCovStk
    (fun k pref hNS hQ => hCovGlo k pref hNS (Or.inl (Or.inr (Or.inr (Or.inl hQ)))))
    (fun k pref hNS => (hCovAux k pref hNS).2.2)
  have hT3 : μ.probOf (fun ω => prefixStop rCh ω ≤ N ∧ prefixStop rCh ω ≤ prefixStop rStop ω) ≤
      charEnergyTailBound M_dir D₀ n :=
    hCh n hnCh hn3 rExtExtra rStop
      (fun k pref hNS => (hDet n hnDet hn k pref (hCovGlo k pref hNS)).1)
      hCovExt
      (fun k pref hNS hQ => hCovGlo k pref hNS (Or.inl (Or.inr (Or.inr (Or.inl hQ)))))
      (fun k pref hNS hQH => hCovGlo k pref hNS (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hQH))))))
      (fun k pref hNS hSH => hCovGlo k pref hNS (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hSH)))))))))))
      (fun k pref hNS hC => hCovStk k pref hNS (Or.inr (Or.inr (Or.inl hC))))
      hStkEglo
  -- (4) `rZ` (`ruleZeroProbPrefix μ`) tail is identically `0`:
  have hT4 : μ.probOf (fun ω => prefixStop rZ ω ≤ N ∧ prefixStop rZ ω ≤ prefixStop rStop ω) = 0 := by
    unfold FinProbSpace.probOf
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · rw [if_neg]
      rintro ⟨hLeN, _⟩
      have hEx := (firstFailure_le_iff (fun k => rZ k (pathPrefix ω k)) ⟨N, Nat.lt_succ_self N⟩).mp hLeN
      rcases hEx with ⟨k, _, hZero⟩
      have hPos := prefixFiberProb_pos_of_prob_pos μ hP k
      exact hPos.ne' hZero
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      split_ifs <;> [exact h0; rfl]
  unfold stkFullActualTailBound; dsimp only
  linarith only [hUnion4, hT1, hT2, hT3, hT4]

end NoThreeInLine.Closure
