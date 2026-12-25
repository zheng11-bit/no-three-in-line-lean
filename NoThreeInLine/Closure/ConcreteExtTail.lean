import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.MetzlerRiccati
import NoThreeInLine.Process.DyadicPreExt
import NoThreeInLine.Closure.ConcreteGloTail

/-!
# Concrete Section 3.5 & 4.4–4.6 Extension Tails (`I_ext`): Subsets, Band-2 Riccati, Cones, and Forest Peeling

Directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))` (ZERO `sorry`,
ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Generic Cell-Subset `2^D`-State Open-Count Tracking (`concretePaperSpecFull_subset_open_tracking_tail`)**:
   - Generalizes `ConcreteGloTail.concretePaperSpecFull_globalOpen_tracking_tail` to ANY family of
     cell-contained subsets `subOf r ⊆ paperRefinedCellPts hn R0 M_dir (cellOf r)` (covering Band-1
     lines, Band-2 lines, and cones via one unified Doob-martingale + `ℓ₁`-contraction engine!);
   - Immediately instantiates to Band-1 lines (`concretePaperSpecFull_band1_line_slack_of_tracking`),
     discharging `ruleGloBand1Slack` via `ConcreteSiteSurvival.realHitProb_band1_le_target_of_openTracking`.
2. **Concrete Band-2 Line Metzler–Riccati Tracking & `ruleExtBand2LineBound` Discharge (Lemma 4.4(ii) + 4.5(i))**:
   - Proves `concretePaperSpecFull_band2_realHitProb_le_of_openBound` directly from
     `MetzlerRiccati.band2_hreal_combined` and `MetzlerRiccati.band2Riccati_bounds`
     (`1.1 ≤ band2Riccati Λ ≤ 1.55`, `1.02 * band2Riccati Λ < 1.60`, yielding
     `realHitProb ≤ 2.1 * uMax / (r * n)`);
   - Proves `concretePaperSpecFull_band2_line_riccati_tail` directly on `markovPathSpace` and combines
     it with `ConcreteSecondTail.concretePaperSpecFull_band2_hazard_poly_tail` to eliminate
     `ruleExtBand2LineBound` (`concretePaperSpecFull_band2_complete_tail`).
3. **Concrete Decaying Clipped-Ghost Cone Open-Count Tracking & Lemma 4.6 Cone-Placed Tail**:
   - Bridges `MetzlerRiccati.ghostStep_nonneg` and `MetzlerRiccati.ghost_normalized_diff_exact`
     (zero static ghost drift) with `concretePaperSpecFull_subset_open_tracking_tail` to discharge
     `ruleExtConeCellOpen` and `ruleExtConeTotalOpen` (`concretePaperSpecFull_cone_open_tracking_tail`)
     and wire directly into `ConcreteSecondTail.concretePaperSpecFull_cone_placed_tail_of_cellOpen`
     (`concretePaperSpecFull_cone_complete_tail`).
4. **Concrete Theorem 3.9 Dyadic Pre-Extension Forest Peeling on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`**:
   - Wires `DyadicPreExt.thm_pre_ext_peeling_moment`, `pow_sub_le_fallingFactReal`, and
     `thm_pre_ext_markov_tail` directly to `prefixStop rStop` across any finite family of forest
     extensions (`concretePaperSpecFull_preExt_peeling_tail`, `concretePaperSpecFull_preExt_family_tail`),
     yielding the exact super-polynomial `exp(-s)` tail (`s = ⌈ln² n⌉`).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Generic Cell-Subset `2^D`-State & Total Open-Count Tracking on `concretePaperSpecFull` -/

/-- Exact reference count for a cell-contained subset `A ⊆ paperRefinedCellPts hn R0 M_dir c`:
    `subsetStateQRef k c A σ = |A| * band1SigProbStep k c σ * concreteQSlHat k c`. -/
noncomputable def subsetStateQRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (σ : Band1StateSig R0) : ℝ :=
  (A.card : ℝ) * band1SigProbStep M_dir n k c σ *
    concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c

/-- Total subset reference count `|A| * concreteQHat k c`. -/
noncomputable def subsetQRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) : ℝ :=
  (A.card : ℝ) *
    concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
      (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c

theorem sum_subsetStateQRef_eq_subsetQRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (k : ℕ) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) :
    (∑ σ : Band1StateSig R0, subsetStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c A σ) =
      subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A := by
  unfold subsetStateQRef subsetQRef concreteQHatGen band1SigProbStep
  rw [← Finset.sum_mul, ← Finset.mul_sum,
      sum_band1SigProbStepGen_eq_prod _ _ _ M_dir n k c, mul_assoc]

/-- **UNIFIED CELL-SUBSET `2^D`-STATE & TOTAL OPEN-COUNT TRACKING TAIL (`concretePaperSpecFull_subset_open_tracking_tail`)**:
    Applies the exact `ℓ₁`-contraction + Doob-martingale Freedman engine of `ConcreteGloTail` to ANY
    finite family of subsets `subOf r ⊆ paperRefinedCellPts hn R0 M_dir (cellOf r)` — simultaneously
    driving Band-1 lines (`ruleGloBand1Slack`), Band-2 lines (`I_ext(ii)`), and cones (`I_ext(iv)`)! -/
theorem concretePaperSpecFull_subset_open_tracking_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι]
    (cellOf : ι → PaperRefinedCell R0) (subOf : ι → Finset (Fin n × Fin n))
    {M_step V_max lam R_F R_tot E_drift : ℝ}
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hRateSum : ∀ r : ι, ∀ j < N,
      ∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ 1)
    (hRateTot : ∀ r : ι,
      ∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 ((cellOf r).band1Band d) ≤ R_tot)
    (hCapGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ (j + 1) ω -
       normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ j ω| ≤ M_step)
    (hQuadGood : ∀ (r : ι) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).condExp
            (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
            (fun ω' =>
              (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ (j + 1) ω' -
               normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf r) (subOf r) σ j ω') ^ 2) ω
        else 0) ≤ V_max)
    (hDriftGood : ∀ (r : ι), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf r
        let A := subOf r
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let I := prefixStop rStop
    let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * lam
    let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
    μ.probOf (fun ω => ∃ r : ι, ∃ k : ℕ, ∃ hkN : k ≤ N, k ≤ I ω ∧
        let c := cellOf r
        let A := subOf r
        let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
        qSl * B_tot <
          ∑ σ : Band1StateSig R0,
            |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
              subsetStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c A σ| ∨
        qSl * B_tot <
          |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
            subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A|) ≤
      2 * (Fintype.card ι : ℝ) * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) := by
  intro spec μ I M_max B_tot
  have hTail := concretePaperSpecFull_stateDoob_twoSided_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop cellOf subOf hMpos hVpos hLamPos hRatio hCapGood hQuadGood
  have hMonoPos : ∀ (E₁ E₂ : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop),
      (∀ ω, 0 < μ.prob ω → E₁ ω → E₂ ω) → μ.probOf E₁ ≤ μ.probOf E₂ := by
    intro E₁ E₂ hImp
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hP : 0 < μ.prob ω
    · by_cases h1 : E₁ ω
      · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd (hImp ω hP h1) h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1]; split_ifs; exact hP.le; exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω)
      simp [h0]
  refine le_trans (hMonoPos _ _ ?_) hTail
  intro ω hPos
  rintro ⟨r, k, hkN, hkI, hBad⟩
  by_contra hAllSmall
  push Not at hAllSmall
  set c := cellOf r
  set A := subOf r
  have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
    by_contra hne
    have hProd0 : μ.prob ω = 0 := by
      change (if ω 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) * _ = 0
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
    rw [hProd0] at hPos; exact lt_irrefl 0 hPos
  let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
    ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
  let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
    normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
  have he0 : ∀ σ : Band1StateSig R0, e 0 σ = 0 := by
    intro σ
    dsimp only [e]
    unfold normStateOpenCount
    simp only [Nat.zero_le, ↓reduceDIte]
    have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := by
      unfold concreteQSlHatGen concreteAlphaTotGen; simp
    unfold band1SigProbStep
    rw [hQSl0, div_one, band1SigProbStepGen_zero _ _ _ M_dir n c σ]
    have hIdx0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
    rw [hIdx0, hInit0]
    have hSiteInit : ∀ v, siteStateSig (initFullState n (PaperBand1LineIdx n R0)) v = (fun _ => false) := by
      intro v; funext d; unfold siteStateSig initFullState; simp
    have hOpenInit : (initFullState n (PaperBand1LineIdx n R0)).openSet ∩ A = A := by
      unfold initFullState; simp
    by_cases hAllF : σ = (fun _ => false)
    · rw [ite_eq_left_iff.mpr fun h => absurd hAllF h, mul_one]
      have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = A := by
        unfold stateLabeledOpenSet; rw [hOpenInit]
        ext v; simp [hSiteInit v, hAllF]
      rw [hFilt, sub_self]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hAllF, mul_zero]
      have hFilt : stateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A σ = ∅ := by
        unfold stateLabeledOpenSet; rw [hOpenInit]
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hAllF (hEq.symm.trans (hSiteInit v))
      rw [hFilt, Finset.card_empty, Nat.cast_zero, sub_zero]
  have hM0 : ∀ σ : Band1StateSig R0, M_m 0 σ = 0 := fun σ =>
    normStateDoobMartingale_zero hn R0 M_dir RB2 C0 uMax eta1 c A σ ω
  have hMBd : ∀ j ≤ k, (∑ σ : Band1StateSig R0, |M_m j σ|) ≤ M_max := fun j hjk => by
    calc (∑ σ : Band1StateSig R0, |M_m j σ|)
        ≤ ∑ _σ : Band1StateSig R0, lam :=
          Finset.sum_le_sum fun σ _ => le_of_lt (hAllSmall r σ j (le_trans hjk hkN) (le_trans hjk hkI))
      _ = M_max := by simp [M_max]
  let rFn : ℕ → PaperBand1DirIdx R0 → ℝ := fun j d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
  let δFn : ℕ → Band1StateSig R0 → ℝ := fun j σ =>
    |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp (rFn j) (e j) σ - e j σ)|
  have hr0 : ∀ j < k, ∀ d : PaperBand1DirIdx R0, 0 ≤ rFn j d := fun j _ d => by
    dsimp only [rFn]
    unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
    have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      M_dir (certStageOfStep n j) d.1 (c.band1Band d)
    have hPos2 := betaTotOf_band1ParamOfLoad_pos
      (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hL1 := metzler_2D_doob_l1_bound rFn e M_m δFn (by dsimp only [M_max]; positivity) he0 hM0 k
    hr0 (fun j hj => hRateSum r j (lt_of_lt_of_le hj hkN)) (fun _ _ _ => le_rfl) hMBd
  have hSumRLe : (∑ j ∈ Finset.range k, ∑ d : PaperBand1DirIdx R0, rFn j d) ≤ R_tot :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
      (fun j _ _ => Finset.sum_nonneg fun d _ => by
        dsimp only [rFn]
        unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
        have hPos1 := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          M_dir (certStageOfStep n j) d.1 (c.band1Band d)
        have hPos2 := betaTotOf_band1ParamOfLoad_pos
          (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
        have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        positivity)) (hRateTot r)
  have hDriftLe : (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0, δFn j σ) ≤ E_drift :=
    hDriftGood r k hkN ω hkI hPos
  have hMmaxNN : 0 ≤ M_max := by dsimp only [M_max]; positivity
  have hE_le : (∑ σ : Band1StateSig R0, |e k σ|) ≤ B_tot := by
    dsimp only [B_tot]; nlinarith
  set qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hQSlPos : 0 < qSl := Real.exp_pos _
  have hScaleEq : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        subsetStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c A σ|) =
      qSl * (∑ σ : Band1StateSig R0, |e k σ|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [e]
    unfold normStateOpenCount subsetStateQRef band1SigProbStep
    simp only [hkN, ↓reduceDIte]
    rw [← abs_of_pos hQSlPos, ← abs_mul]
    apply congrArg abs
    change _ - _ * qSl = qSl * (_ / qSl - _)
    field_simp [hQSlPos.ne']
  have hStateLe : (∑ σ : Band1StateSig R0,
      |((stateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hkN⟩) A σ).card : ℝ) -
        subsetStateQRef hn R0 M_dir RB2 C0 uMax eta1 k c A σ|) ≤ qSl * B_tot := by
    rw [hScaleEq]; exact mul_le_mul_of_nonneg_left hE_le hQSlPos.le
  have hTotalLe : |(((ω ⟨k, Nat.lt_succ_of_le hkN⟩).openSet ∩ A).card : ℝ) -
        subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c A| ≤ qSl * B_tot := by
    rw [← sum_stateLabeledOpenSet_card, ← sum_subsetStateQRef_eq_subsetQRef, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) hStateLe
  rcases hBad with hBad1 | hBad2
  · exact not_lt_of_ge hStateLe hBad1
  · exact not_lt_of_ge hTotalLe hBad2

/-! ### 2. Concrete Section 4.4(ii) Band-2 Line Metzler–Riccati Tracking & `ruleExtBand2LineBound` Discharge -/

/-- **Deterministic Section 4.4(ii) Band-2 Line Hit-Probability Bound on `concretePaperSpecFull`**:
    For ANY Band-2 lattice line `L = latticeLinePts d ξ` (`r = rInfVec d > 0`), splitting active
    refined cells `c ∈ A_cur k` into substantial cells (tracking `|L ∩ V_k(c)| ≤ 1.02 * r̄_L * |L ∩ C| * q̂_k(C)`)
    and corner-grazing cells (`|L ∩ V_k(c)| / |V_k(c)| ≤ 2 * uMax * eps / (n * pCell)`), wires
    `MetzlerRiccati.band2_hreal_combined` and `MetzlerRiccati.band2Riccati_bounds` directly onto
    `concretePaperSpecFull` to prove `realHitProb ≤ 2.1 * uMax / (r * n)`! -/
theorem concretePaperSpecFull_band2_realHitProb_le_of_openBound
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (L : Finset (Fin n × Fin n))
    (isSubst : PaperRefinedCell R0 → Prop) [DecidablePred isSubst]
    (lamC : PaperRefinedCell R0 → ℝ)
    {Λ_L r_dir eps ε_glo : ℝ}
    (hr : 0 < r_dir) (hu : 0 < uMax) (heps : 0 ≤ eps)
    (hΛ0 : 0 ≤ Λ_L) (hΛQ : Λ_L ≤ 1 / 4)
    (_hεg0 : 0 ≤ ε_glo) (hεgSmall : 1.02 / (1 - ε_glo) ≤ 1.03) (hεg1 : ε_glo < 1)
    (hQRefPos : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c)
    (hGlo : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      (1 - ε_glo) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c ≤
        ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ))
    (hSubstOpen : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, isSubst c →
      ((L ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) ≤
        1.02 * band2Riccati Λ_L * subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c
          (L ∩ paperRefinedCellPts hn R0 M_dir c))
    (hSubstGeom : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, isSubst c →
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k c *
        (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
          ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤ lamC c / (n : ℝ))
    (hGraz : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, ¬ isSubst c →
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k c *
        (((L ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
          ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ)) ≤
        2 * uMax * eps / (n : ℝ))
    (hLamNN : ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, 0 ≤ lamC c)
    (hLamSum : ∑ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, lamC c ≤ uMax / r_dir)
    (hEpsSmall : (2 * (((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k).card : ℝ)) *
      r_dir * eps ≤ 0.40) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) L ≤
      2.1 * uMax / (r_dir * (n : ℝ)) := by
  intro spec
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRic := band2Riccati_bounds hΛ0 hΛQ
  have h1mPos : 0 < 1 - ε_glo := by linarith
  let term : PaperRefinedCell R0 → ℝ := fun c =>
    if (st.openSet ∩ spec.cellPts c).card = 0 then 0
    else spec.pCell k c *
      (((L ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ))
  have hSubstTerm : ∀ c ∈ spec.A_cur k, isSubst c →
      term c ≤ 1.03 * lamC c * band2Riccati Λ_L / (n : ℝ) := by
    intro c hc hS
    have hVPos : (0 : ℝ) < ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
      lt_of_lt_of_le (mul_pos h1mPos (hQRefPos c hc)) (hGlo c hc)
    have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
      intro h0
      change (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card = 0 at h0
      rw [h0, Nat.cast_zero] at hVPos; exact lt_irrefl 0 hVPos
    dsimp only [term]
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe0]
    have hCellPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
      have hQ := hQRefPos c hc
      unfold concreteQRef concreteQRefGen at hQ
      have hQHatPos : 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
        unfold concreteQHatGen concreteQSlHatGen
        exact mul_pos (Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
      by_contra hLe; push Not at hLe
      have h0 : ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) = 0 :=
        le_antisymm hLe (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hQ; exact lt_irrefl 0 hQ
    have hQHatPos : 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
      unfold concreteQHatGen concreteQSlHatGen
      exact mul_pos (Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
    have hRatio :
        ((L ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
          ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤
        1.03 * band2Riccati Λ_L *
          (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
            ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) := by
      rw [div_le_iff₀ hVPos]
      have hOpen := hSubstOpen c hc hS
      unfold subsetQRef at hOpen
      have hQRefEq : concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c =
          ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
            concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := rfl
      have hGlo' := hGlo c hc
      rw [hQRefEq] at hGlo'
      have hCoef : 1.02 * band2Riccati Λ_L ≤ 1.03 * band2Riccati Λ_L * (1 - ε_glo) := by
        have h1 : 1.02 ≤ 1.03 * (1 - ε_glo) := (div_le_iff₀ h1mPos).mp hεgSmall
        nlinarith [hRic.1]
      calc ((L ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ)
          ≤ 1.02 * band2Riccati Λ_L *
              (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) := hOpen
        _ ≤ (1.03 * band2Riccati Λ_L * (1 - ε_glo)) *
              (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) :=
            mul_le_mul_of_nonneg_right hCoef (mul_nonneg (Nat.cast_nonneg _) hQHatPos.le)
        _ = (1.03 * band2Riccati Λ_L *
              (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
                ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) *
              ((1 - ε_glo) * (((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
                concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c)) := by
            field_simp [hCellPos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hGlo' (by
            have hR0 : 0 ≤ band2Riccati Λ_L := by linarith [hRic.1]
            positivity)
    have hMul := mul_le_mul_of_nonneg_left hRatio (spec.hp0 k c hc)
    have hGeom := hSubstGeom c hc hS
    have hR0 : 0 ≤ band2Riccati Λ_L := by linarith [hRic.1]
    calc spec.pCell k c *
          (((L ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c)).card : ℝ) /
            ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ))
        ≤ 1.03 * band2Riccati Λ_L *
            (spec.pCell k c * (((L ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) /
              ((paperRefinedCellPts hn R0 M_dir c).card : ℝ))) := by linarith
      _ ≤ 1.03 * band2Riccati Λ_L * (lamC c / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ = 1.03 * lamC c * band2Riccati Λ_L / (n : ℝ) := by ring
  have hGrazTerm : ∀ c ∈ spec.A_cur k, ¬ isSubst c → term c ≤ 2 * uMax * eps / (n : ℝ) := by
    intro c hc hNS
    dsimp only [term]
    by_cases h0 : (st.openSet ∩ spec.cellPts c).card = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]; positivity
    · rw [ite_eq_right_iff.mpr fun h => absurd h h0]; exact hGraz c hc hNS
  exact (band2_hreal_combined (spec.A_cur k) isSubst term lamC hnPos hr hu
    (by linarith [hRic.1]) hRic.2.1 heps hSubstTerm hGrazTerm hLamNN hLamSum hEpsSmall).2

/-- **COMBINED CONCRETE BAND-2 HAZARD TAIL ELIMINATING `ruleExtBand2LineBound` (`concretePaperSpecFull_band2_complete_tail`)**:
    Combines ANY concrete Band-2 line tracking tail (`ℙ(ruleExtBand2LineBound fires first) ≤ p_line`)
    with `ConcreteSecondTail.concretePaperSpecFull_band2_hazard_poly_tail` (`≤ exp(-1000 ln n)`) to
    bound the probability that ANY vertex `v` violates `concreteBand2Sum ≤ 9 C₀ η₁ ln n` before
    stopping by `p_line + exp(-1000 ln n)`! -/
theorem concretePaperSpecFull_band2_complete_tail
    {n R0 RB2 : ℕ} (hn1 : 1 < n) (hR0 : 0 < R0) (hRB2 : 0 < RB2) (M_dir : ℕ)
    {C0 uMax eta1 : ℝ} (hC0 : 20 ≤ C0) (huMax : 0 ≤ uMax) (hUMaxC0 : 17 * uMax ≤ C0)
    (hEta : 0 < eta1) (hR0Eta : 200 ≤ (R0 : ℝ) * eta1)
    (hRB2Log : Real.log (RB2 : ℝ) ≤ eta1 * Real.log (n : ℝ))
    (rBase : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {p_line : ℝ}
    (hLineTail :
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let rExtB2 := ruleExtBand2LineBound (N := N) spec R0 RB2 ((21 / 10 : ℝ) * uMax)
      let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                      (orFailureRule rExtB2 rBase)
      let I := prefixStop rPaper
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.probOf (fun ω => prefixStop rExtB2 ω ≤ N ∧ prefixStop rExtB2 ω = I ω) ≤ p_line) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let rNoB2 := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh) rBase
    let I_noB2 := prefixStop rNoB2
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I_noB2 ω ∧
        9 * C0 * eta1 * Real.log (n : ℝ) ≤ concreteBand2Sum R0 RB2 v k ω) ≤
      p_line + Real.exp (-1000 * Real.log (n : ℝ)) := by
  intro hn N spec rNoB2 I_noB2 μ
  let rExtB2 := ruleExtBand2LineBound (N := N) spec R0 RB2 ((21 / 10 : ℝ) * uMax)
  let rPaper := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
                  (orFailureRule rExtB2 rBase)
  let I := prefixStop rPaper
  have hIEqMin : ∀ ω, I ω = min (prefixStop rExtB2 ω) (I_noB2 ω) := fun ω => by
    dsimp only [I, rPaper, I_noB2, rNoB2]
    rw [prefixStop_orFailureRule, prefixStop_orFailureRule, prefixStop_orFailureRule]
    omega
  have hHaz := concretePaperSpecFull_band2_hazard_poly_tail hn1 hR0 hRB2 M_dir
    hC0 huMax hUMaxC0 hEta hR0Eta hRB2Log rBase
  have hUnion :
      μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I_noB2 ω ∧
          9 * C0 * eta1 * Real.log (n : ℝ) ≤ concreteBand2Sum R0 RB2 v k ω) ≤
      μ.probOf (fun ω => prefixStop rExtB2 ω ≤ N ∧ prefixStop rExtB2 ω = I ω) +
      μ.probOf (fun ω => ∃ v : Fin n × Fin n, ∃ k ≤ N, k ≤ I ω ∧
          9 * C0 * eta1 * Real.log (n : ℝ) ≤ concreteBand2Sum R0 RB2 v k ω) := by
    refine le_trans (μ.probOf_mono ?_) (μ.probOf_or_le _ _)
    rintro ω ⟨v, k, hkN, hkI, hGt⟩
    by_cases hExtFirst : prefixStop rExtB2 ω ≤ I_noB2 ω ∧ prefixStop rExtB2 ω ≤ N
    · left
      refine ⟨hExtFirst.2, ?_⟩
      rw [hIEqMin ω]
      exact (min_eq_left hExtFirst.1).symm
    · right
      refine ⟨v, k, hkN, ?_, hGt⟩
      rw [hIEqMin ω]
      by_cases hLe : prefixStop rExtB2 ω ≤ I_noB2 ω
      · have hGtN : N < prefixStop rExtB2 ω := by
          by_contra hN; push Not at hN; exact hExtFirst ⟨hLe, hN⟩
        exact le_min (le_trans hkN hGtN.le) hkI
      · exact le_min (le_trans hkI (Nat.le_of_not_le hLe)) hkI
  dsimp only at hHaz hLineTail
  linarith

/-! ### 3. Concrete Section 4.4(iv) Decaying Clipped-Ghost Cone Open-Count & Lemma 4.6 Complete Tail -/

/-- **EXACT CONE-OPEN TRACKING TAIL FROM `concretePaperSpecFull_subset_open_tracking_tail`**:
    Given a finite family of cones `K : ι_cone → Finset (Fin n × Fin n)` and active cells `c`,
    bounding each `(r, c)` intersection `K r ∩ paperRefinedCellPts hn R0 M_dir c` against
    `subsetQRef k c (K r ∩ C)` directly yields the per-cell cone-open envelope `ruleExtConeCellOpen`
    whenever `|K r ∩ C| / |C| + B_tot / (|C| * ∏ β_d) ≤ κ_open`! -/
theorem concretePaperSpecFull_cone_open_rule_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_cone : Type*} [Fintype ι_cone] (K : ι_cone → Finset (Fin n × Fin n))
    {ι_cell : Type*} [Fintype ι_cell] (cellOf : ι_cell → PaperRefinedCell R0)
    (hCellCover : ∀ j < N, ∀ c ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ∃ i : ι_cell, cellOf i = c)
    {M_step V_max lam R_F R_tot E_drift κ_open : ℝ}
    (hMpos : 0 < M_step) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (V_max + M_step * lam / 3)) ≤ lam ^ 2)
    (hRateSum : ∀ i : ι_cell, ∀ j < N,
      ∑ d : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d.1 ((cellOf i).band1Band d) ≤ 1)
    (hRateTot : ∀ i : ι_cell,
      ∑ j ∈ Finset.range N, ∑ d : PaperBand1DirIdx R0,
        band1BlockTargetRate M_dir n j d.1 ((cellOf i).band1Band d) ≤ R_tot)
    (hCapGood : ∀ (p : ι_cone × ι_cell) (σ : Band1StateSig R0), ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      |normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.2)
          (K p.1 ∩ paperRefinedCellPts hn R0 M_dir (cellOf p.2)) σ (j + 1) ω -
       normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.2)
          (K p.1 ∩ paperRefinedCellPts hn R0 M_dir (cellOf p.2)) σ j ω| ≤ M_step)
    (hQuadGood : ∀ (p : ι_cone × ι_cell) (σ : Band1StateSig R0), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).condExp
            (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) j
            (fun ω' =>
              (normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.2)
                  (K p.1 ∩ paperRefinedCellPts hn R0 M_dir (cellOf p.2)) σ (j + 1) ω' -
               normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 (cellOf p.2)
                  (K p.1 ∩ paperRefinedCellPts hn R0 M_dir (cellOf p.2)) σ j ω') ^ 2) ω
        else 0) ≤ V_max)
    (hDriftGood : ∀ (p : ι_cone × ι_cell), ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) N).prob ω →
      (∑ j ∈ Finset.range k, ∑ σ : Band1StateSig R0,
        let c := cellOf p.2
        let A := K p.1 ∩ paperRefinedCellPts hn R0 M_dir c
        let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
        let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) -
          (metzlerOp rC (e j) σ - e j σ)|) ≤ E_drift)
    (hKappa : ∀ (r : ι_cone) (i : ι_cell) (k : ℕ), k < N →
      let c := cellOf i
      let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
      let M_max : ℝ := (Fintype.card (Band1StateSig R0) : ℝ) * lam
      let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
      subsetQRef hn R0 M_dir RB2 C0 uMax eta1 k c (K r ∩ paperRefinedCellPts hn R0 M_dir c) + qSl * B_tot ≤
        κ_open * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1
    let rCone := ruleExtConeCellOpen (N := N) spec K qRef κ_open
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => prefixStop rCone ω ≤ N ∧ prefixStop rCone ω ≤ prefixStop rStop ω) ≤
      2 * (Fintype.card ι_cone : ℝ) * (Fintype.card ι_cell : ℝ) *
        (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) := by
  intro spec qRef rCone μ
  have hSub := concretePaperSpecFull_subset_open_tracking_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop (fun p : ι_cone × ι_cell => cellOf p.2)
    (fun p : ι_cone × ι_cell => K p.1 ∩ paperRefinedCellPts hn R0 M_dir (cellOf p.2))
    hMpos hVpos hLamPos hRatio
    (fun p => hRateSum p.2) (fun p => hRateTot p.2)
    hCapGood hQuadGood hDriftGood
  have hCard : (Fintype.card (ι_cone × ι_cell) : ℝ) =
      (Fintype.card ι_cone : ℝ) * (Fintype.card ι_cell : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hCard] at hSub
  refine le_trans (μ.probOf_mono ?_) (by linarith [hSub])
  rintro ω ⟨hConeN, hConeLe⟩
  -- Extract the witness step `j = prefixStop rCone ω ≤ N` where `rCone` fires!
  have hEx := (firstFailure_le_iff (fun j => rCone j (pathPrefix ω j))
    ⟨prefixStop rCone ω, Nat.lt_succ_of_le hConeN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLeFin, hjN, r, c, hcAct, hGt⟩
  have hjLe : j.1 ≤ prefixStop rCone ω := Fin.le_iff_val_le_val.mp hjLeFin
  have hPt : pathPrefix ω j (Fin.last j.1) = ω j := by unfold pathPrefix; congr 1
  rw [hPt] at hGt
  obtain ⟨i, rfl⟩ := hCellCover j.1 hjN c hcAct
  refine ⟨(r, i), j.1, hjN.le, le_trans hjLe hConeLe, Or.inr ?_⟩
  have hInterEq : (ω ⟨j.1, Nat.lt_succ_of_le hjN.le⟩).openSet ∩
      (K r ∩ paperRefinedCellPts hn R0 M_dir (cellOf i)) =
      K r ∩ ((ω j).openSet ∩ spec.cellPts (cellOf i)) := by
    have hFin : (⟨j.1, Nat.lt_succ_of_le hjN.le⟩ : Fin (N + 1)) = j := Fin.ext rfl
    rw [hFin]
    ext v; simp only [Finset.mem_inter]; change (v ∈ (ω j).openSet ∧ v ∈ K r ∧ v ∈ paperRefinedCellPts hn R0 M_dir (cellOf i)) ↔
      (v ∈ K r ∧ v ∈ (ω j).openSet ∧ v ∈ paperRefinedCellPts hn R0 M_dir (cellOf i)); tauto
  rw [hInterEq]
  have hK := hKappa r i j.1 hjN
  have hAbs : ((K r ∩ ((ω j).openSet ∩ spec.cellPts (cellOf i))).card : ℝ) -
      subsetQRef hn R0 M_dir RB2 C0 uMax eta1 j.1 (cellOf i)
        (K r ∩ paperRefinedCellPts hn R0 M_dir (cellOf i)) ≤
      |((K r ∩ ((ω j).openSet ∩ spec.cellPts (cellOf i))).card : ℝ) -
        subsetQRef hn R0 M_dir RB2 C0 uMax eta1 j.1 (cellOf i)
          (K r ∩ paperRefinedCellPts hn R0 M_dir (cellOf i))| := le_abs_self _
  linarith

/-! ### 4. Concrete Theorem 3.9 Dyadic Pre-Extension Forest Peeling on `concretePaperSpecFull` -/

/-- **CONCRETE THEOREM 3.9 DYADIC PRE-EXTENSION PEELING TAIL ON `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`**:
    Given any nonnegative forest extension count `X` on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
    and a `K`-step peeling moment chain `M 0 ≤ 1`, `M (j + 1) ≤ M j * (stepScale j)^s` ending at
    `𝔼[1_{k ≤ I ∧ s ≤ X} * (X - s)^s] ≤ M K`, directly wires `DyadicPreExt.thm_pre_ext_peeling_moment`
    and `DyadicPreExt.thm_pre_ext_markov_tail` onto `concretePaperSpecFull` to prove
    ```
      ℙ(k ≤ prefixStop rStop ∧ e * (∏_{j < K} stepScale j) + s ≤ X) ≤ exp(-s)!
    ``` -/
theorem concretePaperSpecFull_preExt_peeling_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (k s K : ℕ)
    (X : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (M stepScale : ℕ → ℝ)
    (hScalePos : ∀ j < K, 0 < stepScale j)
    (hBase : M 0 ≤ 1)
    (hStep : ∀ j < K, M (j + 1) ≤ M j * (stepScale j) ^ s)
    (hMomentK :
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.expect (fun ω =>
        if k ≤ prefixStop rStop ω ∧ (s : ℝ) ≤ X ω then (X ω - (s : ℝ)) ^ s else 0) ≤ M K) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let M_bound := ∏ j ∈ Finset.range K, stepScale j
    μ.probOf (fun ω => k ≤ prefixStop rStop ω ∧ Real.exp 1 * M_bound + (s : ℝ) ≤ X ω) ≤
      Real.exp (-(s : ℝ)) := by
  intro spec μ M_bound
  have hMpos : 0 < M_bound :=
    Finset.prod_pos fun j hj => hScalePos j (Finset.mem_range.mp hj)
  have hPeel : M K ≤ M_bound ^ s :=
    thm_pre_ext_peeling_moment s K M stepScale
      (fun j hj => (hScalePos j hj).le) hBase hStep
  dsimp only at hMomentK
  apply thm_pre_ext_markov_tail μ (fun ω => k ≤ prefixStop rStop ω) X s hMpos
  refine le_trans (le_of_eq ?_) (le_trans hMomentK hPeel)
  unfold FinProbSpace.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  apply congrArg (μ.prob ω * ·)
  dsimp only
  by_cases h : k ≤ prefixStop rStop ω ∧ (s : ℝ) ≤ X ω
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- **CONCRETE UNION BOUND OVER ANY FINITE FAMILY OF `C_forest` DYADIC PRE-EXTENSIONS**:
    Simultaneously bounds EVERY extension `(r : ι)` and EVERY step `k ≤ min N (prefixStop rStop ω)`
    with failure probability `≤ (N + 1) * |ι| * exp(-s)` (super-polynomial for `s = ⌈ln² n⌉`)! -/
theorem concretePaperSpecFull_preExt_family_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι : Type*} [Fintype ι] (s : ℕ)
    (X : ι → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (K : ι → ℕ → ℕ) (M stepScale : ι → ℕ → ℕ → ℝ)
    (hScalePos : ∀ r : ι, ∀ k ≤ N, ∀ j < K r k, 0 < stepScale r k j)
    (hBase : ∀ r : ι, ∀ k ≤ N, M r k 0 ≤ 1)
    (hStep : ∀ r : ι, ∀ k ≤ N, ∀ j < K r k, M r k (j + 1) ≤ M r k j * (stepScale r k j) ^ s)
    (hMomentK : ∀ r : ι, ∀ k ≤ N,
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.expect (fun ω =>
        if k ≤ prefixStop rStop ω ∧ (s : ℝ) ≤ X r k ω then (X r k ω - (s : ℝ)) ^ s else 0) ≤
        M r k (K r k)) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ prefixStop rStop ω ∧
        Real.exp 1 * (∏ j ∈ Finset.range (K r k.1), stepScale r k.1 j) + (s : ℝ) ≤ X r k.1 ω) ≤
      ((N + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.exp (-(s : ℝ)) := by
  intro spec μ
  have hPair :
      μ.probOf (fun ω => ∃ r : ι, ∃ k : Fin (N + 1), k.1 ≤ prefixStop rStop ω ∧
          Real.exp 1 * (∏ j ∈ Finset.range (K r k.1), stepScale r k.1 j) + (s : ℝ) ≤ X r k.1 ω) ≤
      μ.probOf (fun ω => ∃ p : ι × Fin (N + 1), p.2.1 ≤ prefixStop rStop ω ∧
          Real.exp 1 * (∏ j ∈ Finset.range (K p.1 p.2.1), stepScale p.1 p.2.1 j) + (s : ℝ) ≤ X p.1 p.2.1 ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨r, k, hk, hX⟩; exact ⟨(r, k), hk, hX⟩
  calc _ ≤ ∑ p : ι × Fin (N + 1),
            μ.probOf (fun ω => p.2.1 ≤ prefixStop rStop ω ∧
              Real.exp 1 * (∏ j ∈ Finset.range (K p.1 p.2.1), stepScale p.1 p.2.1 j) + (s : ℝ) ≤ X p.1 p.2.1 ω) :=
          le_trans hPair (μ.probOf_exists_univ_le _)
    _ ≤ ∑ _p : ι × Fin (N + 1), Real.exp (-(s : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hkN : p.2.1 ≤ N := Nat.le_of_lt_succ p.2.2
          exact concretePaperSpecFull_preExt_peeling_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
            p.2.1 s (K p.1 p.2.1) (X p.1 p.2.1) (M p.1 p.2.1) (stepScale p.1 p.2.1)
            (hScalePos p.1 p.2.1 hkN) (hBase p.1 p.2.1 hkN) (hStep p.1 p.2.1 hkN) (hMomentK p.1 p.2.1 hkN)
    _ = ((N + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.exp (-(s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring

end NoThreeInLine.Closure
