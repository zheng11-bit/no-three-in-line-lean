import NoThreeInLine.Closure.ConcreteGloRSAndDrift
import NoThreeInLine.Closure.ConcreteMissingHelpers

/-!
# Helper lemmas referenced by `ConcreteGloFinalDischarge` / `ConcreteStkCharEnergy*` (`ConcreteMissingHelpers3`)
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process

lemma egloT3_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    0 ≤ egloT3 hn R0 M_dir RB2 hm c₁ c₂ B₃ := by
  unfold egloT3
  dsimp only
  split_ifs
  · exact le_rfl
  · exact div_nonneg (egloBTrip_nonneg hn R0 M_dir RB2 hm c₁ c₂ B₃) (Nat.cast_nonneg _)

lemma band1BlockTargetRate_nonneg (M_dir n k : ℕ) (d : ℤ × ℤ) (b : ℤ) :
    0 ≤ band1BlockTargetRate M_dir n k d b := by
  unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
  have hNum := (band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    M_dir (certStageOfStep n k) d b).le
  have hDen : 0 ≤ betaTotOf (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d b)) * (n : ℝ) :=
    mul_nonneg (betaTotOf_band1ParamOfLoad_pos _).le (Nat.cast_nonneg _)
  exact div_nonneg hNum hDen

/-- For any constant `C` and `k ≥ 1`, eventually `C ≤ (ln n)^k`. -/
lemma exists_N_const_le_log_pow (C : ℝ) (k : ℕ) (hk : 1 ≤ k := by norm_num) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ n ≥ N0, C ≤ (Real.log (n : ℝ)) ^ k := by
  let C1 : ℝ := max C 1
  have hC1 : 1 ≤ C1 := le_max_right C 1
  refine ⟨max 3 (Nat.ceil (Real.exp C1)), le_max_left _ _, fun n hnGe => ?_⟩
  have hExpLe : Real.exp C1 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hnGe)
  have hLogGe : C1 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos C1) hExpLe
    rwa [Real.log_exp] at this
  have hLog1 : 1 ≤ Real.log (n : ℝ) := le_trans hC1 hLogGe
  have hPowEq : (Real.log (n : ℝ)) ^ k = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hPow1 : 1 ≤ (Real.log (n : ℝ)) ^ (k - 1) := one_le_pow₀ hLog1
  have hGe : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ k := by
    rw [hPowEq]; nlinarith
  linarith [le_max_left C 1]

/-- Partition identity: summing `|stateLabeledOpenSet st A σ|` over all Band-1 signatures equals `|st.openSet ∩ A|`. -/
theorem sum_card_stateLabeledOpenSet {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) :
    (∑ σ : Band1StateSig R0, (stateLabeledOpenSet st A σ).card) = (st.openSet ∩ A).card := by
  unfold stateLabeledOpenSet
  exact (Finset.card_eq_sum_card_fiberwise (f := siteStateSig st)
    (s := st.openSet ∩ A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

/-- Uniform constant upper bound on `concreteAlphaDiscDerivBarGen` at the certified schedule. -/
theorem concreteCellAlphaBarGen_le_const {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ)
    {j : ℕ} (hj : j ≤ Nat.floor (certMass * (n : ℝ))) (c : PaperRefinedCell R0) :
    concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 j c ≤
      certAlphaDiscDerivMax := by
  unfold concreteAlphaDiscDerivBarGen finsetMaxReal
  split_ifs with hNe
  · exact Finset.sup'_le hNe _ fun v' _ => concreteAlphaDiscDerivGen_le_const hn3 R0 M_dir RB2 hj v'
  · unfold certAlphaDiscDerivMax; norm_num

/-- Every Band-1 lattice line meets a micro-subcell in at most `n / m + 1` points. -/
theorem maxBand1LineInterCard_microSubCell_le {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m : ℕ} (hm : 0 < m) (B : MicroSubCell R0 m) :
    maxBand1LineInterCard (R0 := R0) (microSubCellPts hn R0 M_dir hm B) ≤ n / m + 1 := by
  have hCoordCap : ∀ (idx : Fin m),
      ((Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = idx.1).card ≤ n / m + 1 := by
    intro idx
    set S := (Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = idx.1
    by_cases hEmpty : S = ∅
    · rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
    · have hNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let xMin := S.min' hNe
      have hxMinMem : xMin ∈ S := Finset.min'_mem S hNe
      have hxMinEq : (m * xMin.1) / n = idx.1 := (Finset.mem_filter.mp hxMinMem).2
      have hxMinLo : idx.1 * n ≤ m * xMin.1 := by
        have := Nat.div_mul_le_self (m * xMin.1) n
        rw [hxMinEq] at this; exact this
      have hSub : S.image Fin.val ⊆ Finset.Icc xMin.1 (xMin.1 + n / m) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hGe : xMin.1 ≤ x.1 := Finset.min'_le S x hx
        have hxEq : (m * x.1) / n = idx.1 := (Finset.mem_filter.mp hx).2
        have hxHi : m * x.1 < (idx.1 + 1) * n := by
          have := (Nat.div_lt_iff_lt_mul hn).mp (by rw [hxEq]; exact Nat.lt_succ_self idx.1)
          simpa [Nat.mul_comm] using this
        have hDiffMul : m * (x.1 - xMin.1) < n := by
          have hSubMul : m * (x.1 - xMin.1) = m * x.1 - m * xMin.1 := Nat.mul_sub_left_distrib m x.1 xMin.1
          have hExpand : (idx.1 + 1) * n = idx.1 * n + n := Nat.succ_mul idx.1 n
          omega
        have hDiffLe : x.1 - xMin.1 ≤ n / m := by
          have hLt : x.1 - xMin.1 ≤ (n - 1) / m := by
            rw [Nat.le_div_iff_mul_le hm]
            have : m * (x.1 - xMin.1) ≤ n - 1 := by omega
            simpa [Nat.mul_comm] using this
          exact le_trans hLt (Nat.div_le_div_right (Nat.sub_le n 1))
        exact Finset.mem_Icc.mpr ⟨hGe, by omega⟩
      have hInj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hInj).symm
        _ ≤ (Finset.Icc xMin.1 (xMin.1 + n / m)).card := Finset.card_le_card hSub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]
  unfold maxBand1LineInterCard
  refine Finset.sup_le fun l _ => ?_
  let I := latticeLinePts l.dir l.toLatticeIntercept ∩ microSubCellPts hn R0 M_dir hm B
  by_cases hd1 : l.dir.1 = 0
  · have hd2 : l.dir.2 ≠ 0 := fun h2 => l.dir_ne_zero (Prod.ext hd1 h2)
    have hInj : Set.InjOn (Prod.snd : Fin n × Fin n → Fin n) (I : Set (Fin n × Fin n)) := by
      intro p hp q hq hSnd
      have hpL : l.dir.1 * (p.2 : ℤ) - l.dir.2 * (p.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      have hqL : l.dir.1 * (q.2 : ℤ) - l.dir.2 * (q.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
      rw [hd1, zero_mul, zero_sub] at hpL hqL
      have hMul : l.dir.2 * (p.1 : ℤ) = l.dir.2 * (q.1 : ℤ) := by linarith
      have hFstZ : (p.1 : ℤ) = (q.1 : ℤ) := mul_left_cancel₀ hd2 hMul
      exact Prod.ext (Fin.ext (by exact_mod_cast hFstZ)) hSnd
    have hImgSub : I.image Prod.snd ⊆ (Finset.univ : Finset (Fin n)).filter fun y => (m * y.1) / n = B.iy.1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hSq := (mem_microSubCellPts_iff hn R0 M_dir hm B p).mp (Finset.mem_inter.mp hp).2
      have hEqY : (m * p.2.1) / n = B.iy.1 := congrArg (fun q => q.2.1) hSq.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqY⟩
    calc I.card = (I.image Prod.snd).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).filter fun y => (m * y.1) / n = B.iy.1).card := Finset.card_le_card hImgSub
      _ ≤ n / m + 1 := hCoordCap B.iy
  · have hInj : Set.InjOn (Prod.fst : Fin n × Fin n → Fin n) (I : Set (Fin n × Fin n)) := by
      intro p hp q hq hFst
      have hpL : l.dir.1 * (p.2 : ℤ) - l.dir.2 * (p.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      have hqL : l.dir.1 * (q.2 : ℤ) - l.dir.2 * (q.1 : ℤ) = l.toLatticeIntercept :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
      have hFstZ : (p.1 : ℤ) = (q.1 : ℤ) := by rw [hFst]
      have hMul : l.dir.1 * (p.2 : ℤ) = l.dir.1 * (q.2 : ℤ) := by rw [hFstZ] at hpL; linarith
      have hSndZ : (p.2 : ℤ) = (q.2 : ℤ) := mul_left_cancel₀ hd1 hMul
      exact Prod.ext hFst (Fin.ext (by exact_mod_cast hSndZ))
    have hImgSub : I.image Prod.fst ⊆ (Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = B.ix.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have hSq := (mem_microSubCellPts_iff hn R0 M_dir hm B p).mp (Finset.mem_inter.mp hp).2
      have hEqX : (m * p.1.1) / n = B.ix.1 := congrArg (fun q => q.1.1) hSq.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqX⟩
    calc I.card = (I.image Prod.fst).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).filter fun x => (m * x.1) / n = B.ix.1).card := Finset.card_le_card hImgSub
      _ ≤ n / m + 1 := hCoordCap B.ix

/-- Summing micro-subcell open deviations `egloDeltaQTot` over all micro-squares recovers the macro cell deviation. -/
theorem sum_egloDeltaQTot_eq_macro_diff {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ) (k : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (c : PaperRefinedCell R0) :
    (∑ ij : Fin m × Fin m,
        egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩) =
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) -
        concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c := by
  have hMicro : ∀ ij : Fin m × Fin m,
      egloDeltaQTot hn R0 M_dir RB2 hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ =
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) -
        ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := fun ij => by
    unfold egloDeltaQTot egloDeltaQ egloQOpen
    rw [Finset.sum_sub_distrib]
    have hL : (∑ σ : Band1StateSig R0,
        ((stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩) σ).card : ℝ)) =
        ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) := by
      exact_mod_cast sum_card_stateLabeledOpenSet st (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩)
    have hR : (∑ σ : Band1StateSig R0,
        ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          band1SigProbStep M_dir n k c σ *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c) =
        ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
          concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_band1SigProbStep_eq_prod]
      unfold concreteQHatGen band1BetaTotStep; ring
    rw [hL, hR]
  simp_rw [hMicro]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hOpen : (∑ ij : Fin m × Fin m,
      ((st.openSet ∩ microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) =
      ((st.openSet ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    exact_mod_cast sum_inter_microSubCellPts_card hn R0 M_dir hm c st.openSet
  have hCell : (∑ ij : Fin m × Fin m,
      ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ)) =
      ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) := by
    have h1 := sum_inter_microSubCellPts_card hn R0 M_dir hm c Finset.univ
    simp only [Finset.univ_inter] at h1
    exact_mod_cast h1
  rw [hOpen, hCell]; rfl

/-- Macro-cell open-count deviation bound directly from `¬ ruleGloEgloQ`, summed over nonempty micro-squares. -/
theorem not_ruleGloEgloQ_implies_macro_open_diff (p : ScheduleBase)
    {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ) (c_Q : ℝ)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p hn M_dir RB2 c_Q k pref)
    (c : PaperRefinedCell p.R0) (hcFin : c ∈ paperRefinedCellFinset p.R0 M_dir)
    (hcLive : paperRefinedCellIsLive p.R0 c) (hkEx : k.1 ≤ paperRefinedCellExitTick n p.R0 c) :
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
    let st := pref (Fin.last k.1)
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c
    |((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) -
        concreteQRef hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c| ≤
      c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl := by
  intro m hm nonEmptySq st qSl
  rw [← sum_egloDeltaQTot_eq_macro_diff hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st c]
  have hSubSum : (∑ ij : Fin m × Fin m,
        egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ij.1, ij.2⟩) =
      ∑ ij ∈ nonEmptySq,
        egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ij.1, ij.2⟩ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
    have hE : microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
    unfold egloDeltaQTot egloDeltaQ egloQOpen stateLabeledOpenSet
    simp [hE]
  rw [hSubSum]
  have hEach : ∀ ij ∈ nonEmptySq,
      |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ij.1, ij.2⟩| ≤
        qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) := fun ij _ => by
    have hMemLive : (⟨c, ij.1, ij.2⟩ : MicroSubCell p.R0 m) ∈ liveMicroCellFinset p.R0 M_dir m :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, ij), Finset.mem_product.mpr ⟨hcFin, Finset.mem_univ ij⟩, rfl⟩, hcLive⟩
    have hNotCell : ¬ qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m) <
        ∑ σ : Band1StateSig p.R0,
          |egloQOpen hn p.R0 M_dir hm st ⟨c, ij.1, ij.2⟩ σ -
            ((microSubCellPts hn p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) *
              band1SigProbStep M_dir n k.1 c σ * qSl| := fun hGt =>
      hNotQ ⟨⟨⟨c, ij.1, ij.2⟩, hMemLive⟩, hkEx, hGt⟩
    have hLe := not_lt.mp hNotCell
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) hLe
  calc |∑ ij ∈ nonEmptySq,
          egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ij.1, ij.2⟩|
      ≤ ∑ ij ∈ nonEmptySq,
          |egloDeltaQTot hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c, ij.1, ij.2⟩| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij ∈ nonEmptySq, (qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
        Finset.sum_le_sum hEach
    _ = (nonEmptySq.card : ℝ) * (qSl * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl := by
        ring

/-- Symmetry of summed `band3CollinearPairs` when swapping the root set `A₃` and third set `A₂`. -/
theorem sum_band3CollinearPairs_swap_v_w {n : ℕ} (RB2 : ℕ)
    (A₁ A₂ A₃ : Finset (Fin n × Fin n)) :
    ∑ v ∈ A₃, band3CollinearPairs RB2 v A₁ A₂ =
      ∑ w ∈ A₂, band3CollinearPairs RB2 w A₁ A₃ := by
  classical
  let P : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) → Prop := fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    Collinear (toZ t.1) (toZ t.2.1) (toZ t.2.2) ∧
    RB2 < rInfVec (primVec ((t.2.1.1 : ℤ) - (t.1.1 : ℤ), (t.2.1.2 : ℤ) - (t.1.2 : ℤ)))
  have hEqCard : ∀ (X Y : Finset (Fin n × Fin n)),
      ∑ v ∈ X, band3CollinearPairs RB2 v A₁ Y =
        ((X ×ˢ (A₁ ×ˢ Y)).filter P).card := fun X Y => by
    unfold band3CollinearPairs
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hEqCard A₃ A₂, hEqCard A₂ A₃]
  refine Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hMem, hv1, hv2, h12, hCol, hH⟩
    rcases Finset.mem_product.mp hMem with ⟨hv, h12M⟩
    rcases Finset.mem_product.mp h12M with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h1, hv⟩⟩,
      h12.symm, hv2.symm, hv1.symm, ?_, ?_⟩
    · rw [collinear_iff_det2_eq_zero] at hCol ⊢
      unfold det2 Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
    · have hu1 : ((t.2.1.1 : ℤ) - (t.1.1 : ℤ), (t.2.1.2 : ℤ) - (t.1.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hv1
        have hx : (t.2.1.1 : ℤ) = (t.1.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have hy : (t.2.1.2 : ℤ) = (t.1.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast hx.symm)) (Fin.ext (by exact_mod_cast hy.symm))
      have hu2 : ((t.2.1.1 : ℤ) - (t.2.2.1 : ℤ), (t.2.1.2 : ℤ) - (t.2.2.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply h12
        have hx : (t.2.1.1 : ℤ) = (t.2.2.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have hy : (t.2.1.2 : ℤ) = (t.2.2.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))
      have hDet : det2 ((t.2.1.1 : ℤ) - (t.1.1 : ℤ), (t.2.1.2 : ℤ) - (t.1.2 : ℤ))
          ((t.2.1.1 : ℤ) - (t.2.2.1 : ℤ), (t.2.1.2 : ℤ) - (t.2.2.2 : ℤ)) = 0 := by
        have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
        unfold det2 at hc ⊢; unfold Process.toZ at hc; dsimp only at hc ⊢; linarith
      exact (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hH
  · intro t₁ _ t₂ _ hEq
    rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨hc, hb, ha⟩
    subst ha; subst hb; subst hc; rfl
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hMem, hz1, hz2, h12, hCol, hH⟩
    rcases Finset.mem_product.mp hMem with ⟨hz, h12M⟩
    rcases Finset.mem_product.mp h12M with ⟨h1, hv⟩
    refine ⟨(t.2.2, t.2.1, t.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨h1, hz⟩⟩, h12.symm, hz2.symm, hz1.symm, ?_, ?_⟩, rfl⟩
    · rw [collinear_iff_det2_eq_zero] at hCol ⊢
      unfold det2 Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith
    · have hu1 : ((t.2.1.1 : ℤ) - (t.1.1 : ℤ), (t.2.1.2 : ℤ) - (t.1.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hz1
        have hx : (t.2.1.1 : ℤ) = (t.1.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have hy : (t.2.1.2 : ℤ) = (t.1.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast hx.symm)) (Fin.ext (by exact_mod_cast hy.symm))
      have hu2 : ((t.2.1.1 : ℤ) - (t.2.2.1 : ℤ), (t.2.1.2 : ℤ) - (t.2.2.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply h12
        have hx : (t.2.1.1 : ℤ) = (t.2.2.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have hy : (t.2.1.2 : ℤ) = (t.2.2.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))
      have hDet : det2 ((t.2.1.1 : ℤ) - (t.1.1 : ℤ), (t.2.1.2 : ℤ) - (t.1.2 : ℤ))
          ((t.2.1.1 : ℤ) - (t.2.2.1 : ℤ), (t.2.1.2 : ℤ) - (t.2.2.2 : ℤ)) = 0 := by
        have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
        unfold det2 at hc ⊢; unfold Process.toZ at hc; dsimp only at hc ⊢; linarith
      exact (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hH

end NoThreeInLine.Closure
