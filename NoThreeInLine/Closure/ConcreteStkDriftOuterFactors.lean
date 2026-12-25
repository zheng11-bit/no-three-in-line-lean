import NoThreeInLine.Closure.ConcreteStkDriftOuterSuffix

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-- **EXPLICIT `D₀`-INDEPENDENT `P₁₈` ARITHMETIC-SMOOTHNESS TOLERANCE (`stkOuterEpsArithMax`)**:
    Depends STRICTLY on `(q, M_dir)` (never on `D₀` or `n`), calibrated so the outer-leaf (`r.pathLen = p.Mstk`)
    Lemma 6.6 smoothness error stays strictly below `(1 / 256) * p.c0 * (ln n / n) * stkResBarrierExact q r j`! -/
noncomputable def stkOuterEpsArithMax (q : certScheduleBaseActual.DEMParams) (M_dir : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let K_ref : ℕ := (paperRefinedCellFinset p.R0 M_dir).card
  let c_beta : ℝ := (0.225 * certEpsDir) ^ D
  let C_B3 : ℝ := (K_ref : ℝ) ^ 2 * (2 : ℝ) ^ D * (2 * p.uMax / c_beta) * 320001 * 25 + 2
  (1 / 256 : ℝ) * p.c0 / (2 * C_B3 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * (24 : ℝ) ^ (p.Mstk - 19) * (2 : ℝ) ^ (p.Mstk - 1))

lemma stkOuterEpsArithMax_pos (q : certScheduleBaseActual.DEMParams) (M_dir : ℕ) :
    0 < stkOuterEpsArithMax q M_dir := by
  unfold stkOuterEpsArithMax
  have hc0 : 0 < certScheduleBaseActual.c0 := certScheduleBaseActual.c0_pos
  have hBstk : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
  have hu : (0 : ℝ) < certScheduleBaseActual.uMax := lt_of_lt_of_le zero_lt_one certScheduleBaseActual.huMax_ge1
  have hEps : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  positivity


lemma stkP3_band1SigProbStep_nonneg_p3 {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    0 ≤ band1SigProbStep M_dir n k c σ := by
  unfold band1SigProbStep band1SigProbStepGen
  exact Finset.prod_nonneg fun d _ => by
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le

lemma stkP3_band1SigProbStep_le_one_p3 {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    band1SigProbStep M_dir n k c σ ≤ 1 := by
  unfold band1SigProbStep band1SigProbStepGen
  exact Finset.prod_le_one₀
    (fun d _ => by
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
    (fun d _ => by
      split_ifs
      · unfold band1Beta1StepGen beta1Of; exact stk_mul_exp_neg_le_one _
      · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))

private lemma band1SigProbStep_eq_prod_beta1_beta0_p3 {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
        concreteBeta1Cell M_dir n k c d) *
      (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = false),
        band1Beta0Step M_dir n k d.1 (c.band1Band d)) =
      band1SigProbStep M_dir n k c σ := by
  unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell band1Beta0Step
  have hPart : (Finset.univ : Finset (PaperBand1DirIdx R0)) =
      (Finset.univ.filter fun d => σ d = true) ∪ (Finset.univ.filter fun d => σ d = false) := by
    ext d; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; cases σ d <;> simp
  have hDisjD : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx R0 => σ d = true)
      (Finset.univ.filter fun d => σ d = false) :=
    Finset.disjoint_left.mpr fun d h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  conv_rhs => rw [hPart, Finset.prod_union hDisjD]
  congr 1
  · exact Finset.prod_congr rfl fun d hd => by rw [if_pos (Finset.mem_filter.mp hd).2]
  · exact Finset.prod_congr rfl fun d hd => by rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]

lemma stkP3_band1SigProbStep_le_prod_localAmp_p3 {R0 : ℕ} (K : ℝ) (hK : 0 ≤ K)
    {M_dir n k : ℕ} (hLogPos : 0 < Real.log (n : ℝ))
    (c : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    band1SigProbStep M_dir n k c σ ≤
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = true),
        localAmp K (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k c d) *
          (concreteBeta1Cell M_dir n k c d + 1) := by
  rw [← band1SigProbStep_eq_prod_beta1_beta0_p3 M_dir n k c σ]
  have hB0Le1 : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => σ d = false),
        band1Beta0Step M_dir n k d.1 (c.band1Band d)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
      (fun _ _ => by unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
  refine le_trans (mul_le_of_le_one_right (Finset.prod_nonneg fun d _ => concreteBeta1Cell_nonneg M_dir n k c d) hB0Le1) ?_
  exact Finset.prod_le_prod₀ (fun d _ => concreteBeta1Cell_nonneg M_dir n k c d) fun d _ => by
    have hA := (localAmp_bounds hK hLogPos (concreteBeta1Cell_nonneg M_dir n k c d)).1
    nlinarith only [hA, concreteBeta1Cell_nonneg M_dir n k c d]

lemma stkP3_stkResVScaleExact_nonneg_p3 {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 ≤ stkResVScaleExact hn M_dir RB2 hm D₀ M_stk r k := by
  rw [stkResVScaleExact_eq_prod]
  exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg _ _ _ _ _ _ _ _))
    (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) (Nat.cast_pos.mpr hn).le))
    (Finset.prod_nonneg fun _ _ => mul_nonneg (stkP3_band1SigProbStep_nonneg_p3 _ _ _ _ _) (Real.exp_pos _).le)

lemma stkP3_conResVScaleExact_outer_eq_p3 {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hMax : r.len.1 + 1 = M_stk) (x z : Fin n × Fin n) (j : ℕ) :
    let T_suf := stkResOuterSufTpl r hMax
    let freeOpT := T_suf.openSlots.filter fun i => ¬ (i.1 = 0 ∨ i.1 = 2 * (M_stk - 1))
    conResVScaleExact hn M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z) j =
      (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) +
        conResGeoFloor (stkResOuterConIdx r hMax x z)) *
      ((∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i)) / (n : ℝ)) *
       (∏ i ∈ freeOpT, band1SigProbStep M_dir n j (band3RegionResCell (T_suf.region i)) (T_suf.sig i) *
         concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)))) := by
  intro T_suf freeOpT
  have hFree : (stkResOuterConIdx r hMax x z).freeOpenSlots = freeOpT :=
    stkP3_stkRes_outer_freeOpenSlots_eq_p3 r hMax x z
  have hPl : (∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i))) =
      ∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i)) / (n : ℝ) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
  have hOp : (∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i))) *
      (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = true),
        concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
      (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = false),
        band1Beta0Step M_dir n j d.1 ((band3RegionResCell (T_suf.region i)).band1Band d)) =
      ∏ i ∈ freeOpT, band1SigProbStep M_dir n j (band3RegionResCell (T_suf.region i)) (T_suf.sig i) *
        concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← band1SigProbStep_eq_prod_beta1_beta0_p3 M_dir n j (band3RegionResCell (T_suf.region i)) (T_suf.sig i)]; ring
  unfold conResVScaleExact conResVScaleFull conResVScale conBeta0Prod
  simp_rw [hFree]
  change ((((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) +
      conResGeoFloor (stkResOuterConIdx r hMax x z)) *
    (∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) *
    (∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i))) *
    (∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i))) *
    (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = true),
      concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
    (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = false),
      band1Beta0Step M_dir n j d.1 ((band3RegionResCell (T_suf.region i)).band1Band d))) = _
  calc _ = (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax x z)).card : ℝ) +
            conResGeoFloor (stkResOuterConIdx r hMax x z)) *
          ((∏ i ∈ T_suf.placedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ T_suf.placedSlots, concreteRhoCell n j (band3RegionResCell (T_suf.region i)))) *
          ((∏ i ∈ freeOpT, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i))) *
            (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = true),
              concreteBeta1Cell M_dir n j (band3RegionResCell (T_suf.region i)) d) *
            (∏ i ∈ freeOpT, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => T_suf.sig i d = false),
              band1Beta0Step M_dir n j d.1 ((band3RegionResCell (T_suf.region i)).band1Band d))) := by ring
    _ = _ := by rw [hPl, hOp]; ring

lemma stkP3_stkResWCrit_pos_p3 (q : certScheduleBaseActual.DEMParams)
    {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 < stkResWCrit q (by omega : 0 < n) M_dir RB2 hm D₀ M_stk r k := by
  have hn2 : 2 ≤ n := by omega
  have hLPos : 0 < egloL n := egloL_pos hn2
  unfold stkResWCrit stkResPostGVVScaleExact stkBeta0Prod
  refine mul_pos conBeta0Inv_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (stkCV_pos q hn2 r.pathLen) (egloEClock_pos _ _ _))
    (Real.rpow_pos_of_pos hLPos _)) (Real.exp_pos _))
    (Finset.prod_pos fun i _ => mul_pos (localAmp_pos _ _ _) (by linarith only [concreteRhoCell_nonneg (n := n) k (band3RegionResCell (r.template.region i))])))
    (Finset.prod_pos fun i _ => Finset.prod_pos fun d _ => mul_pos (localAmp_pos _ _ _) (by linarith only [concreteBeta1Cell_nonneg M_dir n k (band3RegionResCell (r.template.region i)) d])))
    (stkResVScale_pos hn3 M_dir RB2 hm D₀ M_stk r k))
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _))

end NoThreeInLine.Closure
