import NoThreeInLine.Closure.ConcreteStkDevTail

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1100000

/-! ### 4. Section-4 Bridge Lemmas & Master `ruleStkResDevWinActual` Tail Discharge -/

/-- Exact slot-factor product identity `stkResTailPFac r hLen k * stkResFullPFac r⁻ k = stkResFullPFac r k`. -/
lemma stkResTailPFac_mul_fullPFac_prefix_eq {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hLen : 1 ≤ r.len.1) (k : ℕ) :
    stkResTailPFac hn M_dir RB2 r hLen k *
      stkResFullPFac hn M_dir RB2 (stkResPrefix r hLen) k =
    stkResFullPFac hn M_dir RB2 r k := by
  let p := certScheduleBaseActual
  set r_pre := stkResPrefix r hLen
  let embed : Fin (2 * (r_pre.len.1 + 1) + 1) → Fin (2 * (r.len.1 + 1) + 1) :=
    fun i => ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
  have hEmbInj : Function.Injective embed := fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)
  let last_j : Fin r.pathLen := ⟨r.len.1, by unfold StkResIdx.pathLen; omega⟩
  let iMid : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 1, by omega⟩
  let iEnd : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 2, by omega⟩
  have hMid : r.template.isPlaced iMid = r.template.midPlaced last_j :=
    r.template.isPlaced_midSlot last_j
  have hNotEmbMid : iMid ∉ r_pre.template.nonRootPlacedSlots.image embed ∧ iMid ∉ r_pre.template.nonRootOpenSlots.image embed := by
    constructor <;> (intro h; rcases Finset.mem_image.mp h with ⟨x, _, hEq⟩; have := congrArg Fin.val hEq; have := x.2; dsimp [embed, iMid, r_pre, stkResPrefix] at *; omega)
  have hNotEmbEnd : iEnd ∉ r_pre.template.nonRootOpenSlots.image embed := by
    intro h; rcases Finset.mem_image.mp h with ⟨x, _, hEq⟩; have := congrArg Fin.val hEq; have := x.2; dsimp [embed, iEnd, r_pre, stkResPrefix] at *; omega
  have hEmbPl : ∀ i : Fin (2 * (r_pre.len.1 + 1) + 1), r_pre.template.isPlaced i = r.template.isPlaced (embed i) := fun i => by
    unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
    · dsimp [r_pre, stkResPrefix, embed]
    · rfl
  have hPlSub : r.template.nonRootPlacedSlots =
      if r.template.midPlaced last_j = true then insert iMid (r_pre.template.nonRootPlacedSlots.image embed)
      else r_pre.template.nonRootPlacedSlots.image embed := by
    ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hM
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hT, hx0⟩
        by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
        · right; refine ⟨⟨x.1, hLt⟩, ⟨?_, hx0⟩, Fin.ext rfl⟩; rw [hEmbPl]; exact hT
        · left; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
          · apply Fin.ext; have := x.2; dsimp [iMid, r_pre, stkResPrefix] at *; omega
      · rintro (rfl | ⟨y, ⟨hyT, hy0⟩, rfl⟩)
        · exact ⟨hMid.trans hM, by simp [iMid]⟩
        · exact ⟨by rw [← hEmbPl]; exact hyT, hy0⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hT, hx0⟩
        have hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1 := by
          by_contra hGe; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
          · have hxEq : x.1 / 2 = r.len.1 := by have := x.2; dsimp [r_pre, stkResPrefix] at hGe; omega
            have hMEq : r.template.midPlaced last_j = true := by convert hT using 2; exact Fin.ext hxEq.symm
            exact hM hMEq
        exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hT, hx0⟩, Fin.ext rfl⟩
      · rintro ⟨y, ⟨hyT, hy0⟩, rfl⟩; exact ⟨by rw [← hEmbPl]; exact hyT, hy0⟩
  have hOpSub : r.template.nonRootOpenSlots =
      if r.template.midPlaced last_j = true then insert iEnd (r_pre.template.nonRootOpenSlots.image embed)
      else insert iMid (insert iEnd (r_pre.template.nonRootOpenSlots.image embed)) := by
    ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hM
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hF, hx0⟩
        by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
        · right; exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hF, hx0⟩, Fin.ext rfl⟩
        · left; apply Fin.ext; by_contra hNe
          have hxMid : x.1 = 2 * r.len.1 + 1 := by have := x.2; dsimp [iEnd, r_pre, stkResPrefix] at *; omega
          unfold Band3PathTemplateRes.isPlaced at hF; rw [dif_pos (by omega)] at hF
          have hEqJ : (⟨x.1 / 2, by omega⟩ : Fin (r.len.1 + 1)) = last_j := Fin.ext (by dsimp [last_j]; omega)
          rw [hEqJ, hM] at hF; cases hF
      · rintro (rfl | ⟨y, ⟨hyF, hy0⟩, rfl⟩)
        · exact ⟨by unfold Band3PathTemplateRes.isPlaced; simp [iEnd, show (2 * r.len.1 + 2) % 2 = 0 by omega], by simp [iEnd]⟩
        · exact ⟨by rw [← hEmbPl]; exact hyF, hy0⟩
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hF, hx0⟩
        by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
        · right; right; exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hF, hx0⟩, Fin.ext rfl⟩
        · have hOr : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2 := by have := x.2; dsimp [r_pre, stkResPrefix] at *; omega
          rcases hOr with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Or.inl (Fin.ext h2))
      · rintro (rfl | rfl | ⟨y, ⟨hyF, hy0⟩, rfl⟩)
        · exact ⟨hMid.trans (Bool.eq_false_iff.mpr hM), by simp [iMid]⟩
        · exact ⟨by unfold Band3PathTemplateRes.isPlaced; simp [iEnd, show (2 * r.len.1 + 2) % 2 = 0 by omega], by simp [iEnd]⟩
        · exact ⟨by rw [← hEmbPl]; exact hyF, hy0⟩
  unfold stkResFullPFac
  dsimp only [stkResTailPFac]
  rw [hPlSub, hOpSub]
  split_ifs with hM
  · rw [Finset.prod_insert hNotEmbMid.1, Finset.prod_insert hNotEmbEnd,
        Finset.prod_image (fun _ _ _ _ h => hEmbInj h), Finset.prod_image (fun _ _ _ _ h => hEmbInj h)]
    have hE1 : (∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region (embed i))) / (n : ℝ)) =
        ∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ) := rfl
    have hE2 : (∏ i ∈ r_pre.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region (embed i))) (r.template.sig (embed i)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (embed i)))) =
        ∏ i ∈ r_pre.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r_pre.template.region i)) (r_pre.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) := rfl
    rw [hE1, hE2]; dsimp only [iMid,iEnd,last_j]; ring
  · have hNotMidIn : iMid ∉ insert iEnd (r_pre.template.nonRootOpenSlots.image embed) := by
      intro h; rcases Finset.mem_insert.mp h with hEq | hIn
      · have := congrArg Fin.val hEq; dsimp [iMid, iEnd] at this; omega
      · exact hNotEmbMid.2 hIn
    rw [Finset.prod_insert hNotMidIn, Finset.prod_insert hNotEmbEnd,
        Finset.prod_image (fun _ _ _ _ h => hEmbInj h), Finset.prod_image (fun _ _ _ _ h => hEmbInj h)]
    have hE1 : (∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region (embed i))) / (n : ℝ)) =
        ∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ) := rfl
    have hE2 : (∏ i ∈ r_pre.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r.template.region (embed i))) (r.template.sig (embed i)) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (embed i)))) =
        ∏ i ∈ r_pre.template.nonRootOpenSlots,
          band1SigProbStep M_dir n k (band3RegionResCell (r_pre.template.region i)) (r_pre.template.sig i) *
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) := rfl
    rw [hE1, hE2]; dsimp only [iMid,iEnd,last_j]; ring

/-- Helper: `stkResFullPFac r k` is nonnegative and `(|G(r)| + stkResGeoEnv r) * stkResFullPFac r k ≤ stkResVScaleFull r k`. -/
lemma stkResFullPFac_mul_geo_le_vScaleFull {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 ≤ stkResFullPFac hn M_dir RB2 r k ∧
    (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
      stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
      stkResFullPFac hn M_dir RB2 r k ≤
      stkResVScaleFull hn M_dir RB2 hm D₀ M_stk r k := by
  let p := certScheduleBaseActual
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSigLe : ∀ c σ, 0 ≤ band1SigProbStep M_dir n k c σ ∧
      band1SigProbStep M_dir n k c σ ≤
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true), concreteBeta1Cell M_dir n k c d := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen
    have hP0 : ∀ d : PaperBand1DirIdx p.R0, 0 ≤ if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) := fun d => by
      split_ifs
      · exact concreteBeta1Cell_nonneg M_dir n k c d
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    refine ⟨Finset.prod_nonneg fun d _ => hP0 d, ?_⟩
    have hPart : (Finset.univ : Finset (PaperBand1DirIdx p.R0)) =
        (Finset.univ.filter fun d => σ d = true) ∪ (Finset.univ.filter fun d => σ d = false) := by
      ext d; simp
    have hDisj : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = true)
        (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = false) :=
      Finset.disjoint_left.mpr fun d h1 h2 => Bool.false_ne_true ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
    conv_lhs => rw [hPart, Finset.prod_union hDisj]
    have hT : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) =
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true), concreteBeta1Cell M_dir n k c d :=
      Finset.prod_congr rfl fun d hd => if_pos (Finset.mem_filter.mp hd).2
    have hF : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
          else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) ≤ 1 :=
      Finset.prod_le_one₀ (fun d _ => hP0 d) fun d hd => by
        rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]
        unfold band1Beta0StepGen beta0Of
        exact Real.exp_le_one_iff.mpr (by linarith [band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d))])
    rw [hT]; exact mul_le_of_le_one_right (Finset.prod_nonneg fun d _ => concreteBeta1Cell_nonneg M_dir n k c d) hF
  have hPF0 : 0 ≤ stkResFullPFac hn M_dir RB2 r k := by
    unfold stkResFullPFac
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg _ _) hnPos.le)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (hSigLe _ _).1 (Real.exp_pos _).le)
  refine ⟨hPF0, ?_⟩
  have hOpLe : (∏ i ∈ r.template.nonRootOpenSlots,
        band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) ≤
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i))) *
      (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hSigLe _ _).1 (Real.exp_pos _).le) fun i _ => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hSigLe _ _).2 (Real.exp_pos _).le
  have hPlEq : (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) =
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
  unfold stkResFullPFac stkResVScaleFull stkResVScale
  rw [hPlEq]
  have hP0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / n) *
      (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _)
  have hGeo0 : 0 ≤ ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ M_stk r :=
    add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ M_stk r)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOpLe hP0) hGeo0).trans_eq (by ring)

end NoThreeInLine.Closure
