import NoThreeInLine.Closure.ConcreteStkDevProducts
import NoThreeInLine.Closure.ConcreteStkDevInitial

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

set_option maxHeartbeats 1100000

/-- **BRIDGE LEMMA 1 (`stkRes_tv_k0_zero_badJoin_le`)**:
    For `k₀ = stkResK0 r = 0` and `1 ≤ r.len.1`, proves the exact `C_join0 * (1 / RB2) * stkResVScaleFull r k`
    bad-join mismatch bound for the `TV` target by applying `stkRes_badJoin_card_le` at `j = 0`
    (`initFullState`) to the all-open, all-state-0 geometric twin `r₀` of `r`! -/
theorem stkRes_tv_k0_zero_badJoin_le
    {n M_dir RB2 m_micro D₀ : ℕ} (hn3 : 3 ≤ n)
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hRB2Pos : 1 ≤ RB2)
    (hRB2LeR : RB2 ≤ Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)))
    (hRLeN : Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hPre0 : PreExtBoundAt (by omega : 0 < n) M_dir RB2 0
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0)))
    (hQSl0 : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      0 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 0 c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((Nat.floor ((n : ℝ) ^ ((20 / 100 : ℝ) * certEps0)) : ℕ) : ℝ)) *
        (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hElig : StkResDevEligible r) (hLen : 1 ≤ r.len.1)
    {k : ℕ} (st₀ : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNotRet : ¬ stkResRetired r k st₀)
    (hk0Z : stkResK0 r = 0) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_join0 : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * 64) + (p.Mstk : ℝ) * 4096) * 1 * ((24 : ℝ) ^ p.Mstk + 1)
    let r_pre := stkResPrefix r hLen
    |(∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k) *
      stkResFullPFac hn M_dir RB2 r_pre k -
      stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀| ≤
      C_join0 * (1 / (RB2 : ℝ)) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro hn p D C_join0 r_pre
  -- Construct the all-open, all-state-0 geometric twin `r₀` of `r`:
  let r₀ : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk :=
    { root := r.root, len := r.len
      template := { midPlaced := fun _ => false, region := r.template.region, sig := fun _ _ => false } }
  let stInit := initFullState n (PaperBand1LineIdx n p.R0)
  have hGood0 : IsGoodStkIdx r₀ := ⟨hElig.1.1, fun h => by cases h⟩
  have hNotRet0 : ¬ stkResRetired r₀ 0 stInit := fun hR => by
    rcases hR with hRoot | ⟨i, hiOp0, hBad⟩
    · simp [stInit, initFullState] at hRoot
    · rcases hBad with hNL | hLt
      · have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hiOp0).2
        by_cases hPl : r.template.isPlaced i = true
        · exact hNL (hElig.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩, hi0⟩)).1
        · exact hNotRet (Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hPl⟩, hi0⟩, Or.inl hNL⟩)
      · exact Nat.not_lt_zero _ hLt
  have hInv0 : StateInvariant 0 stInit.toProcessState := stateInvariant_init n
  have hDisj0 : Disjoint stInit.openSet stInit.placed := by simp [stInit, initFullState]
  have hAllValid : ∀ (r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
      (∀ j, r'.template.midPlaced j = false) → (∀ i d, r'.template.sig i d = false) →
      stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' stInit =
        stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r' := fun r' hM hS => by
    unfold stkResValidSet; refine Finset.filter_true_of_mem fun f _ => ?_
    constructor
    · intro i _ hp
      unfold Band3PathTemplateRes.isPlaced at hp
      split_ifs at hp <;> simp [hM] at hp
    · intro i _ _
      refine ⟨Finset.mem_univ _, funext fun d => ?_⟩
      rw [hS]
      simp [siteStateSig, stInit, initFullState]
  have hValid0 : stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ stInit =
      stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r := hAllValid r₀ (fun _ => rfl) (fun _ _ => rfl)
  have hValid0Pre : stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r₀ hLen) stInit =
      stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre :=
    hAllValid (stkResPrefix r₀ hLen) (fun _ => rfl) (fun _ _ => rfl)
  have hRaw0Tail : ∀ y : Fin n × Fin n,
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r₀ hLen y) stInit =
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y)).card : ℝ) := fun y => by
    rw [stkResRawCount_eq_card_validSet, hAllValid (stkResTail1 r₀ hLen y) (fun _ => rfl)
      (fun i d => by dsimp only [stkResTail1,r₀]; split_ifs <;> rfl)]; rfl
  have hRaw0Eq : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ stInit =
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) := by
    rw [stkResRawCount_eq_card_validSet, hValid0]
  have hVSc0 : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ 0 =
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
      stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
    unfold stkResVScale
    have hPlE : r₀.template.nonRootPlacedSlots = ∅ := by
      ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hT _; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT <;> cases hT
    have hQ1 : (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 0 (band3RegionResCell (r₀.template.region i))) = 1 :=
      Finset.prod_eq_one fun _ _ => concreteQSlCell_zero_eq_one hn M_dir RB2 _
    rw [hPlE, Finset.prod_empty, hQ1, mul_one, mul_one]; rfl
  have hPreBd0 : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r₀ hLen) stInit ≤
      1 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResPrefix r₀ hLen) 0 := by
    rw [one_mul, stkResRawCount_eq_card_validSet, hValid0Pre]; unfold stkResVScale
    have hPlE : (stkResPrefix r₀ hLen).template.nonRootPlacedSlots = ∅ := by
      ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hT _; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT <;> cases hT
    have hQ1 : (∏ i ∈ (stkResPrefix r₀ hLen).template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 0 (band3RegionResCell ((stkResPrefix r₀ hLen).template.region i))) = 1 :=
      Finset.prod_eq_one fun _ _ => concreteQSlCell_zero_eq_one hn M_dir RB2 _
    rw [hPlE, Finset.prod_empty, hQ1, mul_one, mul_one]
    exact le_add_of_nonneg_right (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResPrefix r₀ hLen))
  have hBJ := stkRes_badJoin_card_le hn3 hR0RB2 hRB2Pos hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps
    (Nat.zero_le _) (by norm_num : (0 : ℝ) ≤ 24) zero_le_one hInv0 hDisj0
    (highSlopeLineResBoundAt_init hn hm) (stkDepth1BoundAt_init hn3 hRB2Pos hm) hPre0
    hQSl0 hMomMicro hMomBdy r₀ hLen hGood0 hNotRet0 hPreBd0
  dsimp only at hBJ
  erw [hValid0Pre, hRaw0Eq, hVSc0] at hBJ
  have hSumTailEq : (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r₀ hLen (f_pre (Fin.last (2 * ((stkResPrefix r₀ hLen).len.1 + 1))))) stInit) =
      ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))).card : ℝ) :=
    Finset.sum_congr rfl fun f_pre _ => hRaw0Tail _
  erw [hSumTailEq, max_eq_left (by norm_num : (24 : ℝ) ≤ 64)] at hBJ
  have hGeoDiff0 : 0 ≤ (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))).card : ℝ)) -
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) := hBJ.1
  have hGeoDiffLe : (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))).card : ℝ)) -
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) ≤
      C_join0 * (1 / (RB2 : ℝ)) *
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) := hBJ.2
  have hPF := stkResFullPFac_mul_geo_le_vScaleFull hn M_dir RB2 hm D₀ p.Mstk r k
  have hCenterEq : stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ =
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) * stkResFullPFac hn M_dir RB2 r k := by
    unfold stkResTVWinCenter; dsimp only; rw [if_pos hk0Z]
    unfold stkResVRef stkResFullPFac; exact mul_assoc _ _ _
  have hLhsEq : (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) k) *
      stkResFullPFac hn M_dir RB2 r_pre k -
      stkResTVWinCenter hn M_dir RB2 hm D₀ p.Mstk r k st₀ =
      ((∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
          ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))).card : ℝ)) -
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ)) *
      stkResFullPFac hn M_dir RB2 r k := by
    rw [hCenterEq, Finset.sum_congr rfl (fun f_pre _ => stkResVRef_tail1_eq hn M_dir RB2 hm D₀ p.Mstk r hLen _ k),
        ← Finset.sum_mul, mul_assoc, stkResTailPFac_mul_fullPFac_prefix_eq hn M_dir RB2 r hLen k, sub_mul]
  rw [hLhsEq, abs_of_nonneg (mul_nonneg hGeoDiff0 hPF.1)]
  calc _ ≤ (C_join0 * (1 / (RB2 : ℝ)) *
            (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) * stkResFullPFac hn M_dir RB2 r k :=
          mul_le_mul_of_nonneg_right hGeoDiffLe hPF.1
    _ = C_join0 * (1 / (RB2 : ℝ)) *
          ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) * stkResFullPFac hn M_dir RB2 r k) := by ring
    _ ≤ C_join0 * (1 / (RB2 : ℝ)) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k :=
          mul_le_mul_of_nonneg_left hPF.2 (by dsimp [C_join0]; positivity)

end NoThreeInLine.Closure
