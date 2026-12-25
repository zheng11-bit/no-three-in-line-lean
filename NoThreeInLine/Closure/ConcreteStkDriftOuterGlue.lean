import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics
import NoThreeInLine.Closure.ConcreteStkDriftOuterSuffix
import NoThreeInLine.Closure.ConcreteStkDriftOuterEdge

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxHeartbeats 32000000 in
/-- **OUTER-LEAF DEPTH-1 / TIER-0 GLUING DECOMPOSITION (`stkRes_outer_badGlue_weighted_le`)**:
    For every maximal-depth `IsGoodStkIdx r` (`r.len.1 + 1 = p.Mstk`) with `¬ stkResRetired r j st`,
    and ANY weight function `w : Fin n × Fin n → ℝ` bounded by `|w z| ≤ W_max`, compares
    `∑ f ∈ Valid(r, st), w (f last)` against
    `∑ g₀ ∈ Valid(r₀, st), ∑ z ∈ S_end, conResRawCount (stkResOuterConIdx r (g₀ 2) z) st * w z`,
    bounding the bad-gluing error by `W_max * C_glueA * (1 / RB2) * stkResVScale r j` via
    `card_macro_walk_edgePred_le` + `card_stkBase_band1_pin_le`! -/
theorem stkRes_outer_badGlue_weighted_le
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    {C_stk1 C_stk_all : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hMax : r.len.1 + 1 = certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j st)
    (hD1Bd : stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (stkResDepth1Prefix r) st ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk (stkResDepth1Prefix r) j)
    (w : Fin n × Fin n → ℝ) {W_max : ℝ} (hW0 : 0 ≤ W_max) (hw : ∀ z, |w z| ≤ W_max) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let r₀ := stkResDepth1Prefix r
    let lastSlot : Fin (2 * r.pathLen + 1) := Fin.last (2 * r.pathLen)
    let c_end := band3RegionResCell (r.template.region lastSlot)
    let σ_end := r.template.sig lastSlot
    let S_end := stateLabeledOpenSet st (paperRefinedCellPts hn p.R0 M_dir c_end) σ_end
    let C_glueA : ℝ :=
      C_stk_all * ((p.Mstk : ℝ) * (3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2))
    |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, w (f lastSlot) -
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end,
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * w z| ≤
      W_max * C_glueA * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn D C_w r₀ lastSlot c_end σ_end S_end C_glueA
  have hMstkGe : 186 ≤ p.Mstk := by have := p.Maux_ge_60; have : p.Mstk = 3 * p.Maux + 6 := rfl; omega
  set L : ℕ := p.Mstk - 1
  have hLenL : r.len.1 = L := Nat.eq_sub_of_add_eq hMax
  have hLPos : 1 ≤ L := by omega
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hCwPos : 0 < C_w := by linarith only [hCw64]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, by
      by_cases hL : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
      · exact Or.inr (hBad hL)
      · exact Or.inl hL⟩)
  have hMacReg : ∀ (i : Fin (2 * r.pathLen + 1)), 3 ≤ i.1 →
      band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region i) =
        paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region i)) := fun i hi3 => by
    have hM' := hGood.1 i hi3
    rcases hReg : r.template.region i with ⟨reg, opt⟩
    rw [hReg] at hM'
    rcases hM' with ⟨hLft, rfl⟩
    cases reg with
    | inl c => rfl
    | inr _ => simp at hLft
  let T_suf := stkResOuterSufTpl r hMax
  let P_suf : Finset (Fin L) := Finset.univ.filter fun t => T_suf.midPlaced t = true
  let ValidExt : (Fin 3 → Fin n × Fin n) → (Fin n × Fin n) → Finset (Fin (2 * L + 1) → Fin n × Fin n) := fun g₀ z =>
    (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z)).filter
      (IsBand3StateValidRes T_suf (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z).isPinnedSlot st)
  have hRawExt : ∀ g₀ z,
      conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st =
        ((ValidExt g₀ z).card : ℝ) := fun g₀ z => by
    unfold conResRawCount band3PathCountRes ValidExt
    rw [Finset.sum_boole]
    unfold conResGeo
    dsimp only [stkResOuterConIdx, ConResIdx.template, T_suf]
    exact congrArg (Nat.cast (R := ℝ)) stkP3_finset_card_filter_congr_dec_p3
  -- Pack `AllTriples := Σ g₀ ∈ Valid(r₀, st), Σ z ∈ S_end, ValidExt g₀ z` and embed `Valid(r, st)` injectively!
  let AllTriples := (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).sigma fun g₀ =>
    S_end.sigma fun z => ValidExt g₀ z
  let toTriple : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) →
      (Σ _ : Fin 3 → Fin n × Fin n, Σ _ : Fin n × Fin n, Fin (2 * L + 1) → Fin n × Fin n) := fun f =>
    ⟨fun i => f ⟨i.1, by have := i.2; omega⟩,
     ⟨f ⟨lastSlot.1, lastSlot.2⟩, fun i => f ⟨2 + i.1, by have := i.2; omega⟩⟩⟩
  have hInjTri : Set.InjOn toTriple (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st : Set _) := fun f₁ _ f₂ _ hEq => by
    have h1 : (fun i : Fin 3 => f₁ ⟨i.1, by have := i.2; omega⟩) =
        (fun i : Fin 3 => f₂ ⟨i.1, by have := i.2; omega⟩) := congrArg Sigma.fst hEq
    have h3 : (fun i : Fin (2 * L + 1) => f₁ ⟨2 + i.1, by have := i.2; omega⟩) =
        (fun i : Fin (2 * L + 1) => f₂ ⟨2 + i.1, by have := i.2; omega⟩) := congrArg (fun x => x.2.2) hEq
    funext i
    by_cases hi : i.1 < 3
    · exact congrFun h1 ⟨i.1, hi⟩
    · have hS := congrFun h3 ⟨i.1 - 2, by have := i.2; omega⟩
      simpa [show 2 + (i.1 - 2) = i.1 by omega] using hS
  have hMapsTri : ∀ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, toTriple f ∈ AllTriples := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
    rcases stkP3_mem_stkGeoRealizationsRes_iff.mp hfG with ⟨hInj, hRoot, hReg, hR0, hT, hDist⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨stkP3_mem_stkGeoRealizationsRes_iff.mpr ⟨
      fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp only at this; omega),
      hRoot, fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ (fun h => hi0 h),
      fun a b hNe => hR0 ⟨a.1, by have := a.2; omega⟩ ⟨b.1, by have := b.2; omega⟩
        (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))),
      fun t => hT ⟨t.1, by have := t.2; omega⟩,
      fun t₁ t₂ hNe => hDist ⟨t₁.1, by have := t₁.2; omega⟩ ⟨t₂.1, by have := t₂.2; omega⟩
        (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))⟩,
      fun i hi0 hPl => hfPl ⟨i.1, by have := i.2; omega⟩ (fun h => hi0 h) (by
        exact (stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hPl),
      fun i hi0 hOp => hfOp ⟨i.1, by have := i.2; omega⟩ (fun h => hi0 h) (by
        exact (stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hOp)⟩,
      Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · have hOpLast := hfOp lastSlot (by simp [lastSlot, StkResIdx.pathLen])
        (by unfold Band3PathTemplateRes.isPlaced; simp [lastSlot, StkResIdx.pathLen])
      have hRegLast := hReg lastSlot (by simp [lastSlot, StkResIdx.pathLen])
      rw [hMacReg lastSlot (by simp [lastSlot, StkResIdx.pathLen]; omega)] at hRegLast
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hOpLast.1, hRegLast⟩, hOpLast.2⟩
    · dsimp only [ValidExt, toTriple]
      refine Finset.mem_filter.mpr ⟨stkP3_mem_conResGeo_tier0_iff.mpr ⟨
        fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp only at this; omega),
        ⟨fun h => by have := congrArg Fin.val (hInj h); simp [lastSlot, StkResIdx.pathLen] at this; omega,
         congrArg f (Fin.ext (by simp [spineSlot])),
         congrArg f (Fin.ext (by simp [spineSlot, Fin.last, lastSlot, StkResIdx.pathLen]; omega))⟩,
        fun i _ => hReg ⟨2 + i.1, by have := i.2; omega⟩ (by dsimp only; omega),
        fun a b hNe _ => hR0 ⟨2 + a.1, by have := a.2; omega⟩ ⟨2 + b.1, by have := b.2; omega⟩
          (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))),
        fun t => by
          have hTs := hT ⟨1 + t.1, by have := t.2; omega⟩
          have hE0 : (⟨2 + (spineSlot t.castSucc).1, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t.1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
          have hE1 : (⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              midSlot ⟨1 + t.1, by have := t.2; omega⟩ := Fin.ext (by simp [midSlot]; omega)
          have hE2 : (⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t.1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
          dsimp only; rw [hE0, hE1, hE2]; exact hTs,
        fun t₁ t₂ hNe => by
          have hD := hDist ⟨1 + t₁.1, by have := t₁.2; omega⟩ ⟨1 + t₂.1, by have := t₂.2; omega⟩
            (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
          have hE10 : (⟨2 + (spineSlot t₁.castSucc).1, by have := (spineSlot t₁.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t₁.1, by have := t₁.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
          have hE12 : (⟨2 + (spineSlot t₁.succ).1, by have := (spineSlot t₁.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t₁.1, by have := t₁.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
          have hE20 : (⟨2 + (spineSlot t₂.castSucc).1, by have := (spineSlot t₂.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t₂.1, by have := t₂.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
          have hE22 : (⟨2 + (spineSlot t₂.succ).1, by have := (spineSlot t₂.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
              spineSlot (⟨1 + t₂.1, by have := t₂.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
          dsimp only; rw [hE10, hE12, hE20, hE22]; exact hD⟩,
        fun i _ hPl => hfPl ⟨2 + i.1, by have := i.2; omega⟩ (by dsimp only; omega) (by
          unfold Band3PathTemplateRes.isPlaced at hPl ⊢; dsimp only [T_suf, stkResOuterSufTpl] at hPl ⊢
          by_cases hOdd : i.1 % 2 = 1
          · rw [dif_pos hOdd] at hPl; rw [dif_pos (by omega)]
            rwa [show (⟨(2 + i.1) / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨1 + i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp only; omega)]
          · rw [dif_neg hOdd] at hPl; cases hPl),
        fun i _ hOp => hfOp ⟨2 + i.1, by have := i.2; omega⟩ (by dsimp only; omega) (by
          unfold Band3PathTemplateRes.isPlaced at hOp ⊢; dsimp only [T_suf, stkResOuterSufTpl] at hOp ⊢
          by_cases hOdd : i.1 % 2 = 1
          · rw [dif_pos hOdd] at hOp; rw [dif_pos (by omega)]
            rwa [show (⟨(2 + i.1) / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨1 + i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp only; omega)]
          · rw [dif_neg (by omega)])⟩
  let ImgTri := (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).image toTriple
  have hImgSub : ImgTri ⊆ AllTriples := fun x hx => by rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩; exact hMapsTri f hf
  -- Rewrite the difference of weighted sums as `- ∑_{x ∈ AllTriples \ ImgTri} w x.2.1`, bounded by `W_max * (AllTriples \ ImgTri).card`!
  have hSumDiffEq :
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, w (f lastSlot) -
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * w z =
      - ∑ x ∈ AllTriples \ ImgTri, w x.2.1 := by
    have hLHS1 : ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, w (f lastSlot) =
        ∑ x ∈ ImgTri, w x.2.1 := by
      rw [Finset.sum_image hInjTri]; rfl
    have hLHS2 : ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
          ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * w z =
        ∑ x ∈ AllTriples, w x.2.1 := by
      dsimp only [AllTriples]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun g₀ _ => ?_; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun z _ => ?_; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]; exact congrArg (· * w z) (hRawExt g₀ z)
    have hSD : ∑ x ∈ AllTriples \ ImgTri, w x.2.1 + ∑ x ∈ ImgTri, w x.2.1 = ∑ x ∈ AllTriples, w x.2.1 :=
      Finset.sum_sdiff hImgSub
    rw [hLHS1, hLHS2]; linarith only [hSD]
  have hAbsLeCard : |∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, w (f lastSlot) -
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
        ∑ z ∈ S_end, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (stkResOuterConIdx r hMax (g₀ ⟨2, by omega⟩) z) st * w z| ≤
      W_max * ((AllTriples \ ImgTri).card : ℝ) := by
    rw [hSumDiffEq, abs_neg]
    calc _ ≤ ∑ _x ∈ AllTriples \ ImgTri, W_max := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => hw x.2.1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Now bound `((AllTriples \ ImgTri).card : ℝ)` fiberwise over `g₀ ∈ Valid(r₀, st)` via `card_macro_walk_edgePred_le`!
  have hSaveMicro : (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
    have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
    have h1 : ((m_micro : ℝ) ^ 2 * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹) * (RB2 : ℝ) =
        ((m_micro : ℝ) ^ 2 * (RB2 : ℝ)) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by ring
    rw [h1, div_le_one hPos]; exact hMicroRB2Eps
  have hLiveSuf : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ t ∈ P_suf, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (T_suf.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (T_suf.region i)) := fun i hi hiOp => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    have hInOp : (⟨2 + i.1, by have := i.2; dsimp [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1)) ∈ r.template.nonRootOpenSlots := by
      refine stkP3_mem_nonRootOpenSlots_iff.mpr ⟨?_, by dsimp only; omega⟩
      change r.template.isPlaced ⟨2 + i.1, by have := i.2; omega⟩ = false
      rw [← stkP3_isPlaced_stkResOuterSufTpl_eq r hMax i]
      unfold Band3PathTemplateRes.isPlaced; dsimp only [stkResOuterSufTpl]
      by_cases hOdd : i.1 % 2 = 1
      · rw [dif_pos hOdd]
        cases hM' : r.template.midPlaced ⟨1 + i.1 / 2, by have := i.2; omega⟩
        · rfl
        · exact (hiOp ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩, Fin.ext (by simp [midSlot]; omega)⟩).elim
      · rw [dif_neg hOdd]
    exact hLiveOp _ hInOp
  have hNQGeRB2 : ∀ (i : Fin (2 * L + 1)), 1 ≤ i.1 → ¬ (∃ t ∈ P_suf, i = midSlot t) →
      (RB2 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region i)) := fun i hi1 hiOp => by
    have hL' := hLiveSuf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) hiOp
    have h1 := mul_le_mul_of_nonneg_left (hQSlLo _ hL'.1 hL'.2) hnPos.le
    have hEq : (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
      calc (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(1 - (96 / 100 : ℝ) * certEps0)) := (Real.rpow_add hnPos _ _).symm
        _ = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by congr 1; ring
    exact le_trans hRB2Eps (hEq ▸ h1)
  set sufSlotProd : ℝ := ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region i
  have hSufProdNN : 0 ≤ sufSlotProd := Finset.prod_nonneg fun i _ => by
    unfold slotWtAt; split_ifs
    · exact div_nonneg zero_le_one hnPos.le
    · exact (concreteQSlCell_pos hn M_dir RB2 j _).le
  -- Fiber bound for fixed `g₀ ∈ Valid(r₀, st)`:
  have hPerG0 : ∀ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st,
      (((AllTriples \ ImgTri).filter fun x => x.1 = g₀).card : ℝ) ≤
        ((p.Mstk : ℝ) * (3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2)) *
          (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd := fun g₀ hg₀ => by
    have hg0G := stkP3_mem_stkGeoRealizationsRes_iff.mp (Finset.mem_filter.mp hg₀).1
    have hg0Op := (Finset.mem_filter.mp hg₀).2.2
    have ha0Open : g₀ ⟨2, by omega⟩ ∈ st.openSet := (hg0Op ⟨2, by omega⟩ (by dsimp only; omega) (by simp [Band3PathTemplateRes.isPlaced])).1
    have ha0NotPl : g₀ ⟨2, by omega⟩ ∉ st.placed := Finset.disjoint_left.mp hDisj ha0Open
    let FG := (AllTriples \ ImgTri).filter fun x => x.1 = g₀
    -- Inject `FG` into `geoWalkFamily L (g₀ 2) T_suf.region` via `x ↦ x.2.2`:
    have hInjW : Set.InjOn (fun x : Σ _ : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n, Σ _ : Fin n × Fin n, Fin (2 * L + 1) → Fin n × Fin n => x.2.2) (FG : Set _) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hG1 := (Finset.mem_filter.mp hx₁).2; have hG2 := (Finset.mem_filter.mp hx₂).2
      have hM1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₁).1).1
      have hM2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).1
      have hZ1 : x₁.2.2 (Fin.last (2 * L)) = x₁.2.1 := by
        have hM1G : x₁.2.2 ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (x₁.1 ⟨2, by omega⟩) x₁.2.1 T_suf) :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hM1).2).2).1
        exact (congrArg x₁.2.2 (Fin.ext (by simp [spineSlot, Fin.last, L]; omega))).trans (stkP3_mem_conResGeo_tier0_iff.mp hM1G).2.1.2.2
      have hZ2 : x₂.2.2 (Fin.last (2 * L)) = x₂.2.1 := by
        have hM2G : x₂.2.2 ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (x₂.1 ⟨2, by omega⟩) x₂.2.1 T_suf) :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hM2).2).2).1
        exact (congrArg x₂.2.2 (Fin.ext (by simp [spineSlot, Fin.last, L]; omega))).trans (stkP3_mem_conResGeo_tier0_iff.mp hM2G).2.1.2.2
      have hEqG : x₁.1 = x₂.1 := hG1.trans hG2.symm
      have hEqZ : x₁.2.1 = x₂.2.1 := hZ1.symm.trans ((congrFun hEq (Fin.last (2 * L))).trans hZ2)
      rcases x₁ with ⟨a₁, b₁, c₁⟩; rcases x₂ with ⟨a₂, b₂, c₂⟩
      dsimp at hEqG hEqZ hEq; subst hEqG; subst hEqZ; subst hEq; rfl
    let W_act := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (g₀ ⟨2, by omega⟩) T_suf.region).filter fun f_s =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_suf i (f_s i)
    -- Every `x ∈ FG` maps into `W_act` AND satisfies at least one cross-gluing violation against `g₀`!
    have hBadWalk : FG.image (fun x => x.2.2) ⊆
        ((Finset.univ : Finset (Fin 3 × Fin L)).biUnion fun pr =>
          W_act.filter fun f_s =>
            bdyLineHeight (g₀ pr.1, f_s (midSlot pr.2)) ≤ p.R0 ∨
            bdyLineHeight (g₀ pr.1, f_s (spineSlot pr.2.succ)) ≤ p.R0) ∪
        ((Finset.univ : Finset (Fin L)).biUnion fun t_s =>
          W_act.filter fun f_s =>
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.castSucc))) ∧
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.succ)))) := by
      intro f_s hfs; rcases Finset.mem_image.mp hfs with ⟨⟨g', z, f_s'⟩, hx, hEqFs⟩
      dsimp only at hEqFs; subst f_s'
      have hGeq : g' = g₀ := (Finset.mem_filter.mp hx).2; subst g'
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1 with ⟨hInAll, hNotImg⟩
      rcases Finset.mem_sigma.mp hInAll with ⟨_, hIn2⟩
      rcases Finset.mem_sigma.mp hIn2 with ⟨hzEnd, hfsVal⟩
      rcases Finset.mem_filter.mp hfsVal with ⟨hfsGeo, hfsPl, hfsOp⟩
      dsimp only at hfsGeo hfsPl hfsOp
      have hfsGeo' : f_s ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 (g₀ ⟨2, by omega⟩) z T_suf) := hfsGeo
      rcases stkP3_mem_conResGeo_tier0_iff.mp hfsGeo' with ⟨hInjS, ⟨_, hS0, hSEnd⟩, hRegS, hR0S, hTS, hDistS⟩
      rw [show spineSlot (0 : Fin (L + 1)) = ⟨0, by omega⟩ from Fin.ext (by simp [spineSlot])] at hS0
      rw [show spineSlot (Fin.last L) = Fin.last (2 * L) from Fin.ext (by simp [spineSlot, Fin.last])] at hSEnd
      have hInW : f_s ∈ W_act := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInjS, hS0, fun i hi0 => ?_, hTS, hDistS⟩, fun i hi => ?_⟩
        · by_cases hiEnd : i.1 = 2 * L
          · rw [show i = Fin.last (2 * L) from Fin.ext hiEnd, hSEnd]
            have hMac := hMacReg lastSlot (by simp [lastSlot, StkResIdx.pathLen]; omega)
            have hEqR : T_suf.region (Fin.last (2 * L)) = r.template.region lastSlot := by
              dsimp [T_suf, stkResOuterSufTpl]; congr 1; exact Fin.ext (by simp [lastSlot, StkResIdx.pathLen]; omega)
            rw [hEqR, hMac]; exact (Finset.mem_inter.mp (Finset.mem_filter.mp hzEnd).1).2
          · exact hRegS i (by rintro (hP | hP) <;> omega)
        · have hi0 := (Finset.mem_filter.mp hi).2.1
          unfold IsSlotActiveAt; split_ifs with hInP
          · rcases hInP with ⟨t, ht, rfl⟩
            exact hfsPl (midSlot t) (by dsimp only [stkResOuterConIdx, ConResIdx.isPinnedSlot]; rintro (hP | hP) <;> simp [midSlot] at hP <;> omega)
              (by rw [stkP3_isPlaced_midSlot_eq]; exact (Finset.mem_filter.mp ht).2)
          · by_cases hiEnd : i.1 = 2 * L
            · rw [show i = Fin.last (2 * L) from Fin.ext hiEnd, hSEnd]
              exact (Finset.mem_inter.mp (Finset.mem_filter.mp hzEnd).1).1
            · refine (hfsOp i (by dsimp only [stkResOuterConIdx, ConResIdx.isPinnedSlot]; rintro (hP | hP) <;> omega) ?_).1
              unfold Band3PathTemplateRes.isPlaced
              by_cases hOdd : i.1 % 2 = 1
              · rw [dif_pos hOdd]
                cases hM' : T_suf.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩
                · rfl
                · exfalso; exact hInP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩, Fin.ext (by simp [midSlot]; omega)⟩
              · rw [dif_neg hOdd]
      -- If NO cross-gluing violation holds, glue `(g₀, f_s)` into `f ∈ Valid(r, st)`, contradicting `hNotImg`!
      by_contra hNotU
      have hNoA1 : ∀ (i₀ : Fin 3) (t : Fin L),
          p.R0 < bdyLineHeight (g₀ i₀, f_s (midSlot t)) ∧
          p.R0 < bdyLineHeight (g₀ i₀, f_s (spineSlot t.succ)) := fun i₀ t => by
        by_contra hBad; push Not at hBad
        exact hNotU (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i₀, t), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hInW, Or.elim (Classical.em (bdyLineHeight (g₀ i₀, f_s (midSlot t)) ≤ p.R0)) (fun h1 => Or.inl h1) (fun h1 => Or.inr (hBad (by omega)))⟩⟩))
      have hNoA1All : ∀ (i₀ : Fin 3) (i_s : Fin (2 * L + 1)), 1 ≤ i_s.1 → p.R0 < bdyLineHeight (g₀ i₀, f_s i_s) := fun i₀ i_s hi1 => by
        rcases (by omega : i_s.1 = 2 * ((i_s.1 - 1) / 2) + 1 ∨ i_s.1 = 2 * ((i_s.1 - 1) / 2) + 2) with h1 | h2
        · have hEq : i_s = midSlot ⟨(i_s.1 - 1) / 2, by omega⟩ := Fin.ext (by simp [midSlot]; omega)
          rw [hEq]; exact (hNoA1 i₀ ⟨(i_s.1 - 1) / 2, by omega⟩).1
        · have hEq : i_s = spineSlot (⟨(i_s.1 - 1) / 2, by omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
          rw [hEq]; exact (hNoA1 i₀ ⟨(i_s.1 - 1) / 2, by omega⟩).2
      have hNoA2 : ∀ t_s : Fin L,
          ¬ Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.castSucc))) ∨
          ¬ Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.succ))) := fun t_s => by
        by_contra hBad; push Not at hBad
        exact hNotU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t_s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hInW, hBad⟩⟩))
      let f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n := fun i =>
        if hi : i.1 ≤ 2 then g₀ ⟨i.1, by omega⟩ else f_s ⟨i.1 - 2, by have := i.2; omega⟩
      have hfTo : toTriple f = ⟨g₀, z, f_s⟩ := by
        dsimp only [toTriple]
        have h1 : (fun i : Fin 3 => f ⟨i.1, by have := i.2; omega⟩) = g₀ := by
          funext i; dsimp only [f]; rw [dif_pos (by have := i.2; omega)]; rfl
        have h2 : f ⟨lastSlot.1, lastSlot.2⟩ = z := by
          dsimp only [f]; rw [dif_neg (by simp [lastSlot, StkResIdx.pathLen]; omega)]
          exact (congrArg f_s (Fin.ext (by simp [lastSlot, StkResIdx.pathLen]; omega))).trans hSEnd
        have h3 : (fun i : Fin (2 * L + 1) => f ⟨2 + i.1, by have := i.2; omega⟩) = f_s := by
          funext i; dsimp only [f]; by_cases hi : i.1 = 0
          · rw [dif_pos (by omega)]
            exact (congrArg g₀ (Fin.ext (by dsimp only; omega))).trans (hS0.symm.trans (congrArg f_s (Fin.ext hi.symm)))
          · rw [dif_neg (by omega), show (⟨2 + i.1 - 2, by omega⟩ : Fin (2 * L + 1)) = i from Fin.ext (by dsimp only; omega)]
        rw [h1, h2, h3]
      have hfS : ∀ k : Fin (2 * L + 1), f ⟨2 + k.1, by have := k.2; omega⟩ = f_s k :=
        congrFun (congrArg (fun x => x.2.2) hfTo)
      have hfInVal : f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st := by
        refine Finset.mem_filter.mpr ⟨stkP3_mem_stkGeoRealizationsRes_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro a b hEq
          by_cases ha : a.1 ≤ 2 <;> by_cases hb : b.1 ≤ 2
          · dsimp [f] at hEq; rw [dif_pos ha, dif_pos hb] at hEq
            exact Fin.ext (by have := congrArg Fin.val (hg0G.1 hEq); dsimp at this; omega)
          · by_cases ha2 : a.1 = 2
            · have hA : f a = f_s ⟨0, by omega⟩ := by
                dsimp only [f]; rw [dif_pos ha]; exact (congrArg g₀ (Fin.ext (by dsimp only; omega))).trans hS0.symm
              have hB : f b = f_s ⟨b.1 - 2, by omega⟩ := by dsimp [f]; rw [dif_neg hb]
              have := congrArg Fin.val (hInjS (hA.symm.trans (hEq.trans hB))); dsimp at this; omega
            · have hGt := hNoA1All ⟨a.1, by omega⟩ ⟨b.1 - 2, by omega⟩ (by dsimp only; omega)
              dsimp [f] at hEq; rw [dif_pos ha, dif_neg hb] at hEq
              have hEq' : g₀ (⟨a.1, by omega⟩ : Fin 3) = f_s ⟨b.1 - 2, by omega⟩ := hEq
              rw [hEq'] at hGt; simp [bdyLineHeight, primVec, rInfVec] at hGt
          · by_cases hb2 : b.1 = 2
            · have hB : f b = f_s ⟨0, by omega⟩ := by
                dsimp only [f]; rw [dif_pos hb]; exact (congrArg g₀ (Fin.ext (by dsimp only; omega))).trans hS0.symm
              have hA : f a = f_s ⟨a.1 - 2, by omega⟩ := by dsimp [f]; rw [dif_neg ha]
              have := congrArg Fin.val (hInjS (hB.symm.trans (hEq.symm.trans hA))); dsimp at this; omega
            · have hGt := hNoA1All ⟨b.1, by omega⟩ ⟨a.1 - 2, by omega⟩ (by dsimp only; omega)
              dsimp [f] at hEq; rw [dif_neg ha, dif_pos hb] at hEq
              have hEq' : g₀ (⟨b.1, by omega⟩ : Fin 3) = f_s ⟨a.1 - 2, by omega⟩ := hEq.symm
              rw [hEq'] at hGt; simp [bdyLineHeight, primVec, rInfVec] at hGt
          · dsimp [f] at hEq; rw [dif_neg ha, dif_neg hb] at hEq
            exact Fin.ext (by have := congrArg Fin.val (hInjS hEq); dsimp at this; omega)
        · dsimp only [f]; rw [dif_pos (by simp [spineSlot])]; exact (congrArg g₀ (Fin.ext (by simp [spineSlot]))).trans hg0G.2.1
        · intro i hi0
          by_cases hi : i.1 ≤ 2
          · dsimp only [f]; rw [dif_pos hi]; exact hg0G.2.2.1 ⟨i.1, by omega⟩ (fun h => hi0 h)
          · dsimp only [f]; rw [dif_neg hi]
            by_cases hiEnd : i.1 = 2 * (r.len.1 + 1)
            · rw [show (⟨i.1 - 2, by omega⟩ : Fin (2 * L + 1)) = Fin.last (2 * L) from Fin.ext (by simp; omega), hSEnd,
                show r.template.region i = r.template.region lastSlot from congrArg r.template.region (Fin.ext (by simp [lastSlot, StkResIdx.pathLen]; exact hiEnd)),
                hMacReg lastSlot (by simp [lastSlot, StkResIdx.pathLen]; omega)]
              exact (Finset.mem_inter.mp (Finset.mem_filter.mp hzEnd).1).2
            · have hR := hRegS ⟨i.1 - 2, by omega⟩ (by rintro (hP | hP) <;> dsimp only at hP <;> omega)
              simpa [T_suf, stkResOuterSufTpl, show (⟨2 + (i.1 - 2), by have := i.2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = i from Fin.ext (by dsimp only; omega)] using hR
        · intro a b hNe
          by_cases ha : a.1 ≤ 2 <;> by_cases hb : b.1 ≤ 2
          · dsimp only [f]; rw [dif_pos ha, dif_pos hb]
            exact hg0G.2.2.2.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
          · dsimp only [f]; rw [dif_pos ha, dif_neg hb]; exact hNoA1All ⟨a.1, by omega⟩ ⟨b.1 - 2, by omega⟩ (by dsimp only; omega)
          · rw [bdyLineHeight_symm]; dsimp only [f]; rw [dif_pos hb, dif_neg ha]; exact hNoA1All ⟨b.1, by omega⟩ ⟨a.1 - 2, by omega⟩ (by dsimp only; omega)
          · dsimp only [f]; rw [dif_neg ha, dif_neg hb]
            exact hR0S ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
              (by rintro ⟨h1 | h1, h2 | h2⟩ <;> dsimp only at h1 h2 <;> have : a.1 ≠ b.1 := fun h => hNe (Fin.ext h) <;> omega)
        · intro t
          by_cases ht : t.1 = 0
          · have hE : t = ⟨0, by omega⟩ := Fin.ext ht; rw [hE]
            dsimp only [f, spineSlot, midSlot]; simp only [Fin.val_castSucc, Fin.val_succ]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            exact hg0G.2.2.2.2.1 ⟨0, by omega⟩
          · have hS := hTS ⟨t.1 - 1, by have := t.2; omega⟩
            have hE0 : f (spineSlot t.castSucc) = f_s (spineSlot (⟨t.1 - 1, by have := t.2; omega⟩ : Fin L).castSucc) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE1 : f (midSlot t) = f_s (midSlot ⟨t.1 - 1, by have := t.2; omega⟩) :=
              (congrArg f (Fin.ext (by simp [midSlot]; omega))).trans (hfS _)
            have hE2 : f (spineSlot t.succ) = f_s (spineSlot (⟨t.1 - 1, by have := t.2; omega⟩ : Fin L).succ) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            rw [hE0, hE1, hE2]; exact hS
        · intro t₁ t₂ hNe
          by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
          · exact (hNe (Fin.ext (by omega))).elim
          · have hE20 : f (spineSlot t₂.castSucc) = f_s (spineSlot (⟨t₂.1 - 1, by have := t₂.2; omega⟩ : Fin L).castSucc) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE22 : f (spineSlot t₂.succ) = f_s (spineSlot (⟨t₂.1 - 1, by have := t₂.2; omega⟩ : Fin L).succ) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hT1 : t₁ = ⟨0, by omega⟩ := Fin.ext h1; rw [hT1, hE20, hE22]
            dsimp only [f, spineSlot]; simp only [Fin.val_castSucc, Fin.val_succ]; rw [dif_pos (by omega), dif_pos (by omega)]
            exact hNoA2 ⟨t₂.1 - 1, by have := t₂.2; omega⟩
          · have hE10 : f (spineSlot t₁.castSucc) = f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).castSucc) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE12 : f (spineSlot t₁.succ) = f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).succ) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hT2 : t₂ = ⟨0, by omega⟩ := Fin.ext h2; rw [hT2, hE10, hE12]
            dsimp only [f, spineSlot]; simp only [Fin.val_castSucc, Fin.val_succ]; rw [dif_pos (by omega), dif_pos (by omega)]
            by_contra hBoth; push Not at hBoth
            have hNe1 : f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).castSucc) ≠
                f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).succ) := fun h => by
              have := congrArg Fin.val (hInjS h); simp [spineSlot] at this
            have hNe1Z : toZ (f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).castSucc)) ≠
                toZ (f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).succ)) := fun h => hNe1 (toZ_injective h)
            have hSw : Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).castSucc))) ∧
                Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).succ))) := by
              rcases hBoth with ⟨hc, hd⟩
              constructor
              · exact (collinear_symm_23 _ _ _).mp ((collinear_symm_12 _ _ _).mp (collinear_trans_12 hNe1Z hc hd))
              · exact (collinear_symm_23 _ _ _).mp ((collinear_symm_12 _ _ _).mp
                  (collinear_trans_12 (Ne.symm hNe1Z) ((collinear_symm_12 _ _ _).mp hc) ((collinear_symm_12 _ _ _).mp hd)))
            rcases hNoA2 ⟨t₁.1 - 1, by have := t₁.2; omega⟩ with hN | hN <;> exact hN (by first | exact hSw.1 | exact hSw.2)
          · have hE10 : f (spineSlot t₁.castSucc) = f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).castSucc) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE12 : f (spineSlot t₁.succ) = f_s (spineSlot (⟨t₁.1 - 1, by have := t₁.2; omega⟩ : Fin L).succ) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE20 : f (spineSlot t₂.castSucc) = f_s (spineSlot (⟨t₂.1 - 1, by have := t₂.2; omega⟩ : Fin L).castSucc) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            have hE22 : f (spineSlot t₂.succ) = f_s (spineSlot (⟨t₂.1 - 1, by have := t₂.2; omega⟩ : Fin L).succ) :=
              (congrArg f (Fin.ext (by simp [spineSlot]; omega))).trans (hfS _)
            rw [hE10, hE12, hE20, hE22]
            exact hDistS ⟨t₁.1 - 1, by have := t₁.2; omega⟩ ⟨t₂.1 - 1, by have := t₂.2; omega⟩
              (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
        · intro i hi0 hPl
          by_cases hi : i.1 ≤ 2
          · dsimp only [f]; rw [dif_pos hi]
            exact (Finset.mem_filter.mp hg₀).2.1 ⟨i.1, by omega⟩ (fun h => hi0 h) (by
              exact (stkP3_isPlaced_stkResDepth1Prefix_rev r i (by omega)).trans hPl)
          · dsimp only [f]; rw [dif_neg hi]
            have hiNotEnd : i.1 ≠ 2 * (r.len.1 + 1) := by
              intro hE; have := r.template.isPlaced_spineSlot (Fin.last (r.len.1 + 1))
              rw [show i = spineSlot (Fin.last (r.len.1 + 1)) from Fin.ext (by simp [spineSlot]; exact hE)] at hPl
              rw [this] at hPl; cases hPl
            exact hfsPl ⟨i.1 - 2, by omega⟩ (by dsimp only [stkResOuterConIdx, ConResIdx.isPinnedSlot]; rintro (hP | hP) <;> omega) (by
              unfold Band3PathTemplateRes.isPlaced at hPl ⊢; dsimp only [T_suf, stkResOuterSufTpl] at hPl ⊢
              by_cases hOdd : i.1 % 2 = 1
              · rw [dif_pos hOdd] at hPl; rw [dif_pos (by omega)]
                rwa [show (⟨1 + (i.1 - 2) / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp only; omega)]
              · rw [dif_neg hOdd] at hPl; cases hPl)
        · intro i hi0 hOp
          by_cases hi : i.1 ≤ 2
          · dsimp only [f]; rw [dif_pos hi]
            exact hg0Op ⟨i.1, by omega⟩ (fun h => hi0 h) (by
              exact (stkP3_isPlaced_stkResDepth1Prefix_rev r i (by omega)).trans hOp)
          · dsimp only [f]; rw [dif_neg hi]
            by_cases hiEnd : i.1 = 2 * (r.len.1 + 1)
            · rw [show (⟨i.1 - 2, by omega⟩ : Fin (2 * L + 1)) = Fin.last (2 * L) from Fin.ext (by simp; omega), hSEnd,
                show r.template.sig i = r.template.sig lastSlot from congrArg r.template.sig (Fin.ext (by simp [lastSlot, StkResIdx.pathLen]; exact hiEnd))]
              exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hzEnd).1).1, (Finset.mem_filter.mp hzEnd).2⟩
            · have hO := hfsOp ⟨i.1 - 2, by omega⟩ (by dsimp only [stkResOuterConIdx, ConResIdx.isPinnedSlot]; rintro (hP | hP) <;> omega) (by
                unfold Band3PathTemplateRes.isPlaced at hOp ⊢; dsimp only [T_suf, stkResOuterSufTpl] at hOp ⊢
                by_cases hOdd : i.1 % 2 = 1
                · rw [dif_pos hOdd] at hOp; rw [dif_pos (by omega)]
                  rwa [show (⟨1 + (i.1 - 2) / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp only; omega)]
                · rw [dif_neg (by omega)])
              simpa [T_suf, stkResOuterSufTpl, show (⟨2 + (i.1 - 2), by have := i.2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = i from Fin.ext (by dsimp only; omega)] using hO
      exact hNotImg (Finset.mem_image.mpr ⟨f, hfInVal, hfTo⟩)
    -- WAIT: notice `(a = 2, b = 2 * r.pathLen)` in `hBadWalk` needs `i₀ = 2` ONLY for `t = last`, which is ALSO covered if we just use `Fin 3` (`i₀ ∈ {0, 1, 2}`) with `3 * (128 + 3 * D * C_w)`!
    -- Even better: for `i₀ = 2`, we ONLY need `bdyLineHeight (g₀ 2, f_s (Fin.last (2*L))) ≤ p.R0` (which is `t = Fin.last (L - 1)`!).
    -- Let's check the 2 edge-bound calls to `card_macro_walk_edgePred_le`:
    have hEdgeA1 : ∀ (u₀ : Fin n × Fin n) (t : Fin L),
        ((W_act.filter fun f_s =>
            bdyLineHeight (u₀, f_s (midSlot t)) ≤ p.R0 ∨
            bdyLineHeight (u₀, f_s (spineSlot t.succ)) ≤ p.R0).card : ℝ) ≤
          ((128 + 3 * (D : ℝ) * C_w) * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) *
            ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd := fun u₀ t =>
      le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f_s hf_s => by
        have h1 := stkP3_finset_mem_filter_val_p3 hf_s
        have h2 := stkP3_finset_mem_filter_val_p3 h1.1
        exact stkP3_finset_mem_filter_mk_p3 ⟨stkP3_finset_mem_filter_mk_p3 ⟨h2.1, h2.2⟩, h1.2⟩))
        (stkP3_stkRes_outer_edgeA1_le_p3 hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
          hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r hMax hGood
          hSaveMicro hLiveSuf hNQGeRB2 (g₀ ⟨2, by omega⟩) ha0NotPl u₀ t)
    have hEdgeA2 : ∀ t_s : Fin L,
        ((W_act.filter fun f_s =>
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.castSucc))) ∧
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.succ)))).card : ℝ) ≤
          (4096 * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd := fun t_s => by
      have hab0 : g₀ ⟨0, by omega⟩ ≠ g₀ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val (hg0G.1 h); dsimp at this; omega
      have hHt0 : RB2 < rInfVec (primVec (((g₀ ⟨2, by omega⟩).1.1 : ℤ) - ((g₀ ⟨0, by omega⟩).1.1 : ℤ),
          ((g₀ ⟨2, by omega⟩).2.1 : ℤ) - ((g₀ ⟨0, by omega⟩).2.1 : ℤ))) := (hg0G.2.2.2.2.1 ⟨0, by omega⟩).2
      have hCall := card_macro_walk_edgePred_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
        (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : 0 ≤ 1 / (RB2 : ℝ))
        hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy L (g₀ ⟨2, by omega⟩) ha0NotPl P_suf T_suf.region t_s hLiveSuf
        (fun a pr => Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ a) ∧
          Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ pr.2))
        (fun a _ => by
          set E := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_suf (midSlot t_s) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (midSlot t_s)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t_s.succ)) ∧
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ a) ∧
            Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ pr.2)
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr =>
            stkP3_finset_mem_filter_mk_p3 (stkP3_finset_mem_filter_val_p3 hpr) : _ ≤ E.card)) ?_
          have hCol1 : ∀ pr ∈ E, Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ pr.1) := fun pr hpr => by
            rcases (Finset.mem_filter.mp hpr).2 with ⟨_, h2a, _, hTri, _, _, _, _, hCa, hC2⟩
            rw [collinear_iff_det2_eq_zero] at hCa hC2 hTri ⊢; unfold det2 at hCa hC2 hTri ⊢
            have hNeZ : (toZ pr.2).1 - (toZ a).1 ≠ 0 ∨ (toZ pr.2).2 - (toZ a).2 ≠ 0 := by
              by_contra hAll; push Not at hAll; exact h2a (toZ_injective (Prod.ext (by omega) (by omega)))
            rcases hNeZ with hdx | hdy
            · apply mul_left_cancel₀ hdx
              linear_combination ((toZ pr.2).1 - (toZ pr.1).1) * hCa + ((toZ pr.1).1 - (toZ a).1) * hC2 -
                ((toZ (g₀ ⟨2, by omega⟩)).1 - (toZ (g₀ ⟨0, by omega⟩)).1) * hTri
            · apply mul_left_cancel₀ hdy
              linear_combination ((toZ pr.2).2 - (toZ pr.1).2) * hCa + ((toZ pr.1).2 - (toZ a).2) * hC2 -
                ((toZ (g₀ ⟨2, by omega⟩)).2 - (toZ (g₀ ⟨0, by omega⟩)).2) * hTri
          have hLive2 := hLiveSuf (spineSlot t_s.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
          have hMac2 : (T_suf.region (spineSlot t_s.succ)).1.isRight = false := by
            have hLft := (hGood.1 ⟨2 + (spineSlot t_s.succ).1, by have := (spineSlot t_s.succ).2; dsimp [StkResIdx.pathLen]; omega⟩ (by simp [spineSlot]; omega)).1
            change (r.template.region ⟨2 + (spineSlot t_s.succ).1, by have := (spineSlot t_s.succ).2; omega⟩).1.isLeft = true at hLft
            dsimp only [T_suf, stkResOuterSufTpl]
            cases hR : (r.template.region ⟨2 + (spineSlot t_s.succ).1, by have := (spineSlot t_s.succ).2; omega⟩).1 <;> simp [hR] at hLft ⊢
          have hOB2 := (open_primLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hab0 hHt0 (T_suf.region (spineSlot t_s.succ)) hLive2.1 hLive2.2).1
          rw [if_neg (by simp [hMac2])] at hOB2
          have hWt2Eq : slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region (spineSlot t_s.succ) =
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) := by
            unfold slotWtAt; rw [if_neg (by rintro ⟨t', _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)]
          rw [hWt2Eq]
          by_cases hInP : t_s ∈ P_suf
          · have hSub : E ⊆ (st.placed ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩)) ×ˢ
                (st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩
                  band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t_s.succ))) := by
              intro pr hpr; have hC1 := hCol1 pr hpr
              rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, _, _, hAct1, _, hOpReg2, _, hC2⟩
              unfold IsSlotActiveAt at hAct1; rw [if_pos ⟨t_s, hInP, rfl⟩] at hAct1
              exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hOpReg2).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, (Finset.mem_inter.mp hOpReg2).2⟩⟩
            have hCard : (E.card : ℝ) ≤ 128 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) := by
              have h1 : (E.card : ℝ) ≤ ((st.placed ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩)).card : ℝ) *
                  ((st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t_s.succ))).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hSub) (by rw [Finset.card_product])
              have h2 : ((st.placed ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩)).card : ℝ) ≤ 2 := by
                exact_mod_cast card_placed_inter_primLinePts_le_two hInv hab0
              exact le_trans h1 ((mul_le_mul h2 hOB2 (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring))
            have hWt1Eq : slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region (midSlot t_s) = 1 / (n : ℝ) := by
              unfold slotWtAt; rw [if_pos ⟨t_s, hInP, rfl⟩]
            rw [hWt1Eq]
            have hEq : 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * (1 / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) =
                (4096 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ)))) * Real.log (n : ℝ) := by
              field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
            have hQ2NN : 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) := (concreteQSlCell_pos hn M_dir RB2 j _).le
            rw [hEq]; nlinarith only [hCard, hLogGe1, mul_nonneg (div_nonneg hnPos.le hRB2Pos.le) hQ2NN]
          · have hNotM : ¬ ∃ t' ∈ P_suf, midSlot t_s = midSlot t' := fun ⟨t', ht', hEq⟩ =>
              hInP (by have : t_s = t' := Fin.ext (by have := congrArg Fin.val hEq; simp [midSlot] at this; omega); rwa [this])
            have hLive1 := hLiveSuf (midSlot t_s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotM
            have hMac1 : (T_suf.region (midSlot t_s)).1.isRight = false := by
              have hLft := (hGood.1 ⟨2 + (midSlot t_s).1, by have := (midSlot t_s).2; dsimp [StkResIdx.pathLen]; omega⟩ (by simp [midSlot]; omega)).1
              change (r.template.region ⟨2 + (midSlot t_s).1, by have := (midSlot t_s).2; omega⟩).1.isLeft = true at hLft
              dsimp only [T_suf, stkResOuterSufTpl]
              cases hR : (r.template.region ⟨2 + (midSlot t_s).1, by have := (midSlot t_s).2; omega⟩).1 <;> simp [hR] at hLft ⊢
            have hOB1 := (open_primLinePts_inter_region_le hn (by omega) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy hab0 hHt0 (T_suf.region (midSlot t_s)) hLive1.1 hLive1.2).1
            rw [if_neg (by simp [hMac1])] at hOB1
            have hSub : E ⊆ (st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩
                  band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (midSlot t_s))) ×ˢ
                (st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩
                  band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t_s.succ))) := by
              intro pr hpr; have hC1 := hCol1 pr hpr
              rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, _, _, hAct1, hReg1, hOpReg2, _, hC2⟩
              unfold IsSlotActiveAt at hAct1; rw [if_neg hNotM] at hAct1
              exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩, hReg1⟩,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hOpReg2).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, (Finset.mem_inter.mp hOpReg2).2⟩⟩
            have hWt1Eq : slotWtAt hn M_dir RB2 j m_micro D₀ L P_suf T_suf.region (midSlot t_s) =
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t_s))) := by
              unfold slotWtAt; rw [if_neg hNotM]
            rw [hWt1Eq]
            have hQ1NN : 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t_s))) := (concreteQSlCell_pos hn M_dir RB2 j _).le
            have hQ2NN : 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) := (concreteQSlCell_pos hn M_dir RB2 j _).le
            have hCard : (E.card : ℝ) ≤ (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t_s)))) *
                (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ)))) := by
              have h1 : (E.card : ℝ) ≤
                  ((st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩
                      band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (midSlot t_s))).card : ℝ) *
                  ((st.openSet ∩ primLinePts (g₀ ⟨0, by omega⟩) (g₀ ⟨2, by omega⟩) ∩
                      band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region (spineSlot t_s.succ))).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hSub) (by rw [Finset.card_product])
              exact le_trans h1 (mul_le_mul hOB1 hOB2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) hQ1NN))
            have hInvLe : (1 : ℝ) / (RB2 : ℝ) ^ 2 ≤ 1 / (RB2 : ℝ) := one_div_le_one_div_of_le hRB2Pos (by nlinarith only [hRB2Ge1])
            have hEq : (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t_s)))) *
                (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ)))) =
                4096 * (1 / (RB2 : ℝ) ^ 2) * ((n : ℝ) ^ 2) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (midSlot t_s))) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (T_suf.region (spineSlot t_s.succ))) := by ring
            rw [hEq] at hCard
            have hN2Log : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hLogGe1
            calc (E.card : ℝ) ≤ 4096 * (1 / (RB2 : ℝ) ^ 2) * ((n : ℝ) ^ 2) * _ * _ := hCard
              _ ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * _ * _ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hInvLe (by norm_num)) hN2Log (sq_nonneg _) (by positivity)) hQ1NN) hQ2NN)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f_s hf_s => by
        have h1 := stkP3_finset_mem_filter_val_p3 hf_s
        have h2 := stkP3_finset_mem_filter_val_p3 h1.1
        exact stkP3_finset_mem_filter_mk_p3 ⟨h2.1, h2.2, h1.2⟩)) hCall
    have hSumBad : (FG.card : ℝ) ≤
        (∑ pr : Fin 3 × Fin L, ((W_act.filter fun f_s => bdyLineHeight (g₀ pr.1, f_s (midSlot pr.2)) ≤ p.R0 ∨
          bdyLineHeight (g₀ pr.1, f_s (spineSlot pr.2.succ)) ≤ p.R0).card : ℝ)) +
        (∑ t_s : Fin L, ((W_act.filter fun f_s =>
          Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.castSucc))) ∧
          Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.succ)))).card : ℝ)) := by
      rw [← Finset.card_image_of_injOn hInjW]
      exact_mod_cast le_trans (Finset.card_le_card hBadWalk) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    have hLleM : (L : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast (by omega : L ≤ p.Mstk)
    have hA1Sum : (∑ pr : Fin 3 × Fin L, ((W_act.filter fun f_s => bdyLineHeight (g₀ pr.1, f_s (midSlot pr.2)) ≤ p.R0 ∨
          bdyLineHeight (g₀ pr.1, f_s (spineSlot pr.2.succ)) ≤ p.R0).card : ℝ)) ≤
        (3 * (L : ℝ)) * (((128 + 3 * (D : ℝ) * C_w) * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by
      calc _ ≤ ∑ _pr : Fin 3 × Fin L, _ := Finset.sum_le_sum fun pr _ => hEdgeA1 (g₀ pr.1) pr.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hA2Sum : (∑ t_s : Fin L, ((W_act.filter fun f_s =>
          Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.castSucc))) ∧
          Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) (toZ (f_s (spineSlot t_s.succ)))).card : ℝ)) ≤
        (L : ℝ) * ((4096 * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by
      calc _ ≤ ∑ _t_s : Fin L, _ := Finset.sum_le_sum fun t_s _ => hEdgeA2 t_s
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hEqLm : L - 1 = p.Mstk - 2 := by omega
    rw [hEqLm] at hA1Sum hA2Sum
    have hComb : (FG.card : ℝ) ≤ (L : ℝ) * ((3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2) *
        (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by
      have hEq : (3 * (L : ℝ)) * (((128 + 3 * (D : ℝ) * C_w) * C_w ^ (p.Mstk - 2)) * (1 / (RB2 : ℝ)) *
            ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) +
          (L : ℝ) * ((4096 * C_w ^ (p.Mstk - 2)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) =
          (L : ℝ) * ((3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2) *
            (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by ring
      linarith only [hSumBad, hA1Sum, hA2Sum, hEq]
    have hFinal := le_trans hComb (mul_le_mul_of_nonneg_right hLleM (by positivity))
    exact le_trans hFinal (le_of_eq (by ring))
  -- Sum over `g₀ ∈ Valid(r₀, st)` and compare `stkResVScale r₀ j * (n² ln n)^L * sufSlotProd ≤ stkResVScale r j`:
  have hFiberDec : ((AllTriples \ ImgTri).card : ℝ) =
      ∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, (((AllTriples \ ImgTri).filter fun x => x.1 = g₀).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) fun x hx =>
      (Finset.mem_sigma.mp (Finset.mem_sdiff.mp hx).1).1)
  have hScaleMul : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd ≤
      stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hGeoPart : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      stkP3_stkRes_outer_geoLe_p3 hn (lt_of_lt_of_le zero_lt_one hLogGe1) hm r hMax (by omega)
    -- Exact slot-weight identity: `(∏_{r₀} wt) * sufSlotProd = ∏_{r} wt`!
    have hSlotEq :
        ((∏ i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
        sufSlotProd =
        (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
      have hSufSplit : sufSlotProd =
          (∏ i ∈ r.template.nonRootPlacedSlots.filter (fun i => 3 ≤ i.1), (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.nonRootOpenSlots.filter (fun i => 3 ≤ i.1), concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
        dsimp only [sufSlotProd]
        let S_pl := (walkFreeSlots (∅ : Finset (Fin L))).filter fun i => ∃ t ∈ P_suf, i = midSlot t
        let S_op := (walkFreeSlots (∅ : Finset (Fin L))).filter fun i => ¬ ∃ t ∈ P_suf, i = midSlot t
        have hPart : walkFreeSlots (∅ : Finset (Fin L)) = S_pl ∪ S_op := (stkP3_filter_union_filter_not_self _ _).symm
        have hDisjS : Disjoint S_pl S_op := stkP3_disjoint_filter_filter_not_self _ _ _
        rw [hPart, Finset.prod_union hDisjS]
        congr 1
        · refine Finset.prod_bij (fun i _ => (⟨2 + i.1, by have := i.2; dsimp [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ ?_
          · intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, t, ht, rfl⟩
            refine Finset.mem_filter.mpr ⟨stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨?_, by simp [midSlot]⟩, by dsimp only; simp [midSlot]; omega⟩
            exact (stkP3_isPlaced_stkResOuterSufTpl_eq r hMax (midSlot t)).symm.trans (by rw [stkP3_isPlaced_midSlot_eq]; exact (Finset.mem_filter.mp ht).2)
          · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkPl, hk3⟩
            have hk2 := k.2
            have hPl : T_suf.isPlaced ⟨k.1 - 2, by omega⟩ = true :=
              (stkP3_isPlaced_stkResOuterSufTpl_rev r hMax k (by omega)).trans (stkP3_mem_nonRootPlacedSlots_iff.mp hkPl).1
            unfold Band3PathTemplateRes.isPlaced at hPl
            have hOdd : (k.1 - 2) % 2 = 1 := by by_contra h; rw [dif_neg (by dsimp only; exact h)] at hPl; cases hPl
            rw [dif_pos (by dsimp only; exact hOdd)] at hPl
            refine ⟨⟨k.1 - 2, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩,
              ⟨(k.1 - 2) / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩,
              Fin.ext (by simp [midSlot]; omega)⟩
          · intro i hi; unfold slotWtAt; rw [if_pos (Finset.mem_filter.mp hi).2]
        · refine Finset.prod_bij (fun i _ => (⟨2 + i.1, by have := i.2; dsimp [StkResIdx.pathLen]; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ ?_
          · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiW, hNotP⟩
            have hi0 := (Finset.mem_filter.mp hiW).2.1
            refine Finset.mem_filter.mpr ⟨stkP3_mem_nonRootOpenSlots_iff.mpr ⟨?_, by dsimp only; omega⟩, by dsimp only; omega⟩
            change r.template.isPlaced ⟨2 + i.1, by have := i.2; omega⟩ = false
            rw [← stkP3_isPlaced_stkResOuterSufTpl_eq r hMax i]
            unfold Band3PathTemplateRes.isPlaced
            by_cases hOdd : i.1 % 2 = 1
            · rw [dif_pos hOdd]
              cases hM' : T_suf.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩
              · rfl
              · exact (hNotP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩, Fin.ext (by simp [midSlot]; omega)⟩).elim
            · rw [dif_neg hOdd]
          · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkOp, hk3⟩
            have hk2 := k.2
            have hOp : T_suf.isPlaced ⟨k.1 - 2, by omega⟩ = false :=
              (stkP3_isPlaced_stkResOuterSufTpl_rev r hMax k (by omega)).trans (stkP3_mem_nonRootOpenSlots_iff.mp hkOp).1
            refine ⟨⟨k.1 - 2, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩, ?_⟩
            rintro ⟨t, ht, hEq⟩
            rw [hEq, stkP3_isPlaced_midSlot_eq, (Finset.mem_filter.mp ht).2] at hOp; exact Bool.noConfusion hOp
          · intro i hi; unfold slotWtAt; rw [if_neg (Finset.mem_filter.mp hi).2]; rfl
      have hPrePl : (∏ i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) =
          ∏ i ∈ r.template.nonRootPlacedSlots.filter (fun i => ¬ 3 ≤ i.1), (1 : ℝ) / (n : ℝ) := by
        refine Finset.prod_bij (fun i _ => (⟨i.1, by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen] at hi2 ⊢; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; rcases stkP3_mem_nonRootPlacedSlots_iff.mp hi with ⟨hP, hi0⟩
          exact Finset.mem_filter.mpr ⟨stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hP, hi0⟩, by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix] at hi2; dsimp only; omega⟩
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkP, hkLt⟩
          rcases stkP3_mem_nonRootPlacedSlots_iff.mp hkP with ⟨hP, hk0⟩
          exact ⟨⟨k.1, by dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen]; omega⟩, stkP3_mem_nonRootPlacedSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_rev r k (by omega)).trans hP, hk0⟩, Fin.ext rfl⟩
      have hPreOp : (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))) =
          ∏ i ∈ r.template.nonRootOpenSlots.filter (fun i => ¬ 3 ≤ i.1), concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)) := by
        refine Finset.prod_bij (fun i _ => (⟨i.1, by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen] at hi2 ⊢; omega⟩ : Fin (2 * r.pathLen + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; rcases stkP3_mem_nonRootOpenSlots_iff.mp hi with ⟨hO, hi0⟩
          exact Finset.mem_filter.mpr ⟨stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_eq r i).symm.trans hO, hi0⟩, by have hi2 := i.2; dsimp only [r₀, stkResDepth1Prefix] at hi2; dsimp only; omega⟩
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkO, hkLt⟩
          rcases stkP3_mem_nonRootOpenSlots_iff.mp hkO with ⟨hO, hk0⟩
          exact ⟨⟨k.1, by dsimp only [r₀, stkResDepth1Prefix, StkResIdx.pathLen]; omega⟩, stkP3_mem_nonRootOpenSlots_iff.mpr ⟨(stkP3_isPlaced_stkResDepth1Prefix_rev r k (by omega)).trans hO, hk0⟩, Fin.ext rfl⟩
      rw [hSufSplit, hPrePl, hPreOp]
      have hUPl : r.template.nonRootPlacedSlots =
          r.template.nonRootPlacedSlots.filter (fun i => ¬ 3 ≤ i.1) ∪ r.template.nonRootPlacedSlots.filter (fun i => 3 ≤ i.1) := by
        rw [Finset.union_comm]; exact (stkP3_filter_union_filter_not_self _ _).symm
      have hUOp : r.template.nonRootOpenSlots =
          r.template.nonRootOpenSlots.filter (fun i => ¬ 3 ≤ i.1) ∪ r.template.nonRootOpenSlots.filter (fun i => 3 ≤ i.1) := by
        rw [Finset.union_comm]; exact (stkP3_filter_union_filter_not_self _ _).symm
      conv_rhs => rw [hUPl, hUOp, Finset.prod_union (stkP3_disjoint_filter_filter_not_self _ _ _).symm,
        Finset.prod_union (stkP3_disjoint_filter_filter_not_self _ _ _).symm]
      ring
    unfold stkResVScale
    have hSlotNN : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one hnPos.le)
        (Finset.prod_nonneg fun _ _ => (concreteQSlCell_pos hn M_dir RB2 j _).le)
    have hM := mul_le_mul_of_nonneg_right hGeoPart hSlotNN
    conv_lhs at hM => rw [← hSlotEq]
    exact le_trans (le_of_eq (by ring)) (le_trans hM (le_of_eq (by ring)))
  have hCardAll : ((AllTriples \ ImgTri).card : ℝ) ≤ C_glueA * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    rw [hFiberDec]
    have hSumG0 : (∑ g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, (((AllTriples \ ImgTri).filter fun x => x.1 = g₀).card : ℝ)) ≤
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st *
          (((p.Mstk : ℝ) * (3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2)) *
            (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by
      have hRawEq : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st =
          ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st).card : ℝ) := by
        exact stkResRawCount_eq_card_validSet _ _ _ _ _ _ _ r₀ st
      rw [hRawEq]
      calc _ ≤ ∑ _g₀ ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st, _ := Finset.sum_le_sum hPerG0
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j) *
            (((p.Mstk : ℝ) * (3 * (128 + 3 * (D : ℝ) * C_w) + 4096) * C_w ^ (p.Mstk - 2)) *
              (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) :=
          le_trans hSumG0 (mul_le_mul_of_nonneg_right hD1Bd (by positivity))
      _ = C_glueA * (1 / (RB2 : ℝ)) * (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L * sufSlotProd) := by
          dsimp [C_glueA]; ring
      _ ≤ C_glueA * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
          mul_le_mul_of_nonneg_left hScaleMul (by dsimp [C_glueA]; positivity)
  calc _ ≤ W_max * ((AllTriples \ ImgTri).card : ℝ) := hAbsLeCard
    _ ≤ W_max * (C_glueA * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
        mul_le_mul_of_nonneg_left hCardAll hW0
    _ = _ := by ring

end NoThreeInLine.Closure
