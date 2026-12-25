import NoThreeInLine.Closure.ConcreteStkDriftPart1

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma finset_mem_filter_val {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ @Finset.filter α p dp s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p dp s a).mp h

private lemma finset_mem_filter_mk {α : Type*} {s : Finset α} {p : α → Prop}
    {dp : DecidablePred p} {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p dp s :=
  (@Finset.mem_filter α p dp s a).mpr h

private lemma finset_card_filter_congr_dec {α : Type*} {s : Finset α} {p : α → Prop}
    {dp₁ dp₂ : DecidablePred p} :
    (@Finset.filter α p dp₁ s).card = (@Finset.filter α p dp₂ s).card :=
  congrArg Finset.card (Finset.ext fun a => by
    rw [@Finset.mem_filter α p dp₁ s a, @Finset.mem_filter α p dp₂ s a])

set_option maxHeartbeats 8000000 in
/-- **EXACT `BadJoin` BOUND BETWEEN `stkResPrefix r` AND `stkResTail1 r` (`stkRes_badJoin_card_le`)**:
    For every `IsGoodStkIdx r` with `1 ≤ r.len.1` and `¬ stkResRetired r j st`,
    ```
      0 ≤ (∑ f⁻ ∈ Valid(r⁻, st), stkResRawCount (stkResTail1 r hLen (f⁻ last)) st) - stkResRawCount r st
        ≤ C_join * (1 / RB2) * stkResVScale r j
    ```
    with ZERO `m_micro` loss (since `stkResTail1 r` is 100% macro)! -/
theorem stkRes_badJoin_card_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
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
    (hLen : 1 ≤ r.len.1) (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j st)
    (hPreBd : stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (stkResPrefix r hLen) st ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk (stkResPrefix r hLen) j) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_w : ℝ := max 64 C_stk1
    let r_pre := stkResPrefix r hLen
    let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) *
      C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
    0 ≤ (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
            (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st) -
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st ∧
    (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
          (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st) -
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st ≤
      C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn D C_w r_pre C_join
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hR0Pos : 0 < p.R0 := p.R0_pos
  -- Tail regions `reg1, reg2` are 100% MACRO!
  have hMac1 : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1.isLeft ∧
      (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).2 = none := hGood.1 ⟨2 * r.len.1 + 1, by unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 * r.len.1 + 1 by omega)
  have hMac2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isLeft ∧
      (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).2 = none := hGood.1 ⟨2 * r.len.1 + 2, by unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 * r.len.1 + 2 by omega)
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hEndOp : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
    by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show 2 * r.len.1 + 2 ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_neg (show ¬ (2 * r.len.1 + 2) % 2 = 1 by omega)]
  have hLive2 := hLiveOp ⟨2 * r.len.1 + 2, by omega⟩ hEndOp
  have hQ2Lo := hQSlLo _ hLive2.1 hLive2.2
  have hNQ2GeRB2 : (RB2 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
    have h1 := mul_le_mul_of_nonneg_left hQ2Lo hnPos.le
    rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) by
      rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) by rw [Real.rpow_one], ← Real.rpow_add hnPos]; congr 1; ring] at h1
    exact le_trans hRB2Eps h1
  let tailFac : ℝ :=
    (if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then (1 : ℝ) / (n : ℝ) else 1) *
    (if r.template.midPlaced ⟨r.len.1, by omega⟩ = false then
      concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
  have hTailFacNN : 0 ≤ tailFac := by
    dsimp only [tailFac]
    refine mul_nonneg (mul_nonneg ?_ ?_) (Real.exp_pos _).le
    · by_cases h : r.template.midPlaced ⟨r.len.1, by omega⟩ = true
      · rw [if_pos h]; positivity
      · rw [if_neg h]; norm_num
    · by_cases h : r.template.midPlaced ⟨r.len.1, by omega⟩ = false
      · rw [if_pos h]; exact (Real.exp_pos _).le
      · rw [if_neg h]; norm_num
  -- Split `f ∈ stkResValidSet r st` into `(f⁻, h)`!
  let splitPre : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
  let splitTail : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin 3 → Fin n × Fin n) :=
    fun f i => f ⟨2 * r.len.1 + i.1, by have := i.2; omega⟩
  let V_pre := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st
  let V_full := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st
  have hSplitMem : ∀ f ∈ V_full, splitPre f ∈ V_pre ∧
      splitTail f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk
        (stkResTail1 r hLen ((splitPre f) (Fin.last (2 * (r_pre.len.1 + 1))))) st := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hStPl, hStOp⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hB1, hTrip, hDist⟩
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a b hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega),
        hRoot, fun i hi0 => hReg ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩ hi0,
        fun a b hab => hB1 _ _ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
        fun t => hTrip ⟨t.1, by have := t.2; dsimp [r_pre, stkResPrefix] at *; omega⟩,
        fun t₁ t₂ hne => hDist ⟨t₁.1, by have := t₁.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
          ⟨t₂.1, by have := t₂.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩,
        fun i hi0 hP => hStPl ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩ hi0 (by
          unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢
          by_cases hOdd : i.1 % 2 = 1
          · rw [dif_pos hOdd] at hP ⊢; exact hP
          · rw [dif_neg hOdd] at hP; cases hP),
        fun i hi0 hO => hStOp ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩ hi0 (by
          unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢
          by_cases hOdd : i.1 % 2 = 1
          · rw [dif_pos hOdd] at hO ⊢; exact hO
          · rw [dif_neg hOdd])⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a b hEq => Fin.ext (by have := congrArg Fin.val (hInj hEq); dsimp at this; omega),
        by dsimp [splitTail, splitPre, stkResTail1, spineSlot, Fin.last, r_pre, stkResPrefix]; congr 1; apply Fin.ext; dsimp; omega,
        fun i hi0 => by
          rcases (by have := i.2; dsimp [stkResTail1] at this; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]
            simpa [splitTail, stkResTail1] using hReg ⟨2 * r.len.1 + 1, by omega⟩ (show 2 * r.len.1 + 1 ≠ 0 by omega)
          · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
            simpa [splitTail, stkResTail1] using hReg ⟨2 * r.len.1 + 2, by omega⟩ (show 2 * r.len.1 + 2 ≠ 0 by omega),
        fun a b hab => hB1 _ _ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
        fun t => by
          have hT := hTrip ⟨r.len.1, by omega⟩
          have ht0 : t = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp; have ht : t.1 < 1 := t.2; omega)
          rw [ht0]
          have hE2 : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = ⟨2 * (r.len.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hT1 : Collinear (toZ (f ⟨2 * r.len.1, by omega⟩)) (toZ (f ⟨2 * r.len.1 + 1, by omega⟩)) (toZ (f ⟨2 * r.len.1 + 2, by omega⟩)) := by
            rw [hE2]; exact hT.1
          have hT2 : RB2 < bdyLineHeight (f ⟨2 * r.len.1, by omega⟩, f ⟨2 * r.len.1 + 2, by omega⟩) := by
            rw [hE2]; exact hT.2
          exact ⟨hT1, hT2⟩,
        fun t₁ t₂ hne => absurd (Fin.ext (by have h1 : t₁.1 < 1 := t₁.2; have h2 : t₂.1 < 1 := t₂.2; omega : t₁.1 = t₂.1)) hne⟩,
        fun i hi0 hP => by
          rcases (by have := i.2; dsimp [stkResTail1] at this; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE] at hP ⊢
            have hP' : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = true := by
              unfold Band3PathTemplateRes.isPlaced at hP ⊢
              simp [stkResTail1, show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega] at hP ⊢; exact hP
            exact hStPl ⟨2 * r.len.1 + 1, by omega⟩ (show 2 * r.len.1 + 1 ≠ 0 by omega) hP'
          · exfalso; have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE] at hP; simp [Band3PathTemplateRes.isPlaced] at hP,
        fun i hi0 hO => by
          rcases (by have := i.2; dsimp [stkResTail1] at this; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE] at hO ⊢
            have hO' : r.template.isPlaced ⟨2 * r.len.1 + 1, by omega⟩ = false := by
              unfold Band3PathTemplateRes.isPlaced at hO ⊢
              simp [stkResTail1, show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega] at hO ⊢; exact hO
            simpa [splitTail, stkResTail1] using hStOp ⟨2 * r.len.1 + 1, by omega⟩ (show 2 * r.len.1 + 1 ≠ 0 by omega) hO'
          · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
            have hO' : r.template.isPlaced ⟨2 * r.len.1 + 2, by omega⟩ = false := by
              unfold Band3PathTemplateRes.isPlaced; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega]
            simpa [splitTail, stkResTail1] using hStOp ⟨2 * r.len.1 + 2, by omega⟩ (show 2 * r.len.1 + 2 ≠ 0 by omega) hO'⟩
  -- For each `f⁻ ∈ V_pre`, partition `V_tail(f⁻)` into `Good(f⁻)` (glues into `V_full`) and `Bad(f⁻)`:
  have hPerFiber : ∀ f_pre ∈ V_pre,
      let y := f_pre (Fin.last (2 * (r_pre.len.1 + 1)))
      let U := stkResTail1 r hLen y
      let V_tail := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk U st
      let F_f := V_full.filter (fun f => splitPre f = f_pre)
      (F_f.card : ℝ) ≤ (V_tail.card : ℝ) ∧
      ((V_tail.card : ℝ) - (F_f.card : ℝ)) ≤
        ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) *
          (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun f_pre hf_pre => by
    intro y U V_tail F_f
    have hInjT : Set.InjOn splitTail (F_f : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
      have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
      funext i
      by_cases hi : i.1 < 2 * (r_pre.len.1 + 1) + 1
      · have h1 := congrFun hP1 ⟨i.1, hi⟩; have h2 := congrFun hP2 ⟨i.1, hi⟩
        dsimp [splitPre] at h1 h2; exact h1.trans h2.symm
      · rcases (by have := i.2; dsimp [r_pre, stkResPrefix] at hi; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
        · have h := congrFun hEq ⟨1, by omega⟩; dsimp [splitTail] at h
          rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1]; exact h
        · have h := congrFun hEq ⟨2, by omega⟩; dsimp [splitTail] at h
          rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2]; exact h
    have hImgSub : F_f.image splitTail ⊆ V_tail := fun h hh => by
      rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfV, hEq⟩
      have hM := (hSplitMem f hfV).2; rwa [hEq] at hM
    have hCardLe : F_f.card ≤ V_tail.card := by
      rw [← Finset.card_image_of_injOn hInjT]; exact Finset.card_le_card hImgSub
    have hDiffEq : ((V_tail.card : ℝ) - (F_f.card : ℝ)) = ((V_tail \ F_f.image splitTail).card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hImgSub, Finset.card_image_of_injOn hInjT, Nat.cast_sub hCardLe]
    refine ⟨Nat.cast_le.mpr hCardLe, ?_⟩
    rw [hDiffEq]
    -- Every `h ∈ V_tail \ F_f.image splitTail` violates vertex-disjointness, Band-1 distinctness, or Band-3 distinctness with `f⁻`!
    rcases Finset.mem_filter.mp hf_pre with ⟨hf_preG, hf_prePl, hf_preOp⟩
    rcases (Finset.mem_filter.mp hf_preG).2 with ⟨hf_preInj, hf_preRoot, hf_preReg, hf_preB1, hf_preTrip, hf_preDist⟩
    have hyOpen : y ∈ st.openSet := (hf_preOp (Fin.last (2 * (r_pre.len.1 + 1))) (by simp [Fin.last]) (by
      unfold Band3PathTemplateRes.isPlaced; simp [Fin.last, show (2 * (r_pre.len.1 + 1)) % 2 = 0 by omega])).1
    have hyNotPl : y ∉ st.placed := Finset.disjoint_left.mp hDisj hyOpen
    let I_lt : Finset (Fin (2 * (r_pre.len.1 + 1) + 1)) := Finset.univ.filter fun a => a.1 < 2 * r.len.1
    have hBadCover : V_tail \ F_f.image splitTail ⊆
        (I_lt.biUnion fun a => V_tail.filter fun h => h ⟨1, by omega⟩ = f_pre a ∨ h ⟨2, by omega⟩ = f_pre a) ∪
        (I_lt.biUnion fun a => (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d =>
          V_tail.filter fun h =>
            h ⟨1, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept ∨
            h ⟨2, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept) ∪
        ((Finset.univ : Finset (Fin (r_pre.len.1 + 1))).biUnion fun t =>
          V_tail.filter fun h =>
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ y) ∧
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ (h ⟨2, by omega⟩))) := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hhV, hhNotImg⟩
      rcases Finset.mem_filter.mp hhV with ⟨hhG, hhPl, hhOp⟩
      rcases (Finset.mem_filter.mp hhG).2 with ⟨hhInj, hhRoot, hhReg, hhB1, hhTrip, _⟩
      have hhRoot' : h (spineSlot (0 : Fin (U.len.1 + 2))) = f_pre (Fin.last (2 * (r_pre.len.1 + 1))) := hhRoot
      by_contra hNone; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_exists, not_and] at hNone
      rcases hNone with ⟨⟨hNoV, hNoB1⟩, hNoB3⟩
      -- Glue `f⁻` and `h` into `f_glue ∈ F_f` with `splitTail f_glue = h`, contradicting `hhNotImg`!
      let f_glue : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n := fun i =>
        if hi : i.1 < 2 * (r_pre.len.1 + 1) + 1 then f_pre ⟨i.1, hi⟩
        else if i.1 = 2 * r.len.1 + 1 then h ⟨1, by omega⟩
        else h ⟨2, by omega⟩
      have hGluePre : splitPre f_glue = f_pre := by funext i; dsimp [splitPre, f_glue]; rw [if_pos i.2]
      have hGlueTail : splitTail f_glue = h := by
        funext i; dsimp [splitTail, f_glue]
        rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
        · have hE : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hE]
          rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
          have hL : (⟨2 * r.len.1 + 0, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) =
              Fin.last (2 * (r_pre.len.1 + 1)) := Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega)
          rw [hL]; exact hhRoot.symm
        · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]
          rw [dif_neg (by dsimp [r_pre, stkResPrefix]; omega), if_pos rfl]; exact congrArg h (Fin.ext (by dsimp [U, stkResTail1]))
        · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
          rw [dif_neg (by dsimp [r_pre, stkResPrefix]; omega), if_neg (by omega)]
      have hGlueIn : f_glue ∈ V_full := by
        -- Show `f_glue` obeys `IsStkGeoPathRes` and `IsStkStateValidRes`!
        have hFInj : Function.Injective f_glue := fun i₁ i₂ hEq => by
          by_cases h1 : i₁.1 < 2 * (r_pre.len.1 + 1) + 1 <;> by_cases h2 : i₂.1 < 2 * (r_pre.len.1 + 1) + 1
          · dsimp [f_glue] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
            exact Fin.ext (by have := congrArg Fin.val (hf_preInj hEq); dsimp at this; omega)
          · exfalso
            by_cases h1Last : i₁.1 = 2 * r.len.1
            · dsimp [f_glue] at hEq; rw [dif_pos h1, dif_neg h2] at hEq
              have hL : (⟨i₁.1, h1⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = Fin.last (2 * (r_pre.len.1 + 1)) := Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega)
              rw [hL, ← hhRoot'] at hEq
              split_ifs at hEq <;> [ (have := congrArg Fin.val (hhInj hEq); simp [spineSlot] at this);
                                     (have := congrArg Fin.val (hhInj hEq); simp [spineSlot] at this) ]
            · have haMem : (⟨i₁.1, h1⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) ∈ I_lt :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i₁.1 < 2 * r.len.1 by dsimp [r_pre, stkResPrefix] at h1; omega⟩
              dsimp [f_glue] at hEq; rw [dif_pos h1, dif_neg h2] at hEq
              split_ifs at hEq
              · exact (hNoV ⟨i₁.1, h1⟩ haMem hhV).1 hEq.symm
              · exact (hNoV ⟨i₁.1, h1⟩ haMem hhV).2 hEq.symm
          · exfalso
            by_cases h2Last : i₂.1 = 2 * r.len.1
            · dsimp [f_glue] at hEq; rw [dif_neg h1, dif_pos h2] at hEq
              have hL : (⟨i₂.1, h2⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = Fin.last (2 * (r_pre.len.1 + 1)) := Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega)
              rw [hL, ← hhRoot'] at hEq
              split_ifs at hEq <;> [ (have := congrArg Fin.val (hhInj hEq); simp [spineSlot] at this);
                                     (have := congrArg Fin.val (hhInj hEq); simp [spineSlot] at this) ]
            · have haMem : (⟨i₂.1, h2⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) ∈ I_lt :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i₂.1 < 2 * r.len.1 by dsimp [r_pre, stkResPrefix] at h2; omega⟩
              dsimp [f_glue] at hEq; rw [dif_neg h1, dif_pos h2] at hEq
              split_ifs at hEq
              · exact (hNoV ⟨i₂.1, h2⟩ haMem hhV).1 hEq
              · exact (hNoV ⟨i₂.1, h2⟩ haMem hhV).2 hEq
          · dsimp [f_glue] at hEq; rw [dif_neg h1, dif_neg h2] at hEq
            have hi1 : i₁.1 = 2 * r.len.1 + 1 ∨ i₁.1 = 2 * r.len.1 + 2 := by have := i₁.2; dsimp [r_pre, stkResPrefix] at h1; omega
            have hi2 : i₂.1 = 2 * r.len.1 + 1 ∨ i₂.1 = 2 * r.len.1 + 2 := by have := i₂.2; dsimp [r_pre, stkResPrefix] at h2; omega
            rcases hi1 with ha | ha <;> rcases hi2 with hb | hb
            · exact Fin.ext (by omega)
            · exfalso; rw [if_pos ha, if_neg (by omega)] at hEq; have := congrArg Fin.val (hhInj hEq); dsimp [U, stkResTail1] at this; omega
            · exfalso; rw [if_neg (by omega), if_pos hb] at hEq; have := congrArg Fin.val (hhInj hEq); dsimp [U, stkResTail1] at this; omega
            · exact Fin.ext (by omega)
        have hFB1 : ∀ i₁ i₂ : Fin (2 * (r.len.1 + 1) + 1), i₁ ≠ i₂ → p.R0 < bdyLineHeight (f_glue i₁, f_glue i₂) := by
          have hCross : ∀ (a : Fin (2 * (r_pre.len.1 + 1) + 1)) (s : Fin 3), s.1 = 1 ∨ s.1 = 2 →
              p.R0 < bdyLineHeight (f_pre a, h s) := fun a s hs => by
            by_cases haLast : a.1 = 2 * r.len.1
            · have hL : a = Fin.last (2 * (r_pre.len.1 + 1)) := Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega)
              rw [hL, ← hhRoot']; exact hhB1 (spineSlot 0) s (by simp [spineSlot]; rintro h; have := congrArg Fin.val h; dsimp at this; omega)
            · have haMem : a ∈ I_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := a.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
              by_contra hLe; push Not at hLe
              have hNe : f_pre a ≠ h s := fun hEq => by
                rcases hs with h1 | h2
                · exact (hNoV a haMem hhV).1 (by rw [show s = ⟨1, by omega⟩ from Fin.ext h1] at hEq; exact hEq.symm)
                · exact (hNoV a haMem hhV).2 (by rw [show s = ⟨2, by omega⟩ from Fin.ext h2] at hEq; exact hEq.symm)
              obtain ⟨d, hdMem⟩ := exists_band1Dir_of_bdyLineHeight_le p.R0_pos hNe hLe
              rcases hs with h1 | h2
              · exact (hNoB1 a haMem d hhV).1 (by rw [show s = ⟨1, by omega⟩ from Fin.ext h1] at hdMem; exact hdMem)
              · exact (hNoB1 a haMem d hhV).2 (by rw [show s = ⟨2, by omega⟩ from Fin.ext h2] at hdMem; exact hdMem)
          intro i₁ i₂ hne
          by_cases h1 : i₁.1 < 2 * (r_pre.len.1 + 1) + 1 <;> by_cases h2 : i₂.1 < 2 * (r_pre.len.1 + 1) + 1
          · dsimp [f_glue]; rw [dif_pos h1, dif_pos h2]
            exact hf_preB1 ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · dsimp [f_glue]; rw [dif_pos h1, dif_neg h2]
            split_ifs
            · exact hCross ⟨i₁.1, h1⟩ ⟨1, by omega⟩ (Or.inl rfl)
            · exact hCross ⟨i₁.1, h1⟩ ⟨2, by omega⟩ (Or.inr rfl)
          · rw [bdyLineHeight_symm]; dsimp [f_glue]; rw [dif_neg h1, dif_pos h2]
            split_ifs
            · exact hCross ⟨i₂.1, h2⟩ ⟨1, by omega⟩ (Or.inl rfl)
            · exact hCross ⟨i₂.1, h2⟩ ⟨2, by omega⟩ (Or.inr rfl)
          · dsimp [f_glue]; rw [dif_neg h1, dif_neg h2]
            have hi1 : i₁.1 = 2 * r.len.1 + 1 ∨ i₁.1 = 2 * r.len.1 + 2 := by have := i₁.2; dsimp [r_pre, stkResPrefix] at h1; omega
            have hi2 : i₂.1 = 2 * r.len.1 + 1 ∨ i₂.1 = 2 * r.len.1 + 2 := by have := i₂.2; dsimp [r_pre, stkResPrefix] at h2; omega
            rcases hi1 with ha | ha <;> rcases hi2 with hb | hb
            · exfalso; exact hne (Fin.ext (by omega))
            · rw [if_pos ha, if_neg (by omega)]; exact hhB1 ⟨1, by omega⟩ ⟨2, by omega⟩ (fun h => by have h' : (1 : ℕ) = 2 := congrArg Fin.val h; omega)
            · rw [if_neg (by omega), if_pos hb]; exact hhB1 ⟨2, by omega⟩ ⟨1, by omega⟩ (fun h => by have h' : (2 : ℕ) = 1 := congrArg Fin.val h; omega)
            · exfalso; exact hne (Fin.ext (by omega))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFInj,
          by dsimp [f_glue, spineSlot]; exact hf_preRoot,
          fun i hi0 => by
            by_cases hi : i.1 < 2 * (r_pre.len.1 + 1) + 1
            · dsimp [f_glue]; rw [dif_pos hi]; exact hf_preReg ⟨i.1, hi⟩ hi0
            · dsimp [f_glue]; rw [dif_neg hi]
              rcases (by have := i.2; dsimp [r_pre, stkResPrefix] at hi; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · rw [if_pos h1, show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1]
                simpa [U, stkResTail1] using hhReg ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega)
              · rw [if_neg (by omega), show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2]
                simpa [U, stkResTail1] using hhReg ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega),
          hFB1,
          fun t => by
            by_cases ht : t.1 < r.len.1
            · have hT := hf_preTrip ⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩
              have hS0 : f_glue (spineSlot t.castSucc) = f_pre (spineSlot (⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).castSucc) := by
                dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
              have hM0 : f_glue (midSlot t) = f_pre (midSlot (⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1))) := by
                dsimp [f_glue, midSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
              have hS1 : f_glue (spineSlot t.succ) = f_pre (spineSlot (⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).succ) := by
                dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
              rw [hS0, hM0, hS1]; exact hT
            · have htE : t.1 = r.len.1 := by have := t.2; omega
              have hS0 : f_glue (spineSlot t.castSucc) = h (spineSlot (⟨0, by omega⟩ : Fin 1).castSucc) := by
                dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
                have hL : (⟨2 * t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (2 * (r_pre.len.1 + 1) + 1)) = Fin.last (2 * (r_pre.len.1 + 1)) :=
                  Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega)
                rw [hL]; exact hhRoot.symm
              have hM0 : f_glue (midSlot t) = h (midSlot (⟨0, by omega⟩ : Fin 1)) := by
                dsimp [f_glue, midSlot]; rw [dif_neg (by dsimp [r_pre, stkResPrefix]; omega), if_pos (by omega)]
              have hS1 : f_glue (spineSlot t.succ) = h (spineSlot (⟨0, by omega⟩ : Fin 1).succ) := by
                dsimp [f_glue, spineSlot]; rw [dif_neg (by dsimp [r_pre, stkResPrefix]; omega), if_neg (by omega)]; congr 1
              rw [hS0, hM0, hS1]; exact hhTrip ⟨0, by omega⟩,
          fun t₁ t₂ hne => by
            have hSOf : ∀ (t : Fin (r.len.1 + 1)) (_ht : t.1 < r.len.1),
                f_glue (spineSlot t.castSucc) = f_pre (spineSlot (⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).castSucc) ∧
                f_glue (spineSlot t.succ) = f_pre (spineSlot (⟨t.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).succ) := fun t ht =>
              ⟨by dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)],
               by dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]⟩
            have hLast0 : ∀ t : Fin (r.len.1 + 1), t.1 = r.len.1 →
                f_glue (spineSlot t.castSucc) = y ∧ f_glue (spineSlot t.succ) = h ⟨2, by omega⟩ := fun t ht =>
              ⟨by dsimp [f_glue, spineSlot]; rw [dif_pos (by dsimp [r_pre, stkResPrefix]; omega)]
                  congr 1; exact Fin.ext (by dsimp [Fin.last, r_pre, stkResPrefix]; omega),
               by dsimp [f_glue, spineSlot]; rw [dif_neg (by dsimp [r_pre, stkResPrefix]; omega), if_neg (by omega)]⟩
            by_cases ht1 : t₁.1 < r.len.1 <;> by_cases ht2 : t₂.1 < r.len.1
            · rw [(hSOf t₁ ht1).1, (hSOf t₁ ht1).2, (hSOf t₂ ht2).1, (hSOf t₂ ht2).2]
              exact hf_preDist ⟨t₁.1, by dsimp [r_pre, stkResPrefix]; omega⟩ ⟨t₂.1, by dsimp [r_pre, stkResPrefix]; omega⟩
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            · have ht2E : t₂.1 = r.len.1 := by have := t₂.2; omega
              rw [(hSOf t₁ ht1).1, (hSOf t₁ ht1).2, (hLast0 t₂ ht2E).1, (hLast0 t₂ ht2E).2]
              by_contra hBoth; push Not at hBoth
              exact hNoB3 ⟨t₁.1, by dsimp [r_pre, stkResPrefix]; omega⟩ hhV hBoth.1 hBoth.2
            · have ht1E : t₁.1 = r.len.1 := by have := t₁.2; omega
              rw [(hLast0 t₁ ht1E).1, (hLast0 t₁ ht1E).2, (hSOf t₂ ht2).1, (hSOf t₂ ht2).2]
              by_contra hBoth; push Not at hBoth
              -- Symmetrically, if `f⁻(2t₂)` and `f⁻(2t₂+2)` lie on line `(y, h 2)`, then `y` and `h 2` lie on line `(f⁻(2t₂), f⁻(2t₂+2))`!
              set a := f_pre (spineSlot (⟨t₂.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).castSucc)
              set b := f_pre (spineSlot (⟨t₂.1, by dsimp [r_pre, stkResPrefix]; omega⟩ : Fin (r_pre.len.1 + 1)).succ)
              have hyhNe : y ≠ h ⟨2, by omega⟩ := fun hEq => by
                have := congrArg Fin.val (hhInj (hhRoot.trans hEq)); simp [spineSlot] at this
              have hColY : Collinear (toZ a) (toZ b) (toZ y) :=
                (collinear_symm_123 (collinear_trans_12 (fun hEq => hyhNe (toZ_injective hEq)) hBoth.1 hBoth.2)).2.2.2.1
              have hColH : Collinear (toZ a) (toZ b) (toZ (h ⟨2, by omega⟩)) :=
                (collinear_symm_123 (collinear_trans_12 (fun hEq => hyhNe.symm (toZ_injective hEq))
                  (collinear_symm_123 hBoth.1).1 (collinear_symm_123 hBoth.2).1)).2.2.2.1
              exact hNoB3 ⟨t₂.1, by dsimp [r_pre, stkResPrefix]; omega⟩ hhV hColY hColH
            · exfalso; exact hne (Fin.ext (by have := t₁.2; have := t₂.2; omega))⟩,
          fun i hi0 hP => by
            by_cases hi : i.1 < 2 * (r_pre.len.1 + 1) + 1
            · dsimp [f_glue]; rw [dif_pos hi]
              exact hf_prePl ⟨i.1, hi⟩ hi0 (by unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢; by_cases hOdd : i.1 % 2 = 1 <;> [exact (by rw [dif_pos hOdd] at hP ⊢; exact hP); exact (by rw [dif_neg hOdd] at hP; cases hP)])
            · dsimp [f_glue]; rw [dif_neg hi]
              rcases (by have := i.2; dsimp [r_pre, stkResPrefix] at hi; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · rw [if_pos h1]
                exact hhPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by
                  rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1] at hP
                  unfold Band3PathTemplateRes.isPlaced at hP ⊢
                  simp [U, stkResTail1, show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega] at hP ⊢; exact hP)
              · exfalso; rw [show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2] at hP
                unfold Band3PathTemplateRes.isPlaced at hP; simp [show (2 * r.len.1 + 2) % 2 = 0 by omega] at hP,
          fun i hi0 hO => by
            by_cases hi : i.1 < 2 * (r_pre.len.1 + 1) + 1
            · dsimp [f_glue]; rw [dif_pos hi]
              exact hf_preOp ⟨i.1, hi⟩ hi0 (by unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢; by_cases hOdd : i.1 % 2 = 1 <;> [exact (by rw [dif_pos hOdd] at hO ⊢; exact hO); exact (by rw [dif_neg hOdd])])
            · dsimp [f_glue]; rw [dif_neg hi]
              rcases (by have := i.2; dsimp [r_pre, stkResPrefix] at hi; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
              · rw [if_pos h1, show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1]
                simpa [U, stkResTail1] using hhOp ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by
                  rw [show i = ⟨2 * r.len.1 + 1, by omega⟩ from Fin.ext h1] at hO
                  unfold Band3PathTemplateRes.isPlaced at hO ⊢
                  simp [U, stkResTail1, show (2 * r.len.1 + 1) % 2 = 1 by omega, show (2 * r.len.1 + 1) / 2 = r.len.1 by omega] at hO ⊢; exact hO)
              · rw [if_neg (by omega), show i = ⟨2 * r.len.1 + 2, by omega⟩ from Fin.ext h2]
                simpa [U, stkResTail1] using hhOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by unfold Band3PathTemplateRes.isPlaced; simp)⟩
      exact hhNotImg (Finset.mem_image.mpr ⟨f_glue, Finset.mem_filter.mpr ⟨hGlueIn, hGluePre⟩, hGlueTail⟩)
    -- Bound each of the 3 parts of `hBadCover`!
    -- Helper: `U` is 100%-macro depth-1, so `stkResGeoFloor U = n^2 * ln n` and `∏ slotWtAt U = tailFac`!
    have hUFl : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk U = (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      unfold stkResGeoFloor StkResIdx.pathLen
      have h1 : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1.isRight = false := by
        cases hR : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1 <;> simp [hR] at hMac1 ⊢
      have h2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isRight = false := by
        cases hR : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [hR] at hMac2 ⊢
      have hNeg : ¬ ((U.template.region ⟨1, by omega⟩).1.isRight = true ∨ (U.template.region ⟨2, by omega⟩).1.isRight = true) := by
        dsimp [U, stkResTail1]; simp [h1, h2]
      rw [if_neg hNeg]; have hUL0 : U.len.1 = 0 := rfl; rw [hUL0, zero_add, pow_one]
    have hIltCard : (I_lt.card : ℝ) ≤ (2 * p.Mstk : ℝ) := by
      have h1 : I_lt.card ≤ 2 * (r_pre.len.1 + 1) + 1 := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      have h2 : r_pre.len.1 + 1 = r.len.1 := by dsimp [r_pre, stkResPrefix]; omega
      have h3 : r.len.1 < p.Mstk := r.len.2
      exact_mod_cast (by omega : I_lt.card ≤ 2 * p.Mstk)
    have hTCard : ((Finset.univ : Finset (Fin (r_pre.len.1 + 1))).card : ℝ) ≤ (p.Mstk : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]; dsimp [r_pre, stkResPrefix]; exact_mod_cast (by have h := r.len.2; dsimp only [p] at h ⊢; omega : r.len.1 - 1 + 1 ≤ p.Mstk)
    -- Part A (vertex collision `h 1 = w` or `h 2 = w` for fixed `w := f⁻ a ≠ y`): `≤ 128 / RB2 * (n² ln n) * tailFac`!
    have hPartA : ∀ a ∈ I_lt,
        ((V_tail.filter fun h => h ⟨1, by omega⟩ = f_pre a ∨ h ⟨2, by omega⟩ = f_pre a).card : ℝ) ≤
          128 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun a ha => by
      set w := f_pre a
      have hwy : w ≠ y := fun hEq => by
        have h1 := congrArg Fin.val (hf_preInj hEq); dsimp [Fin.last, r_pre, stkResPrefix] at h1
        have h2 := (Finset.mem_filter.mp ha).2; omega
      have hSub12 : (V_tail.filter fun h => h ⟨1, by omega⟩ = w ∨ h ⟨2, by omega⟩ = w) ⊆
          (V_tail.filter fun h => h ⟨1, by omega⟩ = w) ∪ (V_tail.filter fun h => h ⟨2, by omega⟩ = w) := by
        intro h hh; rcases Finset.mem_filter.mp hh with ⟨h1, h2 | h2⟩ <;>
          [exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2⟩);
           exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2⟩)]
      have hSide : ∀ (s₁ s₂ : Fin 3), s₁.1 ∈ ({1, 2} : Finset ℕ) → s₂.1 ∈ ({1, 2} : Finset ℕ) → s₁ ≠ s₂ →
          ((V_tail.filter fun h => h s₁ = w).card : ℝ) ≤
            64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun s₁ s₂ hs1 hs2 hsNe => by
        by_cases hEmp : (V_tail.filter fun h => h s₁ = w) = ∅
        · rw [hEmp, Finset.card_empty, Nat.cast_zero]
          have hT0 : 0 ≤ tailFac := hTailFacNN
          positivity
        · obtain ⟨h₀, hh₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          have hh₀V := (Finset.mem_filter.mp hh₀).1
          have hh₀W : h₀ s₁ = w := (Finset.mem_filter.mp hh₀).2
          have hh₀G := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₀V).1).2
          have hT0 := hh₀G.2.2.2.2.1 ⟨0, by omega⟩
          have hRB2W : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (y.1.1 : ℤ), (w.2.1 : ℤ) - (y.2.1 : ℤ))) := by
            have hY0 : h₀ ⟨0, by omega⟩ = y := hh₀G.2.1
            have h12 : s₁ = ⟨1, by omega⟩ ∨ s₁ = ⟨2, by omega⟩ := by
              simp at hs1; rcases hs1 with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            have hNe1 : y ≠ h₀ ⟨1, by omega⟩ := fun h => by have h' : (0 : ℕ) = 1 := congrArg Fin.val (hh₀G.1 (hY0.trans h)); omega
            have hNe2 : y ≠ h₀ ⟨2, by omega⟩ := fun h => by have h' : (0 : ℕ) = 2 := congrArg Fin.val (hh₀G.1 (hY0.trans h)); omega
            rcases h12 with rfl | rfl
            · rw [← hh₀W]
              have hC0 : Collinear (toZ (h₀ ⟨0, by omega⟩)) (toZ (h₀ ⟨1, by omega⟩)) (toZ (h₀ ⟨2, by omega⟩)) := hT0.1
              rw [hY0] at hC0
              have hHt : bdyLineHeight (y, h₀ ⟨1, by omega⟩) = bdyLineHeight (y, h₀ ⟨2, by omega⟩) := by
                unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe1 hNe2 hC0
              have hB : RB2 < bdyLineHeight (h₀ ⟨0, by omega⟩, h₀ ⟨2, by omega⟩) := hT0.2; rw [hY0, ← hHt] at hB; exact hB
            · rw [← hh₀W]; have hB : RB2 < bdyLineHeight (h₀ ⟨0, by omega⟩, h₀ ⟨2, by omega⟩) := hT0.2; rwa [hY0] at hB
          have hInjS2 : Set.InjOn (fun h : Fin 3 → Fin n × Fin n => h s₂) (V_tail.filter fun h => h s₁ = w : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
            have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.1
            have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.1
            have hW1 := (Finset.mem_filter.mp hf₁).2; have hW2 := (Finset.mem_filter.mp hf₂).2
            funext i
            by_cases hi0 : i.1 = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hR1.trans hR2.symm
            · by_cases hi1 : i = s₁
              · rw [hi1, hW1, hW2]
              · have hi2 : i = s₂ := by
                  simp at hs1 hs2; have := i.2; have hNeV : s₁.1 ≠ s₂.1 := fun h => hsNe (Fin.ext h)
                  have hi1V : i.1 ≠ s₁.1 := fun h => hi1 (Fin.ext h)
                  exact Fin.ext (by omega)
                rw [hi2]; exact hEq
          cases hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ with
          | true =>
            by_cases hs2Pl : s₂.1 = 1
            · -- `s₂ = 1` (placed), `s₁ = 2`: `h 1 ∈ st.placed ∩ primLinePts y w`, `≤ 2`!
              have hImgS : (V_tail.filter fun h => h s₁ = w).image (fun h => h s₂) ⊆ st.placed ∩ primLinePts y w := by
                intro u hu; rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
                rcases Finset.mem_filter.mp hh with ⟨hhV, hhW⟩
                rcases Finset.mem_filter.mp hhV with ⟨hhG, hhPl, _⟩
                have hG := (Finset.mem_filter.mp hhG).2
                have hPl1 : h s₂ ∈ st.placed := hhPl s₂ (by omega) (by
                  rw [show s₂ = ⟨1, by omega⟩ from Fin.ext hs2Pl]; simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hPlLast])
                have hCol : Collinear (toZ y) (toZ w) (toZ (h s₂)) := by
                  have h1 : Collinear (toZ (h ⟨0, by omega⟩)) (toZ (h ⟨1, by omega⟩)) (toZ (h ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1
                  have hY0 : h ⟨0, by omega⟩ = y := hG.2.1
                  have hs1v : s₁.1 = 1 ∨ s₁.1 = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs1
                  have hs12 : s₁ = ⟨2, by omega⟩ := Fin.ext (by dsimp; have : s₁.1 ≠ s₂.1 := fun h => hsNe (Fin.ext h); omega)
                  rw [show s₂ = ⟨1, by omega⟩ from Fin.ext hs2Pl]
                  rw [hs12] at hhW; rw [hY0, hhW] at h1
                  exact (collinear_symm_123 h1).2.1
                exact Finset.mem_inter.mpr ⟨hPl1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩
              have hC2 : ((V_tail.filter fun h => h s₁ = w).card : ℝ) ≤ 2 := by
                rw [← Finset.card_image_of_injOn hInjS2]
                exact_mod_cast le_trans (Finset.card_le_card hImgS) (card_placed_inter_primLinePts_le_two hInv hwy.symm)
              have hGe1 : 1 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
                dsimp only [tailFac]; rw [if_pos hPlLast, if_neg (by simp [hPlLast])]
                have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * 1 *
                    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
                    (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) / (RB2 : ℝ)) * Real.log (n : ℝ) := by
                  field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
                rw [hEq]
                have hFrac1 : 1 ≤ ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) / (RB2 : ℝ) :=
                  (one_le_div hRB2Pos).mpr hNQ2GeRB2
                nlinarith
              linarith
            · -- `s₂ = 2` (open, MACRO), `s₁ = 1`: `h 2 ∈ st.openSet ∩ primLinePts y w ∩ reg 2`, `≤ 64 * (n / RB2) * qSl(c₂)`!
              have hs2v : s₂.1 = 1 ∨ s₂.1 = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs2
              have hs1v : s₁.1 = 1 ∨ s₁.1 = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs1
              have hs2E : s₂ = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
              have hs1E : s₁ = ⟨1, by omega⟩ := Fin.ext (by dsimp; have : s₁.1 ≠ s₂.1 := fun h => hsNe (Fin.ext h); omega)
              have hImgS : (V_tail.filter fun h => h s₁ = w).image (fun h => h s₂) ⊆
                  st.openSet ∩ primLinePts y w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) := by
                intro u hu; rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
                rcases Finset.mem_filter.mp hh with ⟨hhV, hhW⟩
                rcases Finset.mem_filter.mp hhV with ⟨hhG, _, hhOp⟩
                have hG := (Finset.mem_filter.mp hhG).2
                have hOp2 := (hhOp s₂ (by rw [hs2E]; show (2 : ℕ) ≠ 0; omega) (by rw [hs2E]; simp [Band3PathTemplateRes.isPlaced])).1
                have hReg2 : h s₂ ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) := by
                  have hM := hG.2.2.1 s₂ (by rw [hs2E]; show (2 : ℕ) ≠ 0; omega); rw [hs2E] at hM ⊢; simpa [U, stkResTail1] using hM
                have hCol : Collinear (toZ y) (toZ w) (toZ (h s₂)) := by
                  have h1 : Collinear (toZ (h ⟨0, by omega⟩)) (toZ (h ⟨1, by omega⟩)) (toZ (h ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1
                  have hY0 : h ⟨0, by omega⟩ = y := hG.2.1
                  rw [hs1E] at hhW; rw [hs2E]; rwa [hY0, hhW] at h1
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOp2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩, hReg2⟩
              have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
                hMomMicro hMomBdy hwy.symm hRB2W (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) hLive2.1 hLive2.2).1
              have hNotR2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isRight = false := by
                cases hR : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [hR] at hMac2 ⊢
              rw [if_neg (by simp [hNotR2])] at hOB
              have hCardB : ((V_tail.filter fun h => h s₁ = w).card : ℝ) ≤
                  64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
                rw [← Finset.card_image_of_injOn hInjS2]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) hOB
              dsimp only [tailFac]; rw [if_pos hPlLast, if_neg (by simp [hPlLast])]
              have hEq : 64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * 1 *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
                  (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) * Real.log (n : ℝ) := by
                field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
              rw [hEq]; nlinarith [show 0 ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) from mul_nonneg (by positivity) (Real.exp_pos _).le]
          | false =>
            -- Both `s₁, s₂` are OPEN & MACRO!
            have hOp1 : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
              by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show 2 * r.len.1 + 1 ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show (2 * r.len.1 + 1) % 2 = 1 by omega), show (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hPlLast
            have hLive1 := hLiveOp ⟨2 * r.len.1 + 1, by omega⟩ hOp1
            have hQ1Lo := hQSlLo _ hLive1.1 hLive1.2
            have hNQ1Ge1 : (1 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) := by
              have h1 := mul_le_mul_of_nonneg_left hQ1Lo hnPos.le
              rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) by
                rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) by rw [Real.rpow_one], ← Real.rpow_add hnPos]; congr 1; ring] at h1
              exact le_trans hRB2Ge1 (le_trans hRB2Eps h1)
            have hNQ2Ge1 : (1 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) :=
              le_trans hRB2Ge1 hNQ2GeRB2
            have hImgS : (V_tail.filter fun h => h s₁ = w).image (fun h => h s₂) ⊆
                st.openSet ∩ primLinePts y w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (U.template.region s₂) := by
              intro u hu; rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
              rcases Finset.mem_filter.mp hh with ⟨hhV, hhW⟩
              rcases Finset.mem_filter.mp hhV with ⟨hhG, _, hhOp⟩
              have hG := (Finset.mem_filter.mp hhG).2
              have hs20 : s₂.1 ≠ 0 := by simp at hs2; omega
              have hOpS2 := (hhOp s₂ hs20 (by
                simp at hs2; rcases hs2 with h1 | h2
                · rw [show s₂ = ⟨1, by omega⟩ from Fin.ext h1]; simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hPlLast]
                · rw [show s₂ = ⟨2, by omega⟩ from Fin.ext h2]; simp [Band3PathTemplateRes.isPlaced])).1
              have hCol : Collinear (toZ y) (toZ w) (toZ (h s₂)) := by
                have h1 : Collinear (toZ (h ⟨0, by omega⟩)) (toZ (h ⟨1, by omega⟩)) (toZ (h ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1
                have hY0 : h ⟨0, by omega⟩ = y := hG.2.1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
                rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2'
                · exfalso; exact hsNe (Fin.ext (by omega))
                · rw [show s₁ = ⟨1, by omega⟩ from Fin.ext h1'] at hhW; rw [show s₂ = ⟨2, by omega⟩ from Fin.ext h2']
                  rwa [hY0, hhW] at h1
                · rw [show s₁ = ⟨2, by omega⟩ from Fin.ext h1'] at hhW; rw [show s₂ = ⟨1, by omega⟩ from Fin.ext h2']
                  rw [hY0, hhW] at h1; exact (collinear_symm_123 h1).2.1
                · exfalso; exact hsNe (Fin.ext (by omega))
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOpS2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩, hG.2.2.1 s₂ hs20⟩
            have hLiveS2 : paperRefinedCellIsLive p.R0 (band3RegionResCell (U.template.region s₂)) ∧
                j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (U.template.region s₂)) := by
              simp at hs2; rcases hs2 with h1 | h2
              · rw [show s₂ = ⟨1, by omega⟩ from Fin.ext h1]; simpa [U, stkResTail1] using hLive1
              · rw [show s₂ = ⟨2, by omega⟩ from Fin.ext h2]; simpa [U, stkResTail1] using hLive2
            have hNotRS2 : (U.template.region s₂).1.isRight = false := by
              simp at hs2; rcases hs2 with h1 | h2
              · rw [show s₂ = ⟨1, by omega⟩ from Fin.ext h1]; dsimp [U, stkResTail1]
                cases hR : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1 <;> simp [hR] at hMac1 ⊢
              · rw [show s₂ = ⟨2, by omega⟩ from Fin.ext h2]; dsimp [U, stkResTail1]
                cases hR : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [hR] at hMac2 ⊢
            have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy hwy.symm hRB2W (U.template.region s₂) hLiveS2.1 hLiveS2.2).1
            rw [if_neg (by simp [hNotRS2])] at hOB
            have hCardB : ((V_tail.filter fun h => h s₁ = w).card : ℝ) ≤
                64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (U.template.region s₂)) := by
              rw [← Finset.card_image_of_injOn hInjS2]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) hOB
            dsimp only [tailFac]; rw [if_neg (by simp [hPlLast]), if_pos hPlLast]
            simp at hs2; rcases hs2 with h1 | h2
            · rw [show s₂ = ⟨1, by omega⟩ from Fin.ext h1] at hCardB; rw [show U.template.region ⟨1, by omega⟩ = r.template.region ⟨2 * r.len.1 + 1, by omega⟩ from rfl] at hCardB
              have hFac1 : (n : ℝ) / (RB2 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
                have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) =
                    ((n : ℝ) / (RB2 : ℝ)) * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) * Real.log (n : ℝ)) := by
                  field_simp [hRB2Pos.ne'] <;> ring
                rw [hEq]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)
              have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac1 (by norm_num : (0 : ℝ) ≤ 64)) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) from (Real.exp_pos _).le)
              linarith
            · rw [show s₂ = ⟨2, by omega⟩ from Fin.ext h2] at hCardB; rw [show U.template.region ⟨2, by omega⟩ = r.template.region ⟨2 * r.len.1 + 2, by omega⟩ from rfl] at hCardB
              have hFac1 : (n : ℝ) / (RB2 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) := by
                have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                    concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) =
                    ((n : ℝ) / (RB2 : ℝ)) * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩))) * Real.log (n : ℝ)) := by
                  field_simp [hRB2Pos.ne'] <;> ring
                rw [hEq]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)
              have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac1 (by norm_num : (0 : ℝ) ≤ 64)) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) from (Real.exp_pos _).le)
              linarith
      have hU := Nat.cast_le (α := ℝ).mpr (le_trans (Finset.card_le_card hSub12) (Finset.card_union_le _ _)); rw [Nat.cast_add] at hU
      linarith [hSide ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                hSide ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    -- Part B (Band-1 line collision for fixed `a ∈ I_lt`, `d : PaperBand1DirIdx`): `≤ 3 * C_w / RB2 * (n² ln n) * tailFac`!
    have hPartB : ∀ a ∈ I_lt, ∀ d : PaperBand1DirIdx p.R0,
        ((V_tail.filter fun h =>
            h ⟨1, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept ∨
            h ⟨2, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept).card : ℝ) ≤
          3 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun a _ d => by
      let l := band1LineOfPtDir d (f_pre a)
      have hUPL : U.pathLen = 1 := rfl
      let P_U : Finset (Fin U.pathLen) := if r.template.midPlaced ⟨r.len.1, by omega⟩ = true then {⟨0, by omega⟩} else ∅
      have hProdU : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin U.pathLen)),
            slotWtAt hn M_dir RB2 j m_micro D₀ U.pathLen P_U U.template.region i) = tailFac := by
        have hFS : walkFreeSlots (∅ : Finset (Fin U.pathLen)) = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * U.pathLen + 1))) := by
          ext i; simp only [walkFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton]
          rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
          · simp [h0, show i ≠ ⟨1, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  show i ≠ ⟨2, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
          · simp [h1, Fin.ext_iff]
          · simp [h2, Fin.ext_iff]
        rw [hFS, Finset.prod_pair (fun h : (⟨1, by omega⟩ : Fin (2 * U.pathLen + 1)) = ⟨2, by omega⟩ => by have := congrArg Fin.val h; dsimp at this; omega)]
        dsimp only [tailFac, slotWtAt, P_U]
        cases hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ <;> simp [midSlot, U, stkResTail1] <;> ring
      have hSubOp : ∀ (s : Fin (2 * U.pathLen + 1)), s.1 ≠ 0 → ¬ (∃ k' ∈ P_U, s = midSlot k') →
          ((V_tail.filter fun h => h ⟨s.1, by have := s.2; dsimp [U, stkResTail1, StkResIdx.pathLen] at *; omega⟩ ∈
              latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
            C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun s hs0 hsOp => by
        have hLiveU : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin U.pathLen)), ¬ (∃ k' ∈ P_U, i = midSlot k') →
            paperRefinedCellIsLive p.R0 (band3RegionResCell (U.template.region i)) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (U.template.region i)) := fun i hi hiOp => by
          have hi0 := (Finset.mem_filter.mp hi).2.1
          rcases (by have := i.2; dsimp [U, stkResTail1, StkResIdx.pathLen] at *; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
          · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]
            have hPlF : r.template.midPlaced ⟨r.len.1, by omega⟩ = false := by
              by_contra hT; cases hM : r.template.midPlaced ⟨r.len.1, by omega⟩
              · exact hT hM
              · exact hiOp ⟨⟨0, by omega⟩, by simp [P_U, hM], Fin.ext (by simp [midSlot, hE])⟩
            have hOp1 : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
              by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show 2 * r.len.1 + 1 ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show (2 * r.len.1 + 1) % 2 = 1 by omega), show (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hPlF
            simpa [U, stkResTail1] using hLiveOp ⟨2 * r.len.1 + 1, by omega⟩ hOp1
          · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]
            simpa [U, stkResTail1] using hLive2
        have hB1 := card_stkBase_band1_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
          hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy U hyNotPl P_U s hs0 hsOp hLiveU l
        dsimp only at hB1; rw [hUFl, hProdU] at hB1
        rw [show (max 64 C_stk1 : ℝ) ^ U.pathLen = max 64 C_stk1 by change (max 64 C_stk1 : ℝ) ^ 1 = _; exact pow_one _] at hB1
        have hSub : (V_tail.filter fun h => h ⟨s.1, by have := s.2; dsimp [U, stkResTail1, StkResIdx.pathLen] at *; omega⟩ ∈
              latticeLinePts l.dir l.toLatticeIntercept) ⊆
            (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).filter fun f =>
              (∀ i ∈ walkFreeSlots (∅ : Finset (Fin U.pathLen)), IsSlotActiveAt st P_U i (f i)) ∧
              f s ∈ latticeLinePts l.dir l.toLatticeIntercept := by
          intro h hh; rcases Finset.mem_filter.mp hh with ⟨hhV, hhL⟩
          rcases Finset.mem_filter.mp hhV with ⟨hhG, hhPl, hhOp⟩
          refine Finset.mem_filter.mpr ⟨hhG, fun i hi => ?_, hhL⟩
          have hi0 := (Finset.mem_filter.mp hi).2.1
          unfold IsSlotActiveAt; split_ifs with hInP
          · rcases hInP with ⟨k', hk', rfl⟩
            have hT : r.template.midPlaced ⟨r.len.1, by omega⟩ = true := by
              by_contra hF; cases hM : r.template.midPlaced ⟨r.len.1, by omega⟩
              · simp [P_U, hM] at hk'
              · exact hF hM
            exact hhPl (midSlot k') (by simp [midSlot]) (by
              rw [show k' = ⟨0, by omega⟩ from Fin.ext (by dsimp; have := k'.2; omega)]; simp [Band3PathTemplateRes.isPlaced, midSlot, U, stkResTail1, hT])
          · refine (hhOp i hi0 ?_).1
            rcases (by have := i.2; dsimp [U, stkResTail1, StkResIdx.pathLen] at *; omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
            · have hE : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hE]
              have hF : r.template.midPlaced ⟨r.len.1, by omega⟩ = false := by
                by_contra hT; cases hM : r.template.midPlaced ⟨r.len.1, by omega⟩
                · exact hT hM
                · exact hInP ⟨⟨0, by omega⟩, by simp [P_U, hM], Fin.ext (by simp [midSlot, hE])⟩
              simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hF]
            · have hE : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hE]; simp [Band3PathTemplateRes.isPlaced]
        have hSave : (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
          rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
          have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
          have h1 : ((m_micro : ℝ) ^ 2 * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹) * (RB2 : ℝ) =
              ((m_micro : ℝ) ^ 2 * (RB2 : ℝ)) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by ring
          rw [h1, div_le_one hPos]; exact hMicroRB2Eps
        have hBaseNN : 0 ≤ C_w * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
          have hT0 : 0 ≤ tailFac := hTailFacNN
          have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity
        have hStep1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => finset_mem_filter_mk (finset_mem_filter_val (hSub hf)))) hB1
        calc _ ≤ C_w * ((m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := hStep1
          _ ≤ C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
              have hM := mul_le_mul_of_nonneg_right hSave hBaseNN; linarith
      have hSub12 : (V_tail.filter fun h =>
            h ⟨1, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept ∨
            h ⟨2, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept) ⊆
          (V_tail.filter fun h => h ⟨1, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept) ∪
          (V_tail.filter fun h => h ⟨2, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept) := by
        intro h hh; rcases Finset.mem_filter.mp hh with ⟨h1, h2 | h2⟩ <;>
          [exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2⟩);
           exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2⟩)]
      have hB2' := hSubOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by rintro ⟨k', _, hEq⟩; have := congrArg Fin.val hEq; simp [midSlot] at this)
      have hB2 : ((V_tail.filter fun h => h ⟨2, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
          C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card fun h hh => finset_mem_filter_mk (finset_mem_filter_val hh))) hB2'
      have hB1 : ((V_tail.filter fun h => h ⟨1, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
          2 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
        cases hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ with
        | false =>
          have h1' := hSubOp ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by rintro ⟨k', hk', _⟩; simp [P_U, hPlLast] at hk')
          have h1 : ((V_tail.filter fun h => h ⟨1, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept).card : ℝ) ≤
              C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac :=
            le_trans (Nat.cast_le.mpr (Finset.card_le_card fun h hh => finset_mem_filter_mk (finset_mem_filter_val hh))) h1'
          have hNN : 0 ≤ C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
            have hT0 : 0 ≤ tailFac := hTailFacNN
            have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity
          linarith
        | true =>
          let S_pl := st.placed ∩ latticeLinePts d.1 l.toLatticeIntercept
          have hSPlLe2 : S_pl.card ≤ 2 := by
            by_contra hGt; push Not at hGt
            obtain ⟨T, hTSub, hT3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hGt)
            rw [Finset.card_eq_three] at hT3
            rcases hT3 with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
            have hm1 := Finset.mem_inter.mp (hTSub (by simp : p₁ ∈ ({p₁, p₂, p₃} : Finset _)))
            have hm2 := Finset.mem_inter.mp (hTSub (by simp : p₂ ∈ ({p₁, p₂, p₃} : Finset _)))
            have hm3 := Finset.mem_inter.mp (hTSub (by simp : p₃ ∈ ({p₁, p₂, p₃} : Finset _)))
            exact hInv.1 p₁ hm1.1 p₂ hm2.1 p₃ hm3.1 h12 h23 h13
              (collinear_of_mem_latticeLinePts (paperBand1DirIdx_ne_zero d) hm1.2 hm2.2 hm3.2)
          let F1 := V_tail.filter fun h => h ⟨1, by omega⟩ ∈ latticeLinePts d.1 l.toLatticeIntercept
          have hMaps : ∀ h ∈ F1, h ⟨1, by omega⟩ ∈ S_pl := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hhV, hhL⟩
            rcases Finset.mem_filter.mp hhV with ⟨_, hhPl, _⟩
            exact Finset.mem_inter.mpr ⟨hhPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hPlLast]), hhL⟩
          have hFib : ∀ u ∈ S_pl, ((F1.filter fun h => h ⟨1, by omega⟩ = u).card : ℝ) ≤
              64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := fun u _ => by
            by_cases hE : (F1.filter fun h => h ⟨1, by omega⟩ = u) = ∅
            · rw [hE, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
            · obtain ⟨h₀, hh₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
              have hh₀V := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₀).1).1
              have hh₀U : h₀ ⟨1, by omega⟩ = u := (Finset.mem_filter.mp hh₀).2
              have hG0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₀V).1).2
              have hY0 : h₀ ⟨0, by omega⟩ = y := hG0.2.1
              have hyu : y ≠ u := fun h => by have h' : (0 : ℕ) = 1 := congrArg Fin.val (hG0.1 (hY0.trans (h.trans hh₀U.symm))); omega
              have hNe2 : y ≠ h₀ ⟨2, by omega⟩ := fun h => by have h' : (0 : ℕ) = 2 := congrArg Fin.val (hG0.1 (hY0.trans h)); omega
              have hT0 := hG0.2.2.2.2.1 ⟨0, by omega⟩
              have hRB2U : RB2 < rInfVec (primVec ((u.1.1 : ℤ) - (y.1.1 : ℤ), (u.2.1 : ℤ) - (y.2.1 : ℤ))) := by
                have hC0 : Collinear (toZ (h₀ ⟨0, by omega⟩)) (toZ (h₀ ⟨1, by omega⟩)) (toZ (h₀ ⟨2, by omega⟩)) := hT0.1
                rw [hY0, hh₀U] at hC0
                have hHt : bdyLineHeight (y, u) = bdyLineHeight (y, h₀ ⟨2, by omega⟩) := by
                  unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hyu hNe2 hC0
                have hB : RB2 < bdyLineHeight (h₀ ⟨0, by omega⟩, h₀ ⟨2, by omega⟩) := hT0.2; rw [hY0, ← hHt] at hB; exact hB
              have hInj2 : Set.InjOn (fun h : Fin 3 → Fin n × Fin n => h ⟨2, by omega⟩) (F1.filter fun h => h ⟨1, by omega⟩ = u : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
                have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).1).2.2.1
                have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).1).2.2.1
                have hU1 := (Finset.mem_filter.mp hf₁).2; have hU2 := (Finset.mem_filter.mp hf₂).2
                funext i; rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
                · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact hR1.trans hR2.symm
                · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact hU1.trans hU2.symm
                · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]; exact hEq
              have hImg : (F1.filter fun h => h ⟨1, by omega⟩ = u).image (fun h => h ⟨2, by omega⟩) ⊆
                  st.openSet ∩ primLinePts y u ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨h, hh, rfl⟩
                rcases Finset.mem_filter.mp hh with ⟨hh1, hhU⟩
                rcases Finset.mem_filter.mp (Finset.mem_filter.mp hh1).1 with ⟨hhG, _, hhOp⟩
                have hG := (Finset.mem_filter.mp hhG).2
                have hY : h ⟨0, by omega⟩ = y := hG.2.1
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hhOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hC0 : Collinear (toZ (h ⟨0, by omega⟩)) (toZ (h ⟨1, by omega⟩)) (toZ (h ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1; rwa [hY, hhU] at hC0⟩⟩,
                  by simpa [U, stkResTail1] using hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩
              have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
                hMomMicro hMomBdy hyu hRB2U (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) hLive2.1 hLive2.2).1
              have hNotR2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isRight = false := by
                cases hR : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [hR] at hMac2 ⊢
              rw [if_neg (by simp [hNotR2])] at hOB
              rw [← Finset.card_image_of_injOn hInj2]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg)) hOB
          have hDec : (F1.card : ℝ) = ∑ u ∈ S_pl, ((F1.filter fun h => h ⟨1, by omega⟩ = u).card : ℝ) := by
            have hNat : F1.card = ∑ u ∈ S_pl, (F1.filter fun h => h ⟨1, by omega⟩ = u).card := by
              rw [Finset.card_eq_sum_card_fiberwise (f := fun h : Fin 3 → Fin n × Fin n => h ⟨1, by omega⟩) (s := F1) (t := S_pl) hMaps]
              refine Finset.sum_congr rfl fun u _ => congrArg Finset.card (by ext h; simp only [Finset.mem_filter])
            exact_mod_cast hNat
          have hSumF : (F1.card : ℝ) ≤ 128 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            rw [hDec]
            calc _ ≤ ∑ _u ∈ S_pl, (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) :=
                  Finset.sum_le_sum hFib
              _ = (S_pl.card : ℝ) * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 2 * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSPlLe2) (mul_nonneg (by positivity) (Real.exp_pos _).le)
              _ = _ := by ring
          dsimp only [tailFac]; rw [if_pos hPlLast, if_neg (by simp [hPlLast])]
          have hCw64 : (128 : ℝ) ≤ 2 * C_w := by have : (64 : ℝ) ≤ C_w := le_max_left _ _; linarith
          have hEq : 2 * C_w * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * 1 *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
              (2 * C_w * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) * Real.log (n : ℝ) := by
            field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
          rw [hEq]
          have hM1 : 128 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) ≤
              2 * C_w * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            have hQ0 : 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := mul_nonneg (by positivity) (Real.exp_pos _).le
            nlinarith
          nlinarith [show 0 ≤ 2 * C_w * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) from
            mul_nonneg (by have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity) (Real.exp_pos _).le]
      have hU := Nat.cast_le (α := ℝ).mpr (le_trans (Finset.card_le_card hSub12) (Finset.card_union_le _ _)); rw [Nat.cast_add] at hU
      linarith
    -- Combine Parts A, B, C via union bound!
    have hFacNN : 0 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
      have hT0 : 0 ≤ tailFac := hTailFacNN
      positivity
    have hUnion : ((V_tail \ F_f.image splitTail).card : ℝ) ≤
        (∑ a ∈ I_lt, ((V_tail.filter fun h => h ⟨1, by omega⟩ = f_pre a ∨ h ⟨2, by omega⟩ = f_pre a).card : ℝ)) +
        (∑ a ∈ I_lt, ∑ d : PaperBand1DirIdx p.R0,
          ((V_tail.filter fun h =>
            h ⟨1, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept ∨
            h ⟨2, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept).card : ℝ)) +
        (∑ t : Fin (r_pre.len.1 + 1), ((V_tail.filter fun h =>
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ y) ∧
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ (h ⟨2, by omega⟩))).card : ℝ)) := by
      have hNat : (V_tail \ F_f.image splitTail).card ≤
          (∑ a ∈ I_lt, (V_tail.filter fun h => h ⟨1, by omega⟩ = f_pre a ∨ h ⟨2, by omega⟩ = f_pre a).card) +
          (∑ a ∈ I_lt, ∑ d : PaperBand1DirIdx p.R0,
            (V_tail.filter fun h =>
              h ⟨1, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept ∨
              h ⟨2, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept).card) +
          (∑ t : Fin (r_pre.len.1 + 1), (V_tail.filter fun h =>
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ y) ∧
            Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ (h ⟨2, by omega⟩))).card) := by
        refine le_trans (Finset.card_le_card hBadCover) (le_trans (Finset.card_union_le _ _) ?_)
        refine Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le ?_)) Finset.card_biUnion_le
        exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast hNat
    have hSA : (∑ a ∈ I_lt, ((V_tail.filter fun h => h ⟨1, by omega⟩ = f_pre a ∨ h ⟨2, by omega⟩ = f_pre a).card : ℝ)) ≤
        (2 * p.Mstk : ℝ) * 128 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
      calc _ ≤ ∑ _a ∈ I_lt, (128 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            Finset.sum_le_sum fun a ha => by linarith [hPartA a ha]
        _ = (I_lt.card : ℝ) * (128 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * p.Mstk : ℝ) * (128 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            mul_le_mul_of_nonneg_right hIltCard (by positivity)
        _ = _ := by ring
    have hSB : (∑ a ∈ I_lt, ∑ d : PaperBand1DirIdx p.R0,
          ((V_tail.filter fun h =>
            h ⟨1, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept ∨
            h ⟨2, by omega⟩ ∈ latticeLinePts d.1 (band1LineOfPtDir d (f_pre a)).toLatticeIntercept).card : ℝ)) ≤
        (2 * p.Mstk : ℝ) * (3 * (D : ℝ) * C_w) * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
      have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
      calc _ ≤ ∑ _a ∈ I_lt, ∑ _d : PaperBand1DirIdx p.R0, (3 * C_w * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun d _ => by linarith [hPartB a ha d]
        _ = (I_lt.card : ℝ) * ((D : ℝ) * (3 * C_w * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac))) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
        _ ≤ (2 * p.Mstk : ℝ) * ((D : ℝ) * (3 * C_w * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac))) :=
            mul_le_mul_of_nonneg_right hIltCard (by positivity)
        _ = _ := by ring
    have hSC : (∑ t : Fin (r_pre.len.1 + 1), ((V_tail.filter fun h =>
          Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ y) ∧
          Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ (h ⟨2, by omega⟩))).card : ℝ)) ≤
        (p.Mstk : ℝ) * 4096 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by
      -- Part C (Band-3 line coincidence with triple `t` of `f⁻`): `≤ 4096 / RB2 * (n² ln n) * tailFac`!
      have hPartC : ∀ t : Fin (r_pre.len.1 + 1),
          ((V_tail.filter fun h =>
              Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ y) ∧
              Collinear (toZ (f_pre (spineSlot t.castSucc))) (toZ (f_pre (spineSlot t.succ))) (toZ (h ⟨2, by omega⟩))).card : ℝ) ≤
            4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
        intro t
        set a := f_pre (spineSlot t.castSucc)
        set b := f_pre (spineSlot t.succ)
        have hab : a ≠ b := fun h => by have := congrArg Fin.val (hf_preInj h); simp [spineSlot] at this
        have hHtAB : RB2 < rInfVec (primVec ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1 : ℤ) - (a.2.1 : ℤ))) := (hf_preTrip t).2
        let FC := V_tail.filter fun h => Collinear (toZ a) (toZ b) (toZ y) ∧ Collinear (toZ a) (toZ b) (toZ (h ⟨2, by omega⟩))
        have hInj12 : Set.InjOn (fun h : Fin 3 → Fin n × Fin n => (h ⟨1, by omega⟩, h ⟨2, by omega⟩)) (FC : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
          have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.1
          have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.1
          funext i; rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact hR1.trans hR2.symm
          · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact congrArg Prod.fst hEq
          · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]; exact congrArg Prod.snd hEq
        have hCol1 : ∀ h ∈ FC, Collinear (toZ a) (toZ b) (toZ (h ⟨1, by omega⟩)) := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhV, hCy, hC2⟩
          have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hhV).1).2
          have hY : h ⟨0, by omega⟩ = y := hG.2.1
          have hy2 : y ≠ h ⟨2, by omega⟩ := fun hEq => by have := congrArg Fin.val (hG.1 (hY.trans hEq)); dsimp at this; omega
          have hTri : Collinear (toZ (h ⟨0, by omega⟩)) (toZ (h ⟨1, by omega⟩)) (toZ (h ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1
          rw [hY] at hTri
          rw [collinear_iff_det2_eq_zero] at hCy hC2 hTri ⊢; unfold det2 at hCy hC2 hTri ⊢
          have hNe : (toZ (h ⟨2, by omega⟩)).1 - (toZ y).1 ≠ 0 ∨ (toZ (h ⟨2, by omega⟩)).2 - (toZ y).2 ≠ 0 := by
            by_contra hAll; push Not at hAll; apply hy2; apply toZ_injective; exact Prod.ext (by omega) (by omega)
          rcases hNe with hdx | hdy
          · apply mul_left_cancel₀ hdx
            linear_combination ((toZ (h ⟨2, by omega⟩)).1 - (toZ (h ⟨1, by omega⟩)).1) * hCy +
              ((toZ (h ⟨1, by omega⟩)).1 - (toZ y).1) * hC2 - ((toZ b).1 - (toZ a).1) * hTri
          · apply mul_left_cancel₀ hdy
            linear_combination ((toZ (h ⟨2, by omega⟩)).2 - (toZ (h ⟨1, by omega⟩)).2) * hCy +
              ((toZ (h ⟨1, by omega⟩)).2 - (toZ y).2) * hC2 - ((toZ b).2 - (toZ a).2) * hTri
        have hOB2 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
          hMomMicro hMomBdy hab hHtAB (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) hLive2.1 hLive2.2).1
        have hNotR2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isRight = false := by
          cases hR : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [hR] at hMac2 ⊢
        rw [if_neg (by simp [hNotR2])] at hOB2
        by_cases hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ = true
        · have hImg : FC.image (fun h => (h ⟨1, by omega⟩, h ⟨2, by omega⟩)) ⊆
              (st.placed ∩ primLinePts a b) ×ˢ
                (st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            intro pr hpr; rcases Finset.mem_image.mp hpr with ⟨h, hh, rfl⟩
            have hC1 := hCol1 h hh
            rcases Finset.mem_filter.mp hh with ⟨hhV, _, hC2⟩
            rcases Finset.mem_filter.mp hhV with ⟨hhG, hhPl, hhOp⟩
            have hG := (Finset.mem_filter.mp hhG).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨hhPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hPlLast]),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩,
               Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hhOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, by simpa [U, stkResTail1] using hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩⟩
          have hCardP : (FC.card : ℝ) ≤ 128 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            rw [← Finset.card_image_of_injOn hInj12]
            have h1 : ((FC.image (fun h => (h ⟨1, by omega⟩, h ⟨2, by omega⟩))).card : ℝ) ≤
                ((st.placed ∩ primLinePts a b).card : ℝ) *
                ((st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hImg) (by rw [Finset.card_product])
            have h2 : ((st.placed ∩ primLinePts a b).card : ℝ) ≤ 2 := by exact_mod_cast card_placed_inter_primLinePts_le_two hInv hab
            have hM := mul_le_mul h2 hOB2 (Nat.cast_nonneg _) (by norm_num)
            have hEq : 2 * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) = 128 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by ring
            exact le_trans h1 (hM.trans_eq hEq)
          dsimp only [tailFac]; rw [if_pos hPlLast, if_neg (by simp [hPlLast])]
          have hEq : 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 / (n : ℝ)) * 1 *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
              (4096 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) * Real.log (n : ℝ) := by
            field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
          rw [hEq]; nlinarith [show 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) from mul_nonneg (by positivity) (Real.exp_pos _).le]
        · have hPlLast : r.template.midPlaced ⟨r.len.1, by omega⟩ = false := Bool.eq_false_iff.mpr hPlLast
          have hOp1 : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
            by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show 2 * r.len.1 + 1 ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show (2 * r.len.1 + 1) % 2 = 1 by omega), show (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hPlLast
          have hLive1 := hLiveOp ⟨2 * r.len.1 + 1, by omega⟩ hOp1
          have hOB1 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hab hHtAB (r.template.region ⟨2 * r.len.1 + 1, by omega⟩) hLive1.1 hLive1.2).1
          have hNotR1 : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1.isRight = false := by
            cases hR : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1 <;> simp [hR] at hMac1 ⊢
          rw [if_neg (by simp [hNotR1])] at hOB1
          have hImg : FC.image (fun h => (h ⟨1, by omega⟩, h ⟨2, by omega⟩)) ⊆
              (st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) ×ˢ
              (st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            intro pr hpr; rcases Finset.mem_image.mp hpr with ⟨h, hh, rfl⟩
            have hC1 := hCol1 h hh
            rcases Finset.mem_filter.mp hh with ⟨hhV, _, hC2⟩
            rcases Finset.mem_filter.mp hhV with ⟨hhG, _, hhOp⟩
            have hG := (Finset.mem_filter.mp hhG).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hhOp ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, U, stkResTail1, hPlLast])).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩, by simpa [U, stkResTail1] using hG.2.2.1 ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega)⟩,
               Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hhOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, by simpa [U, stkResTail1] using hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩⟩
          have hCardP : (FC.card : ℝ) ≤
              (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩))) *
              (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) := by
            rw [← Finset.card_image_of_injOn hInj12]
            have h1 : ((FC.image (fun h => (h ⟨1, by omega⟩, h ⟨2, by omega⟩))).card : ℝ) ≤
                ((st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)).card : ℝ) *
                ((st.openSet ∩ primLinePts a b ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hImg) (by rw [Finset.card_product])
            exact le_trans h1 (mul_le_mul hOB1 hOB2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
          dsimp only [tailFac]; rw [if_neg (by simp [hPlLast]), if_pos hPlLast]
          have hRB2Sq : (1 : ℝ) / (RB2 : ℝ) ^ 2 ≤ (1 : ℝ) / (RB2 : ℝ) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hRB2Pos) hRB2Pos]; nlinarith
          have hEq1 : (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩))) *
              (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) =
              4096 * (1 / (RB2 : ℝ) ^ 2) * (n : ℝ) ^ 2 *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by ring
          rw [hEq1] at hCardP
          have hQNN : 0 ≤ (n : ℝ) ^ 2 * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
          have h1 : 4096 * (1 / (RB2 : ℝ) ^ 2) * (n : ℝ) ^ 2 *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) ≤
              4096 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) := by
            have := mul_le_mul_of_nonneg_right hRB2Sq hQNN; linarith
          have h2 : 4096 * (1 / (RB2 : ℝ)) * (n : ℝ) ^ 2 *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) ≤
              4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                (1 * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) *
                 concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) := by
            nlinarith [mul_nonneg (show 0 ≤ 4096 * (1 / (RB2 : ℝ)) by positivity) hQNN]
          linarith
      calc _ ≤ ∑ _t : Fin (r_pre.len.1 + 1), (4096 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            Finset.sum_le_sum fun t _ => by linarith [hPartC t]
        _ = ((Finset.univ : Finset (Fin (r_pre.len.1 + 1))).card : ℝ) * (4096 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p.Mstk : ℝ) * (4096 * ((1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            mul_le_mul_of_nonneg_right hTCard (by positivity)
        _ = _ := by ring
    linarith
  -- Sum `hPerFiber` over `f⁻ ∈ V_pre` and apply `hPreBd` + `stkResPrefix_scale_bounds`!
  have hFiberDecomp : (V_full.card : ℝ) = ∑ f_pre ∈ V_pre, ((V_full.filter (fun f => splitPre f = f_pre)).card : ℝ) := by
    have hNat : V_full.card = ∑ f_pre ∈ V_pre, (V_full.filter (fun f => splitPre f = f_pre)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := splitPre) (s := V_full) (t := V_pre) (fun f hf => (hSplitMem f hf).1)]
    exact_mod_cast hNat
  have hDiffSum : (∑ f_pre ∈ V_pre, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
        (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st) -
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st =
      ∑ f_pre ∈ V_pre, (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk
        (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st).card : ℝ) -
        ((V_full.filter (fun f => splitPre f = f_pre)).card : ℝ)) := by
    simp_rw [stkResRawCount_eq_card_validSet]
    change (∑ f_pre ∈ V_pre, _) - (V_full.card : ℝ) = _
    rw [hFiberDecomp, Finset.sum_sub_distrib]
  rw [hDiffSum]
  refine ⟨Finset.sum_nonneg fun f_pre hf_pre => sub_nonneg.mpr (hPerFiber f_pre hf_pre).1, ?_⟩
  have hScale := (stkResPrefix_scale_bounds hn3 hR0RB2 hRB2 hm j hjN r hLen).2.2
  have hPreCard : (V_pre.card : ℝ) ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
    rwa [← stkResRawCount_eq_card_validSet]
  have hCoeffNN : 0 ≤ ((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) * (1 / (RB2 : ℝ)) := by
    have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity
  have hTailNN : 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := by
    have hT0 : 0 ≤ tailFac := hTailFacNN
    positivity
  calc _ ≤ ∑ _f_pre ∈ V_pre, (((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) *
            (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) :=
          Finset.sum_le_sum fun f_pre hf_pre => (hPerFiber f_pre hf_pre).2
    _ = (V_pre.card : ℝ) * (((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) *
          (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) *
          (((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) *
            (1 / (RB2 : ℝ)) * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
          mul_le_mul_of_nonneg_right hPreCard (mul_nonneg hCoeffNN hTailNN)
    _ = (((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * (1 / (RB2 : ℝ))) *
          (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := by ring
    _ ≤ (((2 * p.Mstk : ℝ) * (128 + 3 * (D : ℝ) * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * (1 / (RB2 : ℝ))) *
          (((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
          mul_le_mul_of_nonneg_left hScale (mul_nonneg (mul_nonneg (by have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity) hCstkAll) (by positivity))
    _ = C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by dsimp [C_join]; ring

/-! #### 5b. Sharp `m_micro / RB2` Point-Pinning, Band-1 Pinning, Geometric-Blocking & Self-Blocking for `IsGoodStkIdx` -/

set_option maxHeartbeats 2400000 in
/-- Core filter-free version of `card_macro_walk_edgePred_le` (avoids `DecidablePred` `whnf` unification). -/
private lemma card_macro_walk_edgePred_core {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hn : 0 < n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_edge save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCedge : 0 ≤ C_edge) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt hn M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt hn M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell hn M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (L : ℕ) (a₀ : Fin n × Fin n) (ha₀ : a₀ ∉ st.placed)
    (P_old : Finset (Fin L)) (reg : Fin (2 * L + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (jStar : Fin L)
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (edgePred : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) → Prop)
    (hEdgeBd : ∀ a : Fin n × Fin n, a ∉ st.placed →
      ∀ S : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
        (∀ pr ∈ S,
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          IsSlotActiveAt st P_old (midSlot jStar) pr.1 ∧
          pr.1 ∈ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg (midSlot jStar)) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (reg (spineSlot jStar.succ)) ∧
          edgePred a pr) →
        (S.card : ℝ) ≤
          C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
            slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) :
    let p := certScheduleBaseActual
    let C_w : ℝ := max 64 C_stk1
    (((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L a₀ reg).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_old i (f i)) ∧
        edgePred (f (spineSlot jStar.castSucc)) (f (midSlot jStar), f (spineSlot jStar.succ))).card : ℝ) ≤
      (C_edge * C_w ^ (L - 1)) * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg i := by
  intro p C_w
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := jStar.2; omega))
  set jS := jStar.1
  have hjS : jS < L := jStar.2
  set L_suf := L - jS - 1
  have hLSum : jS + 1 + L_suf = L := by omega
  let P_pre : Finset (Fin jS) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin L) ∈ P_old
  let reg_pre : Fin (2 * jS + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨i.1, by have := i.2; omega⟩
  let P_suf : Finset (Fin L_suf) := Finset.univ.filter fun j => (⟨jS + 1 + j.1, by omega⟩ : Fin L) ∈ P_old
  let reg_suf : Fin (2 * L_suf + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => reg ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩
  let F := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L a₀ reg).filter fun f =>
    (∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_old i (f i)) ∧
    edgePred (f (spineSlot jStar.castSucc)) (f (midSlot jStar), f (spineSlot jStar.succ))
  let F_pre := (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ jS a₀ reg_pre).filter fun g =>
    ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), IsSlotActiveAt st P_pre i (g i)
  let projPre : (Fin (2 * L + 1) → Fin n × Fin n) → (Fin (2 * jS + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; omega⟩
  let projMid : (Fin (2 * L + 1) → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
    fun f => (f (midSlot jStar), f (spineSlot jStar.succ))
  let projSuf : (Fin (2 * L + 1) → Fin n × Fin n) → (Fin (2 * L_suf + 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩
  have hPreMem : ∀ f ∈ F, projPre f ∈ F_pre := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hAct, _⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hTrip, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
      hRoot, fun i hi0 => hReg ⟨i.1, by have := i.2; omega⟩ hi0,
      fun t => hTrip ⟨t.1, by have := t.2; omega⟩,
      fun j₁ j₂ hne => hDist ⟨j₁.1, by have := j₁.2; omega⟩ ⟨j₂.1, by have := j₂.2; omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩, fun i hi => ?_⟩
    have hi0 := (Finset.mem_filter.mp hi).2.1
    have hA := hAct ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun _ h => (Finset.notMem_empty _ h).elim⟩)
    unfold IsSlotActiveAt at hA ⊢
    by_cases hIn : ∃ j ∈ P_pre, i = midSlot j
    · rw [if_pos hIn]
      rcases hIn with ⟨j, hj, rfl⟩
      have hInL : ∃ j' ∈ P_old, (⟨(midSlot j).1, by have := (midSlot j).2; omega⟩ : Fin (2 * L + 1)) = midSlot j' :=
        ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by simp [midSlot])⟩
      rw [if_pos hInL] at hA; exact hA
    · rw [if_neg hIn]
      have hNotL : ¬ ∃ j' ∈ P_old, (⟨i.1, by have := i.2; omega⟩ : Fin (2 * L + 1)) = midSlot j' := by
        rintro ⟨j', hj', hEq⟩
        have hVal : i.1 = 2 * j'.1 + 1 := by have := congrArg Fin.val hEq; simpa [midSlot] using this
        have hj'Lt : j'.1 < jS := by have := i.2; omega
        exact hIn ⟨⟨j'.1, hj'Lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, Fin.ext (by simp [midSlot, hVal])⟩
      rw [if_neg hNotL] at hA; exact hA
  -- Bound `F_pre`:
  have hLivePre : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), ¬ (∃ j ∈ P_pre, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_pre i)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_pre i)) := fun i hi hNP => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    refine hLive ⟨i.1, by have := i.2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
    rintro ⟨j', hj', hEq⟩
    have hVal : i.1 = 2 * j'.1 + 1 := by have := congrArg Fin.val hEq; simpa [midSlot] using this
    exact hNP ⟨⟨j'.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, Fin.ext (by simp [midSlot, hVal])⟩
  have hPreBd := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
    jS a₀ ha₀ P_pre ∅ reg_pre hLivePre (fun _ => a₀)
  simp only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hPreBd
  -- Bound each `(g ∈ F_pre, pr)` fiber via `hEdgeBd` and `card_walk_pin_simple_le` on suffix `L_suf`!
  have hLiveSuf : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), ¬ (∃ j ∈ P_suf, i = midSlot j) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_suf i)) ∧
      k ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_suf i)) := fun i hi hNP => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    refine hLive ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 2 * (jS + 1) + i.1 ≠ 0 by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩) ?_
    rintro ⟨j', hj', hEq⟩
    have hVal : 2 * (jS + 1) + i.1 = 2 * j'.1 + 1 := by have := congrArg Fin.val hEq; simpa [midSlot] using this
    have hj'Ge : jS + 1 ≤ j'.1 := by omega
    refine hNP ⟨⟨j'.1 - (jS + 1), by have := j'.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [midSlot]; omega)⟩
    convert hj' using 1; exact Fin.ext (by dsimp; omega)
  have hFiberG : ∀ g ∈ F_pre, ((F.filter fun f => projPre f = g).card : ℝ) ≤
      (C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
        slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) *
      (C_w ^ L_suf * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i) := fun g hg => by
    set a := g (spineSlot (Fin.last jS))
    have haNotPl : a ∉ st.placed := by
      rcases Finset.mem_filter.mp hg with ⟨hgG, hgAct⟩
      by_cases hjS0 : jS = 0
      · have hRoot := (Finset.mem_filter.mp hgG).2.2.1
        have hEq : spineSlot (Fin.last jS) = spineSlot (0 : Fin (jS + 1)) := Fin.ext (by simp [spineSlot, Fin.last, hjS0])
        rw [show a = a₀ from by dsimp [a]; rw [hEq]; exact hRoot]; exact ha₀
      · have hOpA := hgAct (spineSlot (Fin.last jS)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot, Fin.last]; omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hOpA
        rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)] at hOpA
        exact Finset.disjoint_left.mp hDisj hOpA
    let E_g := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
      pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
      RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_old (midSlot jStar) pr.1 ∧
      pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (midSlot jStar)) ∧
      pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg (spineSlot jStar.succ)) ∧ edgePred a pr
    have hMapsE : ∀ f ∈ F.filter (fun f => projPre f = g), projMid f ∈ E_g := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, hPreEq⟩
      rcases Finset.mem_filter.mp hfF with ⟨hfG, hAct, hEP⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hTrip, _⟩
      have haEq : f (spineSlot jStar.castSucc) = a := by
        have h := congrFun hPreEq (spineSlot (Fin.last jS))
        dsimp [projPre, a] at h ⊢; convert h using 2; exact Fin.ext (by simp [spineSlot, Fin.last, jS])
      have hT := hTrip jStar; rw [haEq] at hT hEP
      have hActEnd := hAct (spineSlot jStar.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
      unfold IsSlotActiveAt at hActEnd
      rw [if_neg (by rintro ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)] at hActEnd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => by have := congrArg Fin.val (hInj (h.trans haEq.symm)); simp [midSlot, spineSlot] at this,
        fun h => by have := congrArg Fin.val (hInj (h.trans haEq.symm)); simp [spineSlot] at this,
        fun h => by have := congrArg Fin.val (hInj h); simp [midSlot, spineSlot] at this; omega,
        hT.1, hT.2,
        hAct (midSlot jStar) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩),
        hReg (midSlot jStar) (by simp [midSlot]),
        Finset.mem_inter.mpr ⟨hActEnd, hReg (spineSlot jStar.succ) (by simp [spineSlot])⟩, hEP⟩
    have hSufFiber : ∀ pr ∈ E_g, (((F.filter fun f => projPre f = g).filter fun f => projMid f = pr).card : ℝ) ≤
        C_w ^ L_suf * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i := fun pr hpr => by
      have hbNotPl : pr.2 ∉ st.placed := Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp (Finset.mem_filter.mp hpr).2.2.2.2.2.2.2.2.1).1
      have hSufBd := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
        L_suf pr.2 hbNotPl P_suf ∅ reg_suf hLiveSuf (fun _ => pr.2)
      simp only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hSufBd
      have hInjS : Set.InjOn projSuf (((F.filter fun f => projPre f = g).filter fun f => projMid f = pr) : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
        have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
        have hP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
        have hM1 := (Finset.mem_filter.mp hf₁).2; have hM2 := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases h1 : i.1 < 2 * jS + 1
        · have := congrFun (hP1.trans hP2.symm) ⟨i.1, h1⟩; exact this
        · by_cases h2 : i.1 = 2 * jS + 1
          · rw [show i = midSlot jStar from Fin.ext (by simp [midSlot, jS, h2])]
            exact (congrArg Prod.fst hM1).trans (congrArg Prod.fst hM2).symm
          · have := congrFun hEq ⟨i.1 - 2 * (jS + 1), by have := i.2; omega⟩
            dsimp [projSuf] at this; convert this using 2 <;> exact Fin.ext (by dsimp; omega)
      have hImgS : ((F.filter fun f => projPre f = g).filter fun f => projMid f = pr).image projSuf ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L_suf pr.2 reg_suf).filter fun s =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), IsSlotActiveAt st P_suf i (s i) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hf1, hMidEq⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1 with ⟨hfG, hAct, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hTrip, hDist⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
          by dsimp [projSuf, spineSlot]; rw [← congrArg Prod.snd hMidEq]; congr 1,
          fun i hi0 => hReg ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩ (show 2 * (jS + 1) + i.1 ≠ 0 by omega),
          fun t => by
            have hT := hTrip ⟨jS + 1 + t.1, by have := t.2; omega⟩
            have e1 : (⟨2 * (jS + 1) + (spineSlot t.castSucc).1, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + t.1, by have := t.2; omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have e2 : (⟨2 * (jS + 1) + (midSlot t).1, by have := (midSlot t).2; omega⟩ : Fin (2 * L + 1)) =
                midSlot (⟨jS + 1 + t.1, by have := t.2; omega⟩ : Fin L) := Fin.ext (by simp [midSlot]; omega)
            have e3 : (⟨2 * (jS + 1) + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + t.1, by have := t.2; omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            dsimp only [projSuf]; rw [e1, e2, e3]; exact hT,
          fun j₁ j₂ hne => by
            have hD := hDist ⟨jS + 1 + j₁.1, by have := j₁.2; omega⟩ ⟨jS + 1 + j₂.1, by have := j₂.2; omega⟩
              (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            have e1 : (⟨2 * (jS + 1) + (spineSlot j₁.castSucc).1, by have := (spineSlot j₁.castSucc).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + j₁.1, by have := j₁.2; omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have e2 : (⟨2 * (jS + 1) + (spineSlot j₁.succ).1, by have := (spineSlot j₁.succ).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + j₁.1, by have := j₁.2; omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            have e3 : (⟨2 * (jS + 1) + (spineSlot j₂.castSucc).1, by have := (spineSlot j₂.castSucc).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + j₂.1, by have := j₂.2; omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have e4 : (⟨2 * (jS + 1) + (spineSlot j₂.succ).1, by have := (spineSlot j₂.succ).2; omega⟩ : Fin (2 * L + 1)) =
                spineSlot (⟨jS + 1 + j₂.1, by have := j₂.2; omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            dsimp only [projSuf]; rw [e1, e2, e3, e4]; exact hD⟩, fun i hi => ?_⟩
        have hi0 := (Finset.mem_filter.mp hi).2.1
        have hA := hAct ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 2 * (jS + 1) + i.1 ≠ 0 by omega, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        unfold IsSlotActiveAt at hA ⊢
        by_cases hIn : ∃ j ∈ P_suf, i = midSlot j
        · rw [if_pos hIn]; rcases hIn with ⟨j, hj, rfl⟩
          have hInL : ∃ j' ∈ P_old, (⟨2 * (jS + 1) + (midSlot j).1, by have := (midSlot j).2; omega⟩ : Fin (2 * L + 1)) = midSlot j' :=
            ⟨⟨jS + 1 + j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by simp [midSlot]; omega)⟩
          rw [if_pos hInL] at hA; exact hA
        · rw [if_neg hIn]
          have hNotL : ¬ ∃ j' ∈ P_old, (⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩ : Fin (2 * L + 1)) = midSlot j' := by
            rintro ⟨j', hj', hEq⟩
            have hVal : 2 * (jS + 1) + i.1 = 2 * j'.1 + 1 := by have := congrArg Fin.val hEq; simpa [midSlot] using this
            refine hIn ⟨⟨j'.1 - (jS + 1), by have := j'.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [midSlot]; omega)⟩
            convert hj' using 1; exact Fin.ext (by dsimp; omega)
          rw [if_neg hNotL] at hA; exact hA
      rw [← Finset.card_image_of_injOn hInjS]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) hSufBd
    have hDecE : ((F.filter fun f => projPre f = g).card : ℝ) =
        ∑ pr ∈ E_g, (((F.filter fun f => projPre f = g).filter fun f => projMid f = pr).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := projMid) (s := F.filter fun f => projPre f = g) (t := E_g) hMapsE)
    rw [hDecE]
    calc _ ≤ ∑ _pr ∈ E_g, (C_w ^ L_suf * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i) :=
            Finset.sum_le_sum hSufFiber
      _ = (E_g.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (hEdgeBd a haNotPl E_g (fun pr hpr => (Finset.mem_filter.mp hpr).2))
          (mul_nonneg (mul_nonneg (pow_nonneg hCw0 _) (by positivity))
            (Finset.prod_nonneg fun i _ => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i).le))
  -- Combine `F_pre` and `hFiberG` + exact `slotWtAt` product split!
  have hDecG : (F.card : ℝ) = ∑ g ∈ F_pre, ((F.filter fun f => projPre f = g).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := projPre) (s := F) (t := F_pre) hPreMem)
  have hProdSplit :
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P_pre reg_pre i) *
      (slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
       slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i) =
      ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg i := by
    let ePre : Fin (2 * jS + 1) ↪ Fin (2 * L + 1) :=
      ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eSuf : Fin (2 * L_suf + 1) ↪ Fin (2 * L + 1) :=
      ⟨fun i => ⟨2 * (jS + 1) + i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hWPre : ∀ i : Fin (2 * jS + 1),
        slotWtAt hn M_dir RB2 k m_micro D₀ jS P_pre reg_pre i = slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (ePre i) := fun i => by
      unfold slotWtAt; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl); constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by change (midSlot j).1 = (midSlot _).1; simp [midSlot])⟩
      · rintro ⟨j', hj', hEq⟩
        have hV : i.1 = 2 * j'.1 + 1 := by have h := congrArg Fin.val hEq; change i.1 = (midSlot j').1 at h; simpa [midSlot] using h
        exact ⟨⟨j'.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, Fin.ext (by simp [midSlot, hV])⟩
    have hWSuf : ∀ i : Fin (2 * L_suf + 1),
        slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i = slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (eSuf i) := fun i => by
      unfold slotWtAt; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl); constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨jS + 1 + j.1, by have := j.2; omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by change 2 * (jS + 1) + (midSlot j).1 = (midSlot _).1; simp [midSlot]; omega)⟩
      · rintro ⟨j', hj', hEq⟩
        have hV : 2 * (jS + 1) + i.1 = 2 * j'.1 + 1 := by have h := congrArg Fin.val hEq; change 2 * (jS + 1) + i.1 = (midSlot j').1 at h; simpa [midSlot] using h
        refine ⟨⟨j'.1 - (jS + 1), by have := j'.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [midSlot]; omega)⟩
        convert hj' using 1; exact Fin.ext (by dsimp; omega)
    have hPart : walkFreeSlots (∅ : Finset (Fin L)) =
        (walkFreeSlots (∅ : Finset (Fin jS))).map ePre ∪
        ({midSlot jStar, spineSlot jStar.succ} ∪ (walkFreeSlots (∅ : Finset (Fin L_suf))).map eSuf) := by
      ext i; simp only [walkFreeSlots, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi0
        by_cases h1 : i.1 < 2 * jS + 1
        · exact Or.inl ⟨⟨i.1, h1⟩, hi0, Fin.ext rfl⟩
        · by_cases h2 : i.1 = 2 * jS + 1
          · exact Or.inr (Or.inl (Or.inl (Fin.ext (by simp [midSlot, jS, h2]))))
          · by_cases h3 : i.1 = 2 * jS + 2
            · exact Or.inr (Or.inl (Or.inr (Fin.ext (by simp [spineSlot, jS]; omega))))
            · exact Or.inr (Or.inr ⟨⟨i.1 - 2 * (jS + 1), by have := i.2; omega⟩, show i.1 - 2 * (jS + 1) ≠ 0 by omega, Fin.ext (by change 2 * (jS + 1) + (i.1 - 2 * (jS + 1)) = i.1; omega)⟩)
      · rintro (⟨a, ha, rfl⟩ | ((rfl | rfl) | ⟨a, ha, rfl⟩))
        · exact ha
        · simp [midSlot]
        · simp [spineSlot]
        · change 2 * (jS + 1) + a.1 ≠ 0; omega
    have hD1 : Disjoint ((walkFreeSlots (∅ : Finset (Fin jS))).map ePre)
        ({midSlot jStar, spineSlot jStar.succ} ∪ (walkFreeSlots (∅ : Finset (Fin L_suf))).map eSuf) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_union.mp hx2 with hM | hS
      · rcases Finset.mem_insert.mp hM with hE | hE
        · have h := congrArg Fin.val hE; change a.1 = (midSlot jStar).1 at h; simp [midSlot, jS] at h; have := a.2; omega
        · have h := congrArg Fin.val (Finset.mem_singleton.mp hE); change a.1 = (spineSlot jStar.succ).1 at h; simp [spineSlot, jS] at h; have := a.2; omega
      · rcases Finset.mem_map.mp hS with ⟨b, _, hE⟩; have h := congrArg Fin.val hE; change 2 * (jS + 1) + b.1 = a.1 at h; have := a.2; omega
    have hD2 : Disjoint ({midSlot jStar, spineSlot jStar.succ} : Finset (Fin (2 * L + 1)))
        ((walkFreeSlots (∅ : Finset (Fin L_suf))).map eSuf) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_map.mp hx2 with ⟨b, hb, rfl⟩
      have hb0 := (Finset.mem_filter.mp hb).2.1
      rcases Finset.mem_insert.mp hx1 with hE | hE
      · have h := congrArg Fin.val hE; change 2 * (jS + 1) + b.1 = (midSlot jStar).1 at h; simp [midSlot, jS] at h; omega
      · have h := congrArg Fin.val (Finset.mem_singleton.mp hE); change 2 * (jS + 1) + b.1 = (spineSlot jStar.succ).1 at h; simp [spineSlot, Fin.val_succ, jS] at h; exact hb0 (congrArg Fin.val h)
    rw [hPart, Finset.prod_union hD1, Finset.prod_union hD2, Finset.prod_map, Finset.prod_map,
        Finset.prod_pair (fun h => by have := congrArg Fin.val h; simp [midSlot, spineSlot] at this; omega)]
    simp_rw [← hWPre, ← hWSuf]; ring
  rw [hDecG]
  have hRHS0 : 0 ≤ (C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
      slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
      slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) *
      (C_w ^ L_suf * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCedge hSave0) (by positivity))
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar)).le)
      (slotWtAt_pos hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)).le)
      (mul_nonneg (mul_nonneg (pow_nonneg hCw0 _) (by positivity)) (Finset.prod_nonneg fun i _ => (slotWtAt_pos hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i).le))
  calc _ ≤ (F_pre.card : ℝ) * ((C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
            slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) *
            (C_w ^ L_suf * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFiberG
    _ ≤ (C_w ^ jS * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P_pre reg_pre i) * _ :=
          mul_le_mul_of_nonneg_right hPreBd hRHS0
    _ = (C_edge * (C_w ^ jS * C_w ^ L_suf)) * save *
          (((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf) *
          ((∏ i ∈ walkFreeSlots (∅ : Finset (Fin jS)), slotWtAt hn M_dir RB2 k m_micro D₀ jS P_pre reg_pre i) *
           (slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
            slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) *
           (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L_suf)), slotWtAt hn M_dir RB2 k m_micro D₀ L_suf P_suf reg_suf i)) := by ring
    _ = _ := by
          rw [hProdSplit, ← pow_add, show jS + L_suf = L - 1 by omega]
          have hP : ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ jS * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L_suf =
              ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L := by
            rw [← pow_succ, ← pow_add, show jS + 1 + L_suf = L by omega]
          rw [hP]

set_option maxHeartbeats 2400000 in
/-- Helper: splitting a rooted `geoWalkFamily` of length `L` at triple `jStar < L` into prefix
    `[0 .. jStar)`, triple `jStar` (with predicate `edgePred`), and suffix `(jStar .. L)`! -/
lemma card_macro_walk_edgePred_le {n M_dir RB2 R_bdy m_micro D₀ k : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    {C_stk1 C_edge save : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCedge : 0 ≤ C_edge) (hSave0 : 0 ≤ save)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm k st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 k st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 k c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (L : ℕ) (a₀ : Fin n × Fin n) (ha₀ : a₀ ∉ st.placed)
    (P_old : Finset (Fin L)) (reg : Fin (2 * L + 1) → Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (jStar : Fin L)
    (hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ j ∈ P_old, i = midSlot j) →
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (reg i)) ∧
      k ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (reg i)))
    (edgePred : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) → Prop)
    (hEdgeBd : ∀ a : Fin n × Fin n, a ∉ st.placed →
      ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
          pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧
          Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
          RB2 < bdyLineHeight (a, pr.2) ∧
          IsSlotActiveAt st P_old (midSlot jStar) pr.1 ∧
          pr.1 ∈ band3RegionResPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm D₀ (reg (midSlot jStar)) ∧
          pr.2 ∈ st.openSet ∩ band3RegionResPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm D₀ (reg (spineSlot jStar.succ)) ∧
          edgePred a pr).card : ℝ)) ≤
        C_edge * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ L P_old reg (midSlot jStar) *
          slotWtAt (by omega : 0 < n) M_dir RB2 k m_micro D₀ L P_old reg (spineSlot jStar.succ)) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let C_w : ℝ := max 64 C_stk1
    (((geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L a₀ reg).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_old i (f i)) ∧
        edgePred (f (spineSlot jStar.castSucc)) (f (midSlot jStar), f (spineSlot jStar.succ))).card : ℝ) ≤
      (C_edge * C_w ^ (L - 1)) * save * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
        ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 k m_micro D₀ L P_old reg i :=
  by
    intro hn p C_w
    have hCore := card_macro_walk_edgePred_core hn3 hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hCedge hSave0
      hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy L a₀ ha₀ P_old reg jStar hLive edgePred
      (fun a ha S hS => by
        refine le_trans ?_ (hEdgeBd a ha)
        exact Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => finset_mem_filter_mk ⟨Finset.mem_univ _, hS pr hpr⟩))
    dsimp only [p, C_w] at ⊢
    dsimp only at hCore
    refine le_trans ?_ hCore
    exact Nat.cast_le.mpr (le_of_eq (finset_card_filter_congr_dec (s := geoWalkFamily hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ L a₀ reg)))

private lemma stkRes_depth0_nonRootSlots_of_true {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (u : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hu0 : u.len.1 = 0)
    (hMid : u.template.midPlaced ⟨0, by omega⟩ = true) :
    u.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (u.len.1 + 1) + 1))) ∧
    u.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (u.len.1 + 1) + 1))) := by
  have hP1 : u.template.isPlaced ⟨1, by omega⟩ = true := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (show 1 % 2 = 1 by decide)]
    rw [show (⟨(⟨1, by omega⟩ : Fin (2 * (u.len.1 + 1) + 1)).1 / 2, by change 1 / 2 < u.len.1 + 1; omega⟩ : Fin (u.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by change 1 / 2 = 0; rfl)]
    exact hMid
  have hP2 : u.template.isPlaced ⟨2, by omega⟩ = false := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
  constructor
  · ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
    · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨1, by omega⟩ from Fin.ext h1, hP1]; simp [hu0]
    · rw [show x = ⟨2, by omega⟩ from Fin.ext h2, hP2]; simp [hu0, Fin.ext_iff]
  · ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
    · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨1, by omega⟩ from Fin.ext h1, hP1]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨2, by omega⟩ from Fin.ext h2, hP2]; simp [hu0]

private lemma stkRes_depth0_nonRootSlots_of_false {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (u : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hu0 : u.len.1 = 0)
    (hMid : u.template.midPlaced ⟨0, by omega⟩ = false) :
    u.template.nonRootPlacedSlots = ∅ ∧
    u.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (u.len.1 + 1) + 1))) := by
  have hP1 : u.template.isPlaced ⟨1, by omega⟩ = false := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_pos (show 1 % 2 = 1 by decide)]
    rw [show (⟨(⟨1, by omega⟩ : Fin (2 * (u.len.1 + 1) + 1)).1 / 2, by change 1 / 2 < u.len.1 + 1; omega⟩ : Fin (u.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by change 1 / 2 = 0; rfl)]
    exact hMid
  have hP2 : u.template.isPlaced ⟨2, by omega⟩ = false := by
    unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
  constructor
  · ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hP _; unfold Band3PathTemplateRes.isPlaced at hP
    split_ifs at hP with hOdd
    · have hx0 : (⟨x.1 / 2, by have := x.2; omega⟩ : Fin (u.len.1 + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; have := x.2; omega)
      rw [hx0, hMid] at hP; cases hP
  · ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h0 | h1 | h2
    · rw [show x = ⟨0, by omega⟩ from Fin.ext h0]; simp [hu0, Fin.ext_iff]
    · rw [show x = ⟨1, by omega⟩ from Fin.ext h1, hP1]; simp [hu0]
    · rw [show x = ⟨2, by omega⟩ from Fin.ext h2, hP2]; simp [hu0]

set_option maxHeartbeats 3200000 in
/-- **SHARP `m_micro / RB2` POINT PINNING FOR `IsGoodStkIdx` (`stkRes_sharp_point_pin_le`)**:
    For ANY `IsGoodStkIdx r`, `¬ stkResRetired r j st`, ANY non-root slot `iStar` (`iStar.1 ≠ 0`),
    and ANY `w : Fin n × Fin n`,
    ```
      |{f ∈ stkResValidSet r st | f iStar = w}| ≤ C_pt_stk * (m_micro / RB2) * stkResVScale r j
    ```
    (saving `1 / RB2` for `iStar.1 ≥ 3` and `m_micro / RB2` for `iStar.1 ∈ {1, 2}` — ZERO `m_micro^2` blowup)! -/
theorem stkRes_sharp_point_pin_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    {C_stk1 C_stk_all : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j st)
    (hD1Bd : stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (stkResDepth1Prefix r) st ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk (stkResDepth1Prefix r) j)
    (iStar : Fin (2 * (r.len.1 + 1) + 1)) (hi0 : iStar.1 ≠ 0) (w : Fin n × Fin n) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let C_pt_stk : ℝ := 64 * (C_stk_all + 1) * C_w ^ p.Mstk
    (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => f iStar = w).card : ℝ) ≤
      C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn C_w C_pt_stk
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCw64 : (64 : ℝ) ≤ C_w := le_max_left _ _
  have hCwGe1 : (1 : ℝ) ≤ C_w := by linarith
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hNQGeMR : ∀ i ∈ r.template.nonRootOpenSlots,
      (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)) := fun i hi => by
    have hL := hLiveOp i hi
    have h1 := mul_le_mul_of_nonneg_left (hQSlLo _ hL.1 hL.2) hnPos.le
    rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) by
      rw [show (n : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) by rw [Real.rpow_one], ← Real.rpow_add hnPos]; congr 1; ring] at h1
    exact le_trans hMicroRB2Eps h1
  let V := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st
  let F := V.filter fun f => f iStar = w
  let r₀ := stkResDepth1Prefix r
  let V₀ := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st
  let L := r.len.1
  let P_tail : Finset (Fin L) := Finset.univ.filter fun t => r.template.midPlaced ⟨t.1 + 1, by have := t.2; omega⟩ = true
  let reg_tail : Fin (2 * L + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 + i.1, by have := i.2; omega⟩
  have hProdSplit :
      ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
       (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) =
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
    let e0 : Fin (2 * (r₀.len.1 + 1) + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
      ⟨fun i => ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eT : Fin (2 * L + 1) ↪ Fin (2 * (r.len.1 + 1) + 1) :=
      ⟨fun i => ⟨2 + i.1, by have := i.2; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    -- Rewrite the RHS as product over `{i | i.1 ≠ 0}` of `if isPlaced i then 1/n else qSl(i)`!
    let wtR : Fin (2 * (r.len.1 + 1) + 1) → ℝ := fun i =>
      if r.template.isPlaced i = true then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
    have hAllR : (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0), wtR i := by
      have hDisjPO : Disjoint r.template.nonRootPlacedSlots r.template.nonRootOpenSlots :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          rw [ha] at hb; cases hb
      have hUnPO : r.template.nonRootPlacedSlots ∪ r.template.nonRootOpenSlots =
          Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0) := by
        ext i; simp only [Finset.mem_union, Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        cases r.template.isPlaced i <;> simp
      rw [← hUnPO, Finset.prod_union hDisjPO]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by dsimp [wtR]; rw [if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]
      · refine Finset.prod_congr rfl fun i hi => by dsimp [wtR]; rw [if_neg (by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]; decide)]
    have hAll0 : (∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))) =
        ∏ i ∈ (Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0, wtR i := by
      rw [Finset.prod_map]
      have hDisj0 : Disjoint r₀.template.nonRootPlacedSlots r₀.template.nonRootOpenSlots :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          rw [ha] at hb; cases hb
      have hUn0 : r₀.template.nonRootPlacedSlots ∪ r₀.template.nonRootOpenSlots = Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0) := by
        ext i; simp only [Finset.mem_union, Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        cases r₀.template.isPlaced i <;> simp
      rw [← hUn0, Finset.prod_union hDisj0]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by
          have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hP' : r.template.isPlaced (e0 i) = true := by
            change r.template.isPlaced ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ = true
            unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢
            by_cases hOdd : i.1 % 2 = 1
            · rw [dif_pos hOdd] at hP ⊢
              rw [show (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)]
              exact hP
            · rw [dif_neg hOdd] at hP; cases hP
          dsimp [wtR]; rw [if_pos hP']
      · refine Finset.prod_congr rfl fun i hi => by
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hO' : r.template.isPlaced (e0 i) = false := by
            change r.template.isPlaced ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ = false
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢
            by_cases hOdd : i.1 % 2 = 1
            · rw [dif_pos hOdd] at hO ⊢
              rw [show (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)]
              exact hO
            · rw [dif_neg hOdd]
          dsimp [wtR]; rw [if_neg (by rw [hO']; decide)]; rfl
    have hAllT : (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) =
        ∏ i ∈ (walkFreeSlots (∅ : Finset (Fin L))).map eT, wtR i := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 := (Finset.mem_filter.mp hi).2.1
      change slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i = wtR ⟨2 + i.1, by have := i.2; omega⟩
      unfold slotWtAt; dsimp only [wtR, reg_tail]
      by_cases hIn : ∃ t ∈ P_tail, i = midSlot t
      · rw [if_pos hIn]; rcases hIn with ⟨t, ht, rfl⟩
        have hP : r.template.isPlaced ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ = true := by
          unfold Band3PathTemplateRes.isPlaced
          simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega]
          exact (Finset.mem_filter.mp ht).2
        rw [if_pos hP]
      · rw [if_neg hIn]
        have hO : r.template.isPlaced ⟨2 + i.1, by have := i.2; omega⟩ = false := by
          unfold Band3PathTemplateRes.isPlaced; dsimp only
          by_cases hOdd : (2 + i.1) % 2 = 1
          · rw [dif_pos hOdd]
            cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
            · rfl
            · exfalso; exact hIn ⟨⟨i.1 / 2, by have := i.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
                Fin.ext (by simp [midSlot]; omega)⟩
          · rw [dif_neg hOdd]
        rw [if_neg (by rw [hO]; decide)]
    have hPartAll : Finset.univ.filter (fun i : Fin (2 * (r.len.1 + 1) + 1) => i.1 ≠ 0) =
        (Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0 ∪ (walkFreeSlots (∅ : Finset (Fin L))).map eT := by
      ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, walkFreeSlots,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · intro hi0
        by_cases hLt3 : i.1 < 3
        · exact Or.inl ⟨⟨i.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩, hi0, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.1 - 2, by have := i.2; dsimp only [L]; omega⟩, show i.1 - 2 ≠ 0 by omega, Fin.ext (by change 2 + (i.1 - 2) = i.1; omega)⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ha
        · change 2 + a.1 ≠ 0; omega
    have hDisjAll : Disjoint ((Finset.univ.filter (fun i : Fin (2 * (r₀.len.1 + 1) + 1) => i.1 ≠ 0)).map e0)
        ((walkFreeSlots (∅ : Finset (Fin L))).map eT) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb, hEq⟩
      have hEqV := congrArg Fin.val hEq; change 2 + b.1 = a.1 at hEqV
      have hb0 := (Finset.mem_filter.mp hb).2.1; have ha3 : a.1 < 3 := a.2; omega
    rw [hAllR, hAll0, hAllT, hPartAll, Finset.prod_union hDisjAll]
  have hLiveTail : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ t ∈ P_tail, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail i)) := fun i hi hNP => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    refine hLiveOp ⟨2 + i.1, by have := i.2; omega⟩ (by
      simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, show 2 + i.1 ≠ 0 by omega⟩
      unfold Band3PathTemplateRes.isPlaced; dsimp only
      by_cases hOdd : (2 + i.1) % 2 = 1
      · rw [dif_pos hOdd]
        cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
        · rfl
        · exfalso; exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
            Fin.ext (by simp [midSlot]; omega)⟩
      · rw [dif_neg hOdd])
  let proj0 : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩
  let projT : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * L + 1) → Fin n × Fin n) := fun f i => f ⟨2 + i.1, by have := i.2; omega⟩
  have hProj0Mem : ∀ f ∈ V, proj0 f ∈ V₀ := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hPl, hOp⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hRg, hB1, hTr, _⟩
    dsimp only [V₀, stkResValidSet, stkGeoRealizationsRes]
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
      hRt, fun i hi0 => hRg ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0,
      fun a b hab => hB1 _ _ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
      fun t => by rw [show t = ⟨0, by omega⟩ from Fin.ext (by dsimp; have ht := t.2; dsimp [r₀, stkResDepth1Prefix] at ht; omega)]; exact hTr ⟨0, by omega⟩,
      fun t₁ t₂ hne => absurd (Fin.ext (by have h1 := t₁.2; have h2 := t₂.2; dsimp [r₀, stkResDepth1Prefix] at h1 h2; omega : t₁.1 = t₂.1)) hne⟩,
      ⟨fun i hi0 hP => hPl ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0 (by
        unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd] at hP ⊢
          have hEq : (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)
          rw [hEq]; exact hP
        · rw [dif_neg hOdd] at hP; cases hP),
      fun i hi0 hO => hOp ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0 (by
        unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd] at hO ⊢
          have hEq : (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)
          rw [hEq]; exact hO
        · rw [dif_neg hOdd])⟩⟩
  have hProjTMem : ∀ f ∈ V, projT f ∈ (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (proj0 f ⟨2, by omega⟩) reg_tail).filter fun s =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i) := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hPl, hOp⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hRg, _, hTr, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), rfl,
      fun i hi0 => hRg ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega),
      fun t => by
        have hT := hTr ⟨t.1 + 1, by have := t.2; omega⟩
        have e1 : (⟨2 + (spineSlot t.castSucc).1, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            midSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)) := Fin.ext (by simp [midSlot]; omega)
        have e3 : (⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3]; exact hT,
      fun j₁ j₂ hne => by
        have hD := hDist ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have e1 : (⟨2 + (spineSlot j₁.castSucc).1, by have := (spineSlot j₁.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (spineSlot j₁.succ).1, by have := (spineSlot j₁.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        have e3 : (⟨2 + (spineSlot j₂.castSucc).1, by have := (spineSlot j₂.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e4 : (⟨2 + (spineSlot j₂.succ).1, by have := (spineSlot j₂.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3, e4]; exact hD⟩,
      fun i hi => ?_⟩
    have hi0 := (Finset.mem_filter.mp hi).2.1
    unfold IsSlotActiveAt; split_ifs with hIn
    · rcases hIn with ⟨t, ht, rfl⟩
      exact hPl ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ (show 2 + (midSlot t).1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced
        simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega]
        exact (Finset.mem_filter.mp ht).2)
    · exact (hOp ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced; dsimp only
        by_cases hOdd : (2 + i.1) % 2 = 1
        · rw [dif_pos hOdd]
          cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
          · rfl
          · exfalso; exact hIn ⟨⟨i.1 / 2, by have := i.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
              Fin.ext (by simp [midSlot]; omega)⟩
        · rw [dif_neg hOdd])).1
  have hInjTail : ∀ g₀ : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n, Set.InjOn projT (V.filter fun f => proj0 f = g₀ : Set _) := fun g₀ f₁ hf₁ f₂ hf₂ hEq => by
    have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
    funext i
    by_cases hLt3 : i.1 < 3
    · exact congrFun (hP1.trans hP2.symm) ⟨i.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩
    · have := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩; dsimp [projT] at this
      convert this using 2 <;> exact Fin.ext (by dsimp; omega)
  by_cases hiGe3 : 3 ≤ iStar.1
  · -- **CASE 1 (`iStar.1 ≥ 3`, `1 ≤ r.len.1`)**: peel `g₀ ∈ V₀` + apply `card_macro_walk_edgePred_le` on 100%-macro suffix!
    have hLen : 1 ≤ r.len.1 := by have := iStar.2; omega
    set i' := iStar.1 - 2
    have hi'Ge1 : 1 ≤ i' := by omega
    have hi'Lt : i' < 2 * L + 1 := by have := iStar.2; omega
    set jS : Fin L := ⟨(i' - 1) / 2, by omega⟩
    let edgePred : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) → Prop :=
      fun _ pr => if i' % 2 = 1 then pr.1 = w else pr.2 = w
    have hEdgeBd : ∀ a : Fin n × Fin n, a ∉ st.placed →
        ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_tail (midSlot jS) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) ∧
            edgePred a pr).card : ℝ)) ≤
          64 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) := fun a _ => by
      set E := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_tail (midSlot jS) pr.1 ∧
        pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) ∧ edgePred a pr
      by_cases hEmp : E = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS)).le
        have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ)).le; positivity
      · obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        rcases (Finset.mem_filter.mp hpr₀).2 with ⟨h1a, h2a, h12, hCol0, hHt0, _, _, _, hEP0⟩
        have hMacMid : (reg_tail (midSlot jS)).1.isRight = false := by
          have h : (reg_tail (midSlot jS)).1.isLeft = true :=
            (hGood.1 ⟨2 + (midSlot jS).1, by have := (midSlot jS).2; dsimp only [L] at this; unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 + (midSlot jS).1 by simp [midSlot]; omega)).1
          cases hR : (reg_tail (midSlot jS)).1 <;> simp [hR] at h ⊢
        have hMacEnd : (reg_tail (spineSlot jS.succ)).1.isRight = false := by
          have h : (reg_tail (spineSlot jS.succ)).1.isLeft = true :=
            (hGood.1 ⟨2 + (spineSlot jS.succ).1, by have := (spineSlot jS.succ).2; dsimp only [L] at this; unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 + (spineSlot jS.succ).1 by simp [spineSlot]; omega)).1
          cases hR : (reg_tail (spineSlot jS.succ)).1 <;> simp [hR] at h ⊢
        have hLiveEnd : paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail (spineSlot jS.succ))) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail (spineSlot jS.succ))) :=
          hLiveTail (spineSlot jS.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
        have hEndWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) =
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by
          unfold slotWtAt; rw [if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)]
        have hMidWtGe : (1 : ℝ) / (n : ℝ) ≤ slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) := by
          unfold slotWtAt; split_ifs with hIn
          · exact le_rfl
          · have hOpM : (⟨2 + (midSlot jS).1, by have := (midSlot jS).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
              simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, show 2 + (midSlot jS).1 ≠ 0 by omega⟩
              unfold Band3PathTemplateRes.isPlaced; dsimp only
              rw [dif_pos (show (2 + (midSlot jS).1) % 2 = 1 by simp [midSlot])]
              rw [show (⟨(2 + (midSlot jS).1) / 2, by have := jS.2; dsimp only [midSlot, L] at *; omega⟩ : Fin (r.len.1 + 1)) = ⟨jS.1 + 1, by have := jS.2; dsimp only [L] at this; omega⟩ from Fin.ext (by change (2 + (2 * jS.1 + 1)) / 2 = jS.1 + 1; omega)]
              cases hM : r.template.midPlaced ⟨jS.1 + 1, by have := jS.2; omega⟩
              · rfl
              · exfalso; exact hIn ⟨jS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, rfl⟩
            have h1 := hNQGeMR _ hOpM
            rw [div_le_iff₀ hnPos]
            have h2 : (1 : ℝ) ≤ (m_micro : ℝ) * (RB2 : ℝ) := by nlinarith
            linarith
        by_cases hOdd : i' % 2 = 1
        · -- Midpoint pinned (`pr.1 = w`): count `pr.2 ∈ st.openSet ∩ primLinePts a w ∩ reg_end`!
          dsimp [edgePred] at hEP0; rw [if_pos hOdd] at hEP0
          have haw : a ≠ w := fun h => h1a (hEP0.trans h.symm)
          have hHtAW : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (a.1.1 : ℤ), (w.2.1 : ℤ) - (a.2.1 : ℤ))) := by
            have hHt : bdyLineHeight (a, pr₀.1) = bdyLineHeight (a, pr₀.2) := by
              unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear h1a.symm h2a.symm hCol0
            rw [← hEP0]; change RB2 < bdyLineHeight (a, pr₀.1); rwa [hHt]
          have hInj2 : Set.InjOn Prod.snd (E : Set ((Fin n × Fin n) × (Fin n × Fin n))) := fun p₁ hp₁ p₂ hp₂ hEq => by
            have hA1 : p₁.1 = w := by have h := (Finset.mem_filter.mp hp₁).2.2.2.2.2.2.2.2.2; dsimp [edgePred] at h; rwa [if_pos hOdd] at h
            have hA2 : p₂.1 = w := by have h := (Finset.mem_filter.mp hp₂).2.2.2.2.2.2.2.2.2; dsimp [edgePred] at h; rwa [if_pos hOdd] at h
            exact Prod.ext (hA1.trans hA2.symm) hEq
          have hImg2 : E.image Prod.snd ⊆ st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨pr, hpr, rfl⟩
            rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, hCol, _, _, _, h2In, hEP⟩
            dsimp [edgePred] at hEP; rw [if_pos hOdd] at hEP; rw [hEP] at hCol
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2In).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩, (Finset.mem_inter.mp h2In).2⟩
          have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy haw hHtAW (reg_tail (spineSlot jS.succ)) hLiveEnd.1 hLiveEnd.2).1
          rw [if_neg (by simp [hMacEnd])] at hOB
          have hC : (E.card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by
            rw [← Finset.card_image_of_injOn hInj2]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg2)) hOB
          rw [hEndWt]
          have hFac : (n : ℝ) / (RB2 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) := by
            have h1 := mul_le_mul_of_nonneg_left hMidWtGe (show 0 ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) by positivity)
            have h2 : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) = ((n : ℝ) / (RB2 : ℝ)) * Real.log (n : ℝ) := by
              field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
            nlinarith [show 0 ≤ (n : ℝ) / (RB2 : ℝ) by positivity]
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 64)) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) from (Real.exp_pos _).le)
          linarith
        · -- Endpoint pinned (`pr.2 = w`): count `pr.1` on `primLinePts a w`!
          dsimp [edgePred] at hEP0; rw [if_neg hOdd] at hEP0
          have haw : a ≠ w := fun h => h2a (hEP0.trans h.symm)
          have hHtAW : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (a.1.1 : ℤ), (w.2.1 : ℤ) - (a.2.1 : ℤ))) := by rw [← hEP0]; exact hHt0
          have hInj1 : Set.InjOn Prod.fst (E : Set ((Fin n × Fin n) × (Fin n × Fin n))) := fun p₁ hp₁ p₂ hp₂ hEq => by
            have hA1 : p₁.2 = w := by have h := (Finset.mem_filter.mp hp₁).2.2.2.2.2.2.2.2.2; dsimp [edgePred] at h; rwa [if_neg hOdd] at h
            have hA2 : p₂.2 = w := by have h := (Finset.mem_filter.mp hp₂).2.2.2.2.2.2.2.2.2; dsimp [edgePred] at h; rwa [if_neg hOdd] at h
            exact Prod.ext hEq (hA1.trans hA2.symm)
          have hEndOp : (⟨2 + (spineSlot jS.succ).1, by have := (spineSlot jS.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
            simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, show 2 + (spineSlot jS.succ).1 ≠ 0 by omega⟩
            unfold Band3PathTemplateRes.isPlaced; dsimp only
            rw [dif_neg (show ¬ (2 + (spineSlot jS.succ).1) % 2 = 1 by simp [spineSlot])]
          have hNQEnd := hNQGeMR _ hEndOp
          by_cases hPlM : ∃ t ∈ P_tail, midSlot jS = midSlot t
          · have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) = (1 : ℝ) / (n : ℝ) := by unfold slotWtAt; rw [if_pos hPlM]
            have hImg1 : E.image Prod.fst ⊆ st.placed ∩ primLinePts a w := by
              intro u hu; rcases Finset.mem_image.mp hu with ⟨pr, hpr, rfl⟩
              rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, hCol, _, hAct1, _, _, hEP⟩
              dsimp [edgePred] at hEP; rw [if_neg hOdd] at hEP; rw [hEP] at hCol
              unfold IsSlotActiveAt at hAct1; rw [if_pos hPlM] at hAct1
              exact Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩⟩
            have hC2 : (E.card : ℝ) ≤ 2 := by
              rw [← Finset.card_image_of_injOn hInj1]; exact_mod_cast le_trans (Finset.card_le_card hImg1) (card_placed_inter_primLinePts_le_two hInv haw)
            rw [hMidWt, hEndWt]
            have hGe1 : (1 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by
              have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) =
                  (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) / (RB2 : ℝ)) * Real.log (n : ℝ) := by
                field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
              rw [hEq]
              have hF1 : 1 ≤ ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) / (RB2 : ℝ) :=
                (one_le_div hRB2Pos).mpr (by nlinarith)
              nlinarith
            linarith
          · have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) =
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) := by unfold slotWtAt; rw [if_neg hPlM]
            have hLiveMid := hLiveTail (midSlot jS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hPlM
            have hImg1 : E.image Prod.fst ⊆ st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) := by
              intro u hu; rcases Finset.mem_image.mp hu with ⟨pr, hpr, rfl⟩
              rcases (Finset.mem_filter.mp hpr).2 with ⟨_, _, _, hCol, _, hAct1, hReg1, _, hEP⟩
              dsimp [edgePred] at hEP; rw [if_neg hOdd] at hEP; rw [hEP] at hCol
              unfold IsSlotActiveAt at hAct1; rw [if_neg hPlM] at hAct1
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩⟩, hReg1⟩
            have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy haw hHtAW (reg_tail (midSlot jS)) hLiveMid.1 hLiveMid.2).1
            rw [if_neg (by simp [hMacMid])] at hOB
            have hC : (E.card : ℝ) ≤ 64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) := by
              rw [← Finset.card_image_of_injOn hInj1]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg1)) hOB
            rw [hMidWt, hEndWt]
            have hFac : (n : ℝ) / (RB2 : ℝ) ≤ (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by
              have hEq : (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) =
                  ((n : ℝ) / (RB2 : ℝ)) * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) * Real.log (n : ℝ)) := by
                field_simp [hRB2Pos.ne'] <;> ring
              have h1 : (1 : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by nlinarith [hNQEnd, hmGe1, hRB2Ge1]
              rw [hEq]; exact le_mul_of_one_le_right (by positivity) (by nlinarith [h1, hLogGe1])
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 64)) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) from (Real.exp_pos _).le)
            linarith
    have hFib : ∀ g₀ ∈ V₀, ((F.filter fun f => proj0 f = g₀).card : ℝ) ≤
        (64 * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i := fun g₀ hg₀ => by
      have hyNotPl : g₀ ⟨2, by omega⟩ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj ((Finset.mem_filter.mp hg₀).2.2 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1
      have hW := card_macro_walk_edgePred_core hn3 hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 (by norm_num : (0 : ℝ) ≤ 64)
        (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ)) hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
        L (g₀ ⟨2, by omega⟩) hyNotPl P_tail reg_tail jS hLiveTail edgePred
        (fun a ha S hS => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS pr hpr⟩)) (hEdgeBd a ha))
      dsimp only at hW
      have hImg : (F.filter fun f => proj0 f = g₀).image projT ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (g₀ ⟨2, by omega⟩) reg_tail).filter fun s =>
            (∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i)) ∧
            edgePred (s (spineSlot jS.castSucc)) (s (midSlot jS), s (spineSlot jS.succ)) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hP0⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfV, hfW⟩
        have hM := hProjTMem f hfV; rw [hP0] at hM
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2, ?_⟩
        dsimp [edgePred, projT]
        split_ifs with hO
        · have hEq : (⟨2 + (midSlot jS).1, by have := (midSlot jS).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = iStar :=
            Fin.ext (by simp [midSlot, jS, i']; omega)
          rwa [hEq]
        · have hEq : (⟨2 + (spineSlot jS.succ).1, by have := (spineSlot jS.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = iStar :=
            Fin.ext (by simp [spineSlot, jS, i']; omega)
          rwa [hEq]
      have hInjF : Set.InjOn projT ((F.filter fun f => proj0 f = g₀) : Set _) :=
        (hInjTail g₀).mono fun f hf => by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf) with ⟨hfF, hP0⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfF).1, hP0⟩)
      rw [← Finset.card_image_of_injOn hInjF]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun s hs => finset_mem_filter_mk (finset_mem_filter_val (hImg hs)))) hW
    have hDec : (F.card : ℝ) = ∑ g₀ ∈ V₀, ((F.filter fun f => proj0 f = g₀).card : ℝ) := by
      have hNat : F.card = ∑ g₀ ∈ V₀, (F.filter fun f => proj0 f = g₀).card :=
        Finset.card_eq_sum_card_fiberwise (f := proj0) (s := F) (t := V₀)
          (fun f hf => hProj0Mem f (Finset.mem_filter.mp hf).1)
      exact_mod_cast hNat
    have hEnvEq : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L =
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      have hCard0 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) =
          stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResDepth1Geo
        exact_mod_cast stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r₀ rfl
      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl, hCard0]
      unfold stkResGeoEnv stkResGeoFloor StkResIdx.pathLen
      rw [if_neg (by omega : r.len.1 ≠ 0)]
      have hLen0 : r₀.len.1 = 0 := rfl
      dsimp only [L]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hLen0, pow_zero, mul_one]; ring
      · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
    have hV0Card : (V₀.card : ℝ) ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by
      rwa [← stkResRawCount_eq_card_validSet]
    have hPowLe : C_w ^ (L - 1) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [L, p]; have := r.len.2; omega)
    have hEnvLeNum : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card]
    have hWR0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hDec]
    calc _ ≤ (V₀.card : ℝ) * ((64 * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFib
      _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j) *
            ((64 * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) :=
            mul_le_mul_of_nonneg_right hV0Card (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      _ = (64 * C_stk_all * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) *
            ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
              stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) *
            (((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
             (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i)) := by
            unfold stkResVScale; ring
      _ = (64 * C_stk_all * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r *
            ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))) := by
            rw [hEnvEq, hProdSplit]
      _ ≤ C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            unfold stkResVScale
            have hCLe : (64 * C_stk_all * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) ≤ C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) := by
              dsimp [C_pt_stk]
              have h1 : 64 * C_stk_all * C_w ^ (L - 1) ≤ 64 * (C_stk_all + 1) * C_w ^ p.Mstk := by
                have hA := mul_le_mul_of_nonneg_left hPowLe (by positivity : (0 : ℝ) ≤ 64 * C_stk_all)
                nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C_w) p.Mstk]
              have h2 : (1 : ℝ) / (RB2 : ℝ) ≤ (m_micro : ℝ) / (RB2 : ℝ) := div_le_div_of_nonneg_right hmGe1 hRB2Pos.le
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
            have hM := mul_le_mul hCLe hEnvLeNum (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r) (by dsimp [C_pt_stk]; positivity)
            have hM2 := mul_le_mul_of_nonneg_right hM hWR0
            linarith
  · -- **CASE 2 (`iStar.1 ∈ {1, 2}`)**: pin depth-1 `g₀ ∈ V₀` with `g₀ iStar = w` (saving `m_micro / RB2`), then `card_walk_pin_simple_le` on 100%-macro suffix!
    have hi12 : iStar.1 = 1 ∨ iStar.1 = 2 := by omega
    let i0 : Fin (2 * (r₀.len.1 + 1) + 1) := ⟨iStar.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩
    let V₀_pin := V₀.filter fun g₀ => g₀ i0 = w
    -- Bound `|V₀_pin| ≤ 64 * (m_micro / RB2) * stkResGeoFloor r₀ * wt(r₀)`:
    have hV0Pin : (V₀_pin.card : ℝ) ≤
        64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
          ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) := by
      by_cases hEmp : V₀_pin = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have := (stkResGeoFloor_pos hn3 r₀).le
        exact mul_nonneg (mul_nonneg (by positivity) this) (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
      · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        have hg₀V := (Finset.mem_filter.mp hg₀).1
        have hg₀W : g₀ i0 = w := (Finset.mem_filter.mp hg₀).2
        have hg₀G := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₀V).1).2
        have hRt0 : g₀ ⟨0, by omega⟩ = r.root := hg₀G.2.1
        have hwr : r.root ≠ w := fun h => by have := congrArg Fin.val (hg₀G.1 (hRt0.trans (h.trans hg₀W.symm))); dsimp [i0] at this; omega
        have hHtRW : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (r.root.1.1 : ℤ), (w.2.1 : ℤ) - (r.root.2.1 : ℤ))) := by
          have hT0 := hg₀G.2.2.2.2.1 ⟨0, by omega⟩
          have hNe1 : r.root ≠ g₀ ⟨1, by omega⟩ := fun h => by have hV : (0 : ℕ) = 1 := congrArg Fin.val (hg₀G.1 (hRt0.trans h)); omega
          have hNe2 : r.root ≠ g₀ ⟨2, by omega⟩ := fun h => by have hV : (0 : ℕ) = 2 := congrArg Fin.val (hg₀G.1 (hRt0.trans h)); omega
          rcases hi12 with h1 | h2
          · have hi0E : i0 = ⟨1, by omega⟩ := Fin.ext h1; rw [hi0E] at hg₀W; rw [← hg₀W]
            have hHt : bdyLineHeight (r.root, g₀ ⟨1, by omega⟩) = bdyLineHeight (r.root, g₀ ⟨2, by omega⟩) := by
              unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear hNe1 hNe2 (by have h1 := hT0.1; change Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨1, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) at h1; rwa [hRt0] at h1)
            have hB : RB2 < bdyLineHeight (g₀ ⟨0, by omega⟩, g₀ ⟨2, by omega⟩) := hT0.2; rw [hRt0, ← hHt] at hB; exact hB
          · have hi0E : i0 = ⟨2, by omega⟩ := Fin.ext h2; rw [hi0E] at hg₀W; rw [← hg₀W]
            have hB : RB2 < bdyLineHeight (g₀ ⟨0, by omega⟩, g₀ ⟨2, by omega⟩) := hT0.2; rwa [hRt0] at hB
        have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
          unfold egloScaleB
          have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ hmPos]; push_cast
            have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
            exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
          simpa using pow_le_pow_left₀ (by positivity) h1 2
        have hFl0Ge : ((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ := by
          unfold stkResGeoFloor StkResIdx.pathLen
          have hLen0 : r₀.len.1 = 0 := rfl
          have hLog0 : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe1]
          split_ifs
          · rw [hLen0, pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right hScaleBGe hLog0
          · rw [hLen0, zero_add, pow_one]
            exact mul_le_mul_of_nonneg_right (by rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ hmGe1)) hLog0
        have hOp2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
          by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (2 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
        have hLive2 := hLiveOp ⟨2, by omega⟩ hOp2
        have hNQ2 := hNQGeMR ⟨2, by omega⟩ hOp2
        -- Split by `r.template.midPlaced ⟨0, _⟩`:
        cases hPl0 : r.template.midPlaced ⟨0, by omega⟩ with
        | true =>
          obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_true r₀ rfl hPl0
          have hPl0' : r.template.midPlaced 0 = true := hPl0
          rw [hPlS, hOpS, Finset.prod_singleton, Finset.prod_singleton]
          rcases hi12 with h1 | h2
          · -- `i0 = 1` (placed, macro by `hGood.2 hPl0`!): count `g 2 ∈ st.openSet ∩ primLinePts r.root w ∩ reg 2`!
            have hi0E : i0 = ⟨1, by omega⟩ := Fin.ext h1
            have hInj2 : Set.InjOn (fun g : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => g ⟨2, by omega⟩) (V₀_pin : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
              have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.1
              have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.1
              have hW1 := (Finset.mem_filter.mp hf₁).2; have hW2 := (Finset.mem_filter.mp hf₂).2; rw [hi0E] at hW1 hW2
              funext x; rcases (by have := x.2; dsimp [r₀, stkResDepth1Prefix] at this; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
              · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]; exact hR1.trans hR2.symm
              · rw [show x = ⟨1, by omega⟩ from Fin.ext hx]; exact hW1.trans hW2.symm
              · rw [show x = ⟨2, by omega⟩ from Fin.ext hx]; exact hEq
            have hImg2 : V₀_pin.image (fun g => g ⟨2, by omega⟩) ⊆
                st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩) := by
              intro v hv; rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
              rcases Finset.mem_filter.mp hg with ⟨hgV, hgW⟩; rw [hi0E] at hgW
              rcases Finset.mem_filter.mp hgV with ⟨hgG, _, hgOp⟩
              have hG := (Finset.mem_filter.mp hgG).2; have hR : g ⟨0, by omega⟩ = r.root := hG.2.1
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hgOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hT0 : Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1; rwa [hR, hgW] at hT0⟩⟩,
                hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩
            have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy hwr hHtRW (r.template.region ⟨2, by omega⟩) hLive2.1 hLive2.2).1
            have hCard : (V₀_pin.card : ℝ) ≤
                (if (r.template.region ⟨2, by omega⟩).1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) else 64 * ((n : ℝ) / (RB2 : ℝ))) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := by
              rw [← Finset.card_image_of_injOn hInj2]
              have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg2)) hOB
              split_ifs at h1 ⊢ <;> linarith
            have hMacro1 : (r.template.region ⟨1, by omega⟩).1.isRight = false := by
              have h := hGood.2 hPl0
              rcases hR : (r.template.region ⟨1, by omega⟩).1 with c | mc
              · rfl
              · rw [hR] at h; cases h
            -- Compare `64 * (n / (m * RB2))` (if reg2 micro) or `64 * (n / RB2)` (if reg2 macro) against `64 * (m / RB2) * G_floor(r₀) * (1 / n)`!
            have hCoeff : (if (r.template.region ⟨2, by omega⟩).1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) else 64 * ((n : ℝ) / (RB2 : ℝ))) ≤
                64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((1 : ℝ) / (n : ℝ)) := by
              unfold stkResGeoFloor StkResIdx.pathLen; have hLen0 : r₀.len.1 = 0 := rfl
              by_cases hR2 : (r.template.region ⟨2, by omega⟩).1.isRight = true
              · rw [if_pos hR2, if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true from Or.inr hR2), hLen0, pow_zero, mul_one]
                have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScaleBGe (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)))
                  (show 0 ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) by positivity)
                have h2 : 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) * (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
                    (64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)))) * Real.log (n : ℝ) := by
                  field_simp [hnPos.ne', hmPos.ne', hRB2Pos.ne'] <;> ring
                nlinarith [show 0 ≤ 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) by positivity]
              · have hNeg : ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true) := by
                  rintro (h1 | h2)
                  · exact absurd h1 (by change (r.template.region ⟨1, by omega⟩).1.isRight ≠ true; rw [hMacro1]; decide)
                  · exact hR2 h2
                rw [if_neg hR2, if_neg hNeg, hLen0, zero_add, pow_one]
                have h2 : 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) =
                    (64 * ((n : ℝ) / (RB2 : ℝ))) * ((m_micro : ℝ) * Real.log (n : ℝ)) := by
                  field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
                rw [h2]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)
            exact le_trans hCard (by
              have hM := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) from (Real.exp_pos _).le)
              change _ ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
                ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
              linarith)
          · -- `i0 = 2` (open), `g 1 ∈ st.placed ∩ primLinePts r.root w`: `≤ 2`!
            have hi0E : i0 = ⟨2, by omega⟩ := Fin.ext h2
            have hInj1 : Set.InjOn (fun g : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => g ⟨1, by omega⟩) (V₀_pin : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
              have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.1
              have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.1
              have hW1 := (Finset.mem_filter.mp hf₁).2; have hW2 := (Finset.mem_filter.mp hf₂).2; rw [hi0E] at hW1 hW2
              funext x; rcases (by have := x.2; dsimp [r₀, stkResDepth1Prefix] at this; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
              · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]; exact hR1.trans hR2.symm
              · rw [show x = ⟨1, by omega⟩ from Fin.ext hx]; exact hEq
              · rw [show x = ⟨2, by omega⟩ from Fin.ext hx]; exact hW1.trans hW2.symm
            have hImg1 : V₀_pin.image (fun g => g ⟨1, by omega⟩) ⊆ st.placed ∩ primLinePts r.root w := by
              intro u hu; rcases Finset.mem_image.mp hu with ⟨g, hg, rfl⟩
              rcases Finset.mem_filter.mp hg with ⟨hgV, hgW⟩; rw [hi0E] at hgW
              rcases Finset.mem_filter.mp hgV with ⟨hgG, hgPl, _⟩
              have hG := (Finset.mem_filter.mp hgG).2; have hR : g ⟨0, by omega⟩ = r.root := hG.2.1
              exact Finset.mem_inter.mpr ⟨hgPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hPl0, hPl0']),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 (by have h1 := (hG.2.2.2.2.1 ⟨0, by omega⟩).1; change Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) at h1; rwa [hR, hgW] at h1)).2.1⟩⟩
            have hC2 : (V₀_pin.card : ℝ) ≤ 2 := by
              rw [← Finset.card_image_of_injOn hInj1]; exact_mod_cast le_trans (Finset.card_le_card hImg1) (card_placed_inter_primLinePts_le_two hInv hwr)
            have hGe1 : (1 : ℝ) ≤ ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
                ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩))) := by
              have h1 := mul_le_mul_of_nonneg_left hFl0Ge (mul_nonneg (show 0 ≤ (m_micro : ℝ) / (RB2 : ℝ) by positivity) (mul_nonneg (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) from (Real.exp_pos _).le)))
              have h2 : ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩))) *
                  (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
                  (((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩))) / ((m_micro : ℝ) * (RB2 : ℝ))) * Real.log (n : ℝ) := by
                field_simp [hnPos.ne', hmPos.ne', hRB2Pos.ne'] <;> ring
              have hF1 : 1 ≤ ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩))) / ((m_micro : ℝ) * (RB2 : ℝ)) :=
                (one_le_div (mul_pos hmPos hRB2Pos)).mpr hNQ2
              nlinarith
            change (V₀_pin.card : ℝ) ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
              ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
            linarith
        | false =>
          -- Both slots 1 and 2 are OPEN!
          obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_false r₀ rfl hPl0
          have hPl0' : r.template.midPlaced 0 = false := hPl0
          rw [hPlS, hOpS, Finset.prod_empty, one_mul, Finset.prod_pair (fun h => by have hV : (1 : ℕ) = 2 := congrArg Fin.val h; omega)]
          have hOp1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
            by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (1 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show 1 % 2 = 1 by decide)]; exact hPl0
          have hLive1 := hLiveOp ⟨1, by omega⟩ hOp1
          have hNQ1 := hNQGeMR ⟨1, by omega⟩ hOp1
          -- Count the unpinned open slot `iOther ∈ {1, 2} \ {i0}` via `open_primLinePts_inter_region_le` (`≤ 64 * (n / RB2) * qSl(other)`)!
          let iO : Fin (2 * (r₀.len.1 + 1) + 1) := if i0.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
          have hiONe : iO ≠ i0 := by
            dsimp [iO]; rcases hi12 with h1 | h2
            · simp [i0, r₀, stkResDepth1Prefix, h1, Fin.ext_iff]
            · simp [i0, r₀, stkResDepth1Prefix, h2, Fin.ext_iff]; omega
          have hInjO : Set.InjOn (fun g : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => g iO) (V₀_pin : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
            have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.1
            have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).2.2.1
            have hW1 := (Finset.mem_filter.mp hf₁).2; have hW2 := (Finset.mem_filter.mp hf₂).2
            funext x; rcases (by have := x.2; dsimp [r₀, stkResDepth1Prefix] at this; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
            · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]; exact hR1.trans hR2.symm
            · rcases hi12 with h1 | h2
              · rw [show x = i0 from Fin.ext (by simp [i0, r₀, stkResDepth1Prefix, h1, hx])]; exact hW1.trans hW2.symm
              · rw [show x = iO from Fin.ext (by simp [iO, i0, r₀, stkResDepth1Prefix, h2, hx])]; exact hEq
            · rcases hi12 with h1 | h2
              · rw [show x = iO from Fin.ext (by simp [iO, i0, r₀, stkResDepth1Prefix, h1, hx])]; exact hEq
              · rw [show x = i0 from Fin.ext (by simp [i0, r₀, stkResDepth1Prefix, h2, hx])]; exact hW1.trans hW2.symm
          have hImgO : V₀_pin.image (fun g => g iO) ⊆
              st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r₀.template.region iO) := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
            rcases Finset.mem_filter.mp hg with ⟨hgV, hgW⟩
            rcases Finset.mem_filter.mp hgV with ⟨hgG, _, hgOp⟩
            have hG := (Finset.mem_filter.mp hgG).2; have hR : g ⟨0, by omega⟩ = r.root := hG.2.1
            have hiO0 : iO.1 ≠ 0 := by dsimp [iO, r₀, stkResDepth1Prefix]; split_ifs <;> decide
            have hOpO := (hgOp iO hiO0 (by dsimp [iO]; split_ifs <;> simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hPl0, hPl0'])).1
            have hCol : Collinear (toZ r.root) (toZ w) (toZ (g iO)) := by
              have h1 : Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1; rw [hR] at h1
              rcases hi12 with h1' | h2'
              · have hE0 : i0 = ⟨1, by omega⟩ := Fin.ext h1'; have hEO : iO = ⟨2, by omega⟩ := by simp [iO, i0, h1']
                rw [hE0] at hgW; rw [hEO]; rwa [← hgW]
              · have hE0 : i0 = ⟨2, by omega⟩ := Fin.ext h2'; have hEO : iO = ⟨1, by omega⟩ := by simp [iO, i0, h2']
                rw [hE0] at hgW; rw [hEO]; rw [← hgW]; exact (collinear_symm_123 h1).2.1
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOpO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩, hG.2.2.1 iO hiO0⟩
          have hLiveO : paperRefinedCellIsLive p.R0 (band3RegionResCell (r₀.template.region iO)) ∧
              j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₀.template.region iO)) := by
            dsimp [iO, r₀, stkResDepth1Prefix]; split_ifs; exact hLive2; exact hLive1
          have hOB := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hwr hHtRW (r₀.template.region iO) hLiveO.1 hLiveO.2).1
          have hOBLe : ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r₀.template.region iO)).card : ℝ) ≤
              64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iO)) := by
            refine le_trans hOB ?_; split_ifs
            · have hD : (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) ≤ (n : ℝ) / (RB2 : ℝ) :=
                div_le_div_of_nonneg_left hnPos.le hRB2Pos (by nlinarith)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) (Real.exp_pos _).le
            · exact le_rfl
          have hCardO : (V₀_pin.card : ℝ) ≤
              64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iO)) := by
            rw [← Finset.card_image_of_injOn hInjO]; exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgO)) hOBLe
          -- Compare `(n / RB2) * qSl(iO)` against `(m_micro / RB2) * G_floor(r₀) * qSl(1) * qSl(2)` using `n * qSl(i0) ≥ m_micro * RB2 ≥ m_micro`!
          have hNQi0 : (m_micro : ℝ) ≤ (n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) := by
            rcases hi12 with h1 | h2
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1]; exact le_trans (by nlinarith) hNQ1
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2]; exact le_trans (by nlinarith) hNQ2
          have hFac : (n : ℝ) / (RB2 : ℝ) ≤ ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) := by
            have h1 := mul_le_mul_of_nonneg_left hFl0Ge (mul_nonneg (show 0 ≤ (m_micro : ℝ) / (RB2 : ℝ) by positivity) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) from (Real.exp_pos _).le))
            have h2 : ((m_micro : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) *
                (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
                ((n : ℝ) / (RB2 : ℝ)) * ((((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0))) / (m_micro : ℝ)) * Real.log (n : ℝ)) := by
              field_simp [hmPos.ne', hRB2Pos.ne'] <;> ring
            have hF1 : 1 ≤ ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0))) / (m_micro : ℝ) :=
              (one_le_div hmPos).mpr hNQi0
            have h3 : (n : ℝ) / (RB2 : ℝ) ≤ ((n : ℝ) / (RB2 : ℝ)) * ((((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0))) / (m_micro : ℝ)) * Real.log (n : ℝ)) :=
              le_mul_of_one_le_right (by positivity) (by nlinarith)
            linarith
          have hProd12 : concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iO)) =
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region ⟨1, by omega⟩)) *
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region ⟨2, by omega⟩)) := by
            rcases hi12 with h1 | h2
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1, show iO = ⟨2, by omega⟩ from by simp [iO, i0, h1]]
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2, show iO = ⟨1, by omega⟩ from by simp [iO, i0, h2]]; ring
          have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 64)) (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iO)) from (Real.exp_pos _).le)
          calc (V₀_pin.card : ℝ) ≤ _ := hCardO
            _ ≤ 64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
                  (concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) *
                   concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iO))) := by linarith
            _ = _ := by rw [hProd12]
    -- Now multiply `|V₀_pin|` by the free length-`L` macro suffix bound via `card_walk_pin_simple_le`!
    have hFibT : ∀ g₀ ∈ V₀_pin, ((F.filter fun f => proj0 f = g₀).card : ℝ) ≤
        C_w ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i := fun g₀ hg₀ => by
      have hg₀V := (Finset.mem_filter.mp hg₀).1
      have hyNotPl : g₀ ⟨2, by omega⟩ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj ((Finset.mem_filter.mp hg₀V).2.2 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1
      have hSuf := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
        L (g₀ ⟨2, by omega⟩) hyNotPl P_tail ∅ reg_tail hLiveTail (fun _ => g₀ ⟨2, by omega⟩)
      simp only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hSuf
      have hInjF : Set.InjOn projT ((F.filter fun f => proj0 f = g₀) : Set _) :=
        (hInjTail g₀).mono fun f hf => by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf) with ⟨hfF, hP0⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfF).1, hP0⟩)
      have hImg : (F.filter fun f => proj0 f = g₀).image projT ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (g₀ ⟨2, by omega⟩) reg_tail).filter fun s =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hP0⟩
        have hM := hProjTMem f (Finset.mem_filter.mp hfF).1; rwa [hP0] at hM
      rw [← Finset.card_image_of_injOn hInjF]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun s hs => finset_mem_filter_mk (finset_mem_filter_val (hImg hs)))) hSuf
    have hDec : (F.card : ℝ) = ∑ g₀ ∈ V₀_pin, ((F.filter fun f => proj0 f = g₀).card : ℝ) := by
      have hNat : F.card = ∑ g₀ ∈ V₀_pin, (F.filter fun f => proj0 f = g₀).card :=
        Finset.card_eq_sum_card_fiberwise (f := proj0) (s := F) (t := V₀_pin) (fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfV, hfW⟩
          exact Finset.mem_filter.mpr ⟨hProj0Mem f hfV, hfW⟩)
      exact_mod_cast hNat
    have hFlStep : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L =
        stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
      unfold stkResGeoFloor StkResIdx.pathLen
      have hLen0 : r₀.len.1 = 0 := rfl
      dsimp only [L]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hLen0, pow_zero, mul_one]
      · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
    have hFlLeNum : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      le_trans (stkResGeoFloor_le_geoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
        (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
    have hPowLe : C_w ^ L ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (le_of_lt r.len.2)
    have hWR0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hDec]
    calc _ ≤ (V₀_pin.card : ℝ) * (C_w ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFibT
      _ ≤ (64 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
            ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))))) *
            (C_w ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) :=
            mul_le_mul_of_nonneg_right hV0Pin (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      _ = (64 * C_w ^ L) * ((m_micro : ℝ) / (RB2 : ℝ)) *
            (stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L) *
            (((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
              (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
             (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i)) := by ring
      _ = (64 * C_w ^ L) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r *
            ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))) := by
            rw [hFlStep, hProdSplit]
      _ ≤ C_pt_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            unfold stkResVScale
            have hCLe : 64 * C_w ^ L ≤ C_pt_stk := by
              dsimp [C_pt_stk]; have h1 := mul_le_mul_of_nonneg_left hPowLe (by norm_num : (0 : ℝ) ≤ 64)
              nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C_w) p.Mstk]
            have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCLe (by positivity : 0 ≤ (m_micro : ℝ) / (RB2 : ℝ)))
              hFlLeNum (stkResGeoFloor_pos hn3 r).le (by dsimp [C_pt_stk]; positivity)
            have hM2 := mul_le_mul_of_nonneg_right hM hWR0
            linarith

/-- Helper: exact conversion between `∏ i ∈ walkFreeSlots ∅, slotWtAt ... P_r r.template.region i`
    and `(∏ nonRootPlacedSlots, 1/n) * (∏ nonRootOpenSlots, qSl)` for `P_r := placedMids`! -/
private lemma stkRes_prod_slotWtAt_eq {n M_dir RB2 m_micro D₀ M_stk j : ℕ} (hn : 0 < n)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) :
    let P_r : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    (∏ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)),
      slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region i) =
    (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
    (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
  intro P_r
  have hDisj : Disjoint r.template.nonRootPlacedSlots r.template.nonRootOpenSlots :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [ha] at hb; cases hb
  have hUn : walkFreeSlots (∅ : Finset (Fin (r.len.1 + 1))) = r.template.nonRootPlacedSlots ∪ r.template.nonRootOpenSlots := by
    ext i
    simp only [walkFreeSlots, Finset.mem_union, Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    cases r.template.isPlaced i <;> simp
  let fWt : Fin (2 * (r.len.1 + 1) + 1) → ℝ := fun i =>
    slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region i
  change (∏ i ∈ walkFreeSlots (∅ : Finset (Fin (r.len.1 + 1))), fWt i) = _
  rw [hUn, Finset.prod_union hDisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    dsimp only [fWt]; unfold slotWtAt; rw [if_pos]
    unfold Band3PathTemplateRes.isPlaced at hP
    split_ifs at hP with hO
    · exact ⟨⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, Fin.ext (by simp [midSlot]; omega)⟩
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    dsimp only [fWt]; unfold slotWtAt; rw [if_neg]
    rintro ⟨t, ht, rfl⟩
    unfold Band3PathTemplateRes.isPlaced at hO
    rw [dif_pos (show (midSlot t).1 % 2 = 1 by simp [midSlot])] at hO
    have htEq : (⟨(midSlot t).1 / 2, by change (2 * t.1 + 1) / 2 < r.len.1 + 1; have h := t.2; unfold StkResIdx.pathLen at h; omega⟩ : Fin (r.len.1 + 1)) = t :=
      Fin.ext (by change (2 * t.1 + 1) / 2 = t.1; omega)
    rw [htEq, (Finset.mem_filter.mp ht).2] at hO; cases hO

/-- **SHARP `1 / RB2` BAND-1 LINE PINNING FOR `StkResIdx` (`stkRes_sharp_band1_pin_le`)**:
    Wraps `card_stkBase_band1_pin_le` cleanly using `m_micro² * RB2 ≤ n^{0.955 ε₀}`! -/
theorem stkRes_sharp_band1_pin_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicro2RB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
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
    (hNotRet : ¬ stkResRetired r j st)
    (iStar : Fin (2 * (r.len.1 + 1) + 1)) (hiOp : iStar ∈ r.template.nonRootOpenSlots)
    (l : PaperBand1LineIdx n certScheduleBaseActual.R0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f =>
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
      C_w ^ p.Mstk * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn C_w
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  let P_r : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
  have hRootNotPl : r.root ∉ st.placed := fun h => hNotRet (Or.inl h)
  have hi0 : iStar.1 ≠ 0 := (Finset.mem_filter.mp hiOp).2
  have hiNotP : ¬ ∃ t ∈ P_r, iStar = midSlot t := by
    rintro ⟨t, ht, rfl⟩
    have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
    have hO' : r.template.isPlaced (midSlot (⟨t.1, t.2⟩ : Fin (r.len.1 + 1))) = false := hO
    rw [Band3PathTemplateRes.isPlaced_midSlot] at hO'
    exact absurd ((Finset.mem_filter.mp ht).2.symm.trans hO') (by decide)
  have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ t ∈ P_r, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNP => by
    have hiOp' : (⟨i.1, i.2⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
      simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (Finset.mem_filter.mp hi).2.1⟩
      unfold Band3PathTemplateRes.isPlaced; dsimp only
      by_cases hOdd : i.1 % 2 = 1
      · rw [dif_pos hOdd]
        cases hM : r.template.midPlaced ⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen at this; omega⟩
        · rfl
        · exfalso; exact hNP ⟨⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen at this ⊢; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, Fin.ext (by simp [midSlot]; omega)⟩
      · rw [dif_neg hOdd]
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hiOp', Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hB1 := card_stkBase_band1_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1
    hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r hRootNotPl P_r iStar hi0 hiNotP hLive l
  dsimp only at hB1; rw [stkRes_prod_slotWtAt_eq hn r] at hB1
  have hSub : ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f =>
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept) ⊆
      (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧
        f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfV, hfL⟩
    rcases Finset.mem_filter.mp hfV with ⟨hfG, hfPl, hfOp⟩
    refine Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hfL⟩
    have hi0' := (Finset.mem_filter.mp hi).2.1
    unfold IsSlotActiveAt; split_ifs with hIn
    · rcases hIn with ⟨t, ht, rfl⟩
      exact hfPl (midSlot t) hi0' (by have h := Band3PathTemplateRes.isPlaced_midSlot r.template ⟨t.1, t.2⟩; exact h.trans (Finset.mem_filter.mp ht).2)
    · refine (hfOp i hi0' ?_).1
      unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
      · by_contra hT; have hEq : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ = true := by cases hM : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ <;> simp [hM] at hT ⊢
        exact hIn ⟨⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, Fin.ext (by simp [midSlot]; omega)⟩
      · rfl
  have hSave : (m_micro : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
    have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
    rw [show ((m_micro : ℝ) ^ 2 * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹) * (RB2 : ℝ) =
        ((m_micro : ℝ) ^ 2 * (RB2 : ℝ)) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) by ring, div_le_one hPos]
    exact hMicro2RB2Eps
  have hPowLe : C_w ^ r.pathLen ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 r.len.2
  have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r ≤
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
    le_trans (stkResGeoFloor_le_geoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
      (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
  have hW0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hB1) ?_
  unfold stkResVScale
  have h1 := mul_le_mul hPowLe hSave (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hFlLe (stkResGeoFloor_pos hn3 r).le (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2 hW0
  linarith

set_option maxHeartbeats 3200000 in
/-- **SHARP `m_micro / RB2` GEOMETRIC-BLOCKING BOUND FOR `IsGoodStkIdx` (`stkRes_sharp_geomBlocked_le`)**:
    For ANY `IsGoodStkIdx r`, `¬ stkResRetired r j st`, open slot `iStar ∈ r.template.nonRootOpenSlots`,
    and `w ≠ r.root` (`w ∉ st.placed`),
    ```
      |{f ∈ stkResValidSet r st | f iStar ∈ geometricBlocked st.placed w}|
        ≤ C_gb_stk * (m_micro / RB2) * stkResVScale r j
    ```
    (ZERO `m_micro²` blowup — directly powers sharp `m_micro / RB2` jump caps and quadratic variation)! -/
theorem stkRes_sharp_geomBlocked_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmLeRB2 : m_micro ≤ RB2) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicroRB2Eps : (m_micro : ℝ) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0))
    (hMicro2RB2SqEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last j)).openSet (pref (Fin.last j)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hjN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (pref (Fin.last j)))
    (hD1Bd : stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (stkResDepth1Prefix r) (pref (Fin.last j)) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk (stkResDepth1Prefix r) j)
    (iStar : Fin (2 * (r.len.1 + 1) + 1)) (hiOp : iStar ∈ r.template.nonRootOpenSlots)
    (w : Fin n × Fin n) (hwNeRoot : w ≠ r.root) (hwNotPl : w ∉ (pref (Fin.last j)).placed) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_gb_stk : ℝ := (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk
    (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f =>
        f iStar ∈ geometricBlocked st.placed w).card : ℝ) ≤
      C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn st D K_ref C_w C_gbT C_gb_stk
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hmPos : (0 : ℝ) < (m_micro : ℝ) := Nat.cast_pos.mpr hm
  have hmGe1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hmLeRB2R : (m_micro : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hmLeRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgbT0 : 0 ≤ C_gbT := by dsimp [C_gbT]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hRB2EpsSave : (RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
    have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
    rw [show (RB2 : ℝ) * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹ * (RB2 : ℝ) =
        ((RB2 : ℝ) ^ 2) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) by ring, div_le_one hPos]
    have hM2 : (1 : ℝ) ≤ (m_micro : ℝ) ^ 2 := one_le_pow₀ hmGe1
    nlinarith [sq_nonneg (RB2 : ℝ)]
  have hMic2RB2Save : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
    rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
    have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
    rw [show ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹) * (RB2 : ℝ) =
        (((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 2)) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) by ring, div_le_one hPos]
    exact hMicro2RB2SqEps
  have hLiveOp : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    by_contra hBad; push Not at hBad
    exact hNotRet (Or.inr ⟨i, hi, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  let V := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st
  let F := V.filter fun f => f iStar ∈ geometricBlocked st.placed w
  let r₀ := stkResDepth1Prefix r
  let V₀ := stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ st
  let L := r.len.1
  let P_tail : Finset (Fin L) := Finset.univ.filter fun t => r.template.midPlaced ⟨t.1 + 1, by have := t.2; omega⟩ = true
  let reg_tail : Fin (2 * L + 1) → Band3RegionRes p.R0 M_dir m_micro D₀ := fun i => r.template.region ⟨2 + i.1, by have := i.2; omega⟩
  have hLiveTail : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), ¬ (∃ t ∈ P_tail, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail i)) := fun i hi hNP => by
    have hi0 := (Finset.mem_filter.mp hi).2.1
    refine hLiveOp ⟨2 + i.1, by have := i.2; omega⟩ (by
      simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, show 2 + i.1 ≠ 0 by omega⟩
      unfold Band3PathTemplateRes.isPlaced; dsimp only
      by_cases hOdd : (2 + i.1) % 2 = 1
      · rw [dif_pos hOdd]
        cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
        · rfl
        · exfalso; exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
            Fin.ext (by simp [midSlot]; omega)⟩
      · rw [dif_neg hOdd])
  -- Shared product split (`wt(r₀) * wt(tail) = wt(r)`):
  have hProdSplit :
      ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
       (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) *
      (∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) =
      (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
    let P_r : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    let P_0 : Finset (Fin r₀.pathLen) := Finset.univ.filter fun t => r₀.template.midPlaced t = true
    rw [← stkRes_prod_slotWtAt_eq hn r, ← stkRes_prod_slotWtAt_eq hn r₀]
    let e0 : Fin (2 * r₀.pathLen + 1) ↪ Fin (2 * r.pathLen + 1) :=
      ⟨fun i => ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix, StkResIdx.pathLen] at this ⊢; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eT : Fin (2 * L + 1) ↪ Fin (2 * r.pathLen + 1) :=
      ⟨fun i => ⟨2 + i.1, by have := i.2; unfold StkResIdx.pathLen; omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hU : walkFreeSlots (∅ : Finset (Fin r.pathLen)) =
        (walkFreeSlots (∅ : Finset (Fin r₀.pathLen))).map e0 ∪ (walkFreeSlots (∅ : Finset (Fin L))).map eT := by
      ext i; simp only [Finset.mem_union, Finset.mem_map, walkFreeSlots, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · intro hi0; by_cases h3 : i.1 < 3
        · exact Or.inl ⟨⟨i.1, by change i.1 < 3; exact h3⟩, hi0, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.1 - 2, by have := i.2; dsimp only [L]; unfold StkResIdx.pathLen at this; omega⟩, show i.1 - 2 ≠ 0 by omega, Fin.ext (by change 2 + (i.1 - 2) = i.1; omega)⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ha
        · change 2 + a.1 ≠ 0; omega
    have hD : Disjoint ((walkFreeSlots (∅ : Finset (Fin r₀.pathLen))).map e0) ((walkFreeSlots (∅ : Finset (Fin L))).map eT) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb, hEq⟩
      have hEqV := congrArg Fin.val hEq; change 2 + b.1 = a.1 at hEqV
      have ha : a.1 < 3 := a.2; have hb0 := (Finset.mem_filter.mp hb).2.1; omega
    rw [hU, Finset.prod_union hD, Finset.prod_map, Finset.prod_map]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_; unfold slotWtAt; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl); constructor
      · rintro ⟨t, ht, rfl⟩
        have ht0 : t = ⟨0, by change 0 < 1; omega⟩ := Fin.ext (by dsimp; have : t.1 < 1 := t.2; omega)
        rw [ht0] at ht
        exact ⟨⟨0, by unfold StkResIdx.pathLen; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
          Fin.ext (by change (midSlot t).1 = 2 * 0 + 1; rw [ht0]; rfl)⟩
      · rintro ⟨t, ht, hEq⟩
        have hV : i.1 = 2 * t.1 + 1 := by have h := congrArg Fin.val hEq; change i.1 = (midSlot t).1 at h; simpa [midSlot] using h
        have ht0 : t.1 = 0 := by have : i.1 < 3 := i.2; omega
        have htEq : (⟨0, by unfold StkResIdx.pathLen; omega⟩ : Fin r.pathLen) = t := Fin.ext ht0.symm
        rw [← htEq] at ht
        exact ⟨⟨0, by change 0 < 1; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Fin.ext (by simp [midSlot]; omega)⟩
    · refine Finset.prod_congr rfl fun i _ => ?_; unfold slotWtAt; refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl); constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1 + 1, by have := t.2; dsimp only [L] at this; unfold StkResIdx.pathLen; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Fin.ext (by change 2 + (midSlot t).1 = 2 * (t.1 + 1) + 1; simp [midSlot]; omega)⟩
      · rintro ⟨t, ht, hEq⟩
        have hV : 2 + i.1 = 2 * t.1 + 1 := by have h := congrArg Fin.val hEq; change 2 + i.1 = (midSlot t).1 at h; simpa [midSlot] using h
        have ht1 : 1 ≤ t.1 := by omega
        have htEq : (⟨t.1 - 1 + 1, by have := t.2; unfold StkResIdx.pathLen at *; omega⟩ : Fin r.pathLen) = t := Fin.ext (by dsimp; omega)
        exact ⟨⟨t.1 - 1, by have := t.2; dsimp only [L]; unfold StkResIdx.pathLen at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hMt := (Finset.mem_filter.mp ht).2; rw [← htEq] at hMt; exact hMt⟩, Fin.ext (by simp [midSlot]; omega)⟩
  let proj0 : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n) :=
    fun f i => f ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩
  let projT : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * L + 1) → Fin n × Fin n) := fun f i => f ⟨2 + i.1, by have := i.2; omega⟩
  have hProj0Mem : ∀ f ∈ V, proj0 f ∈ V₀ := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hPl, hOp⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRt, hRg, hB1, hTr, _⟩
    dsimp only [V₀, stkResValidSet, stkGeoRealizationsRes]
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
      hRt, fun i hi0 => hRg ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0,
      fun a b hab => hB1 _ _ (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
      fun t => by rw [show t = ⟨0, by omega⟩ from Fin.ext (by dsimp; have ht := t.2; dsimp [r₀, stkResDepth1Prefix] at ht; omega)]; exact hTr ⟨0, by omega⟩,
      fun t₁ t₂ hne => absurd (Fin.ext (by have h1 := t₁.2; have h2 := t₂.2; dsimp [r₀, stkResDepth1Prefix] at h1 h2; omega : t₁.1 = t₂.1)) hne⟩,
      ⟨fun i hi0 hP => hPl ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0 (by
        unfold Band3PathTemplateRes.isPlaced at hP ⊢; dsimp only at hP ⊢
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd] at hP ⊢
          have hEq : (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)
          rw [hEq]; exact hP
        · rw [dif_neg hOdd] at hP; cases hP),
      fun i hi0 hO => hOp ⟨i.1, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ hi0 (by
        unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only at hO ⊢
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd] at hO ⊢
          have hEq : (⟨i.1 / 2, by have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega⟩ : Fin (r.len.1 + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; have := i.2; dsimp [r₀, stkResDepth1Prefix] at this; omega)
          rw [hEq]; exact hO
        · rw [dif_neg hOdd])⟩⟩
  have hProjTMem : ∀ f ∈ V, projT f ∈ (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (proj0 f ⟨2, by omega⟩) reg_tail).filter fun s =>
      ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i) := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, hPl, hOp⟩
    rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hRg, _, hTr, hDist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega), rfl,
      fun i hi0 => hRg ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega),
      fun t => by
        have hT := hTr ⟨t.1 + 1, by have := t.2; omega⟩
        have e1 : (⟨2 + (spineSlot t.castSucc).1, by have := (spineSlot t.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            midSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)) := Fin.ext (by simp [midSlot]; omega)
        have e3 : (⟨2 + (spineSlot t.succ).1, by have := (spineSlot t.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨t.1 + 1, by have := t.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3]; exact hT,
      fun j₁ j₂ hne => by
        have hD := hDist ⟨j₁.1 + 1, by have := j₁.2; omega⟩ ⟨j₂.1 + 1, by have := j₂.2; omega⟩
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have e1 : (⟨2 + (spineSlot j₁.castSucc).1, by have := (spineSlot j₁.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e2 : (⟨2 + (spineSlot j₁.succ).1, by have := (spineSlot j₁.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₁.1 + 1, by have := j₁.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        have e3 : (⟨2 + (spineSlot j₂.castSucc).1, by have := (spineSlot j₂.castSucc).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).castSucc := Fin.ext (by simp [spineSlot]; omega)
        have e4 : (⟨2 + (spineSlot j₂.succ).1, by have := (spineSlot j₂.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) =
            spineSlot (⟨j₂.1 + 1, by have := j₂.2; omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by simp [spineSlot]; omega)
        dsimp only [projT]; rw [e1, e2, e3, e4]; exact hD⟩,
      fun i hi => ?_⟩
    have hi0 := (Finset.mem_filter.mp hi).2.1
    unfold IsSlotActiveAt; split_ifs with hIn
    · rcases hIn with ⟨t, ht, rfl⟩
      exact hPl ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ (show 2 + (midSlot t).1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced
        simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega]
        exact (Finset.mem_filter.mp ht).2)
    · exact (hOp ⟨2 + i.1, by have := i.2; omega⟩ (show 2 + i.1 ≠ 0 by omega) (by
        unfold Band3PathTemplateRes.isPlaced; dsimp only
        by_cases hOdd : (2 + i.1) % 2 = 1
        · rw [dif_pos hOdd]
          cases hM : r.template.midPlaced ⟨(2 + i.1) / 2, by have := i.2; omega⟩
          · rfl
          · exfalso; exact hIn ⟨⟨i.1 / 2, by have := i.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [show (⟨i.1 / 2 + 1, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) = ⟨(2 + i.1) / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]; exact hM⟩,
              Fin.ext (by simp [midSlot]; omega)⟩
        · rw [dif_neg hOdd])).1
  have hInjTail : ∀ g₀ : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n, Set.InjOn projT (V.filter fun f => proj0 f = g₀ : Set _) := fun g₀ f₁ hf₁ f₂ hf₂ hEq => by
    have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
    funext i; by_cases h3 : i.1 < 3
    · exact congrFun (hP1.trans hP2.symm) ⟨i.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩
    · have := congrFun hEq ⟨i.1 - 2, by have := i.2; omega⟩; dsimp [projT] at this
      convert this using 2 <;> exact Fin.ext (by dsimp; omega)
  by_cases hiGe3 : 3 ≤ iStar.1
  · -- **CASE 1 (`iStar.1 ≥ 3`)**: split `F` into `f (2*(jS+1)) = w` (handled by `stkRes_sharp_point_pin_le`!) and `f (2*(jS+1)) ≠ w` (handled by `card_macro_walk_edgePred_le`!)!
    have hLen : 1 ≤ r.len.1 := by have := iStar.2; omega
    set i' := iStar.1 - 2
    set jS : Fin L := ⟨(i' - 1) / 2, by have := iStar.2; omega⟩
    let iAnchor : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 + (spineSlot jS.castSucc).1, by have := (spineSlot jS.castSucc).2; omega⟩
    have hiAnch0 : iAnchor.1 ≠ 0 := by dsimp [iAnchor]; omega
    have hSplitW : F ⊆ (V.filter fun f => f iAnchor = w) ∪ (F.filter fun f => f iAnchor ≠ w) := fun f hf => by
      by_cases hEq : f iAnchor = w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hEq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hEq⟩)
    have hPartEqW := stkRes_sharp_point_pin_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps
      hCstk1 hCstkAll hInv hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r hGood hNotRet hD1Bd iAnchor hiAnch0 w
    let F_ne := F.filter fun f => f iAnchor ≠ w
    let edgePred : (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) → Prop :=
      fun a pr => a ≠ w ∧ (if i' % 2 = 1 then pr.1 else pr.2) ∈ geometricBlocked st.placed w
    have hEdgeBd : ∀ a : Fin n × Fin n, a ∉ st.placed →
        ((((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_tail (midSlot jS) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) ∧
            edgePred a pr).card : ℝ)) ≤
          (4096 + C_gbT) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) := fun a _ => by
      set E := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
        pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
        RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_tail (midSlot jS) pr.1 ∧
        pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) ∧
        pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) ∧ edgePred a pr
      by_cases hEmp : E = ∅
      · rw [hEmp, Finset.card_empty, Nat.cast_zero]
        have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS)).le
        have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ)).le; positivity
      · obtain ⟨pr₀, hpr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
        have haw : a ≠ w := (Finset.mem_filter.mp hpr₀).2.2.2.2.2.2.2.2.2.1
        have hMacMid : (reg_tail (midSlot jS)).1.isRight = false := by
          have h : (reg_tail (midSlot jS)).1.isLeft = true :=
            (hGood.1 ⟨2 + (midSlot jS).1, by have := (midSlot jS).2; dsimp only [L] at this; unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 + (midSlot jS).1 by simp [midSlot]; omega)).1
          cases hR : (reg_tail (midSlot jS)).1 <;> simp [hR] at h ⊢
        have hMacEnd : (reg_tail (spineSlot jS.succ)).1.isRight = false := by
          have h : (reg_tail (spineSlot jS.succ)).1.isLeft = true :=
            (hGood.1 ⟨2 + (spineSlot jS.succ).1, by have := (spineSlot jS.succ).2; dsimp only [L] at this; unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 + (spineSlot jS.succ).1 by simp [spineSlot]; omega)).1
          cases hR : (reg_tail (spineSlot jS.succ)).1 <;> simp [hR] at h ⊢
        have hLiveEnd : paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail (spineSlot jS.succ))) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail (spineSlot jS.succ))) :=
          hLiveTail (spineSlot jS.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
            (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
        have hEndWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) =
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) := by
          unfold slotWtAt; rw [if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)]
        -- Split `E` into `E_col` (`Collinear a w pr.2`, i.e., triple lies on `primLinePts a w`) and `E_nc` (`¬ Collinear a w pr.2`)!
        let E_col := E.filter fun pr => Collinear (toZ a) (toZ w) (toZ pr.2)
        let E_nc := E.filter fun pr => ¬ Collinear (toZ a) (toZ w) (toZ pr.2)
        have hEU : E ⊆ E_col ∪ E_nc := fun pr hpr => by
          by_cases hC : Collinear (toZ a) (toZ w) (toZ pr.2)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, hC⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, hC⟩)
        -- (1) `E_col`: both `pr.1, pr.2 ∈ primLinePts a w` with `RB2 < bdyLineHeight (a, w)`!
        have hEColBd : (E_col.card : ℝ) ≤ 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) := by
          by_cases hCE : E_col = ∅
          · rw [hCE, Finset.card_empty, Nat.cast_zero]
            have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS)).le
            have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ)).le; positivity
          · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hCE
            rcases Finset.mem_filter.mp hp0 with ⟨hp0E, hp0C⟩
            rcases (Finset.mem_filter.mp hp0E).2 with ⟨_, h2a, _, _, hHt0, _, _, _, _⟩
            have hHtAW : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (a.1.1 : ℤ), (w.2.1 : ℤ) - (a.2.1 : ℤ))) := by
              have hHt : bdyLineHeight (a, w) = bdyLineHeight (a, p0.2) := by
                unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear haw h2a.symm hp0C
              change RB2 < bdyLineHeight (a, w); rwa [hHt]
            have hCol1 : ∀ pr ∈ E_col, Collinear (toZ a) (toZ w) (toZ pr.1) := fun pr hpr => by
              rcases Finset.mem_filter.mp hpr with ⟨hprE, hC2⟩
              rcases (Finset.mem_filter.mp hprE).2 with ⟨_, h2a', _, hCol, _, _, _, _, _⟩
              exact collinear_trans_12 (fun h => h2a' (toZ_injective h).symm)
                (collinear_symm_123 hC2).2.1 (collinear_symm_123 hCol).2.1
            have hOB2 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy haw hHtAW (reg_tail (spineSlot jS.succ)) hLiveEnd.1 hLiveEnd.2).1
            rw [if_neg (by simp [hMacEnd])] at hOB2
            rw [hEndWt]
            by_cases hPlM : ∃ t ∈ P_tail, midSlot jS = midSlot t
            · have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) = (1 : ℝ) / (n : ℝ) := by unfold slotWtAt; rw [if_pos hPlM]
              rw [hMidWt]
              have hSubP : E_col ⊆ (st.placed ∩ primLinePts a w) ×ˢ (st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ))) := fun pr hpr => by
                have hC1 := hCol1 pr hpr
                rcases Finset.mem_filter.mp hpr with ⟨hprE, hC2⟩
                rcases (Finset.mem_filter.mp hprE).2 with ⟨_, _, _, _, _, hAct1, _, h2In, _⟩
                unfold IsSlotActiveAt at hAct1; rw [if_pos hPlM] at hAct1
                exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩,
                  Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2In).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, (Finset.mem_inter.mp h2In).2⟩⟩
              have h1 : (E_col.card : ℝ) ≤ 2 * (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) := by
                have hC : (E_col.card : ℝ) ≤ ((st.placed ∩ primLinePts a w).card : ℝ) *
                    ((st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ))).card : ℝ) := by
                  exact_mod_cast le_trans (Finset.card_le_card hSubP) (by rw [Finset.card_product])
                exact le_trans hC (mul_le_mul (by exact_mod_cast card_placed_inter_primLinePts_le_two hInv haw) hOB2 (Nat.cast_nonneg _) (by norm_num))
              have hEq : 4096 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) =
                  (4096 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) * Real.log (n : ℝ) := by
                field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
              rw [hEq]; nlinarith [show 0 ≤ ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) from mul_nonneg (by positivity) (Real.exp_pos _).le]
            · have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) =
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) := by unfold slotWtAt; rw [if_neg hPlM]
              rw [hMidWt]
              have hLiveMid := hLiveTail (midSlot jS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hPlM
              have hOB1 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
                hMomMicro hMomBdy haw hHtAW (reg_tail (midSlot jS)) hLiveMid.1 hLiveMid.2).1
              rw [if_neg (by simp [hMacMid])] at hOB1
              have hSubP : E_col ⊆
                  (st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS))) ×ˢ
                  (st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ))) := fun pr hpr => by
                have hC1 := hCol1 pr hpr
                rcases Finset.mem_filter.mp hpr with ⟨hprE, hC2⟩
                rcases (Finset.mem_filter.mp hprE).2 with ⟨_, _, _, _, _, hAct1, hReg1, h2In, _⟩
                unfold IsSlotActiveAt at hAct1; rw [if_neg hPlM] at hAct1
                exact Finset.mem_product.mpr
                  ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩⟩, hReg1⟩,
                   Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2In).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩, (Finset.mem_inter.mp h2In).2⟩⟩
              have h1 : (E_col.card : ℝ) ≤
                  (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS)))) *
                  (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) := by
                have hC : (E_col.card : ℝ) ≤
                    ((st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS))).card : ℝ) *
                    ((st.openSet ∩ primLinePts a w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ))).card : ℝ) := by
                  exact_mod_cast le_trans (Finset.card_le_card hSubP) (by rw [Finset.card_product])
                exact le_trans hC (mul_le_mul hOB1 hOB2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
              have hRB2Sq : (1 : ℝ) / (RB2 : ℝ) ^ 2 ≤ (1 : ℝ) / (RB2 : ℝ) := by rw [div_le_div_iff₀ (sq_pos_of_pos hRB2Pos) hRB2Pos]; nlinarith
              have hQNN : 0 ≤ (n : ℝ) ^ 2 * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) :=
                mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
              have h2 := mul_le_mul_of_nonneg_right hRB2Sq hQNN
              have hEq1 : (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS)))) *
                  (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) =
                  4096 * ((1 : ℝ) / (RB2 : ℝ) ^ 2 * ((n : ℝ) ^ 2 * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))))) := by ring
              have h4 : (0 : ℝ) ≤ (1 : ℝ) / (RB2 : ℝ) * ((n : ℝ) ^ 2 * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ)))) := mul_nonneg (by positivity) hQNN
              nlinarith [hLogGe1, h2, h4]
        -- (2) `E_nc` (`¬ Collinear a w pr.2`): apply `card_triple_geomBlocked_noncol_le`!
        have hENcBd : (E_nc.card : ℝ) ≤ C_gbT * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) *
            slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) := by
          by_cases hOdd : i' % 2 = 1
          · -- Pin is `pr.1` (`midSlot jS`), which MUST be open since `iStar ∈ r.template.nonRootOpenSlots`!
            have hNotPlM : ¬ ∃ t ∈ P_tail, midSlot jS = midSlot t := by
              rintro ⟨t, ht, hEq⟩
              have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
              have hiEq : iStar = ⟨2 + (midSlot t).1, by have := (midSlot t).2; omega⟩ := by
                have := congrArg Fin.val hEq; exact Fin.ext (by simp [midSlot, jS, i'] at this ⊢; omega)
              rw [hiEq] at hO; unfold Band3PathTemplateRes.isPlaced at hO
              simp [midSlot, show (2 + (2 * t.1 + 1)) % 2 = 1 by omega, show (2 + (2 * t.1 + 1)) / 2 = t.1 + 1 by omega,
                (Finset.mem_filter.mp ht).2] at hO
            have hLiveMid := hLiveTail (midSlot jS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotPlM
            have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) =
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) := by unfold slotWtAt; rw [if_neg hNotPlM]
            have hGB := card_triple_geomBlocked_noncol_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hjN hInv hHS hPreExt hNotHaz
              hQSlLo hMomMicro hMomBdy a w haw hwNotPl false (reg_tail (midSlot jS)) (reg_tail (spineSlot jS.succ)) hLiveMid (fun _ => hLiveEnd)
            have hSub : E_nc ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
                ¬ Collinear (toZ a) (toZ w) (toZ pr.1) ∧ RB2 < bdyLineHeight (a, pr.1) ∧
                pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) ∧
                (if false then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
                pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) := fun pr hpr => by
              rcases Finset.mem_filter.mp hpr with ⟨hprE, hNC2⟩
              rcases (Finset.mem_filter.mp hprE).2 with ⟨h1a, h2a, h12, hCol, hHt, hAct1, hReg1, h2In, _, hGB1⟩
              rw [if_pos hOdd] at hGB1
              unfold IsSlotActiveAt at hAct1; rw [if_neg hNotPlM] at hAct1
              have hNC1 : ¬ Collinear (toZ a) (toZ w) (toZ pr.1) := fun hC1 => hNC2 (by
                exact collinear_trans_12 (fun h => h1a (toZ_injective h).symm) (collinear_symm_123 hC1).2.1 hCol)
              have h1w : pr.1 ≠ w := fun h => hNC1 (by rw [h, collinear_iff_det2_eq_zero]; unfold det2; ring)
              have hHt1 : RB2 < bdyLineHeight (a, pr.1) := by
                have hEq : bdyLineHeight (a, pr.1) = bdyLineHeight (a, pr.2) := by
                  unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear h1a.symm h2a.symm hCol
                rwa [hEq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1a, h2a, h12, h1w, hCol, hNC1, hHt1,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, hGB1⟩, hReg1⟩, (Finset.mem_inter.mp h2In).1, (Finset.mem_inter.mp h2In).2⟩
            rw [hMidWt, hEndWt]
            have hStep := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hGB
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2EpsSave hCgbT0)
              (show 0 ≤ ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS))) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (spineSlot jS.succ))) from
                mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le)
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep; linarith
          · -- Pin is `pr.2` (`spineSlot jS.succ`): swap `(pr.1, pr.2) ↦ (pr.2, pr.1)` and apply `card_triple_geomBlocked_noncol_le`!
            let plOther : Bool := decide (∃ t ∈ P_tail, midSlot jS = midSlot t)
            have hLiveO : plOther = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (reg_tail (midSlot jS))) ∧
                j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (reg_tail (midSlot jS))) := fun hF =>
              hLiveTail (midSlot jS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (by dsimp [plOther] at hF; simpa using hF)
            have hGB := card_triple_geomBlocked_noncol_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hjN hInv hHS hPreExt hNotHaz
              hQSlLo hMomMicro hMomBdy a w haw hwNotPl plOther (reg_tail (spineSlot jS.succ)) (reg_tail (midSlot jS)) hLiveEnd hLiveO
            have hImg : E_nc.image Prod.swap ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
                ¬ Collinear (toZ a) (toZ w) (toZ pr.1) ∧ RB2 < bdyLineHeight (a, pr.1) ∧
                pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (spineSlot jS.succ)) ∧
                (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
                pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (reg_tail (midSlot jS)) := fun pr hpr => by
              rcases Finset.mem_image.mp hpr with ⟨q0, hq0, rfl⟩
              rcases Finset.mem_filter.mp hq0 with ⟨hq0E, hNC2⟩
              rcases (Finset.mem_filter.mp hq0E).2 with ⟨h1a, h2a, h12, hCol, hHt, hAct1, hReg1, h2In, _, hGB2⟩
              rw [if_neg hOdd] at hGB2
              have h2w : q0.2 ≠ w := fun h => hNC2 (by rw [h, collinear_iff_det2_eq_zero]; unfold det2; ring)
              have hActS : if plOther then q0.1 ∈ st.placed else q0.1 ∈ st.openSet := by
                unfold IsSlotActiveAt at hAct1; dsimp [plOther]; by_cases hP : ∃ t ∈ P_tail, midSlot jS = midSlot t
                · simp [hP] at hAct1 ⊢; exact hAct1
                · simp [hP] at hAct1 ⊢; exact hAct1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2a, h1a, h12.symm, h2w, (collinear_symm_123 hCol).2.1, hNC2, hHt,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2In).1, hGB2⟩, (Finset.mem_inter.mp h2In).2⟩, hActS, hReg1⟩
            have hInjSw : Set.InjOn Prod.swap (E_nc : Set ((Fin n × Fin n) × (Fin n × Fin n))) := Prod.swap_injective.injOn
            have hStep : (E_nc.card : ℝ) ≤ C_gbT * ((RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
                ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
                slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) *
                slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ) := by
              rw [← Finset.card_image_of_injOn hInjSw]
              have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg)) hGB
              have hWtM : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 j (band3RegionResCell (reg_tail (midSlot jS)))) =
                  slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS) := by
                unfold slotWtAt; dsimp [plOther]; by_cases hP : ∃ t ∈ P_tail, midSlot jS = midSlot t <;> simp [hP]
              rw [hWtM, ← hEndWt] at h1; linarith
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRB2EpsSave hCgbT0)
              (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) (by linarith only [hLogGe1])) (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (midSlot jS)).le)
                (slotWtAt_pos hn M_dir RB2 j m_micro D₀ L P_tail reg_tail (spineSlot jS.succ)).le)
            linarith
        have hC := Nat.cast_le (α := ℝ).mpr (le_trans (Finset.card_le_card hEU) (Finset.card_union_le E_col E_nc)); rw [Nat.cast_add] at hC
        linarith
    -- Apply `card_macro_walk_edgePred_le` to each `g₀ ∈ V₀` fiber of `F_ne`!
    have hFib : ∀ g₀ ∈ V₀, ((F_ne.filter fun f => proj0 f = g₀).card : ℝ) ≤
        ((4096 + C_gbT) * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i := fun g₀ hg₀ => by
      have hyNotPl : g₀ ⟨2, by omega⟩ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj ((Finset.mem_filter.mp hg₀).2.2 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1
      have hW := card_macro_walk_edgePred_core hn3 hn hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 (by linarith : (0 : ℝ) ≤ 4096 + C_gbT)
        (by positivity : (0 : ℝ) ≤ 1 / (RB2 : ℝ)) hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
        L (g₀ ⟨2, by omega⟩) hyNotPl P_tail reg_tail jS hLiveTail edgePred
        (fun a ha S hS => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS pr hpr⟩)) (hEdgeBd a ha))
      dsimp only at hW
      have hImg : (F_ne.filter fun f => proj0 f = g₀).image projT ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (g₀ ⟨2, by omega⟩) reg_tail).filter fun s =>
            (∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i)) ∧
            edgePred (s (spineSlot jS.castSucc)) (s (midSlot jS), s (spineSlot jS.succ)) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfNe, hP0⟩
        rcases Finset.mem_filter.mp hfNe with ⟨hfF, hfAnchNe⟩
        rcases Finset.mem_filter.mp hfF with ⟨hfV, hfGB⟩
        have hM := hProjTMem f hfV; rw [hP0] at hM
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2, hfAnchNe, ?_⟩
        dsimp [projT]; split_ifs with hO
        · have hEq : (⟨2 + (midSlot jS).1, by have := (midSlot jS).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = iStar :=
            Fin.ext (by simp [midSlot, jS, i']; omega)
          rwa [hEq]
        · have hEq : (⟨2 + (spineSlot jS.succ).1, by have := (spineSlot jS.succ).2; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = iStar :=
            Fin.ext (by simp [spineSlot, jS, i']; omega)
          rwa [hEq]
      have hInjF : Set.InjOn projT ((F_ne.filter fun f => proj0 f = g₀) : Set _) :=
        (hInjTail g₀).mono fun f hf => by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf) with ⟨hfNe, hP0⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hfNe).1).1, hP0⟩)
      rw [← Finset.card_image_of_injOn hInjF]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun s hs => finset_mem_filter_mk (finset_mem_filter_val (hImg hs)))) hW
    have hDec : (F_ne.card : ℝ) = ∑ g₀ ∈ V₀, ((F_ne.filter fun f => proj0 f = g₀).card : ℝ) := by
      have hNat : F_ne.card = ∑ g₀ ∈ V₀, (F_ne.filter fun f => proj0 f = g₀).card :=
        Finset.card_eq_sum_card_fiberwise (f := proj0) (s := F_ne) (t := V₀)
          (fun f hf => hProj0Mem f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1)
      exact_mod_cast hNat
    have hEnvEq : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L =
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
      have hCard0 : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀).card : ℝ) =
          stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResDepth1Geo
        exact_mod_cast stkGeoRealizationsRes_depth1_card_eq hn p.R0 M_dir RB2 hR0RB2 hm r₀ rfl
      rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk r₀ rfl, hCard0]
      unfold stkResGeoEnv stkResGeoFloor StkResIdx.pathLen
      rw [if_neg (by omega : r.len.1 ≠ 0)]
      have hLen0 : r₀.len.1 = 0 := rfl
      dsimp only [L]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hLen0, pow_zero, mul_one]; ring
      · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
    have hV0Card : (V₀.card : ℝ) ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j := by rwa [← stkResRawCount_eq_card_validSet]
    have hPowLe : C_w ^ (L - 1) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [L, p]; have := r.len.2; omega)
    have hEnvLeNum : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card]
    have hWR0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hNeBd : (F_ne.card : ℝ) ≤
        ((4096 + C_gbT) * C_stk_all * C_w ^ p.Mstk) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      rw [hDec]
      calc _ ≤ (V₀.card : ℝ) * (((4096 + C_gbT) * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
                ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFib
        _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₀ j) * _ :=
              mul_le_mul_of_nonneg_right hV0Card (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
                (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
        _ = ((4096 + C_gbT) * C_stk_all * C_w ^ (L - 1)) * (1 / (RB2 : ℝ)) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r *
              ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
               (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))) := by
              unfold stkResVScale; rw [← hEnvEq, ← hProdSplit]; ring
        _ ≤ ((4096 + C_gbT) * C_stk_all * C_w ^ p.Mstk) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
              unfold stkResVScale
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hPowLe (by positivity : 0 ≤ (4096 + C_gbT) * C_stk_all))
                (div_le_div_of_nonneg_right hmGe1 hRB2Pos.le) (by positivity) (by positivity)
              have h2 := mul_le_mul h1 hEnvLeNum (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r) (by positivity)
              have h3 := mul_le_mul_of_nonneg_right h2 hWR0; linarith
    have hUnion := Nat.cast_le (α := ℝ).mpr (le_trans (Finset.card_le_card hSplitW) (Finset.card_union_le _ _)); rw [Nat.cast_add] at hUnion
    have hVS0 := (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r j).le
    have hCAdd : 64 * (C_stk_all + 1) * C_w ^ p.Mstk + (4096 + C_gbT) * C_stk_all * C_w ^ p.Mstk ≤ C_gb_stk := by
      dsimp [C_gb_stk]; have : 0 ≤ C_w ^ p.Mstk := pow_nonneg (by linarith) _; nlinarith
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCAdd (by positivity : 0 ≤ (m_micro : ℝ) / (RB2 : ℝ))) hVS0
    linarith
  · -- **CASE 2 (`iStar.1 ∈ {1, 2}`)**: `r.root ≠ w` holds by `hwNeRoot`; split depth-1 `V₀` into collinear + noncollinear (`card_triple_geomBlocked_noncol_le`), then free length-`L` macro suffix!
    have hi0 := (Finset.mem_filter.mp hiOp).2
    have hi12 : iStar.1 = 1 ∨ iStar.1 = 2 := by omega
    let i0 : Fin (2 * (r₀.len.1 + 1) + 1) := ⟨iStar.1, by dsimp [r₀, stkResDepth1Prefix]; omega⟩
    let V₀_gb := V₀.filter fun g₀ => g₀ i0 ∈ geometricBlocked st.placed w
    have hScaleBGe : ((n : ℝ) / (m_micro : ℝ)) ^ 2 ≤ egloScaleB n m_micro := by
      unfold egloScaleB
      have h1 : (n : ℝ) / (m_micro : ℝ) ≤ ((n / m_micro + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hmPos]; push_cast
        have := Nat.div_add_mod n m_micro; have := Nat.mod_lt n hm
        exact_mod_cast (by nlinarith : n ≤ (n / m_micro + 1) * m_micro)
      simpa using pow_le_pow_left₀ (by positivity) h1 2
    have hFl0Ge : ((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ := by
      unfold stkResGeoFloor StkResIdx.pathLen
      have hLen0 : r₀.len.1 = 0 := rfl
      have hLog0 : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hLogGe1]
      split_ifs
      · rw [hLen0, pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right hScaleBGe hLog0
      · rw [hLen0, zero_add, pow_one]
        exact mul_le_mul_of_nonneg_right (by rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ hmGe1)) hLog0
    have hN2LogLe : (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (m_micro : ℝ) ^ 2 * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ := by
      have h1 := mul_le_mul_of_nonneg_left hFl0Ge (sq_nonneg (m_micro : ℝ))
      have h2 : (m_micro : ℝ) ^ 2 * (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
        field_simp [hmPos.ne'] <;> ring
      linarith
    -- Bound `|V₀_gb| ≤ (4096 + C_gbT) * (m_micro / RB2) * stkResGeoFloor r₀ * wt(r₀)`!
    have hV0GB : (V₀_gb.card : ℝ) ≤
        (4096 + C_gbT) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
          ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) := by
      let V₀_col := V₀_gb.filter fun g₀ => Collinear (toZ r.root) (toZ w) (toZ (g₀ i0))
      let V₀_nc := V₀_gb.filter fun g₀ => ¬ Collinear (toZ r.root) (toZ w) (toZ (g₀ i0))
      have hU0 : V₀_gb ⊆ V₀_col ∪ V₀_nc := fun g hg => by
        by_cases hC : Collinear (toZ r.root) (toZ w) (toZ (g i0))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, hC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hC⟩)
      have hOp2 : (⟨2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
        by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (2 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_neg (show ¬ 2 % 2 = 1 by decide)]
      have hLive2 := hLiveOp ⟨2, by omega⟩ hOp2
      -- (2a) `V₀_col`: all 3 points `r.root, g 1, g 2` lie on `primLinePts r.root w`!
      have hCol0Bd : (V₀_col.card : ℝ) ≤
          4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
            ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) := by
        by_cases hCE : V₀_col = ∅
        · rw [hCE, Finset.card_empty, Nat.cast_zero]
          have := (stkResGeoFloor_pos hn3 r₀).le
          exact mul_nonneg (mul_nonneg (by positivity) this) (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCE
          rcases Finset.mem_filter.mp hg₀ with ⟨hg₀GB, hg₀C⟩
          have hg₀G := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₀GB).1).1).2
          have hR0' : g₀ ⟨0, by omega⟩ = r.root := hg₀G.2.1
          have hHtRW : RB2 < rInfVec (primVec ((w.1.1 : ℤ) - (r.root.1.1 : ℤ), (w.2.1 : ℤ) - (r.root.2.1 : ℤ))) := by
            have hT0 := hg₀G.2.2.2.2.1 ⟨0, by omega⟩
            have hNeI : r.root ≠ g₀ i0 := fun h => by have := congrArg Fin.val (hg₀G.1 (hR0'.trans h)); dsimp [i0] at this; omega
            have hHtI : RB2 < bdyLineHeight (r.root, g₀ i0) := by
              rcases hi12 with h1 | h2
              · have hNe2 : r.root ≠ g₀ ⟨2, by omega⟩ := fun h => by have hV : (0 : ℕ) = 2 := congrArg Fin.val (hg₀G.1 (hR0'.trans h)); omega
                have hC0 : Collinear (toZ (g₀ ⟨0, by omega⟩)) (toZ (g₀ ⟨1, by omega⟩)) (toZ (g₀ ⟨2, by omega⟩)) := hT0.1
                rw [hR0'] at hC0
                have hEq := primVec_rInfVec_eq_of_collinear (show r.root ≠ g₀ ⟨1, by omega⟩ from by rwa [show i0 = ⟨1, by omega⟩ from Fin.ext h1] at hNeI)
                  hNe2 hC0
                have hB0 : RB2 < bdyLineHeight (g₀ ⟨0, by omega⟩, g₀ ⟨2, by omega⟩) := hT0.2
                rw [hR0'] at hB0
                rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1]; unfold bdyLineHeight NoThreeInLine.Process.toZ at hB0 ⊢; dsimp only at hB0 ⊢; rw [hEq]; exact hB0
              · have hB0 : RB2 < bdyLineHeight (g₀ ⟨0, by omega⟩, g₀ ⟨2, by omega⟩) := hT0.2
                rw [hR0'] at hB0; rwa [show i0 = ⟨2, by omega⟩ from Fin.ext h2]
            have hEq := primVec_rInfVec_eq_of_collinear hwNeRoot.symm hNeI hg₀C
            unfold bdyLineHeight NoThreeInLine.Process.toZ at hHtI; dsimp only at hHtI; rw [hEq]; exact hHtI
          have hInj12 : Set.InjOn (fun g : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => (g ⟨1, by omega⟩, g ⟨2, by omega⟩)) (V₀_col : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
            have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).1).2.2.1
            have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).1).2.2.1
            funext x; rcases (by have := x.2; dsimp [r₀, stkResDepth1Prefix] at this; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
            · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]; exact hR1.trans hR2.symm
            · rw [show x = ⟨1, by omega⟩ from Fin.ext hx]; exact congrArg Prod.fst hEq
            · rw [show x = ⟨2, by omega⟩ from Fin.ext hx]; exact congrArg Prod.snd hEq
          have hBothCol : ∀ g ∈ V₀_col, Collinear (toZ r.root) (toZ w) (toZ (g ⟨1, by omega⟩)) ∧ Collinear (toZ r.root) (toZ w) (toZ (g ⟨2, by omega⟩)) := fun g hg => by
            rcases Finset.mem_filter.mp hg with ⟨hgGB, hgC⟩
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hgGB).1).1).2
            have hR : g ⟨0, by omega⟩ = r.root := hG.2.1
            have hTri : Collinear (toZ r.root) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := by have h1 : Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := (hG.2.2.2.2.1 ⟨0, by omega⟩).1; rwa [hR] at h1
            have hNe1 : r.root ≠ g ⟨1, by omega⟩ := fun h => by have hV : (0 : ℕ) = 1 := congrArg Fin.val (hG.1 (hR.trans h)); omega
            have hNe2 : r.root ≠ g ⟨2, by omega⟩ := fun h => by have hV : (0 : ℕ) = 2 := congrArg Fin.val (hG.1 (hR.trans h)); omega
            rcases hi12 with h1 | h2
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1] at hgC
              exact ⟨hgC, collinear_trans_12 (fun h => hNe1 (toZ_injective h)) (collinear_symm_123 hgC).2.1 hTri⟩
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2] at hgC
              exact ⟨collinear_trans_12 (fun h => hNe2 (toZ_injective h)) (collinear_symm_123 hgC).2.1 (collinear_symm_123 hTri).2.1, hgC⟩
          have hOB2 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
            hMomMicro hMomBdy hwNeRoot.symm hHtRW (r.template.region ⟨2, by omega⟩) hLive2.1 hLive2.2).1
          cases hPl0 : r.template.midPlaced ⟨0, by omega⟩ with
          | true =>
            obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_true r₀ rfl hPl0
            have hPl0' : r.template.midPlaced 0 = true := hPl0
            rw [hPlS, hOpS, Finset.prod_singleton, Finset.prod_singleton]
            have hImg : V₀_col.image (fun g => (g ⟨1, by omega⟩, g ⟨2, by omega⟩)) ⊆
                (st.placed ∩ primLinePts r.root w) ×ˢ (st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)) := fun pr hpr => by
              rcases Finset.mem_image.mp hpr with ⟨g, hg, rfl⟩
              have hBC := hBothCol g hg
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 with ⟨hgG, hgPl, hgOp⟩
              have hG := (Finset.mem_filter.mp hgG).2
              exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hgPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hPl0, hPl0']),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC.1⟩⟩,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hgOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC.2⟩⟩, hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩⟩
            have hCard : (V₀_col.card : ℝ) ≤
                2 * (if (r.template.region ⟨2, by omega⟩).1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) else 64 * ((n : ℝ) / (RB2 : ℝ))) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := by
              rw [← Finset.card_image_of_injOn hInj12]
              have h1 : ((V₀_col.image (fun g => (g ⟨1, by omega⟩, g ⟨2, by omega⟩))).card : ℝ) ≤
                  ((st.placed ∩ primLinePts r.root w).card : ℝ) *
                  ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hImg) (by rw [Finset.card_product])
              have hPl2 : ((st.placed ∩ primLinePts r.root w).card : ℝ) ≤ 2 := by
                exact_mod_cast card_placed_inter_primLinePts_le_two hInv hwNeRoot.symm
              have h2 := le_trans h1 (mul_le_mul hPl2 hOB2 (Nat.cast_nonneg _) (by norm_num))
              split_ifs at h2 ⊢ <;> linarith
            have hMacro1 : (r.template.region ⟨1, by omega⟩).1.isRight = false := by
              have h := hGood.2 hPl0
              rcases hR : (r.template.region ⟨1, by omega⟩).1 with c | mc
              · rfl
              · rw [hR] at h; cases h
            have hCoeff : 2 * (if (r.template.region ⟨2, by omega⟩).1.isRight then 64 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) else 64 * ((n : ℝ) / (RB2 : ℝ))) ≤
                4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((1 : ℝ) / (n : ℝ)) := by
              unfold stkResGeoFloor StkResIdx.pathLen; have hLen0 : r₀.len.1 = 0 := rfl
              by_cases hR2 : (r.template.region ⟨2, by omega⟩).1.isRight = true
              · rw [if_pos hR2, if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true from Or.inr hR2), hLen0, pow_zero, mul_one]
                have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScaleBGe (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)))
                  (show 0 ≤ 4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) by positivity)
                have h2 : 4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) * (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
                    (4096 * ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)))) * Real.log (n : ℝ) := by field_simp [hnPos.ne', hmPos.ne', hRB2Pos.ne'] <;> ring
                nlinarith [show 0 ≤ (n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ)) by positivity]
              · have hNeg : ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight = true ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight = true) := by
                  rintro (h1 | h2)
                  · exact absurd h1 (by change (r.template.region ⟨1, by omega⟩).1.isRight ≠ true; rw [hMacro1]; decide)
                  · exact hR2 h2
                rw [if_neg hR2, if_neg hNeg, hLen0, zero_add, pow_one]
                have h2 : 4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) =
                    (4096 * ((n : ℝ) / (RB2 : ℝ))) * ((m_micro : ℝ) * Real.log (n : ℝ)) := by field_simp [hnPos.ne', hRB2Pos.ne'] <;> ring
                have hm1 : (1 : ℝ) ≤ (m_micro : ℝ) := by exact_mod_cast hm
                have hML : (1 : ℝ) ≤ (m_micro : ℝ) * Real.log (n : ℝ) := by nlinarith [hm1, hLogGe1]
                rw [h2]; nlinarith [hML, show 0 ≤ (n : ℝ) / (RB2 : ℝ) by positivity]
            have hM := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) from (Real.exp_pos _).le)
            change (V₀_col.card : ℝ) ≤ 4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
              ((1 / (n : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
            linarith
          | false =>
            obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_false r₀ rfl hPl0
            have hPl0' : r.template.midPlaced 0 = false := hPl0
            rw [hPlS, hOpS, Finset.prod_empty, one_mul, Finset.prod_pair (fun h => by have hV : (1 : ℕ) = 2 := congrArg Fin.val h; omega)]
            have hOp1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
              by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (1 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show 1 % 2 = 1 by decide)]; exact hPl0
            have hLive1 := hLiveOp ⟨1, by omega⟩ hOp1
            have hOB1 := (open_primLinePts_inter_region_le hn (by omega : 0 < RB2) hRB2LeR hRLeN hm hmRB2LeN hHS hQSlLo
              hMomMicro hMomBdy hwNeRoot.symm hHtRW (r.template.region ⟨1, by omega⟩) hLive1.1 hLive1.2).1
            have hOB1' : ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩)).card : ℝ) ≤
                64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨1, by omega⟩)) := by
              refine le_trans hOB1 ?_; split_ifs
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnPos.le hRB2Pos (by nlinarith)) (by norm_num)) (Real.exp_pos _).le
              · exact le_rfl
            have hOB2' : ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).card : ℝ) ≤
                64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := by
              refine le_trans hOB2 ?_; split_ifs
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnPos.le hRB2Pos (by nlinarith)) (by norm_num)) (Real.exp_pos _).le
              · exact le_rfl
            have hImg : V₀_col.image (fun g => (g ⟨1, by omega⟩, g ⟨2, by omega⟩)) ⊆
                (st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩)) ×ˢ
                (st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)) := fun pr hpr => by
              rcases Finset.mem_image.mp hpr with ⟨g, hg, rfl⟩
              have hBC := hBothCol g hg
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 with ⟨hgG, _, hgOp⟩
              have hG := (Finset.mem_filter.mp hgG).2
              exact Finset.mem_product.mpr
                ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hgOp ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hPl0, hPl0'])).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC.1⟩⟩, hG.2.2.1 ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega)⟩,
                 Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(hgOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC.2⟩⟩, hG.2.2.1 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)⟩⟩
            have hCard : (V₀_col.card : ℝ) ≤
                (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨1, by omega⟩))) *
                (64 * ((n : ℝ) / (RB2 : ℝ)) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩))) := by
              rw [← Finset.card_image_of_injOn hInj12]
              have h1 : ((V₀_col.image (fun g => (g ⟨1, by omega⟩, g ⟨2, by omega⟩))).card : ℝ) ≤
                  ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩)).card : ℝ) *
                  ((st.openSet ∩ primLinePts r.root w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hImg) (by rw [Finset.card_product])
              exact le_trans h1 (mul_le_mul hOB1' hOB2' (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
            -- `(n / RB2)^2 = (m_micro^2 / RB2^2) * (n / m_micro)^2 ≤ (m_micro / RB2) * G_floor(r₀)` since `m_micro ≤ RB2`!
            have hFac : ((n : ℝ) / (RB2 : ℝ)) ^ 2 ≤ ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ := by
              have hMR : (m_micro : ℝ) ^ 2 / (RB2 : ℝ) ^ 2 ≤ (m_micro : ℝ) / (RB2 : ℝ) := by
                rw [div_le_div_iff₀ (sq_pos_of_pos hRB2Pos) hRB2Pos]
                have hProd : (m_micro : ℝ) ^ 2 * (RB2 : ℝ) ≤ (m_micro : ℝ) * (RB2 : ℝ) ^ 2 := by
                  nlinarith [hmLeRB2R, mul_nonneg hmPos.le hRB2Pos.le]
                exact hProd
              have h1 := mul_le_mul hMR hFl0Ge (by positivity) (by positivity)
              have h2 : ((m_micro : ℝ) ^ 2 / (RB2 : ℝ) ^ 2) * (((n : ℝ) / (m_micro : ℝ)) ^ 2 * Real.log (n : ℝ)) =
                  ((n : ℝ) / (RB2 : ℝ)) ^ 2 * Real.log (n : ℝ) := by field_simp [hmPos.ne', hRB2Pos.ne'] <;> ring
              nlinarith [sq_nonneg ((n : ℝ) / (RB2 : ℝ))]
            have hQ12 : 0 ≤ concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨1, by omega⟩)) *
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)) := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
            have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 4096)) hQ12
            change (V₀_col.card : ℝ) ≤ 4096 * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
              (concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨1, by omega⟩)) *
               concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2, by omega⟩)))
            linarith
      -- (2b) `V₀_nc` (`¬ Collinear r.root w (g i0)`): apply `card_triple_geomBlocked_noncol_le`!
      have hNc0Bd : (V₀_nc.card : ℝ) ≤
          C_gbT * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
            ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) := by
        let iOther : Fin (2 * (r₀.len.1 + 1) + 1) := if i0.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        let plOther : Bool := decide (i0.1 = 2 ∧ r.template.midPlaced ⟨0, by omega⟩ = true)
        have hLivePin : paperRefinedCellIsLive p.R0 (band3RegionResCell (r₀.template.region i0)) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₀.template.region i0)) := by
          have hE : r₀.template.region i0 = r.template.region iStar := by dsimp [r₀, stkResDepth1Prefix, i0]
          rw [hE]; exact hLiveOp iStar hiOp
        have hLiveOth : plOther = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r₀.template.region iOther)) ∧
            j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r₀.template.region iOther)) := fun hF => by
          rcases hi12 with h1 | h2
          · have hEO : iOther = ⟨2, by omega⟩ := by simp [iOther, i0, h1]
            rw [hEO]; exact hLive2
          · have hEO : iOther = ⟨1, by omega⟩ := by simp [iOther, i0, h2]
            have hPlF : r.template.midPlaced ⟨0, by omega⟩ = false := by
              dsimp [plOther, i0] at hF; simp [h2] at hF; exact hF
            have hOp1 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots :=
              by simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, show (1 : ℕ) ≠ 0 by omega⟩; unfold Band3PathTemplateRes.isPlaced; dsimp only; rw [dif_pos (show 1 % 2 = 1 by decide)]; exact hPlF
            rw [hEO]; exact hLiveOp ⟨1, by omega⟩ hOp1
        have hGB := card_triple_geomBlocked_noncol_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hjN hInv hHS hPreExt hNotHaz
          hQSlLo hMomMicro hMomBdy r.root w hwNeRoot.symm hwNotPl plOther (r₀.template.region i0) (r₀.template.region iOther) hLivePin hLiveOth
        have hInjPair : Set.InjOn (fun g : Fin (2 * (r₀.len.1 + 1) + 1) → Fin n × Fin n => (g i0, g iOther)) (V₀_nc : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
          have hR1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).1).2.2.1
          have hR2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1).1).2.2.1
          funext x; rcases (by have := x.2; dsimp [r₀, stkResDepth1Prefix] at this; omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
          · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]; exact hR1.trans hR2.symm
          · rcases hi12 with h1 | h2
            · rw [show x = i0 from Fin.ext (by simp [i0, r₀, stkResDepth1Prefix, h1, hx])]; exact congrArg Prod.fst hEq
            · rw [show x = iOther from Fin.ext (by simp [iOther, i0, r₀, stkResDepth1Prefix, h2, hx])]; exact congrArg Prod.snd hEq
          · rcases hi12 with h1 | h2
            · rw [show x = iOther from Fin.ext (by simp [iOther, i0, r₀, stkResDepth1Prefix, h1, hx])]; exact congrArg Prod.snd hEq
            · rw [show x = i0 from Fin.ext (by simp [i0, r₀, stkResDepth1Prefix, h2, hx])]; exact congrArg Prod.fst hEq
        have hImg : V₀_nc.image (fun g => (g i0, g iOther)) ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
            pr.1 ≠ r.root ∧ pr.2 ≠ r.root ∧ pr.1 ≠ pr.2 ∧ pr.1 ≠ w ∧ Collinear (toZ r.root) (toZ pr.1) (toZ pr.2) ∧
            ¬ Collinear (toZ r.root) (toZ w) (toZ pr.1) ∧ RB2 < bdyLineHeight (r.root, pr.1) ∧
            pr.1 ∈ st.openSet ∩ geometricBlocked st.placed w ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r₀.template.region i0) ∧
            (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
            pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r₀.template.region iOther) := fun pr hpr => by
          rcases Finset.mem_image.mp hpr with ⟨g, hg, rfl⟩
          rcases Finset.mem_filter.mp hg with ⟨hgGB, hNC⟩
          rcases Finset.mem_filter.mp hgGB with ⟨hgV, hGB0⟩
          rcases Finset.mem_filter.mp hgV with ⟨hgG, hgPl, hgOp⟩
          have hG := (Finset.mem_filter.mp hgG).2; have hR : g ⟨0, by omega⟩ = r.root := hG.2.1
          have hi0Ne0 : i0.1 ≠ 0 := by dsimp [i0]; omega
          have hiONe0 : iOther.1 ≠ 0 := by dsimp [iOther, r₀, stkResDepth1Prefix]; split_ifs <;> decide
          have hiONeI0 : i0 ≠ iOther := by
            dsimp [iOther]; rcases hi12 with h1 | h2
            · simp [i0, r₀, stkResDepth1Prefix, h1, Fin.ext_iff]
            · simp [i0, r₀, stkResDepth1Prefix, h2, Fin.ext_iff]; omega
          have h1R : g i0 ≠ r.root := fun h => by have := congrArg Fin.val (hG.1 (h.trans hR.symm)); dsimp [i0] at this; omega
          have h2R : g iOther ≠ r.root := fun h => by have := congrArg Fin.val (hG.1 (h.trans hR.symm)); dsimp [iOther, r₀, stkResDepth1Prefix] at this; split_ifs at this <;> (dsimp at this; omega)
          have h12 : g i0 ≠ g iOther := fun h => hiONeI0 (hG.1 h)
          have h1w : g i0 ≠ w := fun h => hNC (by rw [h, collinear_iff_det2_eq_zero]; unfold det2; ring)
          have hT0 := hG.2.2.2.2.1 ⟨0, by omega⟩
          have hCol : Collinear (toZ r.root) (toZ (g i0)) (toZ (g iOther)) := by
            have h1 : Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := hT0.1; rw [hR] at h1
            rcases hi12 with h1' | h2'
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1', show iOther = ⟨2, by omega⟩ from by simp [iOther, i0, h1']]; exact h1
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2', show iOther = ⟨1, by omega⟩ from by simp [iOther, i0, h2']]; exact (collinear_symm_123 h1).2.1
          have hHt : RB2 < bdyLineHeight (r.root, g i0) := by
            have hB : RB2 < bdyLineHeight (g ⟨0, by omega⟩, g ⟨2, by omega⟩) := hT0.2; rw [hR] at hB
            rcases hi12 with h1' | h2'
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1']
              have hEq : bdyLineHeight (r.root, g ⟨1, by omega⟩) = bdyLineHeight (r.root, g ⟨2, by omega⟩) := by
                unfold bdyLineHeight
                exact primVec_rInfVec_eq_of_collinear
                  (fun h => by have hV : (0 : ℕ) = 1 := congrArg Fin.val (hG.1 (hR.trans h)); omega)
                  (fun h => by have hV : (0 : ℕ) = 2 := congrArg Fin.val (hG.1 (hR.trans h)); omega)
                  (by have h1 : Collinear (toZ (g ⟨0, by omega⟩)) (toZ (g ⟨1, by omega⟩)) (toZ (g ⟨2, by omega⟩)) := hT0.1; rwa [hR] at h1)
              rw [hEq]; exact hB
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2']; exact hB
          have hOpPin : g i0 ∈ st.openSet := (hgOp i0 hi0Ne0 (by
            have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
            rcases hi12 with h1' | h2'
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1']; rw [show iStar = ⟨1, by omega⟩ from Fin.ext h1'] at hO
              simpa [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix] using hO
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2']; simp [Band3PathTemplateRes.isPlaced])).1
          have hActOth : if plOther then g iOther ∈ st.placed else g iOther ∈ st.openSet := by
            rcases hi12 with h1' | h2'
            · have hPF : plOther = false := by simp [plOther, i0, h1']
              rw [if_neg (by simp [hPF]), show iOther = ⟨2, by omega⟩ from by simp [iOther, i0, h1']]
              exact (hgOp ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1
            · rw [show iOther = ⟨1, by omega⟩ from by simp [iOther, i0, h2']]
              cases hM : r.template.midPlaced ⟨0, by omega⟩
              · have hM0 : r.template.midPlaced 0 = false := hM
                have hPF : plOther = false := by simp [plOther, i0, h2', hM, hM0]
                rw [if_neg (by simp [hPF])]
                exact (hgOp ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hM, hM0])).1
              · have hM0 : r.template.midPlaced 0 = true := hM
                have hPT : plOther = true := by simp [plOther, i0, h2', hM, hM0]
                rw [if_pos hPT]
                exact hgPl ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced, r₀, stkResDepth1Prefix, hM, hM0])
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1R, h2R, h12, h1w, hCol, hNC, hHt,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hOpPin, hGB0⟩, hG.2.2.1 i0 hi0Ne0⟩, hActOth, hG.2.2.1 iOther hiONe0⟩
        have hWtEq : concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i0)) *
            (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region iOther))) =
            (∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))) := by
          cases hM : r.template.midPlaced ⟨0, by omega⟩ with
          | true =>
            have hM0 : r.template.midPlaced 0 = true := hM
            have hi2 : iStar.1 = 2 := by
              rcases hi12 with h1 | h2
              · exfalso; have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
                rw [show iStar = ⟨1, by omega⟩ from Fin.ext h1] at hO; simp [Band3PathTemplateRes.isPlaced, hM, hM0] at hO
              · exact h2
            obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_true r₀ rfl hM
            rw [hPlS, hOpS, Finset.prod_singleton, Finset.prod_singleton,
                show i0 = ⟨2, by omega⟩ from Fin.ext hi2, show plOther = true from by simp [plOther, i0, hi2, hM, hM0], if_pos rfl]; ring
          | false =>
            have hM0 : r.template.midPlaced 0 = false := hM
            obtain ⟨hPlS, hOpS⟩ := stkRes_depth0_nonRootSlots_of_false r₀ rfl hM
            rw [hPlS, hOpS, Finset.prod_empty, one_mul, Finset.prod_pair (fun h => by have hV : (1 : ℕ) = 2 := congrArg Fin.val h; omega),
                show plOther = false from by simp [plOther, hM, hM0], if_neg Bool.false_ne_true]
            rcases hi12 with h1 | h2
            · rw [show i0 = ⟨1, by omega⟩ from Fin.ext h1, show iOther = ⟨2, by omega⟩ from by simp [iOther, i0, h1]]
            · rw [show i0 = ⟨2, by omega⟩ from Fin.ext h2, show iOther = ⟨1, by omega⟩ from by simp [iOther, i0, h2]]; ring
        have hStep : (V₀_nc.card : ℝ) ≤ C_gbT * ((RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) *
            ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i)))) := by
          rw [← Finset.card_image_of_injOn hInjPair]
          have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg)) hGB
          rw [← hWtEq]; linarith
        have hW0 : 0 ≤ (∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
            (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hGeoStep : ((RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
            ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ := by
          have h1 := mul_le_mul_of_nonneg_left hN2LogLe (by positivity : 0 ≤ (RB2 : ℝ) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
          have h2 := mul_le_mul_of_nonneg_right (le_trans hMic2RB2Save (div_le_div_of_nonneg_right hmGe1 hRB2Pos.le))
            (stkResGeoFloor_pos hn3 r₀).le
          linarith
        have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGeoStep hCgbT0) hW0
        linarith
      have hU := Nat.cast_le (α := ℝ).mpr (le_trans (Finset.card_le_card hU0) (Finset.card_union_le V₀_col V₀_nc)); rw [Nat.cast_add] at hU
      linarith
    -- Multiply `|V₀_gb|` by free length-`L` macro suffix via `card_walk_pin_simple_le`!
    have hFibT : ∀ g₀ ∈ V₀_gb, ((F.filter fun f => proj0 f = g₀).card : ℝ) ≤
        C_w ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
          ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i := fun g₀ hg₀ => by
      have hg₀V := (Finset.mem_filter.mp hg₀).1
      have hyNotPl : g₀ ⟨2, by omega⟩ ∉ st.placed :=
        Finset.disjoint_left.mp hDisj ((Finset.mem_filter.mp hg₀V).2.2 ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega) (by simp [Band3PathTemplateRes.isPlaced])).1
      have hSuf := card_walk_pin_simple_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy
        L (g₀ ⟨2, by omega⟩) hyNotPl P_tail ∅ reg_tail hLiveTail (fun _ => g₀ ⟨2, by omega⟩)
      simp only [Finset.card_empty, pow_zero, div_one, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at hSuf
      have hInjF : Set.InjOn projT ((F.filter fun f => proj0 f = g₀) : Set _) :=
        (hInjTail g₀).mono fun f hf => by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf) with ⟨hfF, hP0⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfF).1, hP0⟩)
      have hImg : (F.filter fun f => proj0 f = g₀).image projT ⊆
          (geoWalkFamily hn p.R0 M_dir RB2 hm D₀ L (g₀ ⟨2, by omega⟩) reg_tail).filter fun s =>
            ∀ i ∈ walkFreeSlots (∅ : Finset (Fin L)), IsSlotActiveAt st P_tail i (s i) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfF, hP0⟩
        have hM := hProjTMem f (Finset.mem_filter.mp hfF).1; rwa [hP0] at hM
      rw [← Finset.card_image_of_injOn hInjF]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun s hs => finset_mem_filter_mk (finset_mem_filter_val (hImg hs)))) hSuf
    have hDec : (F.card : ℝ) = ∑ g₀ ∈ V₀_gb, ((F.filter fun f => proj0 f = g₀).card : ℝ) := by
      have hNat : F.card = ∑ g₀ ∈ V₀_gb, (F.filter fun f => proj0 f = g₀).card :=
        Finset.card_eq_sum_card_fiberwise (f := proj0) (s := F) (t := V₀_gb) (fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfV, hfGB⟩
          exact Finset.mem_filter.mpr ⟨hProj0Mem f hfV, hfGB⟩)
      exact_mod_cast hNat
    have hFlStep : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L =
        stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
      unfold stkResGeoFloor StkResIdx.pathLen
      have hLen0 : r₀.len.1 = 0 := rfl
      dsimp only [L]
      by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
      · rw [if_pos (show (r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight from hP),
            if_pos hP, hLen0, pow_zero, mul_one]
      · rw [if_neg (show ¬ ((r₀.template.region ⟨1, by omega⟩).1.isRight ∨ (r₀.template.region ⟨2, by omega⟩).1.isRight) from hP),
            if_neg hP, hLen0, zero_add, pow_one, pow_succ']; ring
    have hFlLeNum : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      le_trans (stkResGeoFloor_le_geoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
        (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
    have hPowLe : C_w ^ L ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (le_of_lt r.len.2)
    have hWR0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [hDec]
    calc _ ≤ (V₀_gb.card : ℝ) * (C_w ^ L * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L *
              ∏ i ∈ walkFreeSlots (∅ : Finset (Fin L)), slotWtAt hn M_dir RB2 j m_micro D₀ L P_tail reg_tail i) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFibT
      _ ≤ ((4096 + C_gbT) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r₀ *
            ((∏ _i ∈ r₀.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r₀.template.region i))))) * _ :=
            mul_le_mul_of_nonneg_right hV0GB (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
              (Finset.prod_nonneg fun i _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ i).le))
      _ = ((4096 + C_gbT) * C_w ^ L) * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r *
            ((∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
             (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))) := by
            rw [← hFlStep, ← hProdSplit]; ring
      _ ≤ C_gb_stk * ((m_micro : ℝ) / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            unfold stkResVScale
            have hCLe : (4096 + C_gbT) * C_w ^ L ≤ C_gb_stk := by
              dsimp [C_gb_stk]; have h1 := mul_le_mul_of_nonneg_left hPowLe (by linarith : 0 ≤ 4096 + C_gbT)
              have hCwM : 0 ≤ C_w ^ p.Mstk := pow_nonneg (by linarith : (0 : ℝ) ≤ C_w) p.Mstk
              have h2 : (4096 + C_gbT) * C_w ^ p.Mstk ≤ (4160 + C_gbT) * (C_stk_all + 1) * C_w ^ p.Mstk := by
                have hA : 4096 + C_gbT ≤ (4160 + C_gbT) * (C_stk_all + 1) := by nlinarith [hCstkAll, hCgbT0]
                exact mul_le_mul_of_nonneg_right hA hCwM
              linarith
            have hM := mul_le_mul (mul_le_mul_of_nonneg_right hCLe (by positivity : 0 ≤ (m_micro : ℝ) / (RB2 : ℝ)))
              hFlLeNum (stkResGeoFloor_pos hn3 r).le (by dsimp [C_gb_stk]; positivity)
            have hM2 := mul_le_mul_of_nonneg_right hM hWR0; linarith

set_option maxHeartbeats 1600000 in
/-- **SELF-GEOMETRIC-BLOCKING BOUND FOR `StkResIdx` CREATION LOWER DRIFT (`stkRes_sharp_selfGeomBlocked_le`)**:
    Wraps `card_stkBase_bad_le` directly for `P_new = {j_mid}`, saving `m_micro² / RB2` relative to
    `stkResVScale (stkResUnplace r j_mid σ) j`! -/
theorem stkRes_sharp_selfGeomBlocked_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last j)).openSet (pref (Fin.last j)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hjN⟩ pref)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hNotRet : ¬ stkResRetired r j (pref (Fin.last j)))
    (j_mid : Fin (r.len.1 + 1)) (hPl : r.template.midPlaced j_mid = true) (σ : Band1StateSig certScheduleBaseActual.R0)
    (hLiveMid : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid)))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
      ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
    let r_unp := stkResUnplace r j_mid σ
    (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp st).filter fun f =>
        ∃ i ∈ r.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed (f (midSlot j_mid))).card : ℝ) ≤
      C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_unp j := by
  intro p hn st D K_ref C_w C_gbAll C_self r_unp
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  let P_old : Finset (Fin r_unp.pathLen) := Finset.univ.filter fun t => r_unp.template.midPlaced t = true
  let P_new : Finset (Fin r_unp.pathLen) := {j_mid}
  have hDisjP : Disjoint P_old P_new := Finset.disjoint_singleton_right.mpr fun hIn => by
    have hT := (Finset.mem_filter.mp hIn).2; simp [r_unp, stkResUnplace, StkResIdx.withTemplate] at hT
  have hRootNotPl : r_unp.root ∉ st.placed := fun h => hNotRet (Or.inl h)
  have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_unp.pathLen)), ¬ (∃ t ∈ P_old, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r_unp.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r_unp.template.region i)) := fun i hi hNP => by
    by_cases hEq : i = midSlot j_mid
    · rw [hEq]; exact hLiveMid
    · have hiOp : (⟨i.1, i.2⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
        simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, (Finset.mem_filter.mp hi).2.1⟩
        unfold Band3PathTemplateRes.isPlaced; dsimp only
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd]
          have hiLt : i.1 / 2 < r.len.1 + 1 := by
            have := i.2; dsimp only [r_unp, stkResUnplace, StkResIdx.withTemplate, StkResIdx.pathLen] at this; omega
          cases hM : r.template.midPlaced ⟨i.1 / 2, hiLt⟩
          · rfl
          · exfalso
            have htNe : (⟨i.1 / 2, hiLt⟩ : Fin (r.len.1 + 1)) ≠ j_mid :=
              fun h => hEq (Fin.ext (by have := congrArg Fin.val h; simp [midSlot] at *; omega))
            exact hNP ⟨⟨i.1 / 2, hiLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change Function.update r.template.midPlaced j_mid false ⟨i.1 / 2, hiLt⟩ = true
                rw [Function.update_of_ne htNe]; exact hM⟩,
              Fin.ext (by simp [midSlot]; omega)⟩
        · rw [dif_neg hOdd]
      by_contra hBad; push Not at hBad
      exact hNotRet (Or.inr ⟨i, hiOp, Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
  have hBad := card_stkBase_bad_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hCstk1 hjN
    hInv hDisj hHS hStk1 hPreExt hNotHaz hQSlLo hMomMicro hMomBdy r_unp hRootNotPl P_old P_new hDisjP hLive
  dsimp only at hBad; rw [stkRes_prod_slotWtAt_eq hn r_unp] at hBad
  have hSub : ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp st).filter fun f =>
        ∃ i ∈ r.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed (f (midSlot j_mid))) ⊆
      (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r_unp.pathLen)), IsSlotActiveAt st P_old i (f i)) ∧
        IsStkBaseBad st P_new f := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfV, i, hiOp, hiGB⟩
    rcases Finset.mem_filter.mp hfV with ⟨hfG, hfPl, hfOp⟩
    have hG := (Finset.mem_filter.mp hfG).2
    refine Finset.mem_filter.mpr ⟨hfG, fun i' hi' => ?_, ?_⟩
    · have hi0' := (Finset.mem_filter.mp hi').2.1
      unfold IsSlotActiveAt; split_ifs with hIn
      · rcases hIn with ⟨t, ht, rfl⟩
        exact hfPl (midSlot t) hi0' (by have h := Band3PathTemplateRes.isPlaced_midSlot r_unp.template ⟨t.1, t.2⟩; exact h.trans (Finset.mem_filter.mp ht).2)
      · refine (hfOp i' hi0' ?_).1
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · by_contra hT; have hEqT : r_unp.template.midPlaced ⟨i'.1 / 2, by have := i'.2; omega⟩ = true := by cases hM : r_unp.template.midPlaced ⟨i'.1 / 2, by have := i'.2; omega⟩ <;> simp [hM] at hT ⊢
          exact hIn ⟨⟨i'.1 / 2, by have := i'.2; unfold StkResIdx.pathLen at this ⊢; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqT⟩, Fin.ext (by simp [midSlot]; omega)⟩
        · rfl
    · have hiNeM : i ≠ midSlot j_mid := fun hEq => by
        have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
        rw [hEq, Band3PathTemplateRes.isPlaced_midSlot, hPl] at hO; cases hO
      have hfiNe : f i ≠ f (midSlot j_mid) := fun h => hiNeM (hG.1 h)
      have hGBDisj := (Finset.mem_filter.mp hiGB).2
      rcases hGBDisj.resolve_left hfiNe with ⟨u, huPl, hCol⟩
      have hfiOpen : f i ∈ st.openSet := (hfOp i (Finset.mem_filter.mp hiOp).2 (by
        have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hiOp).1).2
        unfold Band3PathTemplateRes.isPlaced at hO ⊢; split_ifs at hO ⊢ with hOdd
        · have htNe : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (r.len.1 + 1)) ≠ j_mid := fun h =>
            hiNeM (Fin.ext (by have := congrArg Fin.val h; simp [midSlot] at *; omega))
          simpa [r_unp, stkResUnplace, StkResIdx.withTemplate, htNe] using hO
        · rfl)).1
      have hfmOpen : f (midSlot j_mid) ∈ st.openSet := (hfOp (midSlot j_mid) (by simp [midSlot]) (by
        rw [Band3PathTemplateRes.isPlaced_midSlot]; simp [r_unp, stkResUnplace, StkResIdx.withTemplate])).1
      have huNeI : u ≠ f i := fun h => Finset.disjoint_left.mp hDisj hfiOpen (h ▸ huPl)
      have huNeW : u ≠ f (midSlot j_mid) := fun h => Finset.disjoint_left.mp hDisj hfmOpen (h ▸ huPl)
      exact Or.inl ⟨j_mid, Finset.mem_singleton_self _, i, hiNeM, u, huPl, huNeI, huNeW, hCol⟩
  have hCLe : ((r_unp.pathLen : ℝ) * (2 * (r_unp.pathLen : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
      ((r_unp.pathLen : ℝ) ^ 2 * (2 * (r_unp.pathLen : ℝ) + 1)) * 4096) * C_w ^ (r_unp.pathLen - 1) ≤ C_self := by
    have hML : (r_unp.pathLen : ℝ) ≤ (p.Mstk : ℝ) := by exact_mod_cast r.len.2
    have hPow : C_w ^ (r_unp.pathLen - 1) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [r_unp, stkResUnplace, StkResIdx.withTemplate, StkResIdx.pathLen, p]; have := r.len.2; omega)
    have hA0 : 0 ≤ 64 * (K_ref : ℝ) * C_stk1 + C_gbAll := by dsimp [C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
    have hP1 : (r_unp.pathLen : ℝ) * (2 * (r_unp.pathLen : ℝ) + 1) ≤ (p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) := by nlinarith
    have hP2 : (r_unp.pathLen : ℝ) ^ 2 * (2 * (r_unp.pathLen : ℝ) + 1) ≤ (p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1) := by
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hML 2) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hP1 hA0) (mul_le_mul_of_nonneg_right hP2 (by norm_num)))
      hPow (pow_nonneg (by linarith) _) (by positivity)
  have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r_unp ≤
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp).card : ℝ) +
        stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp :=
    le_trans (stkResGeoFloor_le_geoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp)
      (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_unp).card])
  have hW0 : 0 ≤ (∏ _i ∈ r_unp.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
      (∏ i ∈ r_unp.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r_unp.template.region i))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine le_trans (le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => finset_mem_filter_mk (finset_mem_filter_val (hSub hf)))) hBad) ?_
  unfold stkResVScale
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hCLe (by positivity : 0 ≤ (m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
    hFlLe (stkResGeoFloor_pos hn3 r_unp).le (by dsimp [C_self, C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 hW0
  linarith

/-! #### 5c. Weighted One-Step Markov Drift for `StkResIdx` & Exact Lemma 6.5 Cancellation in `stkResDev` -/

set_option maxHeartbeats 1600000 in
/-- **BAND-2 PAIR COUNTING FOR `StkResIdx` (`card_stkBase_band2Pair_le`)**:
    For ANY `r : StkResIdx`, `¬ stkResRetired r j st`, and ANY two distinct open slots `i₁ < i₂`,
    counts realized `f ∈ stkGeoRealizationsRes r` (active at `st`) with `bdyLineHeight (f i₁, f i₂) ≤ RB2`,
    saving `1 / RB2` via `card_triple_anyLine_noncol_le` + `card_stkBase_edgePred_le`! -/
theorem card_stkBase_band2Pair_le {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicro2RB2CubeEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    {C_stk1 : ℝ} (hCstk1 : 0 ≤ C_stk1)
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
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
    (hNotRet : ¬ stkResRetired r j st)
    (i₁ i₂ : Fin (2 * (r.len.1 + 1) + 1)) (h12Lt : i₁.1 < i₂.1)
    (hi₁Op : i₁ ∈ r.template.nonRootOpenSlots) (hi₂Op : i₂ ∈ r.template.nonRootOpenSlots) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let C_w : ℝ := max 64 C_stk1
    let P_r : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧
        bdyLineHeight (f i₁, f i₂) ≤ RB2).card : ℝ) ≤
      (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn C_w P_r
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hi₁0 : i₁.1 ≠ 0 := (Finset.mem_filter.mp hi₁Op).2
  have hi₂0 : i₂.1 ≠ 0 := (Finset.mem_filter.mp hi₂Op).2
  set j₁ : ℕ := (i₁.1 - 1) / 2
  set j₂ : ℕ := (i₂.1 - 1) / 2
  have hj₂Lt : j₂ < r.pathLen := by have := i₂.2; unfold StkResIdx.pathLen; omega
  by_cases hSameTrip : j₁ = j₂
  · -- Same triple: `i₁ = 2 j₁ + 1` and `i₂ = 2 j₁ + 2`, so `bdyLineHeight (f i₁, f i₂) = bdyLineHeight (f (2 j₁), f (2 j₁ + 2)) > RB2`!
    have hEmp : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧
        bdyLineHeight (f i₁, f i₂) ≤ RB2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hLe⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, _, _, hTrip, _⟩
      have hT := hTrip ⟨j₁, by omega⟩
      have h1E : i₁ = midSlot ⟨j₁, by omega⟩ := Fin.ext (by dsimp [midSlot, j₁, j₂] at hSameTrip ⊢; omega)
      have h2E : i₂ = spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ := Fin.ext (by dsimp [spineSlot, j₁, j₂] at hSameTrip ⊢; omega)
      have hNe02 : f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).castSucc) ≠ f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ) :=
        fun h => by have := congrArg Fin.val (hInj h); simp [spineSlot] at this
      have hNe12 : f (midSlot ⟨j₁, by omega⟩) ≠ f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ) :=
        fun h => by have := congrArg Fin.val (hInj h); simp [midSlot, spineSlot] at this; omega
      have hEq : bdyLineHeight (f (midSlot ⟨j₁, by omega⟩), f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ)) =
          bdyLineHeight (f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).castSucc), f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ)) := by
        rw [bdyLineHeight_symm (f (midSlot ⟨j₁, by omega⟩)), bdyLineHeight_symm (f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).castSucc))]
        exact bdyLineHeight_eq_of_collinear_ne hNe12.symm hNe02.symm (collinear_symm_123 hT.1).2.2.1
      have hLe' : bdyLineHeight (f (midSlot ⟨j₁, by omega⟩), f (spineSlot (⟨j₁, by omega⟩ : Fin (r.len.1 + 1)).succ)) ≤ RB2 := by
        rw [← h1E, ← h2E]; exact hLe
      rw [hEq] at hLe'; exact absurd hT.2 (not_lt_of_ge hLe')
    rw [hEmp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
  · -- Distinct triples `j₁ < j₂`: `i₁ < 2 * j₂ + 1`, so apply `card_stkBase_edgePred_le` at `jStarFin := ⟨j₂, hj₂Lt⟩`!
    have hi₁LtPref : i₁.1 < 2 * j₂ + 1 := by omega
    let jStarFin : Fin r.pathLen := ⟨j₂, hj₂Lt⟩
    have hRootNotPl : r.root ∉ st.placed := fun h => hNotRet (Or.inl h)
    have hLive : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), ¬ (∃ t ∈ P_r, i = midSlot t) →
        paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
        j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNP => by
      have hiOp' : (⟨i.1, i.2⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
        simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, (Finset.mem_filter.mp hi).2.1⟩
        unfold Band3PathTemplateRes.isPlaced; dsimp only
        by_cases hOdd : i.1 % 2 = 1
        · rw [dif_pos hOdd]
          cases hM : r.template.midPlaced ⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen at this; omega⟩
          · rfl
          · exfalso; exact hNP ⟨⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen at this ⊢; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, Fin.ext (by simp [midSlot]; omega)⟩
        · rw [dif_neg hOdd]
      by_contra hBad; push Not at hBad
      exact hNotRet (Or.inr ⟨i, hiOp', Or.elim (Classical.em (paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)))) (fun hL => Or.inr (hBad hL)) (fun hL => Or.inl hL)⟩)
    let DirB2 : Finset (ℤ × ℤ) := (Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ) ×ˢ Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ)).filter fun d => d ≠ (0, 0)
    have hDirCard : (DirB2.card : ℝ) ≤ 9 * (RB2 : ℝ) ^ 2 := by
      have hSub : DirB2.card ≤ (Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ) ×ˢ Finset.Icc (-(RB2 : ℤ)) (RB2 : ℤ)).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Int.card_Icc] at hSub
      have hCast : (DirB2.card : ℤ) ≤ ((RB2 : ℤ) + 1 - -(RB2 : ℤ)) * ((RB2 : ℤ) + 1 - -(RB2 : ℤ)) := by
        have hEq : (((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat : ℤ) = (RB2 : ℤ) + 1 - -(RB2 : ℤ) := Int.toNat_of_nonneg (by omega)
        have h1 : (DirB2.card : ℤ) ≤ (((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat * ((RB2 : ℤ) + 1 - -(RB2 : ℤ)).toNat : ℕ) := Int.ofNat_le.mpr hSub
        push_cast at h1; rw [hEq] at h1; exact h1
      have hR : (DirB2.card : ℝ) ≤ (2 * (RB2 : ℝ) + 1) * (2 * (RB2 : ℝ) + 1) := by
        have := (Int.cast_le (R := ℝ)).mpr hCast; push_cast at this; linarith
      have h1 : 2 * (RB2 : ℝ) + 1 ≤ 3 * (RB2 : ℝ) := by exact_mod_cast (by omega : 2 * RB2 + 1 ≤ 3 * RB2)
      nlinarith
    let isMid : Bool := decide (i₂.1 % 2 = 1)
    let edgePred : (Fin (2 * jStarFin.1 + 1) → Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) → Prop :=
      fun g pr =>
        let v := if isMid then pr.1 else pr.2
        v ≠ g ⟨i₁.1, hi₁LtPref⟩ ∧ bdyLineHeight (g ⟨i₁.1, hi₁LtPref⟩, v) ≤ RB2
    have hEdgeBd : ∀ g : Fin (2 * jStarFin.1 + 1) → Fin n × Fin n,
        ∀ E : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
        let a := g (spineSlot (Fin.last jStarFin.1))
        (∀ pr ∈ E,
            pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧
            RB2 < bdyLineHeight (a, pr.2) ∧ IsSlotActiveAt st P_r (midSlot jStarFin) pr.1 ∧
            pr.1 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jStarFin)) ∧
            pr.2 ∈ st.openSet ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jStarFin.succ)) ∧
            edgePred g pr) →
        (E.card : ℝ) ≤
          27 * (((RB2 : ℝ) ^ 2) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin) *
            slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ) := by
      intro g E a hE
      set u := g ⟨i₁.1, hi₁LtPref⟩
      have hSubDir : E ⊆ DirB2.biUnion fun d => E.filter fun pr =>
          primVec (((if isMid then pr.1 else pr.2).1.1 : ℤ) - (u.1.1 : ℤ),
                   ((if isMid then pr.1 else pr.2).2.1 : ℤ) - (u.2.1 : ℤ)) = d := fun pr hpr => by
        rcases hE pr hpr with ⟨_, _, _, _, _, _, _, _, hvu, hB2⟩
        set v := if isMid then pr.1 else pr.2
        change v ≠ u at hvu
        set dv : ℤ × ℤ := ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))
        have hdvNe : dv ≠ (0, 0) := fun h0 => hvu (by
          have h1 : (v.1.1 : ℤ) - (u.1.1 : ℤ) = 0 := congrArg Prod.fst h0
          have h2 : (v.2.1 : ℤ) - (u.2.1 : ℤ) = 0 := congrArg Prod.snd h0
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        have hpvNe : primVec dv ≠ (0, 0) := by
          intro h0; have hM := mul_primVec_eq dv; rw [h0] at hM; simp at hM; exact hdvNe hM.symm
        have hRLe : rInfVec (primVec dv) ≤ RB2 := hB2
        have hA1 : (primVec dv).1.natAbs ≤ RB2 := le_trans (le_max_left _ _) hRLe
        have hA2 : (primVec dv).2.natAbs ≤ RB2 := le_trans (le_max_right _ _) hRLe
        exact Finset.mem_biUnion.mpr ⟨primVec dv, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hpvNe⟩,
          Finset.mem_filter.mpr ⟨hpr, rfl⟩⟩
      have hLiveEnd : paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (spineSlot jStarFin.succ))) ∧
          j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (spineSlot jStarFin.succ))) :=
        hLive (spineSlot jStarFin.succ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spineSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)
      have hEndWt : slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ) =
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (spineSlot jStarFin.succ))) := by
        unfold slotWtAt; rw [if_neg (by rintro ⟨t, _, hEq⟩; have := congrArg Fin.val hEq; simp [spineSlot, midSlot] at this; omega)]; rfl
      have hPerD : ∀ d ∈ DirB2,
          ((E.filter fun pr =>
              primVec (((if isMid then pr.1 else pr.2).1.1 : ℤ) - (u.1.1 : ℤ),
                       ((if isMid then pr.1 else pr.2).2.1 : ℤ) - (u.2.1 : ℤ)) = d).card : ℝ) ≤
            3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin) *
              slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ) := fun d _ => by
        set E_d := E.filter fun pr =>
          primVec (((if isMid then pr.1 else pr.2).1.1 : ℤ) - (u.1.1 : ℤ),
                   ((if isMid then pr.1 else pr.2).2.1 : ℤ) - (u.2.1 : ℤ)) = d
        by_cases hEmp : E_d = ∅
        · rw [hEmp, Finset.card_empty, Nat.cast_zero]
          have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin)).le
          have := (slotWtAt_pos hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ)).le; positivity
        · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          rcases Finset.mem_filter.mp hp0 with ⟨hp0E, hp0D⟩
          rcases hE p0 hp0E with ⟨h01a, h02a, _, h0Col, h0Ht, _, _, _, hv0u, hv0B2⟩
          set v₀ := if isMid then p0.1 else p0.2
          have hv0a : v₀ ≠ a := by dsimp [v₀]; split_ifs <;> assumption
          have hHtV0 : RB2 < bdyLineHeight (a, v₀) := by
            dsimp [v₀]; split_ifs with hM
            · have hEq : bdyLineHeight (a, p0.1) = bdyLineHeight (a, p0.2) := by
                unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear h01a.symm h02a.symm h0Col
              rwa [hEq]
            · exact h0Ht
          have hNotCol : ¬ Collinear (toZ u) (toZ v₀) (toZ a) := fun hC => by
            have hEq : bdyLineHeight (a, v₀) = bdyLineHeight (u, v₀) := by
              rw [bdyLineHeight_symm a v₀, bdyLineHeight_symm u v₀]; unfold bdyLineHeight
              exact primVec_rInfVec_eq_of_collinear hv0a hv0u (collinear_symm_123 hC).2.2.2.1
            rw [hEq] at hHtV0; exact absurd hHtV0 (not_lt_of_ge hv0B2)
          have hColLine : ∀ pr ∈ E_d, (if isMid then pr.1 else pr.2) ∈ primLinePts u v₀ := fun pr hpr => by
            have hEqD : primVec (((if isMid then pr.1 else pr.2).1.1 : ℤ) - (u.1.1 : ℤ),
                ((if isMid then pr.1 else pr.2).2.1 : ℤ) - (u.2.1 : ℤ)) =
                primVec ((v₀.1.1 : ℤ) - (u.1.1 : ℤ), (v₀.2.1 : ℤ) - (u.2.1 : ℤ)) :=
              (Finset.mem_filter.mp hpr).2.trans hp0D.symm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [collinear_iff_det2_eq_zero]; unfold det2 NoThreeInLine.Process.toZ; dsimp only
            set v := if isMid then pr.1 else pr.2
            have hM1 := mul_primVec_eq ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))
            have hM2 := mul_primVec_eq ((v₀.1.1 : ℤ) - (u.1.1 : ℤ), (v₀.2.1 : ℤ) - (u.2.1 : ℤ))
            set gx : ℤ := (gcdVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) : ℤ)
            set g0 : ℤ := (gcdVec ((v₀.1.1 : ℤ) - (u.1.1 : ℤ), (v₀.2.1 : ℤ) - (u.2.1 : ℤ)) : ℤ)
            set px : ℤ := (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))).1
            set py : ℤ := (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))).2
            set qx : ℤ := (primVec ((v₀.1.1 : ℤ) - (u.1.1 : ℤ), (v₀.2.1 : ℤ) - (u.2.1 : ℤ))).1
            set qy : ℤ := (primVec ((v₀.1.1 : ℤ) - (u.1.1 : ℤ), (v₀.2.1 : ℤ) - (u.2.1 : ℤ))).2
            have hpx : px = qx := congrArg Prod.fst hEqD
            have hpy : py = qy := congrArg Prod.snd hEqD
            have h1x : gx * px = (v.1.1 : ℤ) - (u.1.1 : ℤ) := congrArg Prod.fst hM1
            have h1y : gx * py = (v.2.1 : ℤ) - (u.2.1 : ℤ) := congrArg Prod.snd hM1
            have h2x : g0 * qx = (v₀.1.1 : ℤ) - (u.1.1 : ℤ) := congrArg Prod.fst hM2
            have h2y : g0 * qy = (v₀.2.1 : ℤ) - (u.2.1 : ℤ) := congrArg Prod.snd hM2
            rw [← h1x, ← h1y, ← h2x, ← h2y, hpx, hpy]; ring
          cases hM : isMid with
          | true =>
            -- `i₂ = midSlot jStarFin` (OPEN since `i₂ ∈ r.template.nonRootOpenSlots`)!
            have hNotPlM : ¬ ∃ t ∈ P_r, midSlot jStarFin = midSlot t := by
              rintro ⟨t, ht, hEq⟩
              have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂Op).1).2
              have hi2M : i₂ = midSlot (⟨t.1, t.2⟩ : Fin (r.len.1 + 1)) := by
                have hOdd : i₂.1 % 2 = 1 := by simpa [isMid] using hM
                have hV := congrArg Fin.val hEq; dsimp [midSlot, jStarFin, j₂] at hV
                exact Fin.ext (by dsimp [midSlot]; omega)
              rw [hi2M, Band3PathTemplateRes.isPlaced_midSlot] at hO
              exact absurd ((Finset.mem_filter.mp ht).2.symm.trans hO) (by decide)
            have hLiveMid := hLive (midSlot jStarFin) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩) hNotPlM
            have hMidWt : slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin) =
                concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot jStarFin))) := by unfold slotWtAt; rw [if_neg hNotPlM]; rfl
            have hAL := card_triple_anyLine_noncol_le hn3 hRB2 hm hPreExt hQSlLo a u v₀ hv0u.symm hNotCol false
              (r.template.region (midSlot jStarFin)) (r.template.region (spineSlot jStarFin.succ)) hLiveMid (fun _ => hLiveEnd)
            have hSub : E_d ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧ RB2 < bdyLineHeight (a, pr.1) ∧
                pr.1 ∈ st.openSet ∩ primLinePts u v₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jStarFin)) ∧
                (if false then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
                pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jStarFin.succ)) := fun pr hpr => by
              have hL := hColLine pr hpr; rw [if_pos hM] at hL
              rcases hE pr (Finset.mem_filter.mp hpr).1 with ⟨h1a, h2a, h12, hCol, hHt, hAct1, hReg1, h2In, _⟩
              unfold IsSlotActiveAt at hAct1; rw [if_neg hNotPlM] at hAct1
              have hHt1 : RB2 < bdyLineHeight (a, pr.1) := by
                have hEq : bdyLineHeight (a, pr.1) = bdyLineHeight (a, pr.2) := by
                  unfold bdyLineHeight; exact primVec_rInfVec_eq_of_collinear h1a.symm h2a.symm hCol
                rwa [hEq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1a, h2a, h12, hCol, hHt1,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAct1, hL⟩, hReg1⟩, (Finset.mem_inter.mp h2In).1, (Finset.mem_inter.mp h2In).2⟩
            rw [hMidWt, hEndWt]
            have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) hAL
            simp only [Bool.false_eq_true, ↓reduceIte] at h1; linarith
          | false =>
            -- `i₂ = spineSlot jStarFin.succ`: swap `(pr.1, pr.2) ↦ (pr.2, pr.1)` and apply `card_triple_anyLine_noncol_le`!
            let plOther : Bool := decide (∃ t ∈ P_r, midSlot jStarFin = midSlot t)
            have hLiveO : plOther = false → paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region (midSlot jStarFin))) ∧
                j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region (midSlot jStarFin))) := fun hF =>
              hLive (midSlot jStarFin) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [midSlot], fun _ h => (Finset.notMem_empty _ h).elim⟩)
                (by dsimp [plOther] at hF; simpa using hF)
            have hAL := card_triple_anyLine_noncol_le hn3 hRB2 hm hPreExt hQSlLo a u v₀ hv0u.symm hNotCol plOther
              (r.template.region (spineSlot jStarFin.succ)) (r.template.region (midSlot jStarFin)) hLiveEnd hLiveO
            have hImg : E_d.image Prod.swap ⊆ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun pr =>
                pr.1 ≠ a ∧ pr.2 ≠ a ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ a) (toZ pr.1) (toZ pr.2) ∧ RB2 < bdyLineHeight (a, pr.1) ∧
                pr.1 ∈ st.openSet ∩ primLinePts u v₀ ∩ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (spineSlot jStarFin.succ)) ∧
                (if plOther then pr.2 ∈ st.placed else pr.2 ∈ st.openSet) ∧
                pr.2 ∈ band3RegionResPts hn p.R0 M_dir hm D₀ (r.template.region (midSlot jStarFin)) := fun pr hpr => by
              rcases Finset.mem_image.mp hpr with ⟨q0, hq0, rfl⟩
              have hL := hColLine q0 hq0; rw [if_neg (by simp [hM])] at hL
              rcases hE q0 (Finset.mem_filter.mp hq0).1 with ⟨h1a, h2a, h12, hCol, hHt, hAct1, hReg1, h2In, _⟩
              have hActS : if plOther then q0.1 ∈ st.placed else q0.1 ∈ st.openSet := by
                unfold IsSlotActiveAt at hAct1; dsimp [plOther]; by_cases hP : ∃ t ∈ P_r, midSlot jStarFin = midSlot t <;> simp [hP] at hAct1 ⊢ <;> exact hAct1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2a, h1a, h12.symm, (collinear_symm_123 hCol).2.1, hHt,
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2In).1, hL⟩, (Finset.mem_inter.mp h2In).2⟩, hActS, hReg1⟩
            have hInjSw : Set.InjOn Prod.swap (E_d : Set ((Fin n × Fin n) × (Fin n × Fin n))) := Prod.swap_injective.injOn
            rw [← Finset.card_image_of_injOn hInjSw]
            have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hImg)) hAL
            have hWtM : (if plOther then (1 : ℝ) / (n : ℝ) else concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot jStarFin)))) =
                slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin) := by
              unfold slotWtAt; dsimp only [plOther]; by_cases hP : ∃ t ∈ P_r, midSlot jStarFin = midSlot t <;> simp [hP] <;> rfl
            rw [hWtM, ← hEndWt] at h1; linarith
      have hSumD : (E.card : ℝ) ≤ (DirB2.card : ℝ) * (3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin) *
            slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ)) := by
        have hU : (E.card : ℝ) ≤ ∑ d ∈ DirB2, ((E.filter fun pr =>
            primVec (((if isMid then pr.1 else pr.2).1.1 : ℤ) - (u.1.1 : ℤ),
                     ((if isMid then pr.1 else pr.2).2.1 : ℤ) - (u.2.1 : ℤ)) = d).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hSubDir) Finset.card_biUnion_le
        calc _ ≤ ∑ _d ∈ DirB2, _ := le_trans hU (Finset.sum_le_sum hPerD)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hMulD := mul_le_mul_of_nonneg_right hDirCard (mul_nonneg (mul_nonneg (mul_nonneg
        (show 0 ≤ 3 * ((n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) by positivity)
        (mul_nonneg (sq_nonneg (n : ℝ)) (Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)))))
        (slotWtAt_pos hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (midSlot jStarFin)).le)
        (slotWtAt_pos hn M_dir RB2 j m_micro D₀ r.pathLen P_r r.template.region (spineSlot jStarFin.succ)).le)
      linarith [hSumD, hMulD]
    have hEP := card_stkBase_edgePred_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hCstk1 (by norm_num : (0 : ℝ) ≤ 27)
      (by positivity : (0 : ℝ) ≤ ((RB2 : ℝ) ^ 2) * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0))
      hDisj hHS hStk1 hQSlLo hMomMicro hMomBdy r hRootNotPl P_r jStarFin hLive edgePred
      (fun g _ _ => hEdgeBd g _ fun pr hpr => (finset_mem_filter_val hpr).2)
    dsimp only at hEP; rw [stkRes_prod_slotWtAt_eq hn r] at hEP
    have hSub : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2) ⊆
        (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧
          edgePred (fun i => f ⟨i.1, by have := i.2; have := jStarFin.2; unfold StkResIdx.pathLen at this; omega⟩) (f (midSlot jStarFin), f (spineSlot jStarFin.succ)) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hB2⟩
      have hInj := (Finset.mem_filter.mp hfG).2.1
      refine Finset.mem_filter.mpr ⟨hfG, hfAct, ?_⟩
      have hvEq : (if isMid then f (midSlot jStarFin) else f (spineSlot jStarFin.succ)) = f i₂ := by
        dsimp only [isMid]; split_ifs with hO
        · have hOdd : i₂.1 % 2 = 1 := of_decide_eq_true hO
          congr 1; exact Fin.ext (by dsimp [midSlot, jStarFin, j₂]; omega)
        · have hEven : i₂.1 % 2 ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr hO)
          congr 1; exact Fin.ext (by dsimp [spineSlot, jStarFin, j₂]; omega)
      dsimp [edgePred]; rw [hvEq]
      exact ⟨fun h => (ne_of_lt h12Lt) (congrArg Fin.val (hInj h)).symm, hB2⟩
    have hSave : (m_micro : ℝ) ^ 2 * ((RB2 : ℝ) ^ 2 * (n : ℝ) ^ (-(955 / 1000 : ℝ) * certEps0)) ≤ 1 / (RB2 : ℝ) := by
      rw [le_div_iff₀ hRB2Pos, show -(955 / 1000 : ℝ) * certEps0 = -((955 / 1000 : ℝ) * certEps0) by ring, Real.rpow_neg hnPos.le]
      have hPos : 0 < (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := Real.rpow_pos_of_pos hnPos _
      rw [show (m_micro : ℝ) ^ 2 * ((RB2 : ℝ) ^ 2 * ((n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))⁻¹) * (RB2 : ℝ) =
          (((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3)) / (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) by ring, div_le_one hPos]
      exact hMicro2RB2CubeEps
    have hPowLe : C_w ^ (r.pathLen - 1) ≤ C_w ^ p.Mstk := pow_le_pow_right₀ hCwGe1 (by dsimp only [p]; have := r.len.2; unfold StkResIdx.pathLen; omega)
    have hFlLe : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r ≤
        ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
      le_trans (stkResGeoFloor_le_geoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)
        (by linarith [Nat.cast_nonneg (α := ℝ) (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card])
    have hW0 : 0 ≤ (∏ _i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hEP' : (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2).card : ℝ) ≤ _ :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => finset_mem_filter_mk (finset_mem_filter_val (hSub hf)))) hEP
    refine le_trans hEP' ?_
    unfold stkResVScale
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hPowLe (by norm_num : (0 : ℝ) ≤ 27)) hSave (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hFlLe (stkResGeoFloor_pos hn3 r).le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hW0; linarith

/-- Helper: `condExp` of a finite weighted sum of indicators equals sum of weighted `condExp`s. -/
private lemma stk_condExp_finset_sum {Ω β : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (s : Finset β)
    (F : β → Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => ∑ b ∈ s, F b ω') ω = ∑ b ∈ s, μ.condExp ℱ k (F b) ω := by
  induction s using Finset.induction_on with
  | empty => simp [FinProbSpace.condExp]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [μ.condExp_add ℱ k, ih]

/-- Helper: `stepFromCoins` shrinks `openSet`. -/
lemma stk_stepFromCoins_openSet_subset {n : ℕ} {L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (linePts : L_idx → Finset (Fin n × Fin n)) (st : FullProcessState n L_idx)
    (w : Fin n × Fin n) (virt : L_idx → Bool) (thin : (Fin n × Fin n) → Bool) :
    (stepFromCoins linePts st w virt thin).openSet ⊆ st.openSet := fun _ hx =>
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1

/-- Helper: `|E[ind(next) - ind(st) | ℱ_k]| ≤ m * (D * R1_max + H_sl_max + P_thin_max)` for ANY `m`-tuple of open sites! -/
private lemma stk_oneStep_openTuple_abs_change_le
    {n N k R0 m : ℕ} {C : Type*} (hk : k < N)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2Col : ∀ p w v, spec.isBand2Triple p w v → Collinear (toZ p) (toZ w) (toZ v))
    (u : Fin m → Fin n × Fin n)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ spec.A_cur k, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet ∩ spec.cellPts c).card ≠ 0)
    (huOpen : ∀ i : Fin m, u i ∈ (ω ⟨k, Nat.lt_succ_of_le hk.le⟩).openSet)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0, ((ω ⟨k, Nat.lt_succ_of_le hk.le⟩).lineState l).1 < 2 →
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {R1_max H_sl_max P_thin_max : ℝ}
    (hR1Le : ∀ i : Fin m, ∀ d : PaperBand1DirIdx R0, spec.targetRate k (band1LineOfPtDir d (u i)) ≤ R1_max)
    (hSlLe : ∀ i : Fin m,
      let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
      band2DelProb spec k st (u i) + band3DelProb spec k st (u i) ≤ H_sl_max ∧
      pThinOfState spec k st (u i) ≤ P_thin_max)
    (σ : Fin m × PaperBand1DirIdx R0 → Bool) :
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨k, Nat.lt_succ_of_le hk.le⟩
    let ind : FullProcessState n (PaperBand1LineIdx n R0) → ℝ := fun s =>
      if ∀ i : Fin m, u i ∈ s.openSet ∧ ∀ d, siteStateSig s (u i) d = σ (i, d) then 1 else 0
    let D := Fintype.card (PaperBand1DirIdx R0)
    |μ.condExp ℱ k (fun ω' => ind (ω' ⟨k + 1, Nat.succ_lt_succ hk⟩) - ind st) ω| ≤
      (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) := by
  intro μ ℱ st ind D
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb k hk.le
  have hFib : μ.fiberProb ℱ k ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ k ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist k x = ℱ.hist k ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hk (fun s => ind s - ind st) ω hFib hNotAb hNonempty]
  let Ev : OneStepOutcome n (PaperBand1LineIdx n R0) → Prop := fun s =>
    ∃ i : Fin m, (s.1 ∈ band23KillerSet spec st (u i) ∨ s.2.2 (u i) = true) ∨
      ∃ d : PaperBand1DirIdx R0, s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true
  have hZero : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0), s.1 ∈ st.openSet → ¬ Ev s →
      ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st = 0 := fun s hwO hNo => by
    have hEq : ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = ind st := by
      dsimp only [ind]; refine if_congr (forall_congr' fun i => ?_) rfl rfl
      have hNoI := not_or.mp (not_exists.mp hNo i)
      have hNoB := not_or.mp hNoI.1
      have hNoL : ∀ d : PaperBand1DirIdx R0, ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true) :=
        fun d => not_exists.mp hNoI.2 d
      have hStayOpen : u i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet :=
        (stepFromCoins_site_open_iff spec hLine hB2Col st hInv1 (huOpen i) hwO s.2.1 s.2.2).mpr
          ⟨hNoB.1, Bool.eq_false_iff.mpr hNoB.2, fun d _ => hNoL d⟩
      have hSigEq : ∀ d : PaperBand1DirIdx R0,
          siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (u i) d = siteStateSig st (u i) d := fun d => by
        cases hS : siteStateSig st (u i) d
        · rw [stepFromCoins_site_sig_eq spec hLine st hInv1 (huOpen i) s.1 s.2.1 s.2.2 d hS, decide_eq_false (hNoL d)]
        · exact stepFromCoins_site_sig_stay_true spec.linePts st (u i) s.1 s.2.1 s.2.2 d hS (hNoL d)
      exact ⟨fun h => ⟨huOpen i, fun d => by rw [← hSigEq d]; exact h.2 d⟩,
             fun h => ⟨hStayOpen, fun d => by rw [hSigEq d]; exact h.2 d⟩⟩
    rw [hEq, sub_self]
  have hTermLe : ∀ s : OneStepOutcome n (PaperBand1LineIdx n R0),
      |oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)| ≤
        oneStepWeight spec k st s *
          (∑ i : Fin m,
            ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
             (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
             ∑ d : PaperBand1DirIdx R0,
               if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)) := fun s => by
    have hW0 : 0 ≤ oneStepWeight spec k st s := oneStepWeight_nonneg spec k st s
    rw [abs_mul, abs_of_nonneg hW0]
    by_cases hwO : s.1 ∈ st.openSet
    · by_cases hE : Ev s
      · refine mul_le_mul_of_nonneg_left ?_ hW0
        have hAbs1 : |ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st| ≤ 1 := by
          dsimp only [ind]; split_ifs <;> norm_num
        have hGe1 : (1 : ℝ) ≤ ∑ i : Fin m,
            ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
             (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
             ∑ d : PaperBand1DirIdx R0,
               if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0) := by
          rcases hE with ⟨i, (hK | hTh) | ⟨d, hL⟩⟩
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            rw [if_pos hK]; linarith [show 0 ≤ (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
                ∑ d : PaperBand1DirIdx R0, if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0 by positivity]
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            rw [if_pos hTh]; linarith [show 0 ≤ (if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
                ∑ d : PaperBand1DirIdx R0, if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0 by positivity]
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
            have hd1 : (1 : ℝ) ≤ ∑ d' : PaperBand1DirIdx R0,
                if s.1 ∈ spec.linePts (band1LineOfPtDir d' (u i)) ∨ s.2.1 (band1LineOfPtDir d' (u i)) = true then (1 : ℝ) else 0 := by
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ d))
              rw [if_pos hL]
            linarith [show 0 ≤ (if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
                (if s.2.2 (u i) = true then (1 : ℝ) else 0) by positivity]
        linarith
      · rw [hZero s hwO hE, abs_zero, mul_zero]; exact mul_nonneg hW0 (Finset.sum_nonneg fun _ _ => by positivity)
    · have hWZero : oneStepWeight spec k st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur k, if s.1 ∈ st.openSet ∩ spec.cellPts c then
            spec.pCell k c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      rw [hWZero, zero_mul, zero_mul]
  calc |∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)|
      ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), |oneStepWeight spec k st s * (ind (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - ind st)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0), oneStepWeight spec k st s *
          (∑ i : Fin m, ((if s.1 ∈ band23KillerSet spec st (u i) then (1 : ℝ) else 0) +
            (if s.2.2 (u i) = true then (1 : ℝ) else 0) +
            ∑ d : PaperBand1DirIdx R0,
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun s _ => hTermLe s
    _ = ∑ i : Fin m,
          ((∑ s, if s.1 ∈ band23KillerSet spec st (u i) then oneStepWeight spec k st s else 0) +
           (∑ s, if s.2.2 (u i) = true then oneStepWeight spec k st s else 0) +
           ∑ d : PaperBand1DirIdx R0,
             ∑ s, if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · congr 1 <;> refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    _ ≤ ∑ i : Fin m, (H_sl_max + P_thin_max + (D : ℝ) * R1_max) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hK : (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
            if s.1 ∈ band23KillerSet spec st (u i) then oneStepWeight spec k st s else 0) =
            band2DelProb spec k st (u i) + band3DelProb spec k st (u i) := by
          rw [oneStepWeight_realHit, realHitProb_band23KillerSet_eq]
        have hT := oneStepWeight_thin spec k st hNonempty (u i)
        have hB1 : ∀ d : PaperBand1DirIdx R0,
            (∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) ≤ R1_max := fun d => by
          have hLt2 : (st.lineState (band1LineOfPtDir d (u i))).1 < 2 :=
            open_site_band1Line_lt_two spec hLine st hInv1 (huOpen i) d
          have hSl := hSlackAll (band1LineOfPtDir d (u i)) hLt2
          rw [oneStepWeight_lineHit_eq_targetRate spec k st hNonempty (band1LineOfPtDir d (u i)) hLt2 hSl]
          exact hR1Le i d
        have hSumB1 : (∑ d : PaperBand1DirIdx R0, ∑ s : OneStepOutcome n (PaperBand1LineIdx n R0),
              if s.1 ∈ spec.linePts (band1LineOfPtDir d (u i)) ∨ s.2.1 (band1LineOfPtDir d (u i)) = true then oneStepWeight spec k st s else 0) ≤ (D : ℝ) * R1_max := by
          calc _ ≤ ∑ _d : PaperBand1DirIdx R0, R1_max := Finset.sum_le_sum fun d _ => hB1 d
            _ = (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [(hSlLe i).1, (hSlLe i).2, hK, hT, hSumB1]
    _ = (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
/-- **WEIGHTED ONE-STEP STAY + PROMOTION MARKOV DRIFT FOR `StkResIdx` (`stkRes_oneStep_stay_and_promo_drift_weighted`)**:
    For ANY nonnegative bounded $\mathcal{F}_j$-measurable weight `w` (`0 ≤ w f ≤ W_max`), computes
    `E[∑_{f ∈ F_pl} w f * (indF f next - indF f st) | ℱ_j]` while **PRESERVING** the exact signed
    Band-3 residual sum `- ∑ f ∈ Valid(r, st), w f * ∑ i ∈ nonRootOpenSlots, Δ_B3(f i)`! -/
theorem stkRes_oneStep_stay_and_promo_drift_weighted
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hMicro2RB2CubeEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max δ_B3_max W_max : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max) (hδB3NN : 0 ≤ δ_B3_max)
    (hWMax0 : 0 ≤ W_max)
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
    (hQGe : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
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
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
      pThinOfState spec j st u ≤ P_thin_max)
    (hB3Pt : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      |band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_B3_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hRawSigBd : ∀ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig certScheduleBaseActual.R0,
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r j)
    (w : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → ℝ)
    (hw : ∀ f, 0 ≤ w f ∧ w f ≤ W_max) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let m := r.template.nonRootOpenSlots.card
    let Dm := m * D + m
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) →
        FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsStkStateValidRes r.template s f then 1 else 0
    let wCount : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (r.len.1 + 1) → ℝ := fun T =>
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate T) st, w f
    let promoSum : ℝ := ∑ i ∈ r.template.nonRootOpenSlots,
      ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
          wCount (stkResDemoteSig r i d).template
    let b3ResSum : ℝ := ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
      w f * ∑ i ∈ r.template.nonRootOpenSlots,
        (band3DelProb spec j st (f i) -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))
    let C_w : ℝ := max 64 C_stk1
    |μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
      (-stkResHExit hn M_dir RB2 r j * wCount r.template + promoSum - b3ResSum)| ≤
      W_max * (
        ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) *
          ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
        ((m : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
          (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max))) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn N spec μ ℱ st D m Dm pairCap F_pl indF wCount promoSum b3ResSum C_w
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hOpenLive : ∀ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi => by
    have hN : ¬ (¬ paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∨
        paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) < j) :=
      fun h => hNotRet (Or.inr ⟨i, hi, h⟩)
    push Not at hN; exact hN
  let F_B2 := F_pl.filter fun f =>
    ∃ i₁ ∈ r.template.nonRootOpenSlots, ∃ i₂ ∈ r.template.nonRootOpenSlots, i₁ ≠ i₂ ∧ bdyLineHeight (f i₁, f i₂) ≤ RB2
  let F_B3 := F_pl.filter fun f =>
    ∀ i₁ ∈ r.template.nonRootOpenSlots, ∀ i₂ ∈ r.template.nonRootOpenSlots, i₁ ≠ i₂ → RB2 < bdyLineHeight (f i₁, f i₂)
  -- Step 1: Bound `|F_pl| ≤ 2^{D * (2 Mstk + 1)} * C_stk_all * stkResVScale r j`!
  have hFplCard : (F_pl.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hSub : F_pl ⊆ Finset.univ.biUnion fun σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0 =>
        stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
      refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk ⟨r.template.midPlaced, r.template.region, fun i => siteStateSig st (f i)⟩ rfl]; exact hfG
      · intro i hi0 hP; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)
      · intro i hi0 hO; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩), rfl⟩
    have hSum : (F_pl.card : ℝ) ≤ ∑ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨r.template.midPlaced, r.template.region, σ⟩) st := by
      simp_rw [stkResRawCount_eq_card_validSet]
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hCardS : ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
      rw [hSig, ← pow_mul]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; have := r.len.2; omega))
    calc (F_pl.card : ℝ) ≤ ∑ _σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0, C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hRawSigBd σ)
      _ = ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)); linarith
  -- Step 2: Bound `|F_B2| ≤ m^2 * 27 * C_w ^ Mstk * (1 / RB2) * stkResVScale r j` via `card_stkBase_band2Pair_le`!
  have hFB2Card : (F_B2.card : ℝ) ≤ ((m : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    let P_r : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    let Pairs := (r.template.nonRootOpenSlots ×ˢ r.template.nonRootOpenSlots).filter fun pr => pr.1.1 < pr.2.1
    have hSub : F_B2 ⊆ Pairs.biUnion fun pr => (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
        (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧ bdyLineHeight (f pr.1, f pr.2) ≤ RB2 := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfP, i₁, hi₁, i₂, hi₂, hne, hB2⟩
      rcases Finset.mem_filter.mp hfP with ⟨hfG, hfPl, hfOp⟩
      have hActAll : ∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i) := fun i hi => by
        have hi0 := (Finset.mem_filter.mp hi).2.1
        unfold IsSlotActiveAt; split_ifs with hIn
        · rcases hIn with ⟨t, ht, rfl⟩
          exact hfPl (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change r.template.isPlaced (midSlot (⟨t.1, t.2⟩ : Fin (r.len.1 + 1))) = true; rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht).2⟩, hi0⟩)
        · refine hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi0⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; have hEq : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ = true := by cases hM : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ <;> simp [hM] at hT ⊢
            exact hIn ⟨⟨i.1 / 2, by have := i.2; unfold StkResIdx.pathLen; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, Fin.ext (by simp [midSlot]; omega)⟩
          · rfl
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, hlt⟩, Finset.mem_filter.mpr ⟨hfG, hActAll, hB2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, i₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₂, hi₁⟩, hgt⟩,
          Finset.mem_filter.mpr ⟨hfG, hActAll, by rwa [bdyLineHeight_symm]⟩⟩
    have hPairC : (Pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : Pairs.card ≤ (r.template.nonRootOpenSlots ×ˢ r.template.nonRootOpenSlots).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      have hR : (Pairs.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
      linarith [sq (m : ℝ)]
    have hU : (F_B2.card : ℝ) ≤ ∑ pr ∈ Pairs, (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
          (∀ i ∈ walkFreeSlots (∅ : Finset (Fin r.pathLen)), IsSlotActiveAt st P_r i (f i)) ∧ bdyLineHeight (f pr.1, f pr.2) ≤ RB2).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    calc (F_B2.card : ℝ) ≤ ∑ _pr ∈ Pairs, ((27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
          le_trans hU (Finset.sum_le_sum fun pr hpr => by
            rcases Finset.mem_filter.mp hpr with ⟨hP, hlt⟩; rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
            exact card_stkBase_band2Pair_le hn3 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicro2RB2CubeEps hCstk1
              hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r hNotRet pr.1 pr.2 hlt h1 h2)
      _ = (Pairs.card : ℝ) * ((27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
          mul_le_mul_of_nonneg_right hPairC (mul_nonneg (mul_nonneg (by have : (64 : ℝ) ≤ C_w := le_max_left _ _; positivity) (by positivity))
            (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))
      _ = _ := by ring
  -- Step 3: Express `wCount r`, `promoSum`, `b3ResSum` as sums over `F_pl`, and apply `fullThreeBandKernel_oneStep_openTuple_drift_gen` to each `f ∈ F_B3`!
  let eOp : Fin m ≃ r.template.nonRootOpenSlots := r.template.nonRootOpenSlots.equivFin.symm
  let rVec : Fin m × PaperBand1DirIdx p.R0 → ℝ := fun ⟨t, d⟩ =>
    band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region (eOp t).1)).band1Band d)
  let σ_r : Fin m × PaperBand1DirIdx p.R0 → Bool := fun ⟨t, d⟩ => r.template.sig (eOp t).1 d
  let indOp : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) →
      FullProcessState n (PaperBand1LineIdx n p.R0) → (Fin m × PaperBand1DirIdx p.R0 → Bool) → ℝ :=
    fun f s τ => if ∀ t : Fin m, f (eOp t).1 ∈ s.openSet ∧ ∀ d, siteStateSig s (f (eOp t).1) d = τ (t, d) then 1 else 0
  have hIndEqNext : ∀ f ∈ F_pl, ∀ s : FullProcessState n (PaperBand1LineIdx n p.R0),
      st.placed ⊆ s.placed → indF f s = indOp f s σ_r := fun f hf s hPlSub => by
    rcases Finset.mem_filter.mp hf with ⟨_, hfPl, _⟩
    dsimp [indF, indOp]; refine if_congr ?_ rfl rfl
    constructor
    · intro hVal t; rcases hVal.2 (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp (eOp t).2).1).2 with ⟨hO, hS⟩
      exact ⟨hO, fun d => congrFun hS d⟩
    · intro hAll; refine ⟨fun i hi0 hP => hPlSub (hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hi0⟩)),
        fun i hi0 hO => ?_⟩
      have hiM : i ∈ r.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hi0⟩
      have hT := hAll (eOp.symm ⟨i, hiM⟩)
      have hE : (eOp (eOp.symm ⟨i, hiM⟩)).1 = i := congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hiM⟩)
      rw [hE] at hT; refine ⟨hT.1, funext fun d => ?_⟩
      have hSd := hT.2 d; dsimp [σ_r] at hSd; rwa [hE] at hSd
  have hIndCEEq : ∀ f ∈ F_pl,
      μ.condExp ℱ j (fun ω' => indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st) ω =
      μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω := fun f hf => by
    have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
      have hPos : 0 < μ.fiberProb ℱ j ω := by
        unfold FinProbSpace.fiberProb
        have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
          (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
        simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
      exact hPos.ne'
    rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj (fun s => indF f s - indF f st) ω hFib hNotAb hNonempty,
        fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj (fun s => indOp f s σ_r - indOp f st σ_r) ω hFib hNotAb hNonempty]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hIndEqNext f hf st (Finset.Subset.refl _), hIndEqNext f hf (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (by intro x hx; unfold stepFromCoins; exact Finset.mem_insert_of_mem hx)]
  have hWCountEq : wCount r.template = ∑ f ∈ F_pl, w f * indOp f st σ_r := by
    dsimp [wCount]; symm
    have hS : ∑ f ∈ F_pl, w f * indOp f st σ_r = ∑ f ∈ F_pl, if IsStkStateValidRes r.template st f then w f else 0 := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [← hIndEqNext f hf st (Finset.Subset.refl _)]; dsimp [indF]; split_ifs <;> ring
    rw [hS, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f; simp only [F_pl, stkResValidSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hG, _, _⟩, hV⟩; exact ⟨hG, hV⟩
    · rintro ⟨hG, hV⟩; exact ⟨⟨hG, fun i hi => hV.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
        fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩, hV⟩
  have hB3ResEq : b3ResSum = ∑ f ∈ F_pl, w f * (indOp f st σ_r * ∑ t : Fin m,
      (band3DelProb spec j st (f (eOp t).1) -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (eOp t).1) * (Real.log (n : ℝ) / (n : ℝ)))) := by
    dsimp [b3ResSum]; symm
    have hS : ∀ f ∈ F_pl, w f * (indOp f st σ_r * ∑ t : Fin m,
          (band3DelProb spec j st (f (eOp t).1) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (eOp t).1) * (Real.log (n : ℝ) / (n : ℝ)))) =
        if IsStkStateValidRes r.template st f then
          w f * ∑ i ∈ r.template.nonRootOpenSlots,
            (band3DelProb spec j st (f i) -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))
        else 0 := fun f hf => by
      rw [← hIndEqNext f hf st (Finset.Subset.refl _)]; dsimp [indF]
      split_ifs
      · rw [one_mul]; congr 1
        exact (Equiv.sum_comp eOp (fun x : r.template.nonRootOpenSlots =>
          band3DelProb spec j st (f x.1) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f x.1) * (Real.log (n : ℝ) / (n : ℝ)))).trans
          (Finset.sum_coe_sort r.template.nonRootOpenSlots (fun i =>
            band3DelProb spec j st (f i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ))))
      · ring
    rw [Finset.sum_congr rfl hS, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f; simp only [F_pl, stkResValidSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hG, _, _⟩, hV⟩; exact ⟨hG, hV⟩
    · rintro ⟨hG, hV⟩; exact ⟨⟨hG, fun i hi => hV.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
        fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩, hV⟩
  have hPromoEq : promoSum = ∑ f ∈ F_pl, w f *
      ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
        if σ_r (t, d) = true then rVec (t, d) * indOp f st (Function.update σ_r (t, d) false) else 0 := by
    dsimp only [promoSum]
    have hEach : ∀ (i : Fin (2 * (r.len.1 + 1) + 1)) (hi : i ∈ r.template.nonRootOpenSlots),
        ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        wCount (stkResDemoteSig r i d).template =
        ∑ f ∈ F_pl, w f * indOp f st (Function.update σ_r (eOp.symm ⟨i, hi⟩, d) false) := fun i hi d _ => by
      dsimp [wCount]
      have hGeo : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) =
          stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
        r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d).template rfl
      have hSub : ∑ f ∈ F_pl, w f * indOp f st (Function.update σ_r (eOp.symm ⟨i, hi⟩, d) false) =
          ∑ f ∈ F_pl, if IsStkStateValidRes (stkResDemoteSig r i d).template st f then w f else 0 := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rcases Finset.mem_filter.mp hf with ⟨_, hfPl, hfOp⟩
        dsimp [indOp]; rw [mul_ite, mul_one, mul_zero]; refine if_congr ?_ rfl rfl
        constructor
        · intro hAll; refine ⟨fun x hx0 hP => hfPl x (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hx0⟩),
            fun x hx0 hO => ?_⟩
          have hxM : x ∈ r.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hx0⟩
          have hT := hAll (eOp.symm ⟨x, hxM⟩)
          have hE : (eOp (eOp.symm ⟨x, hxM⟩)).1 = x := congrArg Subtype.val (eOp.apply_symm_apply ⟨x, hxM⟩)
          rw [hE] at hT; refine ⟨hT.1, funext fun d' => ?_⟩
          rw [hT.2 d']
          dsimp [stkResDemoteSig, StkResIdx.withTemplate]
          by_cases hxEq : x = i
          · subst hxEq
            by_cases hdEq : d' = d
            · subst hdEq; simp [Function.update_self]
            · simp [Function.update_of_ne (show (eOp.symm ⟨x, hxM⟩, d') ≠ (eOp.symm ⟨x, hi⟩, d) from fun h => hdEq (congrArg Prod.snd h)),
                Function.update_of_ne hdEq, σ_r, hE]
          · have hNeT : eOp.symm ⟨x, hxM⟩ ≠ eOp.symm ⟨i, hi⟩ := fun h => hxEq (congrArg Subtype.val (eOp.symm.injective h))
            simp [Function.update_of_ne (show (eOp.symm ⟨x, hxM⟩, d') ≠ (eOp.symm ⟨i, hi⟩, d) from fun h => hNeT (congrArg Prod.fst h)),
              Function.update_of_ne hxEq, σ_r, hE]
        · intro hVal t
          have htM := (eOp t).2
          rcases hVal.2 (eOp t).1 (Finset.mem_filter.mp htM).2 (Finset.mem_filter.mp (Finset.mem_filter.mp htM).1).2 with ⟨hO, hS⟩
          refine ⟨hO, fun d' => ?_⟩
          rw [congrFun hS d']; dsimp [stkResDemoteSig, StkResIdx.withTemplate]
          by_cases htEq : (eOp t).1 = i
          · have htSym : t = eOp.symm ⟨i, hi⟩ := eOp.injective (Subtype.ext (by rw [eOp.apply_symm_apply]; exact htEq))
            subst htSym; rw [show (eOp (eOp.symm ⟨i, hi⟩)).1 = i from congrArg Subtype.val (eOp.apply_symm_apply ⟨i, hi⟩), Function.update_self]
            by_cases hdEq : d' = d
            · subst hdEq; simp [Function.update_self]
            · simp [Function.update_of_ne (show (eOp.symm ⟨i, hi⟩, d') ≠ (eOp.symm ⟨i, hi⟩, d) from fun h => hdEq (congrArg Prod.snd h)),
                Function.update_of_ne hdEq, σ_r, htEq]
          · have htNe : t ≠ eOp.symm ⟨i, hi⟩ := fun h => htEq (by rw [h, eOp.apply_symm_apply])
            simp [Function.update_of_ne (show (t, d') ≠ (eOp.symm ⟨i, hi⟩, d) from fun h => htNe (congrArg Prod.fst h)),
              Function.update_of_ne htEq, σ_r]
      rw [hSub, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f; simp only [F_pl, stkResValidSet, hGeo, Finset.mem_filter]
      constructor
      · rintro ⟨hG, hV⟩; exact ⟨⟨hG, fun x hx => hV.1 x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2,
          fun x hx => (hV.2 x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2).1⟩, hV⟩
      · rintro ⟨⟨hG, _, _⟩, hV⟩; exact ⟨hG, hV⟩
    -- Swap sums cleanly via `eOp`:
    have hSwap : (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) * wCount (stkResDemoteSig r i d).template) =
        ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0, if σ_r (t, d) = true then
          rVec (t, d) * ∑ f ∈ F_pl, w f * indOp f st (Function.update σ_r (t, d) false) else 0 := by
      rw [← Finset.sum_coe_sort r.template.nonRootOpenSlots, ← Equiv.sum_comp eOp]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [σ_r, rVec]; split_ifs with hT
      · rw [hEach (eOp t).1 (eOp t).2 d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩), eOp.symm_apply_apply]
      · rfl
    rw [hSwap]
    have hPush : ∀ t : Fin m, ∀ d : PaperBand1DirIdx p.R0,
        (if σ_r (t, d) = true then rVec (t, d) * ∑ f ∈ F_pl, w f * indOp f st (Function.update σ_r (t, d) false) else 0) =
        ∑ f ∈ F_pl, w f * (if σ_r (t, d) = true then rVec (t, d) * indOp f st (Function.update σ_r (t, d) false) else 0) := fun t d => by
      split_ifs; · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    simp_rw [hPush]
    trans ∑ t : Fin m, ∑ f ∈ F_pl, ∑ d : PaperBand1DirIdx p.R0,
        w f * (if σ_r (t, d) = true then rVec (t, d) * indOp f st (Function.update σ_r (t, d) false) else 0)
    · exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
  -- Rewrite the LHS difference as `∑ f ∈ F_pl, w f * err(f)`!
  let driftPred : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun f =>
    (-stkResHExit hn M_dir RB2 r j * indOp f st σ_r +
      ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0, if σ_r (t, d) = true then rVec (t, d) * indOp f st (Function.update σ_r (t, d) false) else 0) -
    indOp f st σ_r * ∑ t : Fin m,
      (band3DelProb spec j st (f (eOp t).1) -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (eOp t).1) * (Real.log (n : ℝ) / (n : ℝ)))
  have hDiffEq : μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
        (-stkResHExit hn M_dir RB2 r j * wCount r.template + promoSum - b3ResSum) =
      ∑ f ∈ F_pl, w f * (μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω - driftPred f) := by
    rw [stk_condExp_finset_sum μ ℱ j F_pl (fun f ω' => w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω]
    have hPull : ∀ f ∈ F_pl, μ.condExp ℱ j (fun ω' => w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω =
        w f * μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω := fun f hf => by
      rw [μ.condExp_const_mul ℱ j, hIndCEEq f hf]
    rw [Finset.sum_congr rfl hPull, hWCountEq, hPromoEq, hB3ResEq, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => by dsimp only [driftPred]; ring
  -- Bound `|CE(f) - driftPred f|` on `F_B3` (via `fullThreeBandKernel_oneStep_openTuple_drift_gen`) and on `F_B2` (trivial `≤ 1 + ...`)!
  have hOnB3 : ∀ f ∈ F_B3,
      |μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω - driftPred f| ≤
        (m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfP, hfB3⟩
    rcases Finset.mem_filter.mp hfP with ⟨hfG, _, hfOp⟩
    have hG := (Finset.mem_filter.mp hfG).2
    let u : Fin m → Fin n × Fin n := fun t => f (eOp t).1
    have huInj : Function.Injective u := fun t₁ t₂ h => eOp.injective (Subtype.ext (hG.1 h))
    have huB3 : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ →
        RB2 < rInfVec (primVec (((u t₂).1.1 : ℤ) - ((u t₁).1.1 : ℤ), ((u t₂).2.1 : ℤ) - ((u t₁).2.1 : ℤ))) := fun t₁ t₂ hne =>
      hfB3 (eOp t₁).1 (eOp t₁).2 (eOp t₂).1 (eOp t₂).2 (fun h => hne (eOp.injective (Subtype.ext h)))
    have hRateEq : ∀ id : Fin m × PaperBand1DirIdx p.R0, spec.targetRate j (band1LineOfPtDir id.2 (u id.1)) = rVec id := fun ⟨t, d⟩ => by
      have hMem := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ (r.template.region (eOp t).1)
        (hG.2.2.1 (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2)
      exact concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j _ hMem d
    have hB23Sing : ∀ t : Fin m, ∀ d : PaperBand1DirIdx p.R0,
        band23KillerSet spec st (u t) ∩ spec.linePts (band1LineOfPtDir d (u t)) ⊆ {u t} := fun t d =>
      band23KillerSet_inter_band1Line_subset_singleton hn p.R0 M_dir RB2 hR0RB2 p.C0 p.uMax p.eta1 st hInv1 hInvSt
        (band1LineOfPtDir d (u t)) (hfOp _ (eOp t).2) (mem_latticeLinePts_band1LineOfPtDir d (u t))
    have hD := fullThreeBandKernel_oneStep_openTuple_drift_gen hR0RB2 hj spec (fun _ => rfl) rfl u huInj huB3 rVec hRateEq
      ω hProb hNotAb hNonempty (fun t => hfOp (eOp t).1 (eOp t).2) hB23Sing hSlackAll
      hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hQGe
      (fun t₁ t₂ hne => hColHit (u t₁) (u t₂) (hfOp _ (eOp t₁).2) (hfOp _ (eOp t₂).2) (fun h => hne (huInj h)) (huB3 t₁ t₂ hne))
      (fun t₁ t₂ hne => hM4 (u t₁) (u t₂) (hfOp _ (eOp t₁).2) (hfOp _ (eOp t₂).2) (fun h => hne (huInj h)))
      (fun t₁ t₂ hne d => hCone (u t₁) (u t₂) (hfOp _ (eOp t₁).2) (hfOp _ (eOp t₂).2) (fun h => hne (huInj h)) (huB3 t₁ t₂ hne) d)
      (fun t d => hR1Le _) (fun t => ⟨(hSlAll (u t) (hfOp _ (eOp t).2)).2.2.1, (hSlAll (u t) (hfOp _ (eOp t).2)).2.2.2⟩) σ_r
    -- Match `metzlerOp rVec (indOp f st) σ_r - indOp f st σ_r - indOp f st σ_r * ∑ t, (b2 + b3 + thin)` to `driftPred f`!
    have hMatch : (metzlerOp rVec (indOp f st) σ_r - indOp f st σ_r) -
        indOp f st σ_r * ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)) =
        driftPred f := by
      have hHazSum : ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)) =
          (∑ t : Fin m, (spec.hLowMax j + concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (band3RegionResCell (r.template.region (eOp t).1)) *
              (Real.log (n : ℝ) / (n : ℝ)))) +
          ∑ t : Fin m, (band3DelProb spec j st (u t) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (u t) * (Real.log (n : ℝ) / (n : ℝ))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
        have hCell : u t ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r.template.region (eOp t).1)) :=
          band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hG.2.2.1 (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2)
        have hLiveT := hOpenLive (eOp t).1 (eOp t).2
        have hPtLive : u t ∈ spec.livePts j := mem_livePts_of_live_le_exitTick hn p.C0 p.uMax p.eta1 hLiveT.1 hLiveT.2 hCell
        exact concretePaperSpecFull_siteHaz_eq_barAlpha_add_deltaB3 hn j st _ (hfOp _ (eOp t).2) hCell hPtLive
          (hSlAll (u t) (hfOp _ (eOp t).2)).1 (hSlAll (u t) (hfOp _ (eOp t).2)).2.1
      have hHExitEq : stkResHExit hn M_dir RB2 r j =
          (∑ t : Fin m, (spec.hLowMax j +
            concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (band3RegionResCell (r.template.region (eOp t).1)) *
              (Real.log (n : ℝ) / (n : ℝ)))) +
          ∑ id : Fin m × PaperBand1DirIdx p.R0, rVec id := by
        unfold stkResHExit
        rw [← Finset.sum_coe_sort r.template.nonRootOpenSlots, ← Equiv.sum_comp eOp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        rfl
      dsimp only [driftPred]; unfold metzlerOp; rw [hHazSum, hHExitEq]
      simp_rw [Fintype.sum_prod_type]; dsimp only [u]; ring
    dsimp only at hD
    change |μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω -
      ((metzlerOp rVec (indOp f st) σ_r - indOp f st σ_r) -
        indOp f st σ_r * ∑ t : Fin m, (band2DelProb spec j st (u t) + band3DelProb spec j st (u t) + pThinOfState spec j st (u t)))| ≤ _ at hD
    rwa [hMatch] at hD
  have hOnB2 : ∀ f ∈ F_B2,
      |μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω - driftPred f| ≤
        stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max) := fun f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfP, _⟩
    rcases Finset.mem_filter.mp hfP with ⟨hfG, _, hfOp⟩
    have hCE1 := stk_oneStep_openTuple_abs_change_le hj spec (fun _ => rfl)
      (fun _ _ _ h => h.2.2.2.1) (fun t => f (eOp t).1) ω hProb hNotAb hNonempty
      (fun t => hfOp (eOp t).1 (eOp t).2) hSlackAll
      (fun t d => hR1Le (band1LineOfPtDir d (f (eOp t).1)))
      (fun t => ⟨(hSlAll (f (eOp t).1) (hfOp _ (eOp t).2)).2.2.1, (hSlAll (f (eOp t).1) (hfOp _ (eOp t).2)).2.2.2⟩) σ_r
    have hInd01 : ∀ τ, 0 ≤ indOp f st τ ∧ indOp f st τ ≤ 1 := fun τ => by dsimp [indOp]; split_ifs <;> norm_num
    have hHE0 : 0 ≤ stkResHExit hn M_dir RB2 r j := by
      unfold stkResHExit; refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun _ _ => band1BlockTargetRate_nonneg _ _ _ _ _)
      · unfold concreteHLowMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
      · exact mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ _ _ _ _ _ _) (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg _))
    have hProLe : |∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0,
          if σ_r (t, d) = true then rVec (t, d) * indOp f st (Function.update σ_r (t, d) false) else 0| ≤
        (m : ℝ) * (D : ℝ) * R1_max := by
      have hG := (Finset.mem_filter.mp hfG).2
      calc _ ≤ ∑ t : Fin m, ∑ d : PaperBand1DirIdx p.R0, R1_max :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => by
                split_ifs
                · have hMem := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ (r.template.region (eOp t).1)
                    (hG.2.2.1 (eOp t).1 (Finset.mem_filter.mp (eOp t).2).2)
                  have hRate : rVec (t, d) ≤ R1_max := by
                    dsimp only [rVec]
                    rw [← concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j _ hMem d]
                    exact hR1Le _
                  rw [abs_mul, abs_of_nonneg (band1BlockTargetRate_nonneg _ _ _ _ _), abs_of_nonneg (hInd01 _).1]
                  exact le_trans (mul_le_of_le_one_right (band1BlockTargetRate_nonneg _ _ _ _ _) (hInd01 _).2) hRate
                · simpa using hR1NN))
        _ = (m : ℝ) * (D : ℝ) * R1_max := by simp [Finset.sum_const, Fintype.card_fin, D]; ring
    have hB3Le : |indOp f st σ_r * ∑ t : Fin m,
          (band3DelProb spec j st (f (eOp t).1) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f (eOp t).1) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        (m : ℝ) * δ_B3_max := by
      rw [abs_mul, abs_of_nonneg (hInd01 σ_r).1]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hInd01 σ_r).2) ?_
      calc _ ≤ ∑ t : Fin m, δ_B3_max := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => hB3Pt (f (eOp t).1) (hfOp _ (eOp t).2))
        _ = (m : ℝ) * δ_B3_max := by simp [Finset.sum_const, Fintype.card_fin]
    have hDriftLe : |driftPred f| ≤ stkResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max + (m : ℝ) * δ_B3_max := by
      dsimp only [driftPred]
      have h1 : |-stkResHExit hn M_dir RB2 r j * indOp f st σ_r| ≤ stkResHExit hn M_dir RB2 r j := by
        rw [abs_mul, abs_neg, abs_of_nonneg hHE0, abs_of_nonneg (hInd01 σ_r).1]
        exact mul_le_of_le_one_right hHE0 (hInd01 σ_r).2
      exact le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 hProLe)) hB3Le)
    have hDist : (m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) +
        (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (D : ℝ) * R1_max + (m : ℝ) * δ_B3_max) =
        stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max) := by ring
    linarith [abs_sub (μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω) (driftPred f), hCE1, hDriftLe, hDist]
  -- Split `F_pl = F_B3 ⊔ F_B2` and combine!
  have hPart : F_pl = F_B3 ∪ F_B2 := by
    ext f; simp only [F_B3, F_B2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf; by_cases hAll : ∀ i₁ ∈ r.template.nonRootOpenSlots, ∀ i₂ ∈ r.template.nonRootOpenSlots, i₁ ≠ i₂ → RB2 < bdyLineHeight (f i₁, f i₂)
      · exact Or.inl ⟨hf, hAll⟩
      · push Not at hAll; exact Or.inr ⟨hf, hAll⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hDisjB : Disjoint F_B3 F_B2 := Finset.disjoint_left.mpr fun f h3 h2 => by
    rcases (Finset.mem_filter.mp h2).2 with ⟨i₁, hi₁, i₂, hi₂, hne, hLe⟩
    exact not_lt_of_ge hLe ((Finset.mem_filter.mp h3).2 i₁ hi₁ i₂ hi₂ hne)
  have hFB3Card : (F_B3.card : ℝ) ≤ (F_pl.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  rw [hDiffEq, hPart, Finset.sum_union hDisjB]
  have hS3 : |∑ f ∈ F_B3, w f * (μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω - driftPred f)| ≤
      W_max * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) *
        ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hE0 : 0 ≤ (m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap := by
      dsimp [pairCap]; positivity
    calc _ ≤ ∑ f ∈ F_B3, (W_max * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f hf => by
            rw [abs_mul, abs_of_nonneg (hw f).1]; exact mul_le_mul (hw f).2 (hOnB3 f hf) (abs_nonneg _) hWMax0)
      _ = (F_B3.card : ℝ) * (W_max * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) *
            (W_max * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap)) :=
          mul_le_mul_of_nonneg_right (le_trans hFB3Card hFplCard) (mul_nonneg hWMax0 hE0)
      _ = _ := by ring
  have hS2 : |∑ f ∈ F_B2, w f * (μ.condExp ℱ j (fun ω' => indOp f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) σ_r - indOp f st σ_r) ω - driftPred f)| ≤
      W_max * ((m : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
        (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
    have hE20 : 0 ≤ stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max) := by
      have hHE0 : 0 ≤ stkResHExit hn M_dir RB2 r j := by
        unfold stkResHExit; refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun _ _ => band1BlockTargetRate_nonneg _ _ _ _ _)
        · unfold concreteHLowMax; have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity
        · exact mul_nonneg (concreteAlphaDiscDerivBarGen_nonneg _ _ _ _ _ _ _ _ _ _) (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg _))
      positivity
    calc _ ≤ ∑ f ∈ F_B2, (W_max * (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max))) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f hf => by
            rw [abs_mul, abs_of_nonneg (hw f).1]; exact mul_le_mul (hw f).2 (hOnB2 f hf) (abs_nonneg _) hWMax0)
      _ = (F_B2.card : ℝ) * (W_max * (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((m : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) *
            (W_max * (stkResHExit hn M_dir RB2 r j + (m : ℝ) * (H_sl_max + P_thin_max + 2 * (D : ℝ) * R1_max + δ_B3_max))) :=
          mul_le_mul_of_nonneg_right hFB2Card (mul_nonneg hWMax0 hE20)
      _ = _ := by ring
  exact le_trans (abs_add_le _ _) (by linarith)

/-- Any distinct pair `(u, w)` lying on the same Band-1 line `band1LineOfPtDir d u` has `bdyLineHeight (u, w) ≤ R0`. -/
private lemma stk_bdyLineHeight_le_R0_of_mem_band1Line {n R0 : ℕ} (d : PaperBand1DirIdx R0)
    {u w : Fin n × Fin n} (hne : u ≠ w)
    (hw : w ∈ latticeLinePts (band1LineOfPtDir d u).dir (band1LineOfPtDir d u).toLatticeIntercept) :
    bdyLineHeight (u, w) ≤ R0 := by
  have hdDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
  have hdProps : IsPrimitiveVec d.1 ∧ rInfVec d.1 ≤ R0 := by
    rcases hdDir with ⟨h1R, hD | hD⟩ | ⟨hPr, _, hLe, _, _⟩
    · rw [hD]; exact ⟨by unfold IsPrimitiveVec; decide, by unfold rInfVec; simpa using h1R⟩
    · rw [hD]; exact ⟨by unfold IsPrimitiveVec; decide, by unfold rInfVec; simpa using h1R⟩
    · exact ⟨hPr, hLe⟩
  have huEq := (Finset.mem_filter.mp (mem_latticeLinePts_band1LineOfPtDir d u)).2
  have hwEq := (Finset.mem_filter.mp hw).2
  set v : ℤ × ℤ := ((w.1.1 : ℤ) - (u.1.1 : ℤ), (w.2.1 : ℤ) - (u.2.1 : ℤ))
  have hvNe : v ≠ (0, 0) := fun h0 => hne (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp [v] at this; omega))
    (Fin.ext (by have := congrArg Prod.snd h0; dsimp [v] at this; omega)))
  have hDetV : det2 d.1 v = 0 := by
    unfold det2; dsimp only [v]
    have h1 : d.1.1 * (u.2.1 : ℤ) - d.1.2 * (u.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept := huEq
    have h2 : d.1.1 * (w.2.1 : ℤ) - d.1.2 * (w.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept := hwEq
    linarith
  have hDetP : det2 d.1 (primVec v) = 0 := by
    have h1 := hDetV; rw [← mul_primVec_eq v, det2_smul_right] at h1
    have hg : ((gcdVec v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hvNe).ne'
    exact (mul_eq_zero.mp h1).resolve_left hg
  have hParam : ∃ t : ℤ, (t * d.1.1, t * d.1.2) = primVec v := by
    have hBez : ((Int.gcd d.1.1 d.1.2 : ℕ) : ℤ) =
        d.1.1 * Int.gcdA d.1.1 d.1.2 + d.1.2 * Int.gcdB d.1.1 d.1.2 :=
      Int.gcd_eq_gcd_ab d.1.1 d.1.2
    have hG1 : Int.gcd d.1.1 d.1.2 = 1 := hdProps.1
    rw [hG1] at hBez
    refine ⟨(primVec v).1 * Int.gcdA d.1.1 d.1.2 + (primVec v).2 * Int.gcdB d.1.1 d.1.2, ?_⟩
    unfold det2 at hDetP
    exact Prod.ext
      (by linear_combination (primVec v).1 * hBez.symm + Int.gcdB d.1.1 d.1.2 * hDetP)
      (by linear_combination (primVec v).2 * hBez.symm - Int.gcdA d.1.1 d.1.2 * hDetP)
  rcases hParam with ⟨t, hParam⟩
  have hPrimV : IsPrimitiveVec (primVec v) := isPrimitiveVec_primVec hvNe
  have htDvd : t.natAbs ∣ 1 := by
    have hG : Int.gcd (primVec v).1 (primVec v).2 = 1 := hPrimV
    have h1 : t.natAbs ∣ (primVec v).1.natAbs := by
      rw [← congrArg Prod.fst hParam, Int.natAbs_mul]; exact dvd_mul_right _ _
    have h2 : t.natAbs ∣ (primVec v).2.natAbs := by
      rw [← congrArg Prod.snd hParam, Int.natAbs_mul]; exact dvd_mul_right _ _
    rw [← hG]; exact Nat.dvd_gcd h1 h2
  have ht1 : t.natAbs = 1 := Nat.eq_one_of_dvd_one htDvd
  unfold bdyLineHeight; change rInfVec (primVec v) ≤ R0
  rw [← hParam]; unfold rInfVec; dsimp only; simp only [Int.natAbs_mul, ht1, one_mul]; exact hdProps.2

set_option maxHeartbeats 1600000 in
/-- **WEIGHTED ONE-STEP CREATION UPPER DRIFT FOR `StkResIdx` (`stkRes_oneStep_create_drift_upper_weighted`)**:
    For ANY nonnegative bounded $\mathcal{F}_j$-measurable weight `w` (`0 ≤ w f ≤ W_max`), upper-bounds
    `E[∑_{f ∈ G(r) \ F_pl} w f * (indF f next - indF f st) | ℱ_j]` by the exact weighted unplace sum
    plus `W_max * pickC * (m * D * R1_max) * (2^{D(2M+1)} C_stk_all * (n * qSl) * vScale)`! -/
theorem stkRes_oneStep_create_drift_upper_weighted
    (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk_all R1_max W_max : ℝ} (hCstkAll : 0 ≤ C_stk_all) (hR1NN : 0 ≤ R1_max) (hWMax0 : 0 ≤ W_max)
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
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hRawUnpBd : ∀ j_mid : Fin (r.len.1 + 1), r.template.midPlaced j_mid = true →
      band3RegionResCell (r.template.region (midSlot j_mid)) ∈ (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j →
      ∀ σ_all : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig certScheduleBaseActual.R0,
        let r' := r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ_all⟩
        stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
          r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
        C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (w : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → ℝ)
    (hw : ∀ f, 0 ≤ w f ∧ w f ≤ W_max) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let m := r.template.nonRootOpenSlots.card
    let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) →
        FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsStkStateValidRes r.template s f then 1 else 0
    let wCount : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (r.len.1 + 1) → ℝ := fun T =>
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate T) st, w f
    let placedMids : Finset (Fin (r.len.1 + 1)) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
      if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
    μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
        w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω ≤
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        pickC c₀ * (∑ σ : Band1StateSig p.R0, wCount (stkResUnplace r j_mid σ).template)) +
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        W_max * pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) *
          ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all *
            ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j)) := by
  intro p hn N spec μ ℱ st D m F_pl indF wCount placedMids pickC
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  let F_new : Fin (r.len.1 + 1) → Finset (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) := fun j_mid =>
    (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
      f (midSlot j_mid) ∈ st.openSet ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
  have hIndStZero : ∀ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl, indF f st = 0 := fun f hf => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNot⟩
    dsimp only [indF]; refine if_neg fun hVal => hfNot (Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩)
    · exact hVal.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    · exact (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
  have hFnewSub : ∀ j_mid ∈ placedMids, F_new j_mid ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl := fun j_mid hjM f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfMidOp, _⟩
    refine Finset.mem_sdiff.mpr ⟨hfG, fun hfPl => ?_⟩
    have hiPl : midSlot j_mid ∈ r.template.nonRootPlacedSlots := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩, by simp [midSlot]⟩
    exact Finset.disjoint_left.mp hDisj hfMidOp ((Finset.mem_filter.mp hfPl).2.1 (midSlot j_mid) hiPl)
  have hFnewDisj : Set.PairwiseDisjoint (placedMids : Set (Fin (r.len.1 + 1))) F_new := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      have hi2Pl : midSlot j₂ ∈ r.template.nonRootPlacedSlots.erase (midSlot j₁) := by
        refine Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj₂).2⟩, by simp [midSlot]⟩⟩
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hf₂).2.2.1 ((Finset.mem_filter.mp hf₁).2.1 (midSlot j₂) hi2Pl)
  have hOutsideZero : ∀ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
      f ∉ placedMids.biUnion F_new →
      ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet →
        indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := fun f hf hNotU s hwO => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNotPl⟩
    have hInj := (Finset.mem_filter.mp hfG).2.1
    dsimp only [indF]; refine if_neg fun hVal => ?_
    have hAllOp : ∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet := fun i hi =>
      stk_stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2
        (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
    have hNotAllPl : ¬ ∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed := fun hPl =>
      hfNotPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
    push Not at hNotAllPl; rcases hNotAllPl with ⟨i₀, hi₀Pl, hfi₀Not⟩
    have hNextPl := hVal.1 i₀ (Finset.mem_filter.mp hi₀Pl).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
    have hfi₀Eq : f i₀ = s.1 := by unfold stepFromCoins at hNextPl; exact (Finset.mem_insert.mp hNextPl).resolve_right hfi₀Not
    have hi₀Odd : i₀.1 % 2 = 1 := by
      have hIsP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2
      unfold Band3PathTemplateRes.isPlaced at hIsP; split_ifs at hIsP with hO; exact hO
    let j_mid : Fin (r.len.1 + 1) := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
    have hi₀Mid : i₀ = midSlot j_mid := Fin.ext (by dsimp [midSlot, j_mid]; omega)
    have hjM : j_mid ∈ placedMids := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hIsP := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀Pl).1).2; rw [hi₀Mid, Band3PathTemplateRes.isPlaced_midSlot] at hIsP; exact hIsP⟩
    apply hNotU; refine Finset.mem_biUnion.mpr ⟨j_mid, hjM, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, by rw [← hi₀Mid, hfi₀Eq]; exact hwO, hAllOp⟩⟩
    rcases Finset.mem_erase.mp hi with ⟨hiNe, hiPl⟩
    have hN := hVal.1 i (Finset.mem_filter.mp hiPl).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hiPl).1).2
    unfold stepFromCoins at hN
    rcases Finset.mem_insert.mp hN with hEq | hIn
    · exact absurd (hInj (hEq.trans hfi₀Eq.symm)) (by rwa [← hi₀Mid] at hiNe)
    · exact hIn
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl, w f * (indF f s - indF f st)) ω hFib hNotAb hNonempty]
  have hRewrite : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
          w f * (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st)) =
      ∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid, w f *
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by
    have h1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        oneStepWeight spec j st s * ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
          w f * (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) =
        ∑ f ∈ placedMids.biUnion F_new, w f * (oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) := fun s => by
      by_cases hwO : s.1 ∈ st.openSet
      · rw [Finset.mul_sum]; symm
        have hEq1 : (∑ f ∈ placedMids.biUnion F_new, w f * (oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2))) =
            ∑ f ∈ placedMids.biUnion F_new, oneStepWeight spec j st s * (w f * (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st)) :=
          Finset.sum_congr rfl fun f hf => by rw [hIndStZero f (Finset.biUnion_subset.mpr hFnewSub hf), sub_zero]; ring
        rw [hEq1]; refine Finset.sum_subset (Finset.biUnion_subset.mpr hFnewSub) fun f hf hNot => ?_
        rw [hIndStZero f hf, hOutsideZero f hf hNot s hwO, sub_self, mul_zero, mul_zero]
      · have hW0 : oneStepWeight spec j st s = 0 := by
          unfold oneStepWeight oneStepPickProb
          have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
          rw [hP0, zero_mul, zero_mul]
        simp [hW0]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_biUnion hFnewDisj]
    refine Finset.sum_congr rfl fun j_mid _ => Finset.sum_congr rfl fun f _ => by rw [← Finset.mul_sum]
  rw [hRewrite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j_mid hjM => ?_
  set i₀ := midSlot j_mid
  set c₀ := band3RegionResCell (r.template.region i₀)
  have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
  have hi₀0 : i₀.1 ≠ 0 := by simp [i₀, midSlot]
  by_cases hAct : c₀ ∈ spec.A_cur j
  · have hPickNN : 0 ≤ pickC c₀ := by dsimp [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
    let sigMatch : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → Prop :=
      fun f => ∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st (f i) = r.template.sig i
    have hPerF : ∀ f ∈ F_new j_mid,
        (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
        pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) + pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hMidOp, hAllOp⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0P, _, _⟩
      set v₀ := f i₀
      have hvCell : v₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
        Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀0)⟩
      have hPickEq : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) ({v₀} : Finset _) = pickC c₀ := by
        rw [← oneStepPickProb_sum_subset]
        have hS : (∑ x : Fin n × Fin n, if x ∈ ({v₀} : Finset _) then oneStepPickProb spec j st x else 0) = oneStepPickProb spec j st v₀ := by simp
        rw [hS, oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ v₀ hvCell]
      have hNeedV : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ≠ v₀ →
          indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := fun s hne => by
        dsimp [indF]; refine if_neg fun hVal => ?_
        have hP := hVal.1 i₀ hi₀0 (by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ)
        unfold stepFromCoins at hP
        rcases Finset.mem_insert.mp hP with hEq | hIn
        · exact hne hEq.symm
        · exact Finset.disjoint_left.mp hDisj hMidOp hIn
      by_cases hSM : sigMatch f
      · rw [if_pos hSM]
        have h1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ ({v₀} : Finset _) then oneStepWeight spec j st s else 0 :=
          Finset.sum_le_sum fun s _ => by
            by_cases hsw : s.1 = v₀
            · rw [if_pos (Finset.mem_singleton.mpr hsw)]
              have hI1 : indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ≤ 1 := by dsimp [indF]; split_ifs <;> norm_num
              nlinarith [oneStepWeight_nonneg spec j st s]
            · rw [hNeedV s hsw, mul_zero, if_neg (fun h => hsw (Finset.mem_singleton.mp h))]
        rw [oneStepWeight_realHit, hPickEq] at h1
        have hNN : 0 ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := by positivity
        linarith
      · rw [if_neg hSM, mul_zero, zero_add]
        have hEx : ∃ i ∈ r.template.nonRootOpenSlots, ∃ d : PaperBand1DirIdx p.R0, siteStateSig st (f i) d ≠ r.template.sig i d := by
          unfold sigMatch at hSM; push Not at hSM; rcases hSM with ⟨i, hi, hne⟩
          have : ∃ d, siteStateSig st (f i) d ≠ r.template.sig i d := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
          rcases this with ⟨d, hd⟩; exact ⟨i, hi, d, hd⟩
        rcases hEx with ⟨i₁, hi₁, d₁, hd₁⟩
        have hi₁0 : i₁.1 ≠ 0 := (Finset.mem_filter.mp hi₁).2
        have hi₁Ne : i₁ ≠ i₀ := fun h => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2; rw [h, Band3PathTemplateRes.isPlaced_midSlot, hPlJ] at this; cases this
        have hVNotLine : v₀ ∉ spec.linePts (band1LineOfPtDir d₁ (f i₁)) := fun hIn => by
          have hLe := stk_bdyLineHeight_le_R0_of_mem_band1Line d₁ (fun h => hi₁Ne (hInj h)) hIn
          have hGt := hR0P i₁ i₀ hi₁Ne; omega
        have hNeedVirt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
            indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 1 →
            s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d₁ (f i₁)) = true := fun s h1 => by
          have hsw : s.1 = v₀ := by by_contra hne; have := hNeedV s hne; linarith
          refine ⟨Finset.mem_singleton.mpr hsw, ?_⟩
          have hVal : IsStkStateValidRes r.template (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f := by
            dsimp [indF] at h1; by_contra hN; rw [if_neg hN] at h1; norm_num at h1
          have hI1 := hVal.2 i₁ hi₁0 (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
          have hSigNext : siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (f i₁) d₁ = r.template.sig i₁ d₁ := congrFun hI1.2 d₁
          cases hStS : siteStateSig st (f i₁) d₁
          · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i₁ hi₁) s.1 s.2.1 s.2.2 d₁ hStS] at hSigNext
            have hT : r.template.sig i₁ d₁ = true := by cases hR : r.template.sig i₁ d₁ <;> [(rw [hStS, hR] at hd₁; exact absurd rfl hd₁); rfl]
            rw [hT] at hSigNext
            rcases stk_of_decide_eq_true hSigNext with hIn | hV
            · rw [hsw] at hIn; exact absurd hIn hVNotLine
            · exact hV
          · have hNoHit := ((stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1
              (hAllOp i₁ hi₁) (hsw ▸ hMidOp) s.2.1 s.2.2).mp hI1.1).2.2 d₁ hStS
            rw [stepFromCoins_site_sig_stay_true spec.linePts st (f i₁) s.1 s.2.1 s.2.2 d₁ hStS hNoHit] at hSigNext
            rw [hStS, hSigNext] at hd₁; exact absurd rfl hd₁
        have hLeVirt : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d₁ (f i₁)) = true then oneStepWeight spec j st s else 0 :=
          Finset.sum_le_sum fun s _ => by
            dsimp [indF]; split_ifs with hV hCond
            · linarith
            · exact absurd (hNeedVirt s (by dsimp [indF]; rw [if_pos hV])) hCond
            · rw [mul_zero]; exact oneStepWeight_nonneg spec j st s
            · rw [mul_zero]
        rw [oneStepWeight_realAndVirt, hPickEq] at hLeVirt
        have hPVLe : pVirtOfState spec j st (band1LineOfPtDir d₁ (f i₁)) ≤ R1_max :=
          le_trans (pVirtOfState_le_targetRate spec j st _ (band1BlockTargetRate_nonneg _ _ _ _ _)) (hR1Le _)
        have h1LeMD : (1 : ℝ) ≤ (m : ℝ) * (D : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (Finset.card_pos.mpr ⟨i₁, hi₁⟩) (Fintype.card_pos_iff.mpr ⟨d₁⟩)
        calc _ ≤ pickC c₀ * pVirtOfState spec j st (band1LineOfPtDir d₁ (f i₁)) := hLeVirt
          _ ≤ pickC c₀ * R1_max := mul_le_mul_of_nonneg_left hPVLe hPickNN
          _ ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := mul_le_mul_of_nonneg_left (by nlinarith) hPickNN
    have hSumMatch : (∑ f ∈ F_new j_mid, w f * (if sigMatch f then (1 : ℝ) else 0)) =
        ∑ σ : Band1StateSig p.R0, wCount (stkResUnplace r j_mid σ).template := by
      have hEach : ∀ σ : Band1StateSig p.R0,
          wCount (stkResUnplace r j_mid σ).template =
          ∑ f ∈ F_new j_mid, if sigMatch f ∧ siteStateSig st (f i₀) = σ then w f else 0 := fun σ => by
        dsimp [wCount]; have hP := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j
        have hG := r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ).template rfl
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext f; simp only [stkResValidSet, F_new, Finset.mem_filter, hG]
        constructor
        · rintro ⟨hfG, hfV⟩
          have hfPl : ∀ i ∈ r.template.nonRootPlacedSlots.erase i₀, f i ∈ st.placed := fun i hi => by
            have hi' : i ∈ (stkResUnplace r j_mid σ).template.nonRootPlacedSlots := by rw [hP.2.1]; exact hi
            exact hfV.1 i (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
          have hi0Op : i₀ ∈ (stkResUnplace r j_mid σ).template.nonRootOpenSlots := by rw [hP.2.2.1]; exact Finset.mem_insert_self _ _
          have hfMid := hfV.2 i₀ (Finset.mem_filter.mp hi0Op).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi0Op).1).2
          have hfOp : ∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet ∧ siteStateSig st (f i) = r.template.sig i := fun i hi => by
            have hi' : i ∈ (stkResUnplace r j_mid σ).template.nonRootOpenSlots := by rw [hP.2.2.1]; exact Finset.mem_insert_of_mem hi
            have h2 := hfV.2 i (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
            have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (show i₀ ∈ r.template.nonRootOpenSlots by rw [← h]; exact hi)
            exact ⟨h2.1, by rw [h2.2]; exact Function.update_of_ne hNe _ _⟩
          exact ⟨⟨hfG, hfPl, hfMid.1, fun i hi => (hfOp i hi).1⟩, fun i hi => (hfOp i hi).2, by rw [hfMid.2]; exact Function.update_self i₀ σ r.template.sig⟩
        · rintro ⟨⟨hfG, hfPl, hfMidO, hfOp⟩, hSM, hS0⟩
          refine ⟨hfG, fun i hi0 hPl' => ?_, fun i hi0 hOp' => ?_⟩
          · have hi' : i ∈ r.template.nonRootPlacedSlots.erase i₀ := by
              rw [← hP.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl'⟩, hi0⟩
            exact hfPl i hi'
          · have hi' : i ∈ insert i₀ r.template.nonRootOpenSlots := by
              rw [← hP.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp'⟩, hi0⟩
            rcases Finset.mem_insert.mp hi' with rfl | hiO
            · exact ⟨hfMidO, by rw [hS0]; exact (Function.update_self i₀ σ r.template.sig).symm⟩
            · have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (show i₀ ∈ r.template.nonRootOpenSlots by rw [← h]; exact hiO)
              exact ⟨hfOp i hiO, by rw [hSM i hiO]; exact (Function.update_of_ne hNe _ _).symm⟩
      simp_rw [hEach]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hSM : sigMatch f
      · rw [if_pos hSM, mul_one, Finset.sum_eq_single (siteStateSig st (f i₀))]
        · rw [if_pos ⟨hSM, rfl⟩]
        · intro σ _ hne; exact if_neg (fun h => hne h.2.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hSM, mul_zero]; exact (Finset.sum_eq_zero fun σ _ => if_neg (fun h => hSM h.1)).symm
    have hFnewCard : (F_new j_mid |>.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hP0 := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ (fun _ => false) j
      have hSub : F_new j_mid ⊆ (Finset.univ : Finset (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ⟩) st := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hMidO, hfOp⟩
        refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
        · rw [r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk ⟨Function.update r.template.midPlaced j_mid false, r.template.region, fun i => siteStateSig st (f i)⟩ rfl]; exact hfG
        · intro i hi0 hPl'
          have hiM : i ∈ r.template.nonRootPlacedSlots.erase i₀ := by
            rw [← hP0.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl'⟩, hi0⟩
          exact hfPl i hiM
        · intro i hi0 hOp'
          have hiM : i ∈ insert i₀ r.template.nonRootOpenSlots := by
            rw [← hP0.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp'⟩, hi0⟩
          rcases Finset.mem_insert.mp hiM with rfl | hiO
          · exact ⟨hMidO, rfl⟩
          · exact ⟨hfOp i hiO, rfl⟩
      have hSum : (F_new j_mid |>.card : ℝ) ≤ ∑ σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ⟩) st := by
        simp_rw [stkResRawCount_eq_card_validSet]
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hCardS : ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
        rw [hSig, ← pow_mul]; push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; have := r.len.2; omega))
      calc (F_new j_mid |>.card : ℝ) ≤ ∑ σ, C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk
              (r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ⟩) j :=
            le_trans hSum (Finset.sum_le_sum fun σ _ => hRawUnpBd j_mid hPlJ hAct σ)
        _ = ∑ _σ, C_stk_all * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
            refine Finset.sum_congr rfl fun σ _ => ?_; rw [← hP0.2.2.2.2.1]; rfl
        _ = ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ concreteQSlCell hn M_dir RB2 j c₀ from (Real.exp_pos _).le))
              (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)))
            linarith
    calc (∑ f ∈ F_new j_mid, w f * ∑ s, oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2))
        ≤ ∑ f ∈ F_new j_mid, (w f * (pickC c₀ * (if sigMatch f then (1 : ℝ) else 0)) + W_max * (pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max))) :=
          Finset.sum_le_sum fun f hf => by
            have h1 := mul_le_mul_of_nonneg_left (hPerF f hf) (hw f).1
            have h2 := mul_le_mul_of_nonneg_right (hw f).2 (by positivity : 0 ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max))
            linarith
      _ = pickC c₀ * (∑ f ∈ F_new j_mid, w f * (if sigMatch f then (1 : ℝ) else 0)) +
          (F_new j_mid |>.card : ℝ) * (W_max * pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          · ring
      _ ≤ _ := by
          rw [hSumMatch]
          have h2 := mul_le_mul_of_nonneg_right hFnewCard (by positivity : 0 ≤ W_max * pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max))
          linarith
  · have hPick0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
    dsimp only; rw [hPick0]; simp only [zero_mul, mul_zero, add_zero]
    refine le_of_eq (Finset.sum_eq_zero fun f hf => ?_)
    have hS0 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) = 0 :=
      Finset.sum_eq_zero fun s _ => by
        rcases Finset.mem_filter.mp hf with ⟨hfG, _, hMidOp, _⟩
        have hReg := (Finset.mem_filter.mp hfG).2.2.2.1
        by_cases hsw : s.1 = f i₀
        · have hW0 : oneStepWeight spec j st s = 0 := by
            unfold oneStepWeight; rw [hsw]
            have hwCell : f i₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
              Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀0)⟩
            rw [oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ (f i₀) hwCell, if_neg hAct, zero_mul, zero_mul]
          rw [hW0, zero_mul]
        · have hI0 : indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := by
            dsimp [indF]; refine if_neg fun hVal => ?_
            have hP := hVal.1 i₀ hi₀0 (by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ)
            unfold stepFromCoins at hP; rcases Finset.mem_insert.mp hP with hEq | hIn
            · exact hsw hEq.symm
            · exact Finset.disjoint_left.mp hDisj hMidOp hIn
          rw [hI0, mul_zero]
    rw [hS0, mul_zero]

set_option maxHeartbeats 3200000 in
/-- **WEIGHTED ONE-STEP CREATION LOWER DRIFT FOR `StkResIdx` (`stkRes_oneStep_create_drift_lower_weighted`)**:
    Lower-bounds `E[∑_{f ∈ G(r) \ F_pl} w f * (indF f next - indF f st) | ℱ_j]` by the exact weighted
    unplace sum minus virtual/thinning + self-geometric-blocking (`stkRes_sharp_selfGeomBlocked_le`,
    saving `m_micro² / RB2`) error! -/
theorem stkRes_oneStep_create_drift_lower_weighted
    (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all R1_max P_thin_max W_max : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hR1NN : 0 ≤ R1_max) (hPthinNN : 0 ≤ P_thin_max) (hWMax0 : 0 ≤ W_max)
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
    (hThinLe : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ P_thin_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hRawUnpBd : ∀ j_mid : Fin (r.len.1 + 1), r.template.midPlaced j_mid = true →
      band3RegionResCell (r.template.region (midSlot j_mid)) ∈ (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j →
      ∀ σ_all : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig certScheduleBaseActual.R0,
        let r' := r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ_all⟩
        stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
          r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
        C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (w : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → ℝ)
    (hw : ∀ f, 0 ≤ w f ∧ w f ≤ W_max) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbAll : ℝ := 4096 + 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
      ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
    let m := r.template.nonRootOpenSlots.card
    let F_pl := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) →
        FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsStkStateValidRes r.template s f then 1 else 0
    let wCount : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (r.len.1 + 1) → ℝ := fun T =>
      ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate T) st, w f
    let placedMids : Finset (Fin (r.len.1 + 1)) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
      if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
    (∑ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      pickC c₀ * (∑ σ : Band1StateSig p.R0, wCount (stkResUnplace r j_mid σ).template)) -
    (∑ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      W_max * pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
        (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) ≤
    μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
        w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω := by
  intro p hn N spec μ ℱ st D K_ref C_w C_gbAll C_self m F_pl indF wCount placedMids pickC
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  let F_new : Fin (r.len.1 + 1) → Finset (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) := fun j_mid =>
    (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).filter fun f =>
      (∀ i ∈ r.template.nonRootPlacedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
      f (midSlot j_mid) ∈ st.openSet ∧
      (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)
  have hIndStZero : ∀ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl, indF f st = 0 := fun f hf => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNot⟩
    dsimp only [indF]; refine if_neg fun hVal => hfNot (Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩)
    · exact hVal.1 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    · exact (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
  have hFnewSub : ∀ j_mid ∈ placedMids, F_new j_mid ⊆ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl := fun j_mid hjM f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfMidOp, _⟩
    refine Finset.mem_sdiff.mpr ⟨hfG, fun hfPl => ?_⟩
    have hiPl : midSlot j_mid ∈ r.template.nonRootPlacedSlots := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩, by simp [midSlot]⟩
    exact Finset.disjoint_left.mp hDisj hfMidOp ((Finset.mem_filter.mp hfPl).2.1 (midSlot j_mid) hiPl)
  have hFnewDisj : Set.PairwiseDisjoint (placedMids : Set (Fin (r.len.1 + 1))) F_new := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      have hi2Pl : midSlot j₂ ∈ r.template.nonRootPlacedSlots.erase (midSlot j₁) := by
        refine Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj₂).2⟩, by simp [midSlot]⟩⟩
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hf₂).2.2.1 ((Finset.mem_filter.mp hf₁).2.1 (midSlot j₂) hi2Pl)
  have hRewriteGe : (∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid, w f *
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
      μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl,
        w f * (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω := by
    rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
      (fun s => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r) \ F_pl, w f * (indF f s - indF f st)) ω hFib hNotAb hNonempty]
    have hL : (∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid, w f * ∑ s, oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
          ∑ f ∈ placedMids.biUnion F_new, w f * (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) := by
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_biUnion hFnewDisj, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hIndStZero f (Finset.biUnion_subset.mpr hFnewSub hf), sub_zero]; ring
    rw [hL]; refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hFnewSub) fun f hf _ => ?_
    rw [hIndStZero f hf, sub_zero]; exact mul_nonneg (hw f).1 (by dsimp [indF]; split_ifs <;> norm_num)
  refine le_trans ?_ hRewriteGe
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j_mid hjM => ?_
  set i₀ := midSlot j_mid
  set c₀ := band3RegionResCell (r.template.region i₀)
  have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
  have hi₀0 : i₀.1 ≠ 0 := by simp [i₀, midSlot]
  by_cases hAct : c₀ ∈ spec.A_cur j
  · have hPropC0 := paperRefinedCell_active_properties hj hAct
    have hPickNN : 0 ≤ pickC c₀ := by dsimp [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
    let sigMatch : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → Prop :=
      fun f => ∀ i ∈ r.template.nonRootOpenSlots, siteStateSig st (f i) = r.template.sig i
    let isSelfGB : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → Prop :=
      fun f => ∃ i ∈ r.template.nonRootOpenSlots, f i ∈ geometricBlocked st.placed (f i₀)
    have hPerF : ∀ f ∈ F_new j_mid,
        pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) -
        pickC c₀ * (if sigMatch f ∧ isSelfGB f then (1 : ℝ) else 0) -
        pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) ≤
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := fun f hf => by
      have hSumNN : 0 ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (oneStepWeight_nonneg spec j st s) (by dsimp [indF]; split_ifs <;> norm_num)
      by_cases hSM : sigMatch f
      · by_cases hGB : isSelfGB f
        · rw [if_pos hSM, if_pos ⟨hSM, hGB⟩]; nlinarith [show 0 ≤ pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) by positivity]
        · rw [if_pos hSM, if_neg (fun h => hGB h.2), mul_one, mul_zero, sub_zero]
          rcases Finset.mem_filter.mp hf with ⟨hfG, hPlF, hMidOp, hAllOp⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0P, _, _⟩
          set v₀ := f i₀
          have hvCell : v₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
            Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀0)⟩
          have hPickEq : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) ({v₀} : Finset _) = pickC c₀ := by
            rw [← oneStepPickProb_sum_subset]
            have hS : (∑ x : Fin n × Fin n, if x ∈ ({v₀} : Finset _) then oneStepPickProb spec j st x else 0) = oneStepPickProb spec j st v₀ := by simp
            rw [hS, oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ v₀ hvCell]
          have hGoodImplies1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 = v₀ →
              (∀ i ∈ r.template.nonRootOpenSlots, s.2.2 (f i) = false ∧ ∀ d : PaperBand1DirIdx p.R0, s.2.1 (band1LineOfPtDir d (f i)) = false) →
              indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 1 := fun s hsw hNoBad => by
            dsimp [indF]; rw [if_pos]; constructor
            · intro i hi0 hPlI
              have hiM : i ∈ r.template.nonRootPlacedSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlI⟩, hi0⟩
              unfold stepFromCoins; rw [hsw]
              by_cases hiEq : i = i₀
              · rw [hiEq]; exact Finset.mem_insert_self v₀ st.placed
              · exact Finset.mem_insert_of_mem (hPlF i (Finset.mem_erase.mpr ⟨hiEq, hiM⟩))
            · intro i hi0 hiOp
              have hiM : i ∈ r.template.nonRootOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiOp⟩, hi0⟩
              have hiNe : i ≠ i₀ := fun h => by rw [h, Band3PathTemplateRes.isPlaced_midSlot, hPlJ] at hiOp; cases hiOp
              have hNoB23 : v₀ ∉ band23KillerSet spec st (f i) := fun hIn => by
                have hSub := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st (f i) hIn)).2
                apply hGB; refine ⟨i, hiM, ?_⟩
                rcases (Finset.mem_filter.mp hSub).2 with hEq | ⟨p₀, hpPl, hCol⟩
                · exact absurd (hInj hEq.symm) hiNe
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
              have hNoLine : ∀ d : PaperBand1DirIdx p.R0,
                  ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) := fun d => by
                rw [hsw]; rintro (hIn | hV)
                · have hLe := stk_bdyLineHeight_le_R0_of_mem_band1Line d (fun h => hiNe (hInj h)) hIn
                  have hGt := hR0P i i₀ hiNe; omega
                · rw [(hNoBad i hiM).2 d] at hV; cases hV
              have hOpenNext : f i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet :=
                (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1
                  (hAllOp i hiM) (hsw ▸ hMidOp) s.2.1 s.2.2).mpr ⟨hsw ▸ hNoB23, (hNoBad i hiM).1, fun d _ => hNoLine d⟩
              refine ⟨hOpenNext, funext fun d => ?_⟩
              rw [← hSM i hiM]
              cases hS : siteStateSig st (f i) d
              · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i hiM) s.1 s.2.1 s.2.2 d hS, decide_eq_false (hNoLine d)]
              · exact stepFromCoins_site_sig_stay_true spec.linePts st (f i) s.1 s.2.1 s.2.2 d hS (hNoLine d)
          have hPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              (if s.1 ∈ ({v₀} : Finset _) then oneStepWeight spec j st s else 0) -
              (∑ i ∈ r.template.nonRootOpenSlots,
                ((if s.1 ∈ ({v₀} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                 ∑ d : PaperBand1DirIdx p.R0,
                   if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)) ≤
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := fun s => by
            have hW0 := oneStepWeight_nonneg spec j st s
            have hIndNN : 0 ≤ indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by dsimp [indF]; split_ifs <;> norm_num
            by_cases hsw : s.1 = v₀
            · rw [if_pos (Finset.mem_singleton.mpr hsw)]
              by_cases hAllGood : ∀ i ∈ r.template.nonRootOpenSlots, s.2.2 (f i) = false ∧ ∀ d : PaperBand1DirIdx p.R0, s.2.1 (band1LineOfPtDir d (f i)) = false
              · rw [hGoodImplies1 s hsw hAllGood, mul_one]
                have hBadNN : 0 ≤ ∑ i ∈ r.template.nonRootOpenSlots,
                    ((if s.1 ∈ ({v₀} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                     ∑ d : PaperBand1DirIdx p.R0, if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0) :=
                  Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
                linarith
              · push Not at hAllGood; rcases hAllGood with ⟨i, hi, hBadI⟩
                have hBadGe : oneStepWeight spec j st s ≤ ∑ i' ∈ r.template.nonRootOpenSlots,
                    ((if s.1 ∈ ({v₀} : Finset _) ∧ s.2.2 (f i') = true then oneStepWeight spec j st s else 0) +
                     ∑ d : PaperBand1DirIdx p.R0, if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i')) = true then oneStepWeight spec j st s else 0) := by
                  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)) hi)
                  by_cases hT : s.2.2 (f i) = true
                  · rw [if_pos ⟨Finset.mem_singleton.mpr hsw, hT⟩]
                    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0))) fun d _ => (by split_ifs <;> linarith : 0 ≤ if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)]
                  · rcases hBadI (Bool.eq_false_iff.mpr hT) with ⟨d, hd⟩
                    have hDGe : oneStepWeight spec j st s ≤ ∑ d' : PaperBand1DirIdx p.R0,
                        if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d' (f i)) = true then oneStepWeight spec j st s else 0 :=
                      le_trans (by rw [if_pos ⟨Finset.mem_singleton.mpr hsw, Bool.eq_true_of_not_eq_false hd⟩])
                        (Finset.single_le_sum (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ d))
                    linarith [show 0 ≤ if s.1 ∈ ({v₀} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0 by split_ifs <;> linarith]
                nlinarith
            · have hNotM : s.1 ∉ ({v₀} : Finset _) := fun h => hsw (Finset.mem_singleton.mp h)
              simp only [hNotM, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_self]
              exact mul_nonneg hW0 hIndNN
          have hSumPt := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hPt s
          rw [Finset.sum_sub_distrib, oneStepWeight_realHit, hPickEq, Finset.sum_comm] at hSumPt
          have hBadBound : (∑ i ∈ r.template.nonRootOpenSlots, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                ((if s.1 ∈ ({v₀} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                 ∑ d : PaperBand1DirIdx p.R0, if s.1 ∈ ({v₀} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)) ≤
              pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) := by
            calc _ = ∑ i ∈ r.template.nonRootOpenSlots, (pickC c₀ * pThinOfState spec j st (f i) +
                    ∑ d : PaperBand1DirIdx p.R0, pickC c₀ * pVirtOfState spec j st (band1LineOfPtDir d (f i))) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_add_distrib, oneStepWeight_realAndThin, hPickEq, Finset.sum_comm]
                  congr 1; exact Finset.sum_congr rfl fun d _ => by rw [oneStepWeight_realAndVirt, hPickEq]
              _ ≤ ∑ _i ∈ r.template.nonRootOpenSlots, (pickC c₀ * P_thin_max + (D : ℝ) * (pickC c₀ * R1_max)) :=
                  Finset.sum_le_sum fun i hi => add_le_add (mul_le_mul_of_nonneg_left (hThinLe (f i) (hAllOp i hi)) hPickNN)
                    (calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, (pickC c₀ * R1_max) := Finset.sum_le_sum fun d _ =>
                            mul_le_mul_of_nonneg_left (le_trans (pVirtOfState_le_targetRate spec j st _ (band1BlockTargetRate_nonneg _ _ _ _ _)) (hR1Le _)) hPickNN
                      _ = (D : ℝ) * (pickC c₀ * R1_max) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
              _ = (m : ℝ) * (pickC c₀ * P_thin_max + (D : ℝ) * (pickC c₀ * R1_max)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = _ := by ring
          linarith
      · rw [if_neg hSM, if_neg (fun h => hSM h.1), mul_zero]
        nlinarith [show 0 ≤ pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) by positivity]
    have hP0 := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ (fun _ => false) j
    have hSumMatch : (∑ f ∈ F_new j_mid, w f * (if sigMatch f then (1 : ℝ) else 0)) =
        ∑ σ : Band1StateSig p.R0, wCount (stkResUnplace r j_mid σ).template := by
      have hEach : ∀ σ : Band1StateSig p.R0,
          wCount (stkResUnplace r j_mid σ).template = ∑ f ∈ F_new j_mid, if sigMatch f ∧ siteStateSig st (f i₀) = σ then w f else 0 := fun σ => by
        dsimp [wCount]; have hP := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j
        have hG := r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ).template rfl
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext f; simp only [stkResValidSet, F_new, Finset.mem_filter, hG]
        constructor
        · rintro ⟨hfG, hfV⟩
          have hi0Op : i₀ ∈ (stkResUnplace r j_mid σ).template.nonRootOpenSlots := by rw [hP.2.2.1]; exact Finset.mem_insert_self _ _
          have hfMid := hfV.2 i₀ (Finset.mem_filter.mp hi0Op).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi0Op).1).2
          have hfOp : ∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet ∧ siteStateSig st (f i) = r.template.sig i := fun i hi => by
            have hi' : i ∈ (stkResUnplace r j_mid σ).template.nonRootOpenSlots := by rw [hP.2.2.1]; exact Finset.mem_insert_of_mem hi
            have h2 := hfV.2 i (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
            have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (show i₀ ∈ r.template.nonRootOpenSlots by rw [← h]; exact hi)
            exact ⟨h2.1, by rw [h2.2]; exact Function.update_of_ne hNe _ _⟩
          exact ⟨⟨hfG, fun i hi => by
            have hi' : i ∈ (stkResUnplace r j_mid σ).template.nonRootPlacedSlots := by rw [hP.2.1]; exact hi
            exact hfV.1 i (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2,
            hfMid.1, fun i hi => (hfOp i hi).1⟩, fun i hi => (hfOp i hi).2, by rw [hfMid.2]; exact Function.update_self i₀ σ r.template.sig⟩
        · rintro ⟨⟨hfG, hfPl, hfMidO, hfOp⟩, hSM, hS0⟩
          refine ⟨hfG, fun i hi0 hPl' => hfPl i (by rw [← hP.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl'⟩, hi0⟩),
            fun i hi0 hOp' => ?_⟩
          have hi' : i ∈ insert i₀ r.template.nonRootOpenSlots := by rw [← hP.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp'⟩, hi0⟩
          rcases Finset.mem_insert.mp hi' with rfl | hiO
          · exact ⟨hfMidO, by rw [hS0]; exact (Function.update_self i₀ σ r.template.sig).symm⟩
          · have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (show i₀ ∈ r.template.nonRootOpenSlots by rw [← h]; exact hiO)
            exact ⟨hfOp i hiO, by rw [hSM i hiO]; exact (Function.update_of_ne hNe σ r.template.sig).symm⟩
      simp_rw [hEach]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hSM : sigMatch f
      · rw [if_pos hSM, mul_one, Finset.sum_eq_single (siteStateSig st (f i₀))]
        · rw [if_pos ⟨hSM, rfl⟩]
        · intro σ _ hne; exact if_neg (fun h => hne h.2.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hSM, mul_zero]; exact (Finset.sum_eq_zero fun σ _ => if_neg (fun h => hSM h.1)).symm
    have hSelfGBCard : ((F_new j_mid |>.filter fun f => sigMatch f ∧ isSelfGB f).card : ℝ) ≤
        (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hSub : (F_new j_mid |>.filter fun f => sigMatch f ∧ isSelfGB f) ⊆
          (Finset.univ : Finset (Band1StateSig p.R0)).biUnion fun σ =>
            (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st).filter isSelfGB := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfN, hSM, hGB⟩
        rcases Finset.mem_filter.mp hfN with ⟨hfG, hfPl, hMidO, hfOp⟩
        have hP := stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ (siteStateSig st (f i₀)) j
        refine Finset.mem_biUnion.mpr ⟨siteStateSig st (f i₀), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, hGB⟩⟩
        · rw [r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid (siteStateSig st (f i₀))).template rfl]; exact hfG
        · intro i hi0 hPl'; exact hfPl i (by rw [← hP.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl'⟩, hi0⟩)
        · intro i hi0 hOp'
          have hi' : i ∈ insert i₀ r.template.nonRootOpenSlots := by rw [← hP.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp'⟩, hi0⟩
          rcases Finset.mem_insert.mp hi' with rfl | hiO
          · exact ⟨hMidO, (Function.update_self i₀ (siteStateSig st (f i₀)) r.template.sig).symm⟩
          · have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (show i₀ ∈ r.template.nonRootOpenSlots by rw [← h]; exact hiO)
            exact ⟨hfOp i hiO, by rw [hSM i hiO]; exact (Function.update_of_ne hNe (siteStateSig st (f i₀)) r.template.sig).symm⟩
      have hU : (((F_new j_mid |>.filter fun f => sigMatch f ∧ isSelfGB f).card : ℕ) : ℝ) ≤
          ∑ σ : Band1StateSig p.R0, (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st).filter isSelfGB).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hEach : ∀ σ : Band1StateSig p.R0,
          (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st).filter isSelfGB).card : ℝ) ≤
          C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := fun σ => by
        have h1 := stkRes_sharp_selfGeomBlocked_le (pref := pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
          hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hj.le hCstk1
          hInvSt hDisj hHS hStk1 hPreExt hNotHaz hQSlLo hMomMicro hMomBdy r hNotRet j_mid hPlJ σ ⟨hPropC0.2.2.1, hPropC0.2.2.2⟩
        dsimp only at h1
        have h1' : (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st).filter isSelfGB).card : ℝ) ≤ _ :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card fun f hf => finset_mem_filter_mk (finset_mem_filter_val hf))) h1
        rw [(stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j).2.2.2.2.1] at h1'; dsimp [C_self, C_gbAll, C_w, K_ref, D] at h1' ⊢; linarith
      have hCardSig : ((Fintype.card (Band1StateSig p.R0) : ℕ) : ℝ) = (2 : ℝ) ^ D := by
        unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
      calc _ ≤ ∑ _σ : Band1StateSig p.R0, C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
              stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := le_trans hU (Finset.sum_le_sum fun σ _ => hEach σ)
        _ = (2 : ℝ) ^ D * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardSig]
        _ = _ := by ring
    have hFnewCard : (F_new j_mid |>.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hSub : F_new j_mid ⊆ (Finset.univ : Finset (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ⟩) st := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hMidO, hfOp⟩
        refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
        · rw [r.withTemplate_geo_eq hn p.R0 M_dir RB2 hm D₀ p.Mstk ⟨Function.update r.template.midPlaced j_mid false, r.template.region, fun i => siteStateSig st (f i)⟩ rfl]; exact hfG
        · intro i hi0 hPl'; exact hfPl i (by rw [← hP0.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl'⟩, hi0⟩)
        · intro i hi0 hOp'
          have hiM : i ∈ insert i₀ r.template.nonRootOpenSlots := by rw [← hP0.2.2.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp'⟩, hi0⟩
          rcases Finset.mem_insert.mp hiM with rfl | hiO
          · exact ⟨hMidO, rfl⟩
          · exact ⟨hfOp i hiO, rfl⟩
      have hSum : (F_new j_mid |>.card : ℝ) ≤ ∑ σ, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk
          (r.withTemplate ⟨Function.update r.template.midPlaced j_mid false, r.template.region, σ⟩) st := by
        simp_rw [stkResRawCount_eq_card_validSet]; exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      have hCardS : ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
        rw [hSig, ← pow_mul]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp only [p]; have := r.len.2; omega))
      calc _ ≤ ∑ _σ : Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0,
              C_stk_all * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
            le_trans hSum (Finset.sum_le_sum fun σ _ => by have h1 := hRawUnpBd j_mid hPlJ hAct σ; rw [← hP0.2.2.2.2.1]; exact h1)
        _ = ((Fintype.card (Fin (2 * (r.len.1 + 1) + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCstkAll (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ concreteQSlCell hn M_dir RB2 j c₀ from (Real.exp_pos _).le)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j))); linarith
    have hGBSum : (∑ f ∈ F_new j_mid, w f * (pickC c₀ * (if sigMatch f ∧ isSelfGB f then (1 : ℝ) else 0))) ≤
        W_max * pickC c₀ * ((F_new j_mid |>.filter fun f => sigMatch f ∧ isSelfGB f).card : ℝ) := by
      calc _ ≤ ∑ f ∈ F_new j_mid, (if sigMatch f ∧ isSelfGB f then W_max * pickC c₀ else 0) :=
            Finset.sum_le_sum fun f _ => by
              split_ifs
              · rw [mul_one]; nlinarith [(hw f).2]
              · simp
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hSumPerF := Finset.sum_le_sum fun f (hf : f ∈ F_new j_mid) => mul_le_mul_of_nonneg_left (hPerF f hf) (hw f).1
    have hLHS : ∑ f ∈ F_new j_mid, w f * (pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) -
          pickC c₀ * (if sigMatch f ∧ isSelfGB f then (1 : ℝ) else 0) -
          pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max))) =
        pickC c₀ * (∑ σ : Band1StateSig p.R0, wCount (stkResUnplace r j_mid σ).template) -
        (∑ f ∈ F_new j_mid, w f * (pickC c₀ * (if sigMatch f ∧ isSelfGB f then (1 : ℝ) else 0))) -
        (∑ f ∈ F_new j_mid, w f * (pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)))) := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hSumMatch, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
    have hThinSum : (∑ f ∈ F_new j_mid, w f * (pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)))) ≤
        (F_new j_mid |>.card : ℝ) * (W_max * pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max))) := by
      calc _ ≤ ∑ _f ∈ F_new j_mid, (W_max * pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max))) :=
            Finset.sum_le_sum fun f _ => by have := mul_le_mul_of_nonneg_right (hw f).2 (by positivity : 0 ≤ pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max))); linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hLHS] at hSumPerF
    have h1 := mul_le_mul_of_nonneg_left hSelfGBCard (mul_nonneg hWMax0 hPickNN)
    have h2 := mul_le_mul_of_nonneg_right hFnewCard (by positivity : 0 ≤ W_max * pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)))
    linarith
  · have hPick0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
    dsimp only; rw [hPick0]; simp only [zero_mul, mul_zero, sub_self]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (hw f).1 (Finset.sum_nonneg fun s _ =>
      mul_nonneg (oneStepWeight_nonneg spec j st s) (by dsimp [indF]; split_ifs <;> norm_num))

/-- One-step root-retirement probability bound: `P(s.1 = r.root | ℱ_j) ≤ pickC c_root`. -/
lemma stkRes_oneStep_retire_prob_le {n M_dir RB2 m_micro D₀ j : ℕ}
    (hn : 0 < n) (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let c_root := paperRefinedCellOfPt hn p.R0 M_dir r.root
    let pickC_root : ℝ := if c_root ∈ spec.A_cur j then spec.pCell j c_root / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_root).card : ℝ) else 0
    (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = r.root then oneStepWeight spec j st s else 0) ≤ pickC_root := by
  intro p spec c_root pickC_root
  have h1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = r.root then oneStepWeight spec j st s else 0) =
      oneStepPickProb spec j st r.root := by
    have hEq : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = r.root then oneStepWeight spec j st s else 0) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ ({r.root} : Finset _) then oneStepWeight spec j st s else 0 :=
      Finset.sum_congr rfl fun s _ => by simp
    rw [hEq, oneStepWeight_realHit, ← oneStepPickProb_sum_subset]; simp
  rw [h1]
  by_cases hOp : r.root ∈ st.openSet
  · have hMem : r.root ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c_root :=
      Finset.mem_inter.mpr ⟨hOp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c_root r.root hMem]
  · have hP0 : oneStepPickProb spec j st r.root = 0 := by
      unfold oneStepPickProb
      exact Finset.sum_eq_zero fun c _ => if_neg fun h => hOp (Finset.mem_inter.mp h).1
    rw [hP0]; dsimp [pickC_root]; split_ifs with hA
    · exact div_nonneg (spec.hp0 j c_root hA) (Nat.cast_nonneg _)
    · exact le_rfl

/-- On `s.1 = r.root`, `stkResRawCount r (stepFromCoins ...) ≤ stkResRawCount r st` (no new realizations can
    be created because `f 0 = r.root` and `f` is injective, so `f (midSlot j_mid) ≠ r.root`)! -/
lemma stkResRawCount_next_le_of_pick_root {n M_dir RB2 m_micro D₀ : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (virt : PaperBand1LineIdx n certScheduleBaseActual.R0 → Bool) (thin : (Fin n × Fin n) → Bool)
    (linePts : PaperBand1LineIdx n certScheduleBaseActual.R0 → Finset (Fin n × Fin n)) :
    stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r
      (stepFromCoins linePts st r.root virt thin) ≤
    ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r).filter fun f =>
        (∀ i ∈ r.template.nonRootPlacedSlots, f i ∈ st.placed) ∧
        (∀ i ∈ r.template.nonRootOpenSlots, f i ∈ st.openSet)).card := by
  rw [stkResRawCount_eq_card_validSet]
  refine Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)
  rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
  have hG := (Finset.mem_filter.mp hfG).2
  refine Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩
  · have hP := hfPl i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    unfold stepFromCoins at hP
    refine (Finset.mem_insert.mp hP).resolve_left fun hEq => ?_
    have h0 : i = ⟨0, by omega⟩ := hG.1 (hEq.trans hG.2.1.symm)
    exact (Finset.mem_filter.mp hi).2 (congrArg Fin.val h0)
  · exact stk_stepFromCoins_openSet_subset linePts st r.root virt thin
      (hfOp i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1

/-- Tail open slots of `r` (`i ∈ nonRootOpenSlots` strictly past the `(r.len.1)`-th junction `2 * r.len.1`):
    for depth 1 (`r.len.1 = 0`), this is ALL of `nonRootOpenSlots`; for depth `≥ 2`, it is `{2*r.len.1+2}`
    (if `midPlaced last = true`) or `{2*r.len.1+1, 2*r.len.1+2}` (if `midPlaced last = false`). -/
def stkTailOpenSlots {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : Finset (Fin (2 * (r.len.1 + 1) + 1)) :=
  r.template.nonRootOpenSlots.filter fun i => 2 * r.len.1 < i.1

lemma stkTailOpenSlots_of_len_zero {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (h0 : r.len.1 = 0) :
    stkTailOpenSlots r = r.template.nonRootOpenSlots := by
  ext i; simp only [stkTailOpenSlots, Finset.mem_filter, h0, mul_zero, and_iff_left_iff_imp]
  intro hi; have := (Finset.mem_filter.mp hi).2; omega

/-- Uniform depth-1 barrier envelope: `stkResBarrierExact q r₁ j ≤ C_bar1 * (egloL n)^15 * egloEClock p n j * stkResVScale r₁ j`,
    with `C_bar1` completely independent of `n, j, r₁`! -/
lemma stkResBarrierExact_depth1_le_eClock (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (r₁ : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen0 : r₁.len.1 = 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_bar1 : ℝ := (q.Bstk : ℝ) ^ (p.Mstk - 1) * (8 : ℝ) ^ 2 +
      2 * conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
    stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r₁ j ≤
      C_bar1 * (egloL n) ^ 15 * egloEClock p n j * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j := by
  intro p hn D C_bar1
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLGe1 : (1 : ℝ) ≤ egloL n := egloL_ge_one (by omega)
  have hRhoLe : ∀ c : PaperRefinedCell p.R0, concreteRhoCell n j c ≤ 7 := fun c =>
    unifiedStepCellDensity_le_seven hnSize hjN c
  have hBeta1Le : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), concreteBeta1Cell M_dir n j c d ≤ 1 := fun c d => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of
    have h0 := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
    have hE : 1 + band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d)) ≤
        Real.exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))) := by
      linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d)))]
    rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith)
  have hSigLe1 : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0), band1SigProbStep M_dir n j c σ ≤ 1 := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_le_one₀ (fun d _ => ?_) (fun d _ => ?_)
    · split_ifs
      · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
      · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · split_ifs
      · exact hBeta1Le c d
      · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
  have hPlCard : r₁.template.nonRootPlacedSlots.card ≤ 2 := by
    have : r₁.template.nonRootPlacedSlots.card ≤ 2 * (r₁.len.1 + 1) + 1 :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
    have hNot0 : (⟨0, by omega⟩ : Fin (2 * (r₁.len.1 + 1) + 1)) ∉ r₁.template.nonRootPlacedSlots := fun h => (Finset.mem_filter.mp h).2 rfl
    have hSub : r₁.template.nonRootPlacedSlots ⊆ Finset.univ.erase ⟨0, by omega⟩ := fun x hx => Finset.mem_erase.mpr ⟨fun h => hNot0 (h ▸ hx), Finset.mem_univ _⟩
    have := Finset.card_le_card hSub; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; omega
  have hOpCard : r₁.template.nonRootOpenSlots.card ≤ 2 := by
    have hNot0 : (⟨0, by omega⟩ : Fin (2 * (r₁.len.1 + 1) + 1)) ∉ r₁.template.nonRootOpenSlots := fun h => (Finset.mem_filter.mp h).2 rfl
    have hSub : r₁.template.nonRootOpenSlots ⊆ Finset.univ.erase ⟨0, by omega⟩ := fun x hx => Finset.mem_erase.mpr ⟨fun h => hNot0 (h ▸ hx), Finset.mem_univ _⟩
    have := Finset.card_le_card hSub; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; omega
  have hB0Le1 : stkBeta0Prod r₁ j ≤ 1 := by
    unfold stkBeta0Prod; refine Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) fun _ _ =>
      Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => by
        unfold band1Beta0Step band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
  have hVScExLe : stkResVScaleExact hn M_dir RB2 hm D₀ p.Mstk r₁ j ≤ (8 : ℝ) ^ 2 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j := by
    unfold stkResVScaleExact stkResVScaleFull
    have hV0 := stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r₁ j
    have hPlP : (∏ i ∈ r₁.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) ≤ (8 : ℝ) ^ 2 := by
      calc _ ≤ ∏ _i ∈ r₁.template.nonRootPlacedSlots, (8 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _)
              (fun i _ => le_trans (hRhoLe (band3RegionResCell (r₁.template.region i))) (by norm_num))
        _ = (8 : ℝ) ^ r₁.template.nonRootPlacedSlots.card := Finset.prod_const _
        _ ≤ (8 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hPlCard
    have hBeta1P0 : 0 ≤ ∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r₁.template.sig i d = true),
        concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _
    have hBeta1P1 : (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r₁.template.sig i d = true),
        concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _)
        (fun _ _ => Finset.prod_le_one₀ (fun _ _ => concreteBeta1Cell_nonneg M_dir n j _ _) (fun _ _ => hBeta1Le _ _))
    have hM1 : stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j *
          (∏ i ∈ r₁.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) *
          (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx certScheduleBaseActual.R0 => r₁.template.sig i d = true),
            concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) ≤
        (8 : ℝ) ^ 2 * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j := by
      calc _ ≤ stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j * (8 : ℝ) ^ 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPlP hV0) hBeta1P1 hBeta1P0 (mul_nonneg hV0 (by norm_num))
        _ = _ := by ring
    exact le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hV0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg j _)) hBeta1P0) hB0Le1) hM1
  have hAmpLe : ∀ x : ℝ, 0 ≤ x → localAmp (conK1Post q) (Real.log (n : ℝ)) x ≤ Real.exp (conK1Post q) := fun x hx =>
    (localAmp_bounds (conK1Post_pos q).le hLogPos hx).2
  have hExpT : Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤ Real.exp (conK2Post q * p.T) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (conK2Post_pos q).le)
    rw [div_le_iff₀ hnPos]
    exact le_trans (Nat.cast_le.mpr hjN) (Nat.floor_le (by have := p.hT_pos; unfold certMass at *; positivity))
  have hLNegLe1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hLGe1 (neg_nonpos.mpr (by positivity))
  have hPL1 : r₁.pathLen = 1 := by unfold StkResIdx.pathLen; omega
  have hBpow0 : (0 : ℝ) ≤ (q.Bstk : ℝ) ^ (p.Mstk - 1) := pow_nonneg q.Bstk_pos.le _
  have h8D0 : 0 ≤ (8 * Real.exp (conK1Post q)) ^ (2 * D + 2) := pow_nonneg (by positivity) _
  have hWCritLe : stkResWCrit q hn M_dir RB2 hm D₀ p.Mstk r₁ j ≤
      conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2) *
        (egloL n) ^ 15 * egloEClock p n j * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j := by
    unfold stkResWCrit stkResPostGVVScaleExact stkCV
    rw [hPL1]
    have hP1 : (∏ i ∈ r₁.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r₁.template.region i)) + 1)) ≤
        (8 * Real.exp (conK1Post q)) ^ 2 := by
      calc _ ≤ ∏ _i ∈ r₁.template.nonRootPlacedSlots, (8 * Real.exp (conK1Post q)) :=
            Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one))
              (fun i _ => by have hR0 : 0 ≤ concreteRhoCell n j (band3RegionResCell (r₁.template.region i)) := concreteRhoCell_nonneg (n := n) j _
                             have hA := hAmpLe _ hR0
                             have hR := hRhoLe (band3RegionResCell (r₁.template.region i))
                             calc _ ≤ Real.exp (conK1Post q) * 8 := mul_le_mul hA (by linarith) (by linarith) (Real.exp_pos _).le
                               _ = 8 * Real.exp (conK1Post q) := by ring)
        _ = (8 * Real.exp (conK1Post q)) ^ r₁.template.nonRootPlacedSlots.card := Finset.prod_const _
        _ ≤ (8 * Real.exp (conK1Post q)) ^ 2 := pow_le_pow_right₀ (by have := Real.one_le_exp (conK1Post_pos q).le; linarith) hPlCard
    have hP2 : (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d + 1)) ≤
        (8 * Real.exp (conK1Post q)) ^ (2 * D) := by
      have hIn : ∀ i ∈ r₁.template.nonRootOpenSlots, (∏ d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d + 1)) ≤
          (8 * Real.exp (conK1Post q)) ^ D := fun i _ => by
        calc _ ≤ ∏ _d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true), (8 * Real.exp (conK1Post q)) :=
              Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
                (fun d _ => by have hB0 : 0 ≤ concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d := concreteBeta1Cell_nonneg M_dir n j _ _
                               have hA := hAmpLe _ hB0; have hB1 := hBeta1Le (band3RegionResCell (r₁.template.region i)) d
                               calc _ ≤ Real.exp (conK1Post q) * 8 := mul_le_mul hA (by linarith) (by linarith) (Real.exp_pos _).le
                                 _ = 8 * Real.exp (conK1Post q) := by ring)
          _ = (8 * Real.exp (conK1Post q)) ^ (Finset.univ.filter (fun d => r₁.template.sig i d = true)).card := Finset.prod_const _
          _ ≤ (8 * Real.exp (conK1Post q)) ^ D := pow_le_pow_right₀ (by have := Real.one_le_exp (conK1Post_pos q).le; linarith) (Finset.card_le_univ _)
      calc _ ≤ ∏ _i ∈ r₁.template.nonRootOpenSlots, (8 * Real.exp (conK1Post q)) ^ D :=
            Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)) hIn
        _ = ((8 * Real.exp (conK1Post q)) ^ D) ^ r₁.template.nonRootOpenSlots.card := Finset.prod_const _
        _ ≤ ((8 * Real.exp (conK1Post q)) ^ D) ^ 2 := pow_le_pow_right₀ (one_le_pow₀ (by have := Real.one_le_exp (conK1Post_pos q).le; linarith)) hOpCard
        _ = (8 * Real.exp (conK1Post q)) ^ (2 * D) := by rw [← pow_mul, Nat.mul_comm]
    have hProdAll : ((∏ i ∈ r₁.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r₁.template.region i)) + 1)) *
          (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d + 1))) ≤
        (8 * Real.exp (conK1Post q)) ^ (2 * D + 2) := by
      rw [pow_add]; have hM := mul_le_mul hP1 hP2 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)) (by positivity)
      linarith
    have hPreLe : (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) ≤
        (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * 1 * Real.exp (conK2Post q * p.T) := by
      have h0 : 0 ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j :=
        mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one hLGe1) 15) hBpow0) (egloEClock_pos p n j).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hLNegLe1 h0) hExpT (Real.exp_pos _).le (by linarith)
    have hM1 := mul_le_mul hPreLe hProdAll (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (concreteRhoCell_nonneg (n := n) j _) zero_le_one)) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one hLGe1) 15) hBpow0) (egloEClock_pos p n j).le) zero_le_one) (Real.exp_pos _).le)
    have hV0 := stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r₁ j
    have hB0NN : 0 ≤ stkBeta0Prod r₁ j := by unfold stkBeta0Prod; exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hEqL : conBeta0Inv * ((egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
          (∏ i ∈ r₁.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r₁.template.region i)) + 1)) *
          (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d + 1)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j * stkBeta0Prod r₁ j) =
        conBeta0Inv * (((egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
          Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)))) *
          ((∏ i ∈ r₁.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r₁.template.region i))) *
            (concreteRhoCell n j (band3RegionResCell (r₁.template.region i)) + 1)) *
           (∏ i ∈ r₁.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r₁.template.sig i d = true),
            localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d) *
              (concreteBeta1Cell M_dir n j (band3RegionResCell (r₁.template.region i)) d + 1)))) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j * stkBeta0Prod r₁ j := by ring
    rw [hEqL]
    calc _ ≤ conBeta0Inv * (((egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * 1 * Real.exp (conK2Post q * p.T)) *
              (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)) *
              stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j * stkBeta0Prod r₁ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 conBeta0Inv_pos.le) hV0) hB0NN
      _ ≤ conBeta0Inv * (((egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j * 1 * Real.exp (conK2Post q * p.T)) *
              (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)) *
              stkResVScale hn M_dir RB2 hm D₀ p.Mstk r₁ j :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg conBeta0Inv_pos.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one hLGe1) 15) hBpow0) (egloEClock_pos p n j).le) zero_le_one) (Real.exp_pos _).le) h8D0)) hV0) hB0Le1
      _ = _ := by ring
  unfold stkResBarrierExact stkResFV stkCV
  rw [hPL1]
  have hFV0 : 0 ≤ (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - 1) * egloEClock p n j :=
    mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one hLGe1) 15) hBpow0) (egloEClock_pos p n j).le
  have h1 := mul_le_mul_of_nonneg_left hVScExLe hFV0
  dsimp only [C_bar1]; linarith

/-- Exact linear promotion and creation identities for `stkResVRef r j` (works for BOTH depth-1 `r` and any `stkResTail1 r hLen y`)! -/
lemma stkRes_vRef_lin_identities (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let placedMids : Finset (Fin (r.len.1 + 1)) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    (stkResPromoLin r j * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j =
      ∑ i ∈ r.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j) ∧
    (stkResCreateLin r j * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j =
      ∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
        (u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
          ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j) ∧
    (∀ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
      ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j =
        ((n : ℝ) * qHat₀ / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) := by
  intro p hn placedMids
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hUnpSum : ∀ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
      ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j =
        ((n : ℝ) * qHat₀ / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j := fun j_mid hjM => by
    dsimp only
    have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
    have hiPl : midSlot j_mid ∈ r.template.nonRootPlacedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩, by simp [midSlot]⟩
    have hRho := hRhoPos (midSlot j_mid) hiPl
    have hEach : ∀ σ : Band1StateSig p.R0,
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j =
        band1SigProbStep M_dir n j (band3RegionResCell (r.template.region (midSlot j_mid))) σ *
          (((n : ℝ) / concreteRhoCell n j (band3RegionResCell (r.template.region (midSlot j_mid)))) *
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot j_mid))) *
            stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) := fun σ => by
      have hP := (stkResUnplace_props (RB2 := RB2) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.1 hRho |>.1
      linarith
    simp_rw [hEach]; rw [← Finset.sum_mul, sum_band1SigProbStep_eq_prod]
    unfold concreteQHatGen concreteQSlCell band1BetaTotStep; ring
  refine ⟨?_, ?_, hUnpSum⟩
  · unfold stkResPromoLin; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d hd => ?_
    have hdT : r.template.sig i d = true := (Finset.mem_filter.mp hd).2
    have hP := (stkResDemoteSig_props (RB2 := RB2) q hn hm r i hi d hdT j).2.2.2.1 (hBetaPos i hi d hdT) |>.1
    rw [hP]; ring
  · unfold stkResCreateLin
    have hPlEq : r.template.nonRootPlacedSlots = placedMids.image midSlot := by
      ext i; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
        placedMids, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hPl, _⟩; unfold Band3PathTemplateRes.isPlaced at hPl
        split_ifs at hPl with hOdd
        · exact ⟨⟨i.1 / 2, by have := i.2; omega⟩, hPl, Fin.ext (by simp [midSlot]; omega)⟩
      · rintro ⟨j_mid, hPl, rfl⟩; exact ⟨by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPl, by simp [midSlot]⟩
    have hInjM : Function.Injective (midSlot (m := r.len.1 + 1)) := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)
    rw [hPlEq, Finset.sum_image (fun _ _ _ _ h => hInjM h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j_mid hjM => ?_
    rw [hUnpSum j_mid hjM]
    have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
    have hiPl : midSlot j_mid ∈ r.template.nonRootPlacedSlots :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩, by simp [midSlot]⟩
    have hRho := hRhoPos (midSlot j_mid) hiPl
    set c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
    have hQHatPos : 0 < concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀ := by
      unfold concreteQHatGen
      exact mul_pos (Finset.prod_pos fun d _ => by
        unfold band1BetaTotStepGen betaTotOf
        have := band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c₀.band1Band d))
        have := Real.exp_pos (-(band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c₀.band1Band d))))
        positivity) (Real.exp_pos _)
    field_simp [hnPos.ne', hRho.ne', hQHatPos.ne']

set_option maxHeartbeats 3200000 in
/-- **PREFIX-TAIL SPLITTING IDENTITIES FOR `stkResTV` (`1 ≤ r.len.1`)**:
    Relates `stkResHExit`, `stkResDemoteSig`, `stkResUnplace`, `stkResCreateLin`, `stkResPromoLin`,
    and fiberwise Band-3 residual differences between `r`, `r⁻ = stkResPrefix r hLen`, and `stkResTail1 r hLen y`! -/
lemma stkRes_prefix_tail_identities (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 m_micro D₀ j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen : 1 ≤ r.len.1)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let r_pre := stkResPrefix r hLen
    let last_j : Fin (r.len.1 + 1) := ⟨r.len.1, by omega⟩
    let w : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun f_pre =>
      stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j
    let placedMids : Finset (Fin (r.len.1 + 1)) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    let placedMidsPre : Finset (Fin (r_pre.len.1 + 1)) := Finset.univ.filter fun j_mid => r_pre.template.midPlaced j_mid = true
    (∀ y, stkResHExit hn M_dir RB2 r j =
      stkResHExit hn M_dir RB2 r_pre j + stkResHExit hn M_dir RB2 (stkResTail1 r hLen y) j) ∧
    (∀ y, ∀ i ∈ (stkResTail1 r hLen y).template.nonRootPlacedSlots,
      0 < concreteRhoCell n j (band3RegionResCell ((stkResTail1 r hLen y).template.region i))) ∧
    (∀ y, ∀ i ∈ (stkResTail1 r hLen y).template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      (stkResTail1 r hLen y).template.sig i d = true →
      0 < concreteBeta1Cell M_dir n j (band3RegionResCell ((stkResTail1 r hLen y).template.region i)) d) ∧
    (∀ y, (∑ i ∈ r.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st) =
      (∑ i ∈ r_pre.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w f_pre)) +
      stkResPromoLin (stkResTail1 r hLen y) j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) ∧
    (∀ (pickC : PaperRefinedCell p.R0 → ℝ),
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st) =
      (∑ j_mid ∈ placedMidsPre,
        let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w f_pre) +
      if r.template.midPlaced last_j = true then
        let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
      else 0) ∧
    (∀ y, stkResCreateLin (stkResTail1 r hLen y) j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
      if r.template.midPlaced last_j = true then
        let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
        let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
        (u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
          ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
      else 0) ∧
    (∀ (ψ : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ) (M_ψ : ℝ),
      (∀ f_pre, |ψ f_pre| ≤ M_ψ) →
      |(∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          ψ (fun i => f ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩)) -
        (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre)| ≤
      M_ψ * ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st) -
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st)) := by
  intro p hn r_pre last_j w placedMids placedMidsPre
  have hr_preLen : r_pre.len.1 + 1 = r.len.1 := by dsimp [r_pre, stkResPrefix]; omega
  let embPre : Fin (2 * (r_pre.len.1 + 1) + 1) → Fin (2 * (r.len.1 + 1) + 1) := fun i => ⟨i.1, by have := i.2; omega⟩
  let embTail : Fin 3 → Fin (2 * (r.len.1 + 1) + 1) := fun x =>
    if x.1 = 0 then ⟨2 * r.len.1, by omega⟩
    else if x.1 = 1 then ⟨2 * r.len.1 + 1, by omega⟩
    else ⟨2 * r.len.1 + 2, by omega⟩
  have hPreInj : Function.Injective embPre := fun a b h => Fin.ext (by have h' := congrArg Fin.val h; exact h')
  have hTailInj : Function.Injective embTail := fun a b h => by
    dsimp [embTail] at h; have := congrArg Fin.val h; have ha := a.2; have hb := b.2; split_ifs at this <;> exact Fin.ext (by dsimp at this; omega)
  have hTailReg : ∀ y x, (stkResTail1 r hLen y).template.region x = r.template.region (embTail x) := fun y x => by
    dsimp [stkResTail1, embTail]; split_ifs <;> rfl
  have hTailSig : ∀ y x, (stkResTail1 r hLen y).template.sig x = r.template.sig (embTail x) := fun y x => by
    dsimp [stkResTail1, embTail]; split_ifs <;> rfl
  have hTailIsPl : ∀ y (x : Fin 3), x.1 ≠ 0 → (stkResTail1 r hLen y).template.isPlaced x = r.template.isPlaced (embTail x) := fun y x hx0 => by
    have hx : x.1 = 1 ∨ x.1 = 2 := by have := x.2; omega
    rcases hx with h1 | h2
    · rw [show embTail x = ⟨2 * r.len.1 + 1, by omega⟩ by dsimp [embTail]; rw [if_neg (by omega), if_pos h1]]
      unfold Band3PathTemplateRes.isPlaced; simp [stkResTail1, h1]; congr 1; exact Fin.ext (by dsimp; omega)
    · rw [show embTail x = ⟨2 * r.len.1 + 2, by omega⟩ by dsimp [embTail]; rw [if_neg (by omega), if_neg (by omega)]]
      unfold Band3PathTemplateRes.isPlaced; simp [h2, show (2 * r.len.1 + 2) % 2 ≠ 1 by omega]
  have hPreIsPl : ∀ i : Fin (2 * (r_pre.len.1 + 1) + 1), r_pre.template.isPlaced i = r.template.isPlaced (embPre i) := fun _ => rfl
  -- Partition `r.template.nonRootOpenSlots = (r⁻.nonRootOpenSlots.image embPre) ⊔ (tail.nonRootOpenSlots.image embTail)`:
  have hOpPart : ∀ y, r.template.nonRootOpenSlots =
      r_pre.template.nonRootOpenSlots.image embPre ∪ (stkResTail1 r hLen y).template.nonRootOpenSlots.image embTail ∧
      Disjoint (r_pre.template.nonRootOpenSlots.image embPre) ((stkResTail1 r hLen y).template.nonRootOpenSlots.image embTail) := fun y => by
    constructor
    · ext i; simp only [Finset.mem_union, Finset.mem_image, Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hO, hi0⟩
        by_cases hLe : i.1 ≤ 2 * r.len.1
        · refine Or.inl ⟨⟨i.1, by omega⟩, ⟨?_, hi0⟩, Fin.ext rfl⟩
          rw [hPreIsPl]; exact hO
        · rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
          · refine Or.inr ⟨⟨1, by omega⟩, ⟨?_, show (1 : ℕ) ≠ 0 by omega⟩, Fin.ext (by simp [embTail, h1])⟩
            rw [hTailIsPl y ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega)]; convert hO using 2; exact Fin.ext (by simp [embTail, h1])
          · refine Or.inr ⟨⟨2, by omega⟩, ⟨?_, show (2 : ℕ) ≠ 0 by omega⟩, Fin.ext (by simp [embTail, h2])⟩
            rw [hTailIsPl y ⟨2, by omega⟩ (show (2 : ℕ) ≠ 0 by omega)]; convert hO using 2; exact Fin.ext (by simp [embTail, h2])
      · rintro (⟨x, ⟨hO, hx0⟩, rfl⟩ | ⟨x, ⟨hO, hx0⟩, rfl⟩)
        · exact ⟨by rw [← hPreIsPl]; exact hO, hx0⟩
        · exact ⟨by rw [← hTailIsPl y x hx0]; exact hO, by dsimp only [embTail]; split_ifs <;> (try dsimp only; omega)⟩
    · refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨z, hz, hEq⟩
      have hz0 := (Finset.mem_filter.mp hz).2; have hx := x.2; have hV := congrArg Fin.val hEq
      dsimp [embPre, embTail] at hV; split_ifs at hV <;> (dsimp at hV; omega)
  have hHExit : ∀ y, stkResHExit hn M_dir RB2 r j =
      stkResHExit hn M_dir RB2 r_pre j + stkResHExit hn M_dir RB2 (stkResTail1 r hLen y) j := fun y => by
    unfold stkResHExit; rw [(hOpPart y).1, Finset.sum_union (hOpPart y).2,
      Finset.sum_image (fun _ _ _ _ h => hPreInj h), Finset.sum_image (fun _ _ _ _ h => hTailInj h)]
    have hPreReg : ∀ x, r_pre.template.region x = r.template.region (embPre x) := fun _ => rfl
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun x _ => by rw [hPreReg x])
      (Finset.sum_congr rfl fun x _ => by rw [hTailReg y x])
  have hTailRho : ∀ y, ∀ i ∈ (stkResTail1 r hLen y).template.nonRootPlacedSlots,
      0 < concreteRhoCell n j (band3RegionResCell ((stkResTail1 r hLen y).template.region i)) := fun y x hx => by
    rw [hTailReg y x]; refine hRhoPos (embTail x) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
    · rw [← hTailIsPl y x (Finset.mem_filter.mp hx).2]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    · have := (Finset.mem_filter.mp hx).2; dsimp only [embTail]; split_ifs <;> (try dsimp only; omega)
  have hTailBeta : ∀ y, ∀ i ∈ (stkResTail1 r hLen y).template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
      (stkResTail1 r hLen y).template.sig i d = true →
      0 < concreteBeta1Cell M_dir n j (band3RegionResCell ((stkResTail1 r hLen y).template.region i)) d := fun y x hx d hd => by
    rw [hTailReg y x]; refine hBetaPos (embTail x) ?_ d (by rw [← hTailSig y x]; exact hd)
    rw [(hOpPart y).1]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem embTail hx)
  -- Helper: `stkResTV` identity for `stkResDemoteSig r i d`:
  have hPromoEq : ∀ y, (∑ i ∈ r.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st) =
      (∑ i ∈ r_pre.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w f_pre)) +
      stkResPromoLin (stkResTail1 r hLen y) j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st := fun y => by
    rw [(hOpPart y).1, Finset.sum_union (hOpPart y).2,
      Finset.sum_image (fun _ _ _ _ h => hPreInj h), Finset.sum_image (fun _ _ _ _ h => hTailInj h)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
      congr 1; unfold stkResTV; rw [dif_pos hLen]; dsimp [w]
      have hPreDem : stkResPrefix (stkResDemoteSig r (embPre i) d) hLen = stkResDemoteSig r_pre i d := by
        refine congrArg r_pre.withTemplate ?_
        unfold stkResDemoteSig StkResIdx.withTemplate; dsimp only [r_pre]
        congr 1; funext x; by_cases hx : x = i
        · subst hx
          have hEq : (⟨x.1, by have := x.2; dsimp [stkResPrefix] at *; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = embPre x := Fin.ext rfl
          rw [hEq, Function.update_self]
          exact (Function.update_self x _ (stkResPrefix r hLen).template.sig).symm
        · have hNe : (⟨x.1, by have := x.2; dsimp [stkResPrefix] at *; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ embPre i :=
            fun h => hx (Fin.ext (by have h' := congrArg Fin.val h; exact h'))
          rw [Function.update_of_ne hNe]
          exact (Function.update_of_ne hx _ (stkResPrefix r hLen).template.sig).symm
      -- Note: `i.1 = 2 * r.len.1` only changes slot `0` of `stkResTail1`, which `stkResVRef` ignores!
      rw [hPreDem]; refine Finset.sum_congr rfl fun f_pre _ => ?_
      have hVRefEq : ∀ z, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 (stkResDemoteSig r (embPre i) d) hLen z) j =
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen z) j := fun z => by
        unfold stkResVRef; congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hx0 := (Finset.mem_filter.mp hx).2
        have hSigEq : (stkResTail1 (stkResDemoteSig r (embPre i) d) hLen z).template.sig x = (stkResTail1 r hLen z).template.sig x := by
          dsimp [stkResTail1, stkResDemoteSig, StkResIdx.withTemplate, embPre]
          rw [if_neg hx0]; split_ifs
          · exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp at hV; have := i.2; omega) _ _
          · exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp at hV; have := i.2; omega) _ _
        rw [hSigEq]
      exact hVRefEq _
    · -- Tail slots `x ∈ (stkResTail1 r hLen y).template.nonRootOpenSlots`:
      have hTVDef : stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
          ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w f_pre := by unfold stkResTV; rw [dif_pos hLen]
      rw [hTVDef, Finset.mul_sum]
      have hProLinInd : ∀ z, stkResPromoLin (stkResTail1 r hLen z) j = stkResPromoLin (stkResTail1 r hLen y) j := fun _ => rfl
      have hPerF : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResPromoLin (stkResTail1 r hLen y) j * w f_pre =
          ∑ x ∈ (stkResTail1 r hLen y).template.nonRootOpenSlots,
            ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => (stkResTail1 r hLen y).template.sig x d = true),
              band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell ((stkResTail1 r hLen y).template.region x)).band1Band d) *
                stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) x d) j := fun f_pre _ => by
        rw [← hProLinInd (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))]
        exact (stkRes_vRef_lin_identities (RB2 := RB2) q hn3 hm (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (hTailRho _) (hTailBeta _)).1
      rw [Finset.sum_congr rfl hPerF, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_comm]; rw [hTailReg y x, hTailSig y x]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]; congr 1
      unfold stkResTV; rw [dif_pos hLen]
      have hx0 := (Finset.mem_filter.mp hx).2
      have hPreEq : stkResPrefix (stkResDemoteSig r (embTail x) d) hLen = r_pre := by
        refine congrArg r_pre.withTemplate ?_
        unfold stkResDemoteSig StkResIdx.withTemplate; dsimp only [r_pre]
        congr 1; funext z
        exact Function.update_of_ne (fun h => by
          have hV := congrArg Fin.val h; have hz := z.2
          dsimp only [embTail] at hV; rw [if_neg hx0] at hV
          split_ifs at hV <;> (dsimp only at hV; omega)) _ _
      rw [hPreEq]; refine Finset.sum_congr rfl fun f_pre _ => ?_
      have hTailEq : stkResTail1 (stkResDemoteSig r (embTail x) d) hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))) =
          stkResDemoteSig (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) x d := by
        unfold stkResTail1 stkResDemoteSig StkResIdx.withTemplate; dsimp [embTail]
        congr 1; congr 1; funext z
        have hz : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 := by have := z.2; omega
        have hx12 : x.1 = 1 ∨ x.1 = 2 := by have := x.2; omega
        rcases hx12 with hx1 | hx2 <;> rcases hz with hz0 | hz1 | hz2
        · have hzx : z ≠ x := fun h => by rw [h] at hz0; omega
          have hne : (⟨2 * r.len.1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ ⟨2 * r.len.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_pos hz0, if_neg (by omega), if_pos hx1, Function.update_of_ne hne, Function.update_of_ne hzx, if_pos hz0]
        · have hzx : z = x := Fin.ext (by omega)
          subst hzx
          rw [if_neg (by omega), if_pos hx1, if_neg (by omega), if_pos hx1, Function.update_self, Function.update_self, if_neg (by omega), if_pos hx1]
        · have hzx : z ≠ x := fun h => by rw [h] at hz2; omega
          have hne : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ ⟨2 * r.len.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hx1, Function.update_of_ne hne, Function.update_of_ne hzx, if_neg (by omega), if_neg (by omega)]
        · have hzx : z ≠ x := fun h => by rw [h] at hz0; omega
          have hne : (⟨2 * r.len.1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ ⟨2 * r.len.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_pos hz0, if_neg (by omega), if_neg (by omega), Function.update_of_ne hne, Function.update_of_ne hzx, if_pos hz0]
        · have hzx : z ≠ x := fun h => by rw [h] at hz1; omega
          have hne : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ ⟨2 * r.len.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg (by omega), if_pos hz1, if_neg (by omega), if_neg (by omega), Function.update_of_ne hne, Function.update_of_ne hzx, if_neg (by omega), if_pos hz1]
        · have hzx : z = x := Fin.ext (by omega)
          subst hzx
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Function.update_self, Function.update_self, if_neg (by omega), if_neg (by omega)]
      rw [hTailEq]
  -- Creation splitting identity:
  have hCreSplit : ∀ (pickC : PaperRefinedCell p.R0 → ℝ),
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st) =
      (∑ j_mid ∈ placedMidsPre,
        let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w f_pre) +
      if r.template.midPlaced last_j = true then
        let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
      else 0 := fun pickC => by
    let embMid : Fin (r_pre.len.1 + 1) → Fin (r.len.1 + 1) := fun j_mid => ⟨j_mid.1, by have := j_mid.2; omega⟩
    have hInjEM : Function.Injective embMid := fun a b h => Fin.ext (by have h' := congrArg Fin.val h; exact h')
    have hNotIn : last_j ∉ placedMidsPre.image embMid := fun h => by
      rcases Finset.mem_image.mp h with ⟨j', _, hEq⟩; have := congrArg Fin.val hEq; have := j'.2; dsimp [last_j, embMid] at *; omega
    have hPreTerm : ∀ j_mid ∈ placedMidsPre,
        (let c₀ := band3RegionResCell (r.template.region (midSlot (embMid j_mid)))
         pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r (embMid j_mid) σ) j st) =
        (let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
         pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w f_pre) := fun j_mid _ => by
      have hC0 : r.template.region (midSlot (embMid j_mid)) = r_pre.template.region (midSlot j_mid) := rfl
      dsimp only; rw [hC0]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      unfold stkResTV; rw [dif_pos hLen]; dsimp [w]
      have hPreUnp : stkResPrefix (stkResUnplace r (embMid j_mid) σ) hLen = stkResUnplace r_pre j_mid σ := by
        refine congrArg r_pre.withTemplate ?_
        unfold stkResUnplace StkResIdx.withTemplate; dsimp only [r_pre]
        congr 1
        · funext x; by_cases hx : x = j_mid
          · subst hx
            have hEq : (⟨x.1, by have := x.2; dsimp [stkResPrefix] at *; omega⟩ : Fin (r.len.1 + 1)) = embMid x := Fin.ext rfl
            rw [hEq, Function.update_self]
            exact (Function.update_self x false (stkResPrefix r hLen).template.midPlaced).symm
          · have hNe : (⟨x.1, by have := x.2; dsimp [stkResPrefix] at *; omega⟩ : Fin (r.len.1 + 1)) ≠ embMid j_mid :=
              fun h => hx (Fin.ext (by have h' := congrArg Fin.val h; exact h'))
            rw [Function.update_of_ne hNe]
            exact (Function.update_of_ne hx false (stkResPrefix r hLen).template.midPlaced).symm
        · funext x; by_cases hx : x = midSlot j_mid
          · subst hx
            have hEq : (⟨(midSlot j_mid).1, by have := (midSlot j_mid).2; dsimp [stkResPrefix] at *; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = midSlot (embMid j_mid) :=
              Fin.ext (by change 2 * j_mid.1 + 1 = 2 * j_mid.1 + 1; rfl)
            rw [hEq, Function.update_self]
            exact (Function.update_self (midSlot j_mid) σ (stkResPrefix r hLen).template.sig).symm
          · have hNe : (⟨x.1, by have := x.2; dsimp [stkResPrefix] at *; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ midSlot (embMid j_mid) :=
              fun h => hx (Fin.ext (by have h' := congrArg Fin.val h; change x.1 = 2 * j_mid.1 + 1 at h'; simpa [midSlot] using h'))
            rw [Function.update_of_ne hNe]
            exact (Function.update_of_ne hx σ (stkResPrefix r hLen).template.sig).symm
      have hTailUnp : ∀ z, stkResTail1 (stkResUnplace r (embMid j_mid) σ) hLen z = stkResTail1 r hLen z := fun z => by
        unfold stkResTail1 stkResUnplace StkResIdx.withTemplate; dsimp [embMid]
        congr 1; congr 1
        · funext x; exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp at hV; have hj := j_mid.2; omega) _ _
        · funext x; split_ifs
          · exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp [midSlot] at hV; have hj := j_mid.2; omega) _ _
          · exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp [midSlot] at hV; have hj := j_mid.2; omega) _ _
          · exact Function.update_of_ne (fun h => by have hV := congrArg Fin.val h; dsimp [midSlot] at hV; have hj := j_mid.2; omega) _ _
      rw [hPreUnp]; exact Finset.sum_congr rfl fun f_pre _ => by rw [hTailUnp]
    by_cases hLast : r.template.midPlaced last_j = true
    · rw [if_pos hLast]
      have hEqSet : placedMids = insert last_j (placedMidsPre.image embMid) := by
        ext j_mid; simp only [placedMids, placedMidsPre, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hP; by_cases hEq : j_mid = last_j
          · exact Or.inl hEq
          · refine Or.inr ⟨⟨j_mid.1, by have := j_mid.2; have hNeV : j_mid.1 ≠ r.len.1 := fun h => hEq (Fin.ext h); dsimp only [r_pre, stkResPrefix]; omega⟩, hP, Fin.ext rfl⟩
        · rintro (rfl | ⟨j', hP, rfl⟩); exact hLast; exact hP
      rw [hEqSet, Finset.sum_insert hNotIn, Finset.sum_image (fun _ _ _ _ h => hInjEM h), add_comm]
      congr 1; exact Finset.sum_congr rfl hPreTerm
    · rw [if_neg hLast, add_zero]
      have hEqSet : placedMids = placedMidsPre.image embMid := by
        ext j_mid; simp only [placedMids, placedMidsPre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hP; have hNe : j_mid ≠ last_j := fun h => hLast (h ▸ hP)
          exact ⟨⟨j_mid.1, by have := j_mid.2; have hNeV : j_mid.1 ≠ r.len.1 := fun h => hNe (Fin.ext h); dsimp only [r_pre, stkResPrefix]; omega⟩, hP, Fin.ext rfl⟩
        · rintro ⟨j', hP, rfl⟩; exact hP
      rw [hEqSet, Finset.sum_image (fun _ _ _ _ h => hInjEM h)]
      exact Finset.sum_congr rfl hPreTerm
  -- Tail creation linear identity:
  have hTailCre : ∀ y, stkResCreateLin (stkResTail1 r hLen y) j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
      if r.template.midPlaced last_j = true then
        let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
        let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
        (u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
          ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
      else 0 := fun y => by
    have hTVDef : stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
        ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w f_pre := by unfold stkResTV; rw [dif_pos hLen]
    rw [hTVDef, Finset.mul_sum]
    by_cases hLast : r.template.midPlaced last_j = true
    · rw [if_pos hLast]
      have hEach : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResCreateLin (stkResTail1 r hLen y) j * w f_pre =
          let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk
              (stkResTail1 (stkResUnplace r last_j σ) hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j := fun f_pre _ => by
        have hCLInd : stkResCreateLin (stkResTail1 r hLen y) j = stkResCreateLin (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j := rfl
        rw [hCLInd]
        have hLin := (stkRes_vRef_lin_identities (RB2 := RB2) q hn3 hm (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (hTailRho _) (hTailBeta _)).2.1
        rw [hLin]
        have hSing : (Finset.univ.filter fun j' : Fin 1 => (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))).template.midPlaced j' = true) = {0} := by
          ext x; simp [Fin.eq_zero x, stkResTail1, last_j, hLast]
        rw [hSing, Finset.sum_singleton]
        have hReg1 : (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))).template.region (midSlot (0 : Fin 1)) = r.template.region (midSlot last_j) := by
          simp [stkResTail1, midSlot, last_j]
        rw [hReg1]; dsimp only; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
        have hEqT : stkResUnplace (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) 0 σ =
            stkResTail1 (stkResUnplace r last_j σ) hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))) := by
          unfold stkResUnplace stkResTail1 StkResIdx.withTemplate; dsimp [last_j]
          congr 1; congr 1
          · funext x; rw [Fin.eq_zero x, Function.update_self, Function.update_self]
          · funext x
            have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by have := x.2; omega
            rcases hx with h0 | h1 | h2
            · have hx1 : x ≠ midSlot (0 : Fin (0 + 1)) := fun h => by have := congrArg Fin.val h; dsimp [midSlot] at this; omega
              have hneL : (⟨2 * r.len.1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ midSlot last_j := fun h => by have := congrArg Fin.val h; dsimp [midSlot, last_j] at this; omega
              rw [Function.update_of_ne hx1, if_pos h0, if_pos h0, Function.update_of_ne hneL]
            · have hx1 : x = midSlot (0 : Fin (0 + 1)) := Fin.ext (by dsimp [midSlot]; omega)
              have heqL : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = midSlot last_j := Fin.ext (by dsimp [midSlot, last_j])
              rw [hx1, Function.update_self, if_neg (by dsimp [midSlot]; omega), if_pos (by dsimp [midSlot]), heqL, Function.update_self]
            · have hx1 : x ≠ midSlot (0 : Fin (0 + 1)) := fun h => by have := congrArg Fin.val h; dsimp [midSlot] at this; omega
              have hneL : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ midSlot last_j := fun h => by have := congrArg Fin.val h; dsimp [midSlot, last_j] at this; omega
              rw [Function.update_of_ne hx1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Function.update_of_ne hneL]
        rw [hEqT]
      rw [Finset.sum_congr rfl hEach, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      unfold stkResTV; rw [dif_pos hLen]
      have hPreUnp : stkResPrefix (stkResUnplace r last_j σ) hLen = r_pre := by
        refine congrArg r_pre.withTemplate ?_
        unfold stkResUnplace StkResIdx.withTemplate; dsimp only [r_pre]
        congr 1
        · funext x; exact Function.update_of_ne (fun h => by have h' := congrArg Fin.val h; have hx := x.2; dsimp only [last_j, stkResPrefix] at h' hx; omega) _ _
        · funext x; exact Function.update_of_ne (fun h => by have h' := congrArg Fin.val h; have hx := x.2; dsimp only [last_j, midSlot, stkResPrefix] at h' hx; omega) _ _
      rw [hPreUnp]
    · rw [if_neg hLast]
      have hPlEmp : (stkResTail1 r hLen y).template.nonRootPlacedSlots = ∅ := by
        ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hP, _⟩; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hOdd
        · have h0 : (⟨x.1 / 2, by have := x.2; omega⟩ : Fin 1) = 0 := Fin.eq_zero _
          rw [h0] at hP; exact hLast hP
      have hCL0 : stkResCreateLin (stkResTail1 r hLen y) j = 0 := by unfold stkResCreateLin; rw [hPlEmp, Finset.sum_empty]
      simp [hCL0]
  -- Fiberwise residual bound:
  have hFibRes : ∀ (ψ : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ) (M_ψ : ℝ),
      (∀ f_pre, |ψ f_pre| ≤ M_ψ) →
      |(∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          ψ (fun i => f ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩)) -
        (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre)| ≤
      M_ψ * ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st) -
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) := fun ψ M_ψ hψ => by
    let restr : (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) → (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) :=
      fun f i => f (embPre i)
    have hRestrMem : ∀ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
        restr f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, hRoot, hReg, hR0, hTri, hDist⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a b h => hPreInj (hInj h), hRoot,
        fun i hi0 => hReg (embPre i) hi0,
        fun a b hne => hR0 (embPre a) (embPre b) (fun h => hne (hPreInj h)),
        fun t => hTri ⟨t.1, by have := t.2; omega⟩,
        fun t₁ t₂ hne => hDist ⟨t₁.1, by have := t₁.2; omega⟩ ⟨t₂.1, by have := t₂.2; omega⟩ (fun h => hne (Fin.ext (by have h' := congrArg Fin.val h; exact h')))⟩,
        fun i hi0 hP => hfPl (embPre i) hi0 (by rw [← hPreIsPl]; exact hP),
        fun i hi0 hO => hfOp (embPre i) hi0 (by rw [← hPreIsPl]; exact hO)⟩
    have hFibLe : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
        (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) ≤
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st := fun f_pre _ => by
      rw [stkResRawCount_eq_card_validSet]; exact_mod_cast Finset.card_le_card_of_injOn
        (fun (f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) (x : Fin 3) => f (embTail x))
        (fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfV, hRf⟩
          rcases Finset.mem_filter.mp hfV with ⟨hfG, hfPl, hfOp⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0, hTri, _⟩
          have hRootE : f (embTail ⟨0, by omega⟩) = f_pre (Fin.last (2 * (r_pre.len.1 + 1))) := by
            rw [← hRf]; dsimp [restr, embPre, embTail]; congr 1; exact Fin.ext (by simp; omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a b h => hTailInj (hInj h), hRootE,
            fun x hx0 => by rw [hTailReg]; exact hReg (embTail x) (by dsimp only [embTail]; split_ifs <;> (try dsimp only; omega)),
            fun a b hne => hR0 (embTail a) (embTail b) (fun h => hne (hTailInj h)),
            fun t => by
              rw [Fin.eq_zero t]
              have h0 : embTail (spineSlot (0 : Fin 1).castSucc) = spineSlot last_j.castSucc := Fin.ext (by simp [embTail, spineSlot, last_j])
              have h1 : embTail (midSlot (0 : Fin 1)) = midSlot last_j := Fin.ext (by simp [embTail, midSlot, last_j])
              have h2 : embTail (spineSlot (0 : Fin 1).succ) = spineSlot last_j.succ := Fin.ext (by simp [embTail, spineSlot, last_j]; omega)
              dsimp only; rw [h0, h1, h2]; exact hTri last_j,
            fun t₁ t₂ hne => absurd (Fin.eq_zero t₁ |>.trans (Fin.eq_zero t₂).symm) hne⟩,
            fun x hx0 hP => hfPl (embTail x) (by dsimp only [embTail]; split_ifs <;> (try dsimp only; omega)) (by rw [← hTailIsPl _ x hx0]; exact hP),
            fun x hx0 hO => by
              have h2 := hfOp (embTail x) (by dsimp only [embTail]; split_ifs <;> (try dsimp only; omega)) (by rw [← hTailIsPl _ x hx0]; exact hO)
              exact ⟨h2.1, by rw [hTailSig]; exact h2.2⟩⟩)
        (fun f₁ hf₁ f₂ hf₂ hEq => by
          have hR1 := (Finset.mem_filter.mp hf₁).2; have hR2 := (Finset.mem_filter.mp hf₂).2
          funext i; by_cases hLe : i.1 ≤ 2 * r.len.1
          · have h1 := congrFun hR1 ⟨i.1, by omega⟩; have h2 := congrFun hR2 ⟨i.1, by omega⟩
            exact h1.trans h2.symm
          · rcases (by have := i.2; omega : i.1 = 2 * r.len.1 + 1 ∨ i.1 = 2 * r.len.1 + 2) with h1 | h2
            · have hiE : i = embTail ⟨1, by omega⟩ := Fin.ext (by dsimp [embTail]; omega)
              rw [hiE]; exact congrFun hEq ⟨1, by omega⟩
            · have hiE : i = embTail ⟨2, by omega⟩ := Fin.ext (by dsimp [embTail]; omega)
              rw [hiE]; exact congrFun hEq ⟨2, by omega⟩)
    have hFibSum : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ψ (restr f)) =
        ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) * ψ f_pre := by
      rw [← Finset.sum_fiberwise_of_maps_to hRestrMem]
      refine Finset.sum_congr rfl fun f_pre _ => ?_
      rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2]), Finset.sum_const, nsmul_eq_mul]
    have hCardSum : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st =
        ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) := by
      rw [stkResRawCount_eq_card_validSet]
      have hNat : (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).card = ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, ((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card := by
        rw [Finset.card_eq_sum_card_fiberwise hRestrMem]
        try refine Finset.sum_congr rfl fun f_pre _ => congrArg Finset.card (by ext f; simp only [Finset.mem_filter])
      exact_mod_cast hNat
    change |(∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ψ (restr f)) - _| ≤ _
    rw [hFibSum, hCardSum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc _ ≤ ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            |(((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) * ψ f_pre -
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            M_ψ * (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st -
              (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ)) :=
          Finset.sum_le_sum fun f_pre hf_pre => by
            have hDiff0 : 0 ≤ stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st -
                (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) :=
              sub_nonneg.mpr (hFibLe f_pre hf_pre)
            have hEq : (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ) * ψ f_pre -
                stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre =
                -(stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st -
                  (((stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st).filter fun f => restr f = f_pre).card : ℝ)) * ψ f_pre := by ring
            rw [hEq, abs_mul, abs_neg, abs_of_nonneg hDiff0, mul_comm]
            exact mul_le_mul_of_nonneg_right (hψ f_pre) hDiff0
  exact ⟨hHExit, hTailRho, hTailBeta, hPromoEq, hCreSplit, hTailCre, hFibRes⟩

set_option maxHeartbeats 12000000 in
/-- **MASTER ONE-STEP CANCELLATION DRIFT FOR `stkResDev` (`stkResDev_oneStep_cancel_drift`, Lemma 6.5)**:
    Works UNIFORMLY for BOTH depth `m = 1` (`r.len.1 = 0`) AND depth `m ≥ 2` (`1 ≤ r.len.1`)!
    Combines weighted stay+promo and creation drifts on `r` and `r⁻ = stkResPrefix r`, cancels ALL
    internal `hExit`, promotion, creation, and prefix Band-3 residual terms (with Lemma 6.5 quadratic
    `e(j)²` self-correction and `BadJoin` `1 / RB2` bound), leaving ONLY:
    - `-stkResHExit r j * stkResDev r j st`,
    - exact promotion sum `∑_{i, d} rate(i, d) * stkResDev (stkResDemoteSig r i d) j st`,
    - exact creation sum `∑_{j_mid} pickC(c_{j_mid}) * ∑_σ stkResDev (stkResUnplace r j_mid σ) j st`,
    - exact tail-leaf Band-3 residual `- ∑_{f ∈ Valid(r, st)} ∑_{i ∈ stkTailOpenSlots r} Δ_B3(f i)`,
    plus an explicit `Err_cancel * stkResVScale r j` error that crushes both `f_V * vScaleExact` and `W_crit / n`! -/
theorem stkResDev_oneStep_cancel_drift
    (q : certScheduleBaseActual.DEMParams)
    {M_dir : ℕ} (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    {n RB2 R_bdy m_micro D₀ j : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hmEq : m_micro = egloMicroGridM certScheduleBaseActual n)
    (hMicro2RB2CubeEps : ((m_micro : ℝ) ^ 2) * ((RB2 : ℝ) ^ 3) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0))
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hCdeltaQ : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_stk_all Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max δ_B3_max c_Q c_beta ε_area : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCstkAll : 0 ≤ C_stk_all)
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max) (hδB3NN : 0 ≤ δ_B3_max)
    (hcQ0 : 0 ≤ c_Q) (hcBetaPos : 0 < c_beta) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2)
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta)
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
    (hBetaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      c_beta ≤ ∏ d : PaperBand1DirIdx certScheduleBaseActual.R0, band1BetaTotStep M_dir n j d.1 (c.band1Band d))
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
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQGe : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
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
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
      pThinOfState spec j st u ≤ P_thin_max)
    (hB3Pt : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      |band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_B3_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStkAll : ∀ r' : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      IsGoodStkIdx r' → ¬ stkResRetired r' j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) →
      stkResRawCount (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
        r' (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) ≤
      C_stk_all * stkResVScale (by omega : 0 < n) M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r' j)
    (hStkTrack : StkTrackAt q (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r) (hNotRet : ¬ stkResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hkAct : stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < j)
    (hRhoPos : ∀ i ∈ r.template.nonRootPlacedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i)))
    (hBetaPos : ∀ i ∈ r.template.nonRootOpenSlots, ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
      r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let D_R : ℝ := (D : ℝ)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let K_tot : ℕ := 3 * p.Mstk + 1
    let c_cap : ℝ := 0.45 * certEpsDir
    let L_b1 : ℝ := p.uMax + 1
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_Q1 : ℝ := C_deltaQ ^ 2 / 2 + certAlphaDiscStepLip / 2
    let C_Qquad : ℝ := (K_op : ℝ) ^ 2 * C_deltaQ ^ 2 + (K_op : ℝ) * C_Q1
    let C_e1 : ℝ := 4 * L_b1 ^ 2 / c_cap
    let C_stepB : ℝ := 2 * L_b1 / c_cap + C_e1
    let C_metz : ℝ := D_R * C_e1 + (D_R * C_stepB) ^ 2
    let C_bStep : ℝ := max (160000 : ℝ) (D_R * p.Cdir + C_metz)
    let C_Bquad : ℝ := (K_tot : ℝ) ^ 2 * ((320000 : ℝ) ^ K_tot) * C_bStep ^ 2 + (K_op : ℝ) * ((320000 : ℝ) ^ K_tot) * C_metz
    let C_PQB : ℝ := C_Qquad * ((320000 : ℝ) ^ K_tot) + C_Bquad + ((K_op : ℝ) * C_deltaQ) * ((K_tot : ℝ) * ((320000 : ℝ) ^ K_tot) * C_bStep)
    let C_lin : ℝ := ((K_op : ℝ) * C_deltaQ + (K_tot : ℝ) * C_bStep) * ((320000 : ℝ) ^ K_tot)
    let C_w : ℝ := max 64 C_stk1
    let C_gbAll : ℝ := 4096 + 64 * D_R + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_self : ℝ := ((p.Mstk : ℝ) * (2 * (p.Mstk : ℝ) + 1) * (64 * (K_ref : ℝ) * C_stk1 + C_gbAll) +
      ((p.Mstk : ℝ) ^ 2 * (2 * (p.Mstk : ℝ) + 1)) * 4096) * C_w ^ p.Mstk
    let C_join : ℝ := ((2 * p.Mstk : ℝ) * (128 + 3 * D_R * C_w) + (p.Mstk : ℝ) * 4096) * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)
    let C_bar1 : ℝ := (q.Bstk : ℝ) ^ (p.Mstk - 1) * (8 : ℝ) ^ 2 +
      2 * conBeta0Inv * (q.Bstk : ℝ) ^ (p.Mstk - 1) * Real.exp (conK2Post q * p.T) * (8 * Real.exp (conK1Post q)) ^ (2 * D + 2)
    let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
    let Dm_max : ℕ := K_op * D + K_op
    let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
    let H_max : ℝ := (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ))
    let prefFac : ℝ := 1 + 7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (1 + C_lin * (Real.log (n : ℝ) / (n : ℝ)))
    let stayErr : ℝ := ((2 : ℝ) ^ (D * K_op) * C_stk_all) * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
      ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
        (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))
    let creErr : ℝ := (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
      ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
        (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)))
    let crossLinErr : ℝ := (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) *
      ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
        (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))
    let pickErr : ℝ := (p.uMax / (n : ℝ)) * errPick * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
    let detErr : ℝ := C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1))
    let quadB3Err : ℝ := (K_op : ℝ) * δ_B3_max *
      (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) +
        C_join * (1 / (RB2 : ℝ)))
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
    |μ.condExp ℱ j (fun ω' =>
        stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω -
      (-stkResHExit hn M_dir RB2 r j * stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st +
        promoDev + creDev - leafB3Res)| ≤
      (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
  intro p hn N spec μ ℱ st D D_R K_ref K_op K_tot c_cap L_b1 C_deltaQ C_Q1 C_Qquad C_e1 C_stepB C_metz C_bStep
    C_Bquad C_PQB C_lin C_w C_gbAll C_self C_join C_bar1 pairCap Dm_max errPick H_max prefFac
    stayErr creErr crossLinErr pickErr detErr quadB3Err placedMids pickC promoDev creDev leafB3Res
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hLogGe1
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hCwGe1 : (1 : ℝ) ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hDR0 : 0 ≤ D_R := Nat.cast_nonneg D
  have hKop0 : (0 : ℝ) ≤ (K_op : ℝ) := Nat.cast_nonneg K_op
  have hMstk0 : (0 : ℝ) ≤ (p.Mstk : ℝ) := Nat.cast_nonneg p.Mstk
  have h2D0 : (0 : ℝ) ≤ (2 : ℝ) ^ D := pow_nonneg (by norm_num) D
  have h2DK0 : (0 : ℝ) ≤ (2 : ℝ) ^ (D * K_op) := pow_nonneg (by norm_num) (D * K_op)
  have hCwM0 : 0 ≤ C_w ^ p.Mstk := pow_nonneg (le_trans zero_le_one hCwGe1) p.Mstk
  have h24M0 : (0 : ℝ) ≤ (24 : ℝ) ^ p.Mstk + 1 := add_nonneg (pow_nonneg (by norm_num) _) zero_le_one
  have h320K0 : (0 : ℝ) ≤ (320000 : ℝ) ^ K_tot := pow_nonneg (by norm_num) K_tot
  have hCself0 : 0 ≤ C_self := by
    dsimp [C_self, C_gbAll]; have := p.C0_pos; have := p.eta1_pos; positivity
  have hCbar1_0 : 0 ≤ C_bar1 := by
    dsimp [C_bar1]; have := conBeta0Inv_pos
    have hB0 : (0 : ℝ) ≤ (q.Bstk : ℝ) ^ (p.Mstk - 1) := pow_nonneg q.Bstk_pos.le _
    have h8D0 : 0 ≤ (8 * Real.exp (conK1Post q)) ^ (2 * D + 2) := pow_nonneg (by positivity) _
    positivity
  have hHmax0 : 0 ≤ H_max := by dsimp [H_max]; have := conPsiEff_ge_two; positivity
  have hKtot0 : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg K_tot
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hCcapPos : 0 < c_cap := mul_pos (by norm_num) hEpsDirPos
  have hLb1Pos : 0 < L_b1 := by dsimp only [L_b1]; linarith [p.huMax_ge1]
  have hCdeltaQ0 : 0 ≤ C_deltaQ := by
    dsimp only [C_deltaQ]; unfold certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
  have hCe10 : 0 ≤ C_e1 := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCcapPos.le
  have hCstepB0 : 0 ≤ C_stepB := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hLb1Pos.le) hCcapPos.le) hCe10
  have hCmetz0 : 0 ≤ C_metz := add_nonneg (mul_nonneg hDR0 hCe10) (sq_nonneg _)
  have hCbStep0 : 0 ≤ C_bStep := le_trans (by norm_num) (le_max_left _ _)
  have hClin0 : 0 ≤ C_lin :=
    mul_nonneg (add_nonneg (mul_nonneg hKop0 hCdeltaQ0) (mul_nonneg hKtot0 hCbStep0)) h320K0
  have hCPQB_base : 0 ≤ C_PQB := by
    have hCQ10 : 0 ≤ C_Q1 := add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by unfold certAlphaDiscStepLip; positivity)
    have hCQq0 : 0 ≤ C_Qquad := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hKop0 hCQ10)
    have hCBq0 : 0 ≤ C_Bquad := add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h320K0) (sq_nonneg _)) (mul_nonneg (mul_nonneg hKop0 h320K0) hCmetz0)
    exact add_nonneg (add_nonneg (mul_nonneg hCQq0 h320K0) hCBq0)
      (mul_nonneg (mul_nonneg hKop0 hCdeltaQ0) (mul_nonneg (mul_nonneg hKtot0 h320K0) hCbStep0))
  have hCPQB0 : 0 ≤ C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
    mul_nonneg hCPQB_base (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hErrPickNN : 0 ≤ errPick := by dsimp [errPick]; have := egloEClock_pos p n j; positivity
  have hStaySum0 : 0 ≤ H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max :=
    add_nonneg (add_nonneg (add_nonneg hHslNN hPthinNN) (mul_nonneg (mul_nonneg (by norm_num) hDR0) hR1NN)) hδB3NN
  have hStayNN : 0 ≤ stayErr := by
    dsimp [stayErr, pairCap]
    exact add_nonneg
      (mul_nonneg (mul_nonneg h2DK0 hCstkAll) (add_nonneg (mul_nonneg hKop0 (mul_nonneg hHslNN hPthinNN)) (by positivity)))
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hCwM0)) (div_nonneg zero_le_one hRB2Pos.le))
        (add_nonneg hHmax0 (mul_nonneg hKop0 hStaySum0)))
  have hCreNN : 0 ≤ creErr := by
    dsimp [creErr]
    exact mul_nonneg (mul_nonneg hMstk0 (mul_nonneg (add_nonneg zero_le_one hErrPickNN) (div_nonneg (le_trans zero_le_one p.huMax_ge1) (mul_nonneg hnPos.le hcBetaPos.le))))
      (add_nonneg (mul_nonneg (mul_nonneg hKop0 (add_nonneg (mul_nonneg hDR0 hR1NN) hPthinNN)) (mul_nonneg h2DK0 hCstkAll))
        (mul_nonneg (mul_nonneg h2D0 hCself0) (div_nonneg (sq_nonneg _) hRB2Pos.le)))
  have hCrossNN : 0 ≤ crossLinErr := by
    dsimp [crossLinErr]
    exact mul_nonneg (mul_nonneg (mul_nonneg hClin0 (div_nonneg hLogPos.le hnPos.le)) (mul_nonneg (by norm_num) h24M0))
      (add_nonneg (mul_nonneg (add_nonneg (add_nonneg hHmax0 (mul_nonneg (mul_nonneg hKop0 hDR0) hR1NN)) (mul_nonneg hKop0 hδB3NN)) hCstkAll)
        (mul_nonneg (mul_nonneg hMstk0 (mul_nonneg (add_nonneg zero_le_one hErrPickNN) (div_nonneg (le_trans zero_le_one p.huMax_ge1) (mul_nonneg hnPos.le hcBetaPos.le)))) (mul_nonneg h2D0 hCstkAll)))
  have hPickNN : 0 ≤ pickErr :=
    mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) hnPos.le) hErrPickNN)
      (add_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (mul_nonneg (by norm_num) hCstkAll) h24M0))
  have hDetNN : 0 ≤ detErr :=
    mul_nonneg hCPQB0 (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCstkAll) h24M0))
  have hCjoin0 : 0 ≤ C_join :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMstk0) (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hDR0) (le_trans zero_le_one hCwGe1)))) (mul_nonneg hMstk0 (by norm_num))) hCstkAll) h24M0
  have hQuadNN : 0 ≤ quadB3Err :=
    mul_nonneg (mul_nonneg hKop0 hδB3NN)
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbar1_0 (pow_nonneg (le_trans zero_le_one (egloL_ge_one hn3)) 15)) (egloEClock_pos p n j).le) (by norm_num)) hCstkAll) h24M0)
        (mul_nonneg hCjoin0 (div_nonneg zero_le_one hRB2Pos.le)))
  have hPrefGe1 : 1 ≤ prefFac := by
    dsimp only [prefFac]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7680000) h24M0)
      (add_nonneg zero_le_one (mul_nonneg hClin0 (div_nonneg hLogPos.le hnPos.le)))]
  have hPickMulQSl : ∀ c : PaperRefinedCell p.R0,
      pickC c * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c) ≤ (1 + errPick) * (p.uMax / ((n : ℝ) * c_beta)) := fun c => by
    by_cases hAct : c ∈ spec.A_cur j
    · have hCNE : (paperRefinedCellPts hn p.R0 M_dir c).card ≠ 0 := fun h0 => hNonempty c hAct (by
        rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty])
      have hPQ := (pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
        ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c (hAreaAll c) (hBetaAll c) hCNE).1 hAct
      have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c ≤ p.uMax :=
        unifiedStageCellVel_le_uMax _ _
      refine le_trans hPQ.2 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huLe (by positivity)) (by linarith))
    · have hP0 : pickC c = 0 := by dsimp [pickC]; rw [if_neg hAct]
      rw [hP0, zero_mul]; have := p.huMax_ge1; positivity
  -- Unified weighted raw Markov drift for ANY good unretired `r'` and weight `0 ≤ w' f ≤ W'`:
  have hWeightedRaw : ∀ (r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
      IsGoodStkIdx r' → ¬ stkResRetired r' j st →
      ∀ (w' : (Fin (2 * (r'.len.1 + 1) + 1) → Fin n × Fin n) → ℝ) (W' : ℝ),
        0 ≤ W' → (∀ f, 0 ≤ w' f ∧ w' f ≤ W') →
      let indF' : (Fin (2 * (r'.len.1 + 1) + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
        fun f s => if IsStkStateValidRes r'.template s f then 1 else 0
      let promo' : ℝ := ∑ i ∈ r'.template.nonRootOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r'.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r'.template.region i)).band1Band d) *
            (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r' i d) st, w' f)
      let cre' : ℝ := ∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true),
        let c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
        pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r' j_mid σ) st, w' f
      let b3' : ℝ := ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st,
        w' f * ∑ i ∈ r'.template.nonRootOpenSlots,
          (band3DelProb spec j st (f i) -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))
      |μ.condExp ℱ j (fun ω' => ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r',
            w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω -
        (-stkResHExit hn M_dir RB2 r' j * (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st, w' f) + promo' + cre' - b3')| ≤
      W' * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := fun r' hG' hNR' w' W' hW'0 hw' => by
    intro indF' promo' cre' b3'
    let F_pl' := (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').filter fun f =>
      (∀ i ∈ r'.template.nonRootPlacedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r'.template.nonRootOpenSlots, f i ∈ st.openSet)
    have hRawSig : ∀ σ : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
        stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) st ≤
        C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := fun σ => by
      have h1 := hStkAll (r'.withTemplate ⟨r'.template.midPlaced, r'.template.region, σ⟩) hG' hNR'
      exact h1
    have hRawUnp : ∀ j_mid : Fin (r'.len.1 + 1), r'.template.midPlaced j_mid = true →
        band3RegionResCell (r'.template.region (midSlot j_mid)) ∈ spec.A_cur j →
        ∀ σ_all : Fin (2 * (r'.len.1 + 1) + 1) → Band1StateSig p.R0,
          let r'' := r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ_all⟩
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r'' st ≤ C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r'' j := fun j_mid hPlJ hAct σ_all => by
      let r'' := r'.withTemplate ⟨Function.update r'.template.midPlaced j_mid false, r'.template.region, σ_all⟩
      have hG'' : IsGoodStkIdx r'' := ⟨hG'.1, fun hP => by
        dsimp [r'', StkResIdx.withTemplate] at hP ⊢
        by_cases h0 : (0 : Fin (r'.len.1 + 1)) = j_mid
        · rw [h0, Function.update_self] at hP; cases hP
        · rw [Function.update_of_ne h0] at hP; exact hG'.2 hP⟩
      have hProp := paperRefinedCell_active_properties hj hAct
      have hNR'' : ¬ stkResRetired r'' j st := by
        rintro (hRt | ⟨i, hi, hBad⟩)
        · exact hNR' (Or.inl hRt)
        · have hOpEq : r''.template.nonRootOpenSlots = insert (midSlot j_mid) r'.template.nonRootOpenSlots :=
            (stkResUnplace_props (RB2 := RB2) q hn hm r' j_mid hPlJ (fun _ => false) j).2.2.1
          rw [hOpEq] at hi; rcases Finset.mem_insert.mp hi with rfl | hiO
          · rcases hBad with hNL | hEx
            · exact hNL hProp.2.2.1
            · exact absurd hEx (not_lt_of_ge hProp.2.2.2)
          · exact hNR' (Or.inr ⟨i, hiO, hBad⟩)
      exact hStkAll r'' hG'' hNR''
    have hStay := stkRes_oneStep_stay_and_promo_drift_weighted hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicro2RB2CubeEps hj
      hCstk1 hCstkAll hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hδB3NN hW'0
      ω hProb hNotAb hDisj hNonempty hQGe hColHit hM4 hCone hSlackAll hR1Le hSlAll hB3Pt
      hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r' hNR' hRawSig w' hw'
    have hCreUp := stkRes_oneStep_create_drift_upper_weighted q hn3 hm hj hCstkAll hR1NN hW'0
      ω hProb hNotAb hDisj hNonempty hR1Le r' hNR' hRawUnp w' hw'
    have hCreLo := stkRes_oneStep_create_drift_lower_weighted q hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hj
      hCstk1 hCstkAll hR1NN hPthinNN hW'0 ω hProb hNotAb hDisj hNonempty hR1Le (fun u hu => (hSlAll u hu).2.2.2)
      hHS hStk1 hPreExt hNotHaz hQSlLo hMomMicro hMomBdy r' hNR' hRawUnp w' hw'
    have hmLe : (r'.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have hLt := r'.len.2; dsimp only [K_op, p] at hLt ⊢; omega)
    have hHExitLe : stkResHExit hn M_dir RB2 r' j ≤ H_max :=
      le_trans (stkResHExit_bounds (RB2 := RB2) hn3 hM hDiv80k hMSize hnSize hj.le r').2
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLe (by linarith [conPsiEff_ge_two])) (by positivity))
    have hDmLe : (max 1 ((r'.template.nonRootOpenSlots.card * D + r'.template.nonRootOpenSlots.card : ℕ) : ℝ)) ≤ (max 1 (Dm_max : ℝ)) := by
      have hmN : r'.template.nonRootOpenSlots.card ≤ K_op :=
        le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have hLt := r'.len.2; dsimp only [K_op, p] at hLt ⊢; omega)
      exact max_le_max le_rfl (by exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right D hmN) hmN)
    have hStayMono : W' * (((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) *
          ((r'.template.nonRootOpenSlots.card : ℝ) * (H_sl_max * P_thin_max) +
            2 * ((max 1 ((r'.template.nonRootOpenSlots.card * D + r'.template.nonRootOpenSlots.card : ℕ) : ℝ)) ^ 3) * pairCap) +
          ((r'.template.nonRootOpenSlots.card : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
            (stkResHExit hn M_dir RB2 r' j + (r'.template.nonRootOpenSlots.card : ℝ) *
              (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j ≤
        W' * stayErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hW'0) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r' j)
      have h1 : ((r'.template.nonRootOpenSlots.card : ℝ) * (H_sl_max * P_thin_max) +
          2 * ((max 1 ((r'.template.nonRootOpenSlots.card * D + r'.template.nonRootOpenSlots.card : ℕ) : ℝ)) ^ 3) * pairCap) ≤
          ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 (Dm_max : ℝ)) ^ 3) * pairCap) :=
        add_le_add (mul_le_mul_of_nonneg_right hmLe (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hDmLe 3) (by norm_num)) (by dsimp [pairCap]; positivity))
      have h2 : ((r'.template.nonRootOpenSlots.card : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
            (stkResHExit hn M_dir RB2 r' j + (r'.template.nonRootOpenSlots.card : ℝ) *
              (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max)) ≤
          ((K_op : ℝ) ^ 2 * (27 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) *
            (H_max + (K_op : ℝ) * (H_sl_max + P_thin_max + 2 * D_R * R1_max + δ_B3_max)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hmLe 2) (mul_nonneg (by norm_num) hCwM0)) (div_nonneg zero_le_one hRB2Pos.le))
          (add_le_add hHExitLe (mul_le_mul_of_nonneg_right hmLe hStaySum0))
          (add_nonneg (stkResHExit_bounds (RB2 := RB2) hn3 hM hDiv80k hMSize hnSize hj.le r').1 (mul_nonneg (Nat.cast_nonneg _) hStaySum0))
          (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hCwM0)) (div_nonneg zero_le_one hRB2Pos.le))
      rw [show (2 * p.Mstk + 1 : ℕ) = K_op from rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg h2DK0 hCstkAll)) h2
    have hPMCard : ((Finset.univ.filter fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true).card : ℝ) ≤ (p.Mstk : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r'.len.2)
    have hCreErrLe : (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true),
          let c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
          W' * pickC c₀ * ((r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) *
          ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j) ≤
        W' * creErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by
      have hInner0 : 0 ≤ (K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
          (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) :=
        add_nonneg (mul_nonneg (mul_nonneg hKop0 (add_nonneg (mul_nonneg hDR0 hR1NN) hPthinNN)) (mul_nonneg h2DK0 hCstkAll))
          (mul_nonneg (mul_nonneg h2D0 hCself0) (div_nonneg (sq_nonneg _) hRB2Pos.le))
      have hTerm : ∀ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true),
          let c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
          W' * pickC c₀ * ((r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) *
          ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j ≤
          W' * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
            ((K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
              (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := fun j_mid _ => by
        dsimp only
        set c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
        have hP0 : 0 ≤ pickC c₀ := by dsimp [pickC]; split_ifs with hA <;> [exact div_nonneg (spec.hp0 j c₀ hA) (Nat.cast_nonneg _); exact le_rfl]
        have hInLe : (r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) ≤
            (K_op : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) := by
          refine add_le_add ?_ le_rfl
          change (r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_stk_all) ≤ _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmLe (add_nonneg (mul_nonneg hDR0 hR1NN) hPthinNN))
            (mul_nonneg h2DK0 hCstkAll)
        have hPQ := hPickMulQSl c₀
        have hEqL : W' * pickC c₀ * ((r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j =
          W' * (pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀)) *
            ((r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
              (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by ring
        rw [hEqL]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hPQ hW'0) hInLe
          (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hDR0 hR1NN) hPthinNN))
            (mul_nonneg (pow_nonneg (by norm_num) (D * (2 * p.Mstk + 1))) hCstkAll))
            (mul_nonneg (mul_nonneg h2D0 hCself0) (div_nonneg (sq_nonneg _) hRB2Pos.le)))
          (mul_nonneg hW'0 (mul_nonneg (add_nonneg zero_le_one hErrPickNN) (div_nonneg (le_trans zero_le_one p.huMax_ge1) (mul_nonneg hnPos.le hcBetaPos.le)))))
          (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r' j)
      calc _ ≤ ∑ _j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true), _ := Finset.sum_le_sum hTerm
        _ = ((Finset.univ.filter fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p.Mstk : ℝ) * _ := mul_le_mul_of_nonneg_right hPMCard (mul_nonneg (mul_nonneg (mul_nonneg hW'0 (by have := p.huMax_ge1; positivity)) hInner0) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r' j))
        _ = _ := by dsimp [creErr]; ring
    have hCreUpLe : (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r'.len.1 + 1) => r'.template.midPlaced j_mid = true),
          let c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
          W' * pickC c₀ * ((r'.template.nonRootOpenSlots.card : ℝ) * D_R * R1_max) *
            ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j)) ≤
        W' * creErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j := by
      refine le_trans (Finset.sum_le_sum fun j_mid _ => ?_) hCreErrLe
      dsimp only; set c₀ := band3RegionResCell (r'.template.region (midSlot j_mid))
      have hP0 : 0 ≤ pickC c₀ := by dsimp [pickC]; split_ifs with hA <;> [exact div_nonneg (spec.hp0 j c₀ hA) (Nat.cast_nonneg _); exact le_rfl]
      have h1 : (r'.template.nonRootOpenSlots.card : ℝ) * D_R * R1_max * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) ≤
          (r'.template.nonRootOpenSlots.card : ℝ) * (D_R * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) := by
        have hExtra : 0 ≤ (r'.template.nonRootOpenSlots.card : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_stk_all) +
            (2 : ℝ) ^ D * C_self * ((m_micro : ℝ) ^ 2 / (RB2 : ℝ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hPthinNN) (mul_nonneg (pow_nonneg (by norm_num) (D * (2 * p.Mstk + 1))) hCstkAll))
            (mul_nonneg (mul_nonneg h2D0 hCself0) (div_nonneg (sq_nonneg _) hRB2Pos.le))
        linarith
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (mul_nonneg hW'0 hP0))
        (mul_nonneg (mul_nonneg hnPos.le (show 0 ≤ concreteQSlCell hn M_dir RB2 j c₀ from (Real.exp_pos _).le)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r' j))
      linarith
    have hSplitSum : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
        (∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) =
        (∑ f ∈ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) +
        (∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) := fun ω' => by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hCELin : μ.condExp ℱ j (fun ω' => ∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r',
          w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω =
        μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω +
        μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl',
          w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω := by
      simp_rw [hSplitSum]; exact μ.condExp_add ℱ j _ _ ω
    rw [hCELin]
    have hCreAbs : |μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl',
          w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω - cre'| ≤
        W' * creErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r' j :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hEqDiff : (μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω +
          μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl',
            w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω) -
        (-stkResHExit hn M_dir RB2 r' j * (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st, w' f) + promo' + cre' - b3') =
        (μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω -
          (-stkResHExit hn M_dir RB2 r' j * (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st, w' f) + promo' - b3')) +
        (μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl',
          w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω - cre') := by ring
    rw [hEqDiff]
    have hTri := abs_add_le (μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl', w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω -
        (-stkResHExit hn M_dir RB2 r' j * (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st, w' f) + promo' - b3'))
      (μ.condExp ℱ j (fun ω' => ∑ f ∈ (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r') \ F_pl',
        w' f * (indF' f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF' f st)) ω - cre')
    linarith [le_trans hStay hStayMono]
  -- Apply `hWeightedRaw` to `r` with weight `w ≡ 1`!
  have hRawR := hWeightedRaw r hGood hNotRet (fun _ => (1 : ℝ)) 1 zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hRawRSimp : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
      (∑ f ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r, (1 : ℝ) *
        ((if IsStkStateValidRes r.template (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) f then (1 : ℝ) else 0) -
         (if IsStkStateValidRes r.template st f then (1 : ℝ) else 0))) =
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st := fun ω' => by
    unfold stkResRawCount; simp_rw [one_mul]; rw [Finset.sum_sub_distrib]
  have hWCount1 : ∀ r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
      (∑ _f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st, (1 : ℝ)) =
      stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r' st := fun r' => by
    rw [stkResRawCount_eq_card_validSet, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Now split into Case 1 (`r.len.1 = 0`) vs Case 2 (`1 ≤ r.len.1`)!
  by_cases hLen : 1 ≤ r.len.1
  · -- **CASE 2 (`1 ≤ r.len.1`, depth `≥ 2`)**: apply `hWeightedRaw` to `r⁻` at `w_vRef` and `w_g`, plus `stkRes_PQB_oneStep_approx` and Lemma 6.5!
    let r_pre := stkResPrefix r hLen
    let last_j : Fin (r.len.1 + 1) := ⟨r.len.1, by omega⟩
    have hGood_pre : IsGoodStkIdx r_pre := stkResPrefix_isGood hLen hGood
    have hNotRet_pre : ¬ stkResRetired r_pre j st := by
      rintro (hRt | ⟨i, hi, hBad⟩); · exact hNotRet (Or.inl hRt)
      · have hiR : (⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ∈ r.template.nonRootOpenSlots := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2⟩
          have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only [r_pre, stkResPrefix] at hO ⊢; split_ifs at hO ⊢ <;> exact hO
        exact hNotRet (Or.inr ⟨⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩, hiR, hBad⟩)
    let tailFac : ℝ := (if r.template.midPlaced last_j = true then (1 : ℝ) / (n : ℝ) else 1) *
      (if r.template.midPlaced last_j = false then concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) *
      concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))
    have hTailFacPos : 0 < tailFac := by
      dsimp [tailFac]
      have h1 : 0 < (if r.template.midPlaced last_j = true then (1 : ℝ) / (n : ℝ) else 1) := by split_ifs <;> positivity
      have h2 : 0 < (if r.template.midPlaced last_j = false then concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 1, by omega⟩)) else 1) := by split_ifs <;> [exact Real.exp_pos _; norm_num]
      exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)
    have hPrefSc := stkResPrefix_scale_bounds hn3 hR0RB2 hRB2 hm j hj.le r hLen
    let W_tail : ℝ := 7680000 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac
    have hWTail0 : 0 ≤ W_tail := by positivity
    have hWTailMul : W_tail * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j ≤
        7680000 * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have h1 := mul_le_mul_of_nonneg_left hPrefSc.2.2 (by norm_num : (0 : ℝ) ≤ 7680000)
      dsimp [W_tail, tailFac, last_j] at h1 ⊢; linarith
    -- Tail `stkResVScale` and `w_g` bounds (for EVERY `y`):
    have hTailFacEq : ∀ y, (∏ _i ∈ (stkResTail1 r hLen y).template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ (stkResTail1 r hLen y).template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell ((stkResTail1 r hLen y).template.region i))) =
        tailFac := fun y => by
      let U := stkResTail1 r hLen y
      cases hM1 : r.template.midPlaced last_j with
      | false =>
        obtain ⟨hPlE, hOpE⟩ := stkRes_depth0_nonRootSlots_of_false U rfl hM1
        rw [hPlE, Finset.prod_empty, one_mul, hOpE, Finset.prod_pair (fun h => by have hV : (1 : ℕ) = 2 := congrArg Fin.val h; omega)]
        simp [U, stkResTail1, tailFac, last_j, hM1]
      | true =>
        obtain ⟨hPlE, hOpE⟩ := stkRes_depth0_nonRootSlots_of_true U rfl hM1
        rw [hPlE, Finset.prod_singleton, hOpE, Finset.prod_singleton]
        simp [U, stkResTail1, tailFac, last_j, hM1]
    have hTailVScaleLe : ∀ y, stkResVScale hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) j ≤
        25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac := fun y => by
      let U := stkResTail1 r hLen y
      have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm U
      simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hCard
      have hEnv : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk U ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
        rw [stkResGeoEnv_of_len_zero hn p.R0 M_dir RB2 hm D₀ p.Mstk U rfl]
        unfold stkResGeoFloor; simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_zero, mul_one, pow_one]
        have hMac1 := hGood.1 ⟨2 * r.len.1 + 1, by unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 * r.len.1 + 1 by omega)
        have hMac2 := hGood.1 ⟨2 * r.len.1 + 2, by unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 * r.len.1 + 2 by omega)
        have hMac1' : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1.isLeft = true := hMac1.1
        have hMac2' : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isLeft = true := hMac2.1
        have hNotR1 : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1.isRight = false := by cases h : (r.template.region ⟨2 * r.len.1 + 1, by omega⟩).1 <;> simp [h] at hMac1' ⊢
        have hNotR2 : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1.isRight = false := by cases h : (r.template.region ⟨2 * r.len.1 + 2, by omega⟩).1 <;> simp [h] at hMac2' ⊢
        simp [hNotR1, hNotR2]
      unfold stkResVScale; rw [mul_assoc, hTailFacEq y]
      have hSum : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk U ≤
          25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right hSum hTailFacPos.le
    have hPT := stkRes_prefix_tail_identities (RB2 := RB2) q hn3 hm r hLen st hRhoPos hBetaPos
    -- Apply `stkRes_PQB_oneStep_approx` to `U₀ := stkResTail1 r hLen r.root`!
    let U₀ := stkResTail1 r hLen r.root
    have hPQB := stkRes_PQB_oneStep_approx (RB2 := RB2) hM hDiv80k hMSize hn3 hm hCdeltaQ hnSize hj U₀ (hPT.2.1 r.root) (hPT.2.2.1 r.root)
    let δ_tail : ℝ :=
      ((∏ i ∈ U₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (U₀.template.region i))) /
       (∏ i ∈ U₀.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (U₀.template.region i)))) *
      ((∏ i ∈ U₀.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (U₀.template.region i))) *
       (∏ i ∈ U₀.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (U₀.template.region i)) (U₀.template.sig i))) -
      ((∏ i ∈ U₀.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (U₀.template.region i))) *
       (∏ i ∈ U₀.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (U₀.template.region i)) (U₀.template.sig i)))
    have hδTailLe : |δ_tail| ≤ C_lin * (Real.log (n : ℝ) / (n : ℝ)) := hPQB.2.1
    let w_v : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun f_pre =>
      stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j
    let w_g : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun f_pre =>
      ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))).card : ℝ) * tailFac
    have hw_v_bd : ∀ f_pre, 0 ≤ w_v f_pre ∧ w_v f_pre ≤ W_tail := fun f_pre =>
      ⟨(stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk _ j).1, hPrefSc.2.1 _⟩
    have hw_g_bd : ∀ f_pre, 0 ≤ w_g f_pre ∧ w_g f_pre ≤ W_tail := fun f_pre => by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hTailFacPos.le, ?_⟩
      have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))))
      simp only [stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hCard
      have h1 := mul_le_mul_of_nonneg_right hCard hTailFacPos.le
      dsimp [w_g, W_tail]; linarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ)) hTailFacPos.le]
    have hTailStepId : ∀ f_pre,
        stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre =
        δ_tail * w_g f_pre := fun f_pre => by
      let U := stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))
      have hPQ0Pos : 0 < ∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (U.template.region i)) :=
        Finset.prod_pos fun _ _ => Real.exp_pos _
      have hEqV : ∀ k, stkResVRef hn M_dir RB2 hm D₀ p.Mstk U k =
          ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card : ℝ) *
          ((∏ _i ∈ U.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
           (∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (U.template.region i)))) *
          ((∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (U.template.region i))) *
           (∏ i ∈ U.template.nonRootOpenSlots, band1SigProbStep M_dir n k (band3RegionResCell (U.template.region i)) (U.template.sig i))) := fun k => by
        unfold stkResVRef
        have hP : (∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (U.template.region i)) / (n : ℝ)) =
            (∏ _i ∈ U.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (U.template.region i))) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by ring
        rw [hP, Finset.prod_mul_distrib]; ring
      dsimp only [w_v, w_g]; rw [hEqV (j + 1), hEqV j, ← hTailFacEq (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))]
      change _ = δ_tail * _
      dsimp only [δ_tail]
      have hTmpl : U.template = U₀.template := rfl
      rw [← hTmpl]
      generalize ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card : ℝ) = C_u
      generalize (∏ _i ∈ U.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) = Pn_u
      generalize (∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (U.template.region i))) = Q1_u
      generalize (∏ i ∈ U.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (U.template.region i))) = Q0_u at hPQ0Pos ⊢
      generalize ((∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (U.template.region i))) *
        (∏ i ∈ U.template.nonRootOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (U.template.region i)) (U.template.sig i))) = B1_u
      generalize ((∏ i ∈ U.template.nonRootPlacedSlots, concreteRhoCell n j (band3RegionResCell (U.template.region i))) *
        (∏ i ∈ U.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (U.template.region i)) (U.template.sig i))) = B0_u
      field_simp [hPQ0Pos.ne']
    -- Decompose `Δ stkResTV r = detSum + stoch(w_v) + δ_tail * stoch(w_g)`!
    let indPre : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f_pre s => if IsStkStateValidRes r_pre.template s f_pre then 1 else 0
    have hTVDiffDecomp : ∀ ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0),
        stkResTV hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
        (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) +
        (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
          w_v f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) +
        δ_tail * (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
          w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) := fun ω' => by
      unfold stkResTV; rw [dif_pos hLen, dif_pos hLen]
      have hValidSum : ∀ (s : FullProcessState n (PaperBand1LineIdx n p.R0)) (g : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ),
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre s, g f_pre) =
          ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre, g f_pre * indPre f_pre s := fun s g => by
        unfold stkResValidSet; rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [indPre]; split_ifs <;> ring
      rw [hValidSum (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩), hValidSum st, hValidSum st, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f_pre _ => ?_
      have hId := hTailStepId f_pre; dsimp only [w_v] at hId ⊢
      have hMul : δ_tail * (w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) =
          (δ_tail * w_g f_pre) * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st) := by ring
      rw [hMul, ← hId]; ring
    -- Call `hWeightedRaw` on `(r⁻, w_v)` and `(r⁻, w_g)`!
    have hPreWv := hWeightedRaw r_pre hGood_pre hNotRet_pre w_v W_tail hWTail0 hw_v_bd
    have hPreWg := hWeightedRaw r_pre hGood_pre hNotRet_pre w_g W_tail hWTail0 hw_g_bd
    -- Bound `|δ_tail * E[stoch(w_g) | ℱ_j]| ≤ |δ_tail| * (W_tail * (stayErr + creErr) * vScale r⁻ j) + crossLinErr * vScale r j`!
    have hWgPredBd : |-stkResHExit hn M_dir RB2 r_pre j * (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre) +
          (∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
              (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_g f_pre)) +
          (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
            let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre) -
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
            (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ))))| ≤
        W_tail * ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
          (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all)) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
      have hmPreLe : (r_pre.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have hLt := r_pre.len.2; dsimp only [K_op, p] at hLt ⊢; omega)
      have hWsumLe : ∀ T : Band3PathTemplateRes p.R0 M_dir m_micro D₀ (r_pre.len.1 + 1),
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r_pre.withTemplate T) st, w_g f_pre) ≤
          W_tail * stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (r_pre.withTemplate T) st := fun T => by
        rw [stkResRawCount_eq_card_validSet]
        calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (r_pre.withTemplate T) st, W_tail :=
              Finset.sum_le_sum fun f_pre _ => (hw_g_bd f_pre).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hRawPre := hStkAll r_pre hGood_pre hNotRet_pre
      have hHEPre := stkResHExit_bounds (RB2 := RB2) hn3 hM hDiv80k hMSize hnSize hj.le r_pre
      have hHEMax : stkResHExit hn M_dir RB2 r_pre j ≤ H_max :=
        le_trans hHEPre.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmPreLe (by linarith [conPsiEff_ge_two])) (by positivity))
      have hT1 : |-stkResHExit hn M_dir RB2 r_pre j * (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre)| ≤
          W_tail * (H_max * C_stk_all) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
        rw [abs_mul, abs_neg, abs_of_nonneg hHEPre.1, abs_of_nonneg (Finset.sum_nonneg fun f_pre _ => (hw_g_bd f_pre).1)]
        have hS : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre) ≤ W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) :=
          le_trans (hWsumLe r_pre.template) (mul_le_mul_of_nonneg_left hRawPre hWTail0)
        have hM := mul_le_mul hHEMax hS (Finset.sum_nonneg fun f_pre _ => (hw_g_bd f_pre).1) hHmax0
        linarith
      have hT2 : |∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
              (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_g f_pre)| ≤
          W_tail * ((K_op : ℝ) * D_R * R1_max * C_stk_all) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
        have hEach : ∀ i ∈ r_pre.template.nonRootOpenSlots, ∀ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
            |band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
              (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_g f_pre)| ≤
            R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j)) := fun i hi d _ => by
          rw [abs_mul, abs_of_nonneg (band1BlockTargetRate_nonneg _ _ _ _ _), abs_of_nonneg (Finset.sum_nonneg fun f_pre _ => (hw_g_bd f_pre).1)]
          by_cases hNE : (stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st).Nonempty
          · rcases hNE with ⟨f₀, hf₀⟩
            have hCell : f₀ i ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (r_pre.template.region i)) :=
              band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.2.1 i (Finset.mem_filter.mp hi).2)
            have hRateLe : band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) ≤ R1_max := by
              rw [← concretePaperSpecFull_targetRate_on_cell hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j _ hCell d]; exact hR1Le _
            have hDemBd : stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st ≤
                C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j :=
              hStkAll (stkResDemoteSig r_pre i d) (stkResDemoteSig_isGood hGood_pre i d) hNotRet_pre
            exact mul_le_mul hRateLe (le_trans (hWsumLe (stkResDemoteSig r_pre i d).template) (mul_le_mul_of_nonneg_left hDemBd hWTail0))
              (Finset.sum_nonneg fun f_pre _ => (hw_g_bd f_pre).1) hR1NN
          · rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.sum_empty, mul_zero]
            exact mul_nonneg hR1NN (mul_nonneg hWTail0 (mul_nonneg hCstkAll (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j)))
        calc _ ≤ ∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
                R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j)) :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi =>
                le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => hEach i hi d hd))
          _ ≤ (r_pre.template.nonRootOpenSlots.card : ℝ) * (D_R * (R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j)))) := by
              have hIn : ∀ i ∈ r_pre.template.nonRootOpenSlots, (∑ _d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
                    R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j))) ≤
                  D_R * (R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j))) := fun i _ => by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by dsimp only [D_R, D]; exact Nat.cast_le.mpr (Finset.card_le_univ _))
                  (mul_nonneg hR1NN (mul_nonneg hWTail0 (mul_nonneg hCstkAll (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j))))
              calc _ ≤ ∑ _i ∈ r_pre.template.nonRootOpenSlots, _ := Finset.sum_le_sum hIn
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K_op : ℝ) * (D_R * (R1_max * (W_tail * (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j)))) :=
              mul_le_mul_of_nonneg_right hmPreLe (mul_nonneg hDR0 (mul_nonneg hR1NN (mul_nonneg hWTail0 (mul_nonneg hCstkAll (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j)))))
          _ = _ := by ring
      have hT3 : |∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
            let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre| ≤
          W_tail * ((p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
        have hEach : ∀ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
            let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
            |pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre| ≤
            W_tail * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := fun j_mid hjM => by
          dsimp only; set c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
          have hPlJ : r_pre.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
          by_cases hAct : c₀ ∈ spec.A_cur j
          · have hProp := paperRefinedCell_active_properties hj hAct
            have hP0 : 0 ≤ pickC c₀ := by dsimp [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
            rw [abs_mul, abs_of_nonneg hP0, abs_of_nonneg (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun f_pre _ => (hw_g_bd f_pre).1)]
            have hSigBd : ∀ σ : Band1StateSig p.R0,
                (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre) ≤
                W_tail * C_stk_all * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := fun σ => by
              have hNRu : ¬ stkResRetired (stkResUnplace r_pre j_mid σ) j st := by
                rintro (hRt | ⟨i, hi, hBad⟩); · exact hNotRet_pre (Or.inl hRt)
                · rw [(stkResUnplace_props (RB2 := RB2) q hn hm r_pre j_mid hPlJ σ j).2.2.1] at hi
                  rcases Finset.mem_insert.mp hi with rfl | hiO
                  · rcases hBad with hNL | hEx
                    · exact hNL hProp.2.2.1
                    · exact absurd hEx (not_lt_of_ge hProp.2.2.2)
                  · exact hNotRet_pre (Or.inr ⟨i, hiO, hBad⟩)
              have h1 := hStkAll (stkResUnplace r_pre j_mid σ) (stkResUnplace_isGood hGood_pre j_mid σ) hNRu
              rw [(stkResUnplace_props (RB2 := RB2) q hn hm r_pre j_mid hPlJ σ j).2.2.2.2.1] at h1
              exact le_trans (hWsumLe (stkResUnplace r_pre j_mid σ).template) (by have := mul_le_mul_of_nonneg_left h1 hWTail0; linarith)
            have hCardSig : ((Fintype.card (Band1StateSig p.R0) : ℕ) : ℝ) = (2 : ℝ) ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
            have hSumS : (∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre) ≤
                (2 : ℝ) ^ D * (W_tail * C_stk_all * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) := by
              calc _ ≤ ∑ _σ : Band1StateSig p.R0, _ := Finset.sum_le_sum fun σ _ => hSigBd σ
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardSig]
            have hM1 := mul_le_mul_of_nonneg_left hSumS hP0
            have hM2 := mul_le_mul_of_nonneg_right (hPickMulQSl c₀) (mul_nonneg (mul_nonneg h2D0 (mul_nonneg hWTail0 hCstkAll)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j))
            linarith
          · have hP0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
            rw [hP0, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hWTail0 (by have := p.huMax_ge1; positivity)) (mul_nonneg h2D0 hCstkAll)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j)
        have hPMC : ((Finset.univ.filter fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true).card : ℝ) ≤ (p.Mstk : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact r_pre.len.2)
        calc _ ≤ ∑ _j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true), _ :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hEach)
          _ = ((Finset.univ.filter fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p.Mstk : ℝ) * _ := mul_le_mul_of_nonneg_right hPMC (mul_nonneg (mul_nonneg (mul_nonneg hWTail0 (by have := p.huMax_ge1; positivity)) (mul_nonneg h2D0 hCstkAll)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r_pre j))
          _ = _ := by ring
      have hT4 : |∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
            (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ)))| ≤
          W_tail * ((K_op : ℝ) * δ_B3_max * C_stk_all) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
        calc _ ≤ ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, W_tail * ((K_op : ℝ) * δ_B3_max) :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f_pre hf_pre => by
                rw [abs_mul, abs_of_nonneg (hw_g_bd f_pre).1]
                refine mul_le_mul (hw_g_bd f_pre).2 ?_ (abs_nonneg _) hWTail0
                calc _ ≤ ∑ _i ∈ r_pre.template.nonRootOpenSlots, δ_B3_max :=
                      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi =>
                        hB3Pt (f_pre i) ((Finset.mem_filter.mp hf_pre).2.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1)
                  _ = (r_pre.template.nonRootOpenSlots.card : ℝ) * δ_B3_max := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (K_op : ℝ) * δ_B3_max := mul_le_mul_of_nonneg_right hmPreLe hδB3NN)
          _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st * (W_tail * ((K_op : ℝ) * δ_B3_max)) := by
              rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
          _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * (W_tail * ((K_op : ℝ) * δ_B3_max)) :=
              mul_le_mul_of_nonneg_right hRawPre (by positivity)
          _ = _ := by ring
      have hTri4 : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
        le_trans (abs_sub (a + b + c) d) (add_le_add (le_trans (abs_add_le (a + b) c) (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
      refine le_trans (hTri4 _ _ _ _) ?_
      linarith
    have hCrossAbs : |δ_tail * μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
          w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω| ≤
        ((C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) * (stayErr + creErr) + crossLinErr) *
          stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      rw [abs_mul]
      have hCEBd : |μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω| ≤
          W_tail * (stayErr + creErr + ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
            (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j := by
        have hAdd : ∀ a b : ℝ, |a| ≤ |a - b| + |b| := fun a b => by
          have := abs_add_le (a - b) b; rwa [sub_add_cancel] at this
        have hT := hAdd (μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω)
          (-stkResHExit hn M_dir RB2 r_pre j * (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre) +
           (∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
             band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
               (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_g f_pre)) +
           (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
             let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
             pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_g f_pre) -
           (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_g f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
             (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
               certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ)))))
        linarith
      have h1 := mul_le_mul hδTailLe hCEBd (abs_nonneg _) (mul_nonneg hClin0 (div_nonneg hLogPos.le hnPos.le))
      have h2 : (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (W_tail * (stayErr + creErr + ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
          (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all))) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) ≤
          (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * ((7680000 * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) *
            (stayErr + creErr + ((H_max + (K_op : ℝ) * D_R * R1_max + (K_op : ℝ) * δ_B3_max) * C_stk_all +
              (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) * ((2 : ℝ) ^ D * C_stk_all)))) := by
        have hM := mul_le_mul_of_nonneg_right hWTailMul (add_nonneg (add_nonneg hStayNN hCreNN)
          (add_nonneg (mul_nonneg (add_nonneg (add_nonneg hHmax0 (mul_nonneg (mul_nonneg hKop0 hDR0) hR1NN)) (mul_nonneg hKop0 hδB3NN)) hCstkAll)
            (mul_nonneg (mul_nonneg hMstk0 (mul_nonneg (add_nonneg zero_le_one hErrPickNN) (div_nonneg (le_trans zero_le_one p.huMax_ge1) (mul_nonneg hnPos.le hcBetaPos.le)))) (mul_nonneg h2D0 hCstkAll))))
        have hM2 := mul_le_mul_of_nonneg_left hM (mul_nonneg hClin0 (div_nonneg hLogPos.le hnPos.le))
        linarith
      dsimp [crossLinErr]; linarith
    -- Deterministic tail step error `detSum`:
    have hDetTail : |(∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) -
        (-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st| ≤
        detErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have hTVDef : stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
          ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre := by unfold stkResTV; rw [dif_pos hLen]
      rw [hTVDef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hEach : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
          |(stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre) -
            (-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) * w_v f_pre| ≤
          C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := fun f_pre _ => by
        let U := stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))
        have hP := (stkRes_PQB_oneStep_approx (RB2 := RB2) hM hDiv80k hMSize hn3 hm hCdeltaQ hnSize hj U (hPT.2.1 _) (hPT.2.2.1 _)).2.2
        have hEq1 : (-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) =
            (-stkResHExit hn M_dir RB2 U j + stkResCreateLin U j + stkResPromoLin U j) := rfl
        rw [hEq1]
        exact le_trans hP (mul_le_mul_of_nonneg_left (hTailVScaleLe _) hCPQB0)
      have hRawPre := hStkAll r_pre hGood_pre hNotRet_pre
      have hScM : (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) ≤
          25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
        have h1 := mul_le_mul_of_nonneg_left hPrefSc.2.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25) hCstkAll)
        dsimp [tailFac, last_j] at h1 ⊢; linarith
      calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hEach)
        _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st *
              (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := by
            rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
        _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) *
              (C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) :=
            mul_le_mul_of_nonneg_right hRawPre (mul_nonneg hCPQB0 (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hLogPos.le)) hTailFacPos.le))
        _ ≤ C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) := by
            have := mul_le_mul_of_nonneg_left hScM hCPQB0; linarith
        _ ≤ detErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            dsimp only [detErr]
            have hEx0 : 0 ≤ C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
              mul_nonneg hCPQB0 (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
            have hEqR : C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (1 + 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) *
                  stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j =
                C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) *
                  stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) +
                C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by ring
            linarith
    -- Last-midpoint `pickC * qHat - u / n²` mismatch error (`pickErr`):
    have hPickLastErr : |(if r.template.midPlaced last_j = true then
          let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
        else 0)| ≤ pickErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      by_cases hLast : r.template.midPlaced last_j = true
      · rw [if_pos hLast]; dsimp only
        set c₀ := band3RegionResCell (r.template.region (midSlot last_j))
        set u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        set qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
        have hiLastPl : midSlot last_j ∈ r.template.nonRootPlacedSlots :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hLast⟩, by simp [midSlot]⟩
        have hRho0 := hRhoPos (midSlot last_j) hiLastPl
        have hQHatPos : 0 < qHat₀ := by
          dsimp [qHat₀, concreteQHatGen]
          exact mul_pos (lt_of_lt_of_le hcBetaPos (hBetaAll c₀)) (Real.exp_pos _)
        have hUnpTVEq : (∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st) =
            ((n : ℝ) * qHat₀ / concreteRhoCell n j c₀) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st := by
          have hPreEq : ∀ σ, stkResPrefix (stkResUnplace r last_j σ) hLen = r_pre := fun σ => by
            refine congrArg r_pre.withTemplate ?_
            unfold stkResUnplace StkResIdx.withTemplate; dsimp only [r_pre]
            congr 1
            · funext x; exact Function.update_of_ne (fun h => by have h' := congrArg Fin.val h; have hx := x.2; dsimp only [last_j, stkResPrefix] at h' hx; omega) _ _
            · funext x; exact Function.update_of_ne (fun h => by have h' := congrArg Fin.val h; have hx := x.2; dsimp only [last_j, midSlot, stkResPrefix] at h' hx; omega) _ _
          have hUnpOne : ∀ σ, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st =
              ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
                stkResVRef hn M_dir RB2 hm D₀ p.Mstk
                  (stkResTail1 (stkResUnplace r last_j σ) hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j := fun σ => by
            unfold stkResTV; rw [dif_pos hLen, hPreEq σ]
          rw [Finset.sum_congr rfl fun σ _ => hUnpOne σ]
          unfold stkResTV; rw [dif_pos hLen]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f_pre _ => ?_
          have hTailEq : ∀ σ, stkResTail1 (stkResUnplace r last_j σ) hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1)))) =
              stkResUnplace (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) 0 σ := fun σ => by
            unfold stkResUnplace stkResTail1 StkResIdx.withTemplate; dsimp [last_j]
            congr 1; congr 1
            · funext x; rw [Fin.eq_zero x, Function.update_self, Function.update_self]
            · funext x; have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by have := x.2; omega
              rcases hx with h0 | h1 | h2
              · have hx1 : x ≠ midSlot (0 : Fin (0 + 1)) := fun h => by have := congrArg Fin.val h; dsimp [midSlot] at this; omega
                have hneL : (⟨2 * r.len.1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ midSlot last_j := fun h => by have := congrArg Fin.val h; dsimp [midSlot, last_j] at this; omega
                rw [Function.update_of_ne hx1, if_pos h0, if_pos h0, Function.update_of_ne hneL]
              · have hx1 : x = midSlot (0 : Fin (0 + 1)) := Fin.ext (by dsimp [midSlot]; omega)
                have heqL : (⟨2 * r.len.1 + 1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) = midSlot last_j := Fin.ext (by dsimp [midSlot, last_j])
                rw [hx1, Function.update_self, if_neg (by dsimp [midSlot]; omega), if_pos (by dsimp [midSlot]), heqL, Function.update_self]
              · have hx1 : x ≠ midSlot (0 : Fin (0 + 1)) := fun h => by have := congrArg Fin.val h; dsimp [midSlot] at this; omega
                have hneL : (⟨2 * r.len.1 + 2, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ midSlot last_j := fun h => by have := congrArg Fin.val h; dsimp [midSlot, last_j] at this; omega
                rw [Function.update_of_ne hx1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Function.update_of_ne hneL]
          simp_rw [hTailEq]
          exact (stkRes_vRef_lin_identities (RB2 := RB2) q hn3 hm (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (hPT.2.1 _) (hPT.2.2.1 _)).2.2
            0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stkResTail1, last_j, hLast]⟩)
        rw [hUnpTVEq]
        by_cases hCNE : (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0
        · have hPQ := pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
            ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) (hBetaAll c₀) hCNE
          have hDiffBd : |pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)| ≤ (p.uMax / ((n : ℝ) ^ 2)) * errPick := by
            by_cases hAct : c₀ ∈ spec.A_cur j
            · have huLe : u₀ ≤ p.uMax := unifiedStageCellVel_le_uMax _ _
              exact le_trans (hPQ.1 hAct).1 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huLe (sq_nonneg (n : ℝ))) hErrPickNN)
            · have hc0Mem : c₀ ∈ paperRefinedCellFinset p.R0 M_dir := by
                dsimp only [c₀, band3RegionResCell]; rcases (r.template.region (midSlot last_j)).1 with c' | mc
                · exact c'.2
                · exact mc.1.2
              have h0 := hPQ.2 hAct hc0Mem
              have hPick0_eq : pickC c₀ = 0 := h0.1
              have hu0_eq : u₀ = 0 := h0.2
              rw [hPick0_eq, hu0_eq]; simp only [zero_mul, zero_div, sub_self, abs_zero]
              exact mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) (sq_nonneg _)) hErrPickNN
          -- Bound `(1 / ρ₀) * stkResTV r j st ≤ 7680000 * C_stk_all * (24^Mstk + 1) * stkResVScale r j`!
          have hTVDivRho : (1 / concreteRhoCell n j c₀) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st ≤
              7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            unfold stkResTV; rw [dif_pos hLen, Finset.mul_sum]
            have hEachR : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
                (1 / concreteRhoCell n j c₀) * w_v f_pre ≤ W_tail := fun f_pre _ => by
              let U := stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))
              have hCard := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm U
              simp only [U, stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hCard
              obtain ⟨hPlE, hOpE⟩ := stkRes_depth0_nonRootSlots_of_true U rfl hLast
              have hSigLe1 : band1SigProbStep M_dir n j (band3RegionResCell (U.template.region ⟨2, by omega⟩)) (U.template.sig ⟨2, by omega⟩) ≤ 1 := by
                unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
                  (fun d _ => by split_ifs
                                 · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 ((band3RegionResCell (U.template.region ⟨2, by omega⟩)).band1Band d)))])
                                 · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))
              have hEq : (1 / concreteRhoCell n j c₀) * w_v f_pre =
                  ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card : ℝ) *
                  band1SigProbStep M_dir n j (band3RegionResCell (U.template.region ⟨2, by omega⟩)) (U.template.sig ⟨2, by omega⟩) * tailFac := by
                change (1 / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk U j = _
                unfold stkResVRef; rw [hPlE, Finset.prod_singleton, hOpE, Finset.prod_singleton]
                have hReg1 : band3RegionResCell (U.template.region ⟨1, by omega⟩) = c₀ := rfl
                have hReg2 : band3RegionResCell (U.template.region ⟨2, by omega⟩) = band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩) := rfl
                have hSig2 : U.template.sig ⟨2, by omega⟩ = r.template.sig ⟨2 * r.len.1 + 2, by omega⟩ := rfl
                have hLastF : ¬ r.template.midPlaced last_j = false := by rw [hLast]; decide
                rw [hReg1, hReg2, hSig2]; dsimp only [tailFac]; rw [if_pos hLast, if_neg hLastF]
                have hRho0' : concreteRhoCell n j c₀ ≠ 0 := hRho0.ne'
                have hCancel : (1 / concreteRhoCell n j c₀) * (concreteRhoCell n j c₀ / (n : ℝ)) = (1 : ℝ) / (n : ℝ) := by
                  rw [one_div, ← mul_div_assoc, inv_mul_cancel₀ hRho0']
                calc _ = ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card : ℝ) *
                      ((1 / concreteRhoCell n j c₀) * (concreteRhoCell n j c₀ / (n : ℝ))) *
                      (band1SigProbStep M_dir n j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩)) (r.template.sig ⟨2 * r.len.1 + 2, by omega⟩) *
                        concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region ⟨2 * r.len.1 + 2, by omega⟩))) := by ring
                  _ = _ := by rw [hCancel]; ring
              rw [hEq]
              have h1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg (stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk U).card) hSigLe1) hTailFacPos.le
              have h2 := mul_le_mul_of_nonneg_right hCard hTailFacPos.le
              have hEq24 : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac = 24 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by ring
              have hEqW : W_tail = 7680000 * (((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) := by dsimp only [W_tail]; ring
              linarith [mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hLogPos.le) hTailFacPos.le]
            calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, W_tail := Finset.sum_le_sum hEachR
              _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st * W_tail := by rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
              _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * W_tail := mul_le_mul_of_nonneg_right (hStkAll r_pre hGood_pre hNotRet_pre) hWTail0
              _ ≤ 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
                  have := mul_le_mul_of_nonneg_left hWTailMul hCstkAll; linarith
          have hTV0 : 0 ≤ stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st := by
            unfold stkResTV; rw [dif_pos hLen]; exact Finset.sum_nonneg fun f_pre _ => (hw_v_bd f_pre).1
          have hAlg : (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) * (((n : ℝ) * qHat₀ / concreteRhoCell n j c₀) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) =
              (pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * (n : ℝ) * ((1 / concreteRhoCell n j c₀) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) := by
            generalize stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st = V
            generalize concreteRhoCell n j c₀ = ρ at hRho0 ⊢
            field_simp [hQHatPos.ne', hRho0.ne', hnPos.ne'] <;> ring
          rw [hAlg, abs_mul, abs_mul, abs_of_pos hnPos, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one hRho0.le) hTV0)]
          have hM1 := mul_le_mul (mul_le_mul_of_nonneg_right hDiffBd hnPos.le) hTVDivRho (mul_nonneg (div_nonneg zero_le_one hRho0.le) hTV0)
            (mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) (sq_nonneg _)) hErrPickNN) hnPos.le)
          have hEqR : (p.uMax / (n : ℝ) ^ 2) * errPick * (n : ℝ) * (7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) =
              (p.uMax / (n : ℝ)) * errPick * (7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            generalize stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j = V
            generalize ((24 : ℝ) ^ p.Mstk + 1) = c24
            field_simp [hnPos.ne'] <;> ring
          rw [hEqR] at hM1; dsimp only [pickErr]
          have hEx0 : 0 ≤ (p.uMax / (n : ℝ)) * errPick * 6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
            mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) hnPos.le) hErrPickNN) (pow_nonneg (by norm_num) _))
              (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
          have hEqP : (p.uMax / (n : ℝ)) * errPick * (6 ^ (2 * p.Mstk) + 7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) *
                stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j =
              (p.uMax / (n : ℝ)) * errPick * 6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
              (p.uMax / (n : ℝ)) * errPick * (7680000 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) *
                stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by ring
          linarith
        · -- Empty cell `paperRefinedCellPts c₀ = ∅` ⇒ every `stkGeoRealizationsRes (tail y) = ∅` ⇒ `stkResTV r j st = 0`!
          push Not at hCNE
          have hTV0 : stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st = 0 := by
            unfold stkResTV; rw [dif_pos hLen]; refine Finset.sum_eq_zero fun f_pre _ => ?_
            have hEmp : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun g hg => by
                have hMem := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hg).2.2.2.1 ⟨1, by omega⟩ (show (1 : ℕ) ≠ 0 by omega))
                have hE : paperRefinedCellPts hn p.R0 M_dir c₀ = ∅ := Finset.card_eq_zero.mp hCNE
                exact Finset.notMem_empty _ (hE ▸ hMem)
            unfold stkResVRef; rw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
          rw [hTV0, mul_zero, mul_zero, abs_zero]; exact mul_nonneg hPickNN (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
      · rw [if_neg hLast, abs_zero]; exact mul_nonneg hPickNN (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
    -- **LEMMA 6.5 QUADRATIC `e(j)²` BAND-3 SELF-CORRECTION + `BadJoin`**:
    have hQuadB3 : |(∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots,
            (band3DelProb spec j st (f i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))) -
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
            (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ)))) - leafB3Res| ≤
        quadB3Err * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      let δPt : Fin n × Fin n → ℝ := fun u =>
        band3DelProb spec j st u - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j u * (Real.log (n : ℝ) / (n : ℝ))
      let embPre : Fin (2 * (r_pre.len.1 + 1) + 1) → Fin (2 * (r.len.1 + 1) + 1) := fun i => ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
      have hSplitOp : ∀ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st,
          (∑ i ∈ r.template.nonRootOpenSlots, δPt (f i)) - (∑ i ∈ stkTailOpenSlots r, δPt (f i)) =
          ∑ i ∈ r_pre.template.nonRootOpenSlots, δPt (f (embPre i)) := fun f _ => by
        have hSub : stkTailOpenSlots r ⊆ r.template.nonRootOpenSlots := Finset.filter_subset _ _
        have hSdiff : r.template.nonRootOpenSlots \ stkTailOpenSlots r = r_pre.template.nonRootOpenSlots.image embPre := by
          ext i; simp only [Finset.mem_sdiff, stkTailOpenSlots, Finset.mem_filter, Finset.mem_image,
            Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hO, hi0⟩, hNotT⟩
            have hLe : i.1 ≤ 2 * r.len.1 := by by_contra hGt; exact hNotT ⟨⟨hO, hi0⟩, by omega⟩
            refine ⟨⟨i.1, by dsimp [r_pre, stkResPrefix]; omega⟩, ⟨?_, hi0⟩, Fin.ext rfl⟩
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only [r_pre, stkResPrefix] at hO ⊢; split_ifs at hO ⊢ <;> exact hO
          · rintro ⟨x, ⟨hO, hx0⟩, rfl⟩
            refine ⟨⟨?_, hx0⟩, fun h => by have := x.2; dsimp [r_pre, stkResPrefix, embPre] at *; omega⟩
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only [r_pre, stkResPrefix, embPre] at hO ⊢; split_ifs at hO ⊢ <;> exact hO
        rw [← Finset.sum_sdiff hSub, add_sub_cancel_right, hSdiff,
            Finset.sum_image (fun _ _ _ _ h => Fin.ext (by have h' := congrArg Fin.val h; exact h'))]
      let ψ : (Fin (2 * (r_pre.len.1 + 1) + 1) → Fin n × Fin n) → ℝ := fun f_pre =>
        if ∀ i ∈ r_pre.template.nonRootOpenSlots, f_pre i ∈ st.openSet then ∑ i ∈ r_pre.template.nonRootOpenSlots, δPt (f_pre i) else 0
      have hψBd : ∀ f_pre, |ψ f_pre| ≤ (K_op : ℝ) * δ_B3_max := fun f_pre => by
        dsimp only [ψ]; split_ifs with hO
        · have hmPreLe : (r_pre.template.nonRootOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; have hLt := r_pre.len.2; dsimp only [K_op, p] at hLt ⊢; omega)
          calc _ ≤ ∑ _i ∈ r_pre.template.nonRootOpenSlots, δ_B3_max :=
                le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => hB3Pt (f_pre i) (hO i hi))
            _ = (r_pre.template.nonRootOpenSlots.card : ℝ) * δ_B3_max := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (K_op : ℝ) * δ_B3_max := mul_le_mul_of_nonneg_right hmPreLe hδB3NN
        · rw [abs_zero]; exact mul_nonneg hKop0 hδB3NN
      have hLhsEq : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots, δPt (f i)) -
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots, δPt (f_pre i)) - leafB3Res =
          ((∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ψ (fun i => f (embPre i))) -
           (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre)) +
          (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j st * ψ f_pre) := by
        have h1 : (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots, δPt (f i)) - leafB3Res =
            ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ψ (fun i => f (embPre i)) := by
          dsimp [leafB3Res, δPt]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun f hf => ?_
          rw [hSplitOp f hf]; dsimp only [ψ]; rw [if_pos]
          intro i hi; exact ((Finset.mem_filter.mp hf).2.2 (embPre i) (Finset.mem_filter.mp hi).2 (by
            have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            unfold Band3PathTemplateRes.isPlaced at hO ⊢; dsimp only [r_pre, stkResPrefix, embPre] at hO ⊢; split_ifs at hO ⊢ <;> exact hO)).1
        have h2 : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots, δPt (f_pre i)) =
            ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ψ f_pre :=
          Finset.sum_congr rfl fun f_pre hf_pre => by
            dsimp only [ψ]; rw [if_pos]
            intro i hi; exact ((Finset.mem_filter.mp hf_pre).2.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
        have h3 : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j st * ψ f_pre) =
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre) -
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ψ f_pre) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun f_pre _ => ?_
          rw [stkResDev_of_len_zero hn M_dir RB2 hm D₀ p.Mstk _ rfl]; dsimp [w_v]; ring
        rw [h2, h3]; linarith [h1]
      rw [hLhsEq]
      -- Bound Part A via `hPT.2.2.2.2.2.2` + `stkRes_badJoin_card_le`!
      have hMicroRB2Eps : ((m_micro : ℝ) ^ 2) * (RB2 : ℝ) ≤ (n : ℝ) ^ ((955 / 1000 : ℝ) * certEps0) := by
        have hRB1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
        have hPow : (RB2 : ℝ) ≤ (RB2 : ℝ) ^ 3 := by
          calc (RB2 : ℝ) = (RB2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (RB2 : ℝ) ^ 3 := pow_le_pow_right₀ hRB1 (by norm_num)
        exact le_trans (mul_le_mul_of_nonneg_left hPow (sq_nonneg _)) hMicro2RB2CubeEps
      have hRB2Eps : (RB2 : ℝ) ≤ (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) :=
        le_trans hRB2Bound (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by unfold certEps0; norm_num))
      have hBJ := stkRes_badJoin_card_le hn3 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hMicroRB2Eps hRB2Eps hj.le hCstk1 hCstkAll
        hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy r hLen hGood hNotRet (hStkAll r_pre hGood_pre hNotRet_pre)
      have hPartA : |(∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ψ (fun i => f (embPre i))) -
            (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) st * ψ f_pre)| ≤
          ((K_op : ℝ) * δ_B3_max) * (C_join * (1 / (RB2 : ℝ)) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) :=
        le_trans (hPT.2.2.2.2.2.2 ψ ((K_op : ℝ) * δ_B3_max) hψBd) (mul_le_mul_of_nonneg_left hBJ.2 (mul_nonneg hKop0 hδB3NN))
      -- Bound Part B via `hStkTrack` + `stkResBarrierExact_depth1_le_eClock`!
      have hPartB : |∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j st * ψ f_pre| ≤
          ((K_op : ℝ) * δ_B3_max) * (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1)) *
            stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
        have hEach : ∀ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            |stkResDev hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) j st * ψ f_pre| ≤
            ((K_op : ℝ) * δ_B3_max) * (C_bar1 * (egloL n) ^ 15 * egloEClock p n j * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac)) := fun f_pre hf_pre => by
          let U := stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))
          have hUGood : IsGoodStkIdx U := ⟨isMacroTailStkIdx_of_len_zero rfl, fun _ => (hGood.1 ⟨2 * r.len.1 + 1, by unfold StkResIdx.pathLen; omega⟩ (show 3 ≤ 2 * r.len.1 + 1 by omega)).1⟩
          have hLastOp : f_pre (Fin.last (2 * (r_pre.len.1 + 1))) ∈ st.openSet := by
            have hL0 : (Fin.last (2 * (r_pre.len.1 + 1))).1 ≠ 0 := by dsimp [Fin.last]; omega
            have hEv : r_pre.template.isPlaced (Fin.last (2 * (r_pre.len.1 + 1))) = false := by
              unfold Band3PathTemplateRes.isPlaced; simp [Fin.last]
            exact ((Finset.mem_filter.mp hf_pre).2.2 _ hL0 hEv).1
          have hUNotRet : ¬ stkResRetired U j st := by
            rintro (hRt | ⟨x, hx, hBad⟩)
            · exact Finset.disjoint_left.mp hDisj hLastOp hRt
            · have hx12 : x.1 = 1 ∨ x.1 = 2 := by have := x.2; dsimp [U, stkResTail1] at this; have := (Finset.mem_filter.mp hx).2; omega
              let embTail : Fin (2 * (U.len.1 + 1) + 1) → Fin (2 * (r.len.1 + 1) + 1) := fun z =>
                if z.1 = 0 then ⟨2 * r.len.1, by omega⟩ else if z.1 = 1 then ⟨2 * r.len.1 + 1, by omega⟩ else ⟨2 * r.len.1 + 2, by omega⟩
              have hMemR : embTail x ∈ r.template.nonRootOpenSlots := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                  rcases hx12 with h1 | h2
                  · have hEmb1 : embTail x = ⟨2 * r.len.1 + 1, by omega⟩ := by dsimp [embTail]; rw [if_neg (by omega), if_pos h1]
                    rw [hEmb1]; unfold Band3PathTemplateRes.isPlaced at hO ⊢
                    rw [dif_pos (by simp [h1])] at hO; rw [dif_pos (by dsimp; omega)]
                    dsimp [U, stkResTail1] at hO
                    have hMidEq : (⟨(2 * r.len.1 + 1) / 2, by omega⟩ : Fin (r.len.1 + 1)) = ⟨r.len.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hMidEq]; exact hO
                  · have hEmb2 : embTail x = ⟨2 * r.len.1 + 2, by omega⟩ := by dsimp [embTail]; rw [if_neg (by omega), if_neg (by omega)]
                    rw [hEmb2]; unfold Band3PathTemplateRes.isPlaced; rw [dif_neg (by dsimp; omega)]
                · dsimp [embTail]; rcases hx12 with h1 | h2
                  · rw [if_neg (by omega), if_pos h1]; dsimp; omega
                  · rw [if_neg (by omega), if_neg (by omega)]; dsimp; omega
              have hRegE : U.template.region x = r.template.region (embTail x) := by
                dsimp [U, stkResTail1, embTail]; rcases hx12 with h1 | h2
                · rw [if_neg (by omega), if_pos h1, if_neg (by omega), if_pos h1]
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [hRegE] at hBad; exact hNotRet (Or.inr ⟨embTail x, hMemR, hBad⟩)
          have hDevBd : |stkResDev hn M_dir RB2 hm D₀ p.Mstk U j st| ≤ stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk U j :=
            hStkTrack U hUGood hUNotRet
          have hBarBd := stkResBarrierExact_depth1_le_eClock (RB2 := RB2) q hn3 hm hnSize hj.le U rfl
          have hDevLe : |stkResDev hn M_dir RB2 hm D₀ p.Mstk U j st| ≤
              C_bar1 * (egloL n) ^ 15 * egloEClock p n j * (25 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * tailFac) :=
            le_trans (le_trans hDevBd hBarBd) (mul_le_mul_of_nonneg_left (hTailVScaleLe _)
              (mul_nonneg (mul_nonneg hCbar1_0 (pow_nonneg (le_trans zero_le_one (egloL_ge_one hn3)) 15)) (egloEClock_pos p n j).le))
          rw [abs_mul, mul_comm]; exact mul_le_mul (hψBd f_pre) hDevLe (abs_nonneg _) (mul_nonneg hKop0 hδB3NN)
        have hC0 : 0 ≤ ((K_op : ℝ) * δ_B3_max) * (C_bar1 * (egloL n) ^ 15 * egloEClock p n j) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδB3NN)
            (mul_nonneg (mul_nonneg hCbar1_0 (pow_nonneg (le_trans zero_le_one (egloL_ge_one hn3)) 15)) (egloEClock_pos p n j).le)
        calc _ ≤ ∑ _f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, _ :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hEach)
          _ = stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st * _ := by rw [Finset.sum_const, nsmul_eq_mul, stkResRawCount_eq_card_validSet]
          _ ≤ (C_stk_all * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j) * _ :=
              mul_le_mul_of_nonneg_right (hStkAll r_pre hGood_pre hNotRet_pre)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδB3NN)
                  (mul_nonneg (mul_nonneg (mul_nonneg hCbar1_0 (pow_nonneg (le_trans zero_le_one (egloL_ge_one hn3)) 15)) (egloEClock_pos p n j).le)
                    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hLogPos.le)) hTailFacPos.le)))
          _ ≤ _ := by
              have h1 := mul_le_mul_of_nonneg_left hPrefSc.2.2 (mul_nonneg hC0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25) hCstkAll))
              dsimp [tailFac, last_j] at h1 ⊢; linarith
      dsimp [quadB3Err]; exact le_trans (abs_add_le _ _) (by linarith)
    -- Combine ALL pieces for `1 ≤ r.len.1`!
    have hCEDev : μ.condExp ℱ j (fun ω' =>
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω =
        μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
        ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) +
         μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_v f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω +
         δ_tail * μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω) := by
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) =
          fun ω' => (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) -
          ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) +
           (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
              w_v f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) +
           δ_tail * (∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
              w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st))) := by
        funext ω'; rw [← hTVDiffDecomp ω']; unfold stkResDev; ring
      have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
        have hPos : 0 < μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb
          have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
            (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
          simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
        exact hPos.ne'
      rw [hFun, stk_condExp_sub μ ℱ j, μ.condExp_add ℱ j, μ.condExp_add ℱ j, μ.condExp_const ℱ j _ ω hFib, μ.condExp_const_mul ℱ j]
    -- Exact algebraic cancellation of `hExit`, `promoDev`, `creDev`!
    have hCancelId : (-stkResHExit hn M_dir RB2 r j * stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st +
          (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) st) +
          (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st)) -
        ((-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st +
         (-stkResHExit hn M_dir RB2 r_pre j * (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre) +
          (∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
              (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_v f_pre)) +
          (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
            let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_v f_pre))) -
        (-stkResHExit hn M_dir RB2 r j * stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st + promoDev + creDev) =
        if r.template.midPlaced last_j = true then
          let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
        else 0 := by
      have hTVDef : (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre) =
          stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st := by unfold stkResTV; rw [dif_pos hLen]
      have hProDevEq : promoDev = (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) st) -
          (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) j st) := by
        dsimp only [promoDev]; unfold stkResDev; simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
      have hCreDevEq : creDev = (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st) -
          (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
            pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st) := by
        dsimp only [creDev]; unfold stkResDev; simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]; rfl
      have hDist : (-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) *
            stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st =
          -stkResHExit hn M_dir RB2 U₀ j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st +
          stkResCreateLin U₀ j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st +
          stkResPromoLin U₀ j * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st := by ring
      rw [hTVDef, hProDevEq, hCreDevEq, hDist]
      dsimp only [U₀]
      rw [hPT.1 r.root, hPT.2.2.2.1 r.root, hPT.2.2.2.2.1 pickC, hPT.2.2.2.2.2.1 r.root]
      unfold stkResDev; split_ifs <;> ring
    -- Final triangle inequality!
    rw [hCEDev]
    dsimp only at hRawR
    simp_rw [hRawRSimp, hWCount1, one_mul] at hRawR
    have hPreWvSc : W_tail * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r_pre j ≤
        7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      have := mul_le_mul_of_nonneg_right hWTailMul (add_nonneg hStayNN hCreNN); linarith
    have hFullTri : ∀ a1 a2 a3 a4 a5 a6 : ℝ, |a1 - a2 - a3 - a4 + a5 - a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| := fun a1 a2 a3 a4 a5 a6 => by
      have h1 := abs_sub (a1 - a2 - a3 - a4 + a5) a6
      have h2 := abs_add_le (a1 - a2 - a3 - a4) a5
      have h3 := abs_sub (a1 - a2 - a3) a4
      have h4 := abs_sub (a1 - a2) a3
      have h5 := abs_sub a1 a2
      linarith
    have hMasterId :
        (μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
          ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
              (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) +
           μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
              w_v f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω +
           δ_tail * μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
              w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω)) -
        (-stkResHExit hn M_dir RB2 r j * stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st + promoDev + creDev - leafB3Res) =
        (μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
          (-stkResHExit hn M_dir RB2 r j * stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st +
           (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
             band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
               stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) st) +
           (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
             pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st) -
           (∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots,
             (band3DelProb spec j st (f i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
               certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))))) -
        ((∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st,
            (stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen (f_pre (Fin.last (2 * (r_pre.len.1 + 1))))) (j + 1) - w_v f_pre)) -
          (-stkResHExit hn M_dir RB2 U₀ j + stkResCreateLin U₀ j + stkResPromoLin U₀ j) * stkResTV hn M_dir RB2 hm D₀ p.Mstk r j st) -
        (μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_v f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω -
          (-stkResHExit hn M_dir RB2 r_pre j * (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre) +
           (∑ i ∈ r_pre.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r_pre.template.sig i d = true),
             band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r_pre.template.region i)).band1Band d) *
               (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r_pre i d) st, w_v f_pre)) +
           (∑ j_mid ∈ Finset.univ.filter (fun j_mid : Fin (r_pre.len.1 + 1) => r_pre.template.midPlaced j_mid = true),
             let c₀ := band3RegionResCell (r_pre.template.region (midSlot j_mid))
             pickC c₀ * ∑ σ : Band1StateSig p.R0, ∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r_pre j_mid σ) st, w_v f_pre) -
           (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
             (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
               certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ)))))) -
        (δ_tail * μ.condExp ℱ j (fun ω' => ∑ f_pre ∈ stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre,
            w_g f_pre * (indPre f_pre (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indPre f_pre st)) ω) +
        (if r.template.midPlaced last_j = true then
          let c₀ := band3RegionResCell (r.template.region (midSlot last_j))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r last_j σ) j st
        else 0) -
        ((∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots,
            (band3DelProb spec j st (f i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ)))) -
         (∑ f_pre ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre st, w_v f_pre * ∑ i ∈ r_pre.template.nonRootOpenSlots,
            (band3DelProb spec j st (f_pre i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f_pre i) * (Real.log (n : ℝ) / (n : ℝ)))) - leafB3Res) := by
      rw [← hCancelId]; ring
    rw [hMasterId]
    refine le_trans (hFullTri _ _ _ _ _ _) ?_
    have hPrefExp : prefFac * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j =
        (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        7680000 * ((24 : ℝ) ^ p.Mstk + 1) * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        (C_lin * (Real.log (n : ℝ) / (n : ℝ))) * (7680000 * ((24 : ℝ) ^ p.Mstk + 1)) * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      dsimp only [prefFac]; ring
    have hGoalExp : (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j =
        prefFac * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        crossLinErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        pickErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        detErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        quadB3Err * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by ring
    linarith
  · -- **CASE 1 (`r.len.1 = 0`, depth 1)**: `stkResTV = stkResVRef`, `stkTailOpenSlots = nonRootOpenSlots`!
    have hLen0 : r.len.1 = 0 := by omega
    have hTV0 : ∀ k s, stkResTV hn M_dir RB2 hm D₀ p.Mstk r k s = stkResVRef hn M_dir RB2 hm D₀ p.Mstk r k :=
      fun k s => stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk r hLen0 k s
    have hTailOp0 : stkTailOpenSlots r = r.template.nonRootOpenSlots := stkTailOpenSlots_of_len_zero r hLen0
    have hPQB := (stkRes_PQB_oneStep_approx (RB2 := RB2) hM hDiv80k hMSize hn3 hm hCdeltaQ hnSize hj r hRhoPos hBetaPos).2.2
    have hLin := stkRes_vRef_lin_identities (RB2 := RB2) q hn3 hm r hRhoPos hBetaPos
    have hCEDev : μ.condExp ℱ j (fun ω' =>
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) ω =
        μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
        (stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) := by
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) => stkResDev hn M_dir RB2 hm D₀ p.Mstk r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st) =
          fun ω' => (stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) -
          (stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) := by
        funext ω'; unfold stkResDev; rw [hTV0, hTV0]; ring
      have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
        have hPos : 0 < μ.fiberProb ℱ j ω := by
          unfold FinProbSpace.fiberProb
          have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
            (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
          simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
        exact hPos.ne'
      rw [hFun, stk_condExp_sub μ ℱ j, μ.condExp_const ℱ j _ ω hFib]
    -- Single midpoint (`j_mid = 0`) pick-error bound for depth 1:
    have hPick0 : |∑ j_mid ∈ placedMids,
          let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j| ≤
        (p.uMax / (n : ℝ)) * errPick * 6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
      by_cases hPl0 : r.template.midPlaced ⟨0, by omega⟩ = true
      · have hSing : placedMids = {⟨0, by omega⟩} := by
          ext x; simp only [placedMids, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; have := x.2; omega)
          rw [hx0]; exact ⟨fun _ => rfl, fun _ => hPl0⟩
        rw [hSing, Finset.sum_singleton]; dsimp only
        set c₀ := band3RegionResCell (r.template.region (midSlot ⟨0, by omega⟩))
        set u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        set qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
        have hi0Pl : midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)) ∈ r.template.nonRootPlacedSlots :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPl0⟩, by simp [midSlot]⟩
        have hRho0 := hRhoPos _ hi0Pl
        have hQHatPos : 0 < qHat₀ := by dsimp [qHat₀, concreteQHatGen]; exact mul_pos (lt_of_lt_of_le hcBetaPos (hBetaAll c₀)) (Real.exp_pos _)
        rw [hLin.2.2 ⟨0, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl0⟩)]
        by_cases hCNE : (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0
        · have hPQ := pickC_mul_qHat_sub_u_div_sq_le p hn3 M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
            ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) (hBetaAll c₀) hCNE
          have hDiffBd : |pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)| ≤ (p.uMax / ((n : ℝ) ^ 2)) * errPick := by
            by_cases hAct : c₀ ∈ spec.A_cur j
            · have huLe : u₀ ≤ p.uMax := unifiedStageCellVel_le_uMax _ _
              exact le_trans (hPQ.1 hAct).1 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huLe (sq_nonneg (n : ℝ))) hErrPickNN)
            · have hc0Mem : c₀ ∈ paperRefinedCellFinset p.R0 M_dir := by
                dsimp only [c₀, band3RegionResCell]; rcases (r.template.region (midSlot ⟨0, by omega⟩)).1 with c' | mc
                · exact c'.2
                · exact mc.1.2
              have h0 := hPQ.2 hAct hc0Mem
              have hPick0_eq : pickC c₀ = 0 := h0.1
              have hu0_eq : u₀ = 0 := h0.2
              rw [hPick0_eq, hu0_eq]; simp only [zero_mul, zero_div, sub_self, abs_zero]; exact mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) (sq_nonneg _)) hErrPickNN
          have hVRefDivRho : (1 / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j ≤
              6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            unfold stkResVRef stkResVScale
            have hPl1 : r.template.nonRootPlacedSlots = ({midSlot ⟨0, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
              exact (stkRes_depth0_nonRootSlots_of_true r hLen0 hPl0).1
            rw [hPl1, Finset.prod_singleton, Finset.prod_singleton]
            have hOpLe : (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ≤
                ∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)) :=
              Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_nonneg fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)]) (Real.exp_pos _).le)
                (fun i _ => mul_le_of_le_one_left (Real.exp_pos _).le (by
                  unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_le_one₀ (fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)])
                    (fun d _ => by split_ifs
                                   · unfold band1Beta1StepGen beta1Of; rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (band1ParamOfLoad (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)))])
                                   · unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _)))))
            have hCardLe : ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) ≤
                ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
              by linarith [stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r]
            have hEqL : (1 / concreteRhoCell n j c₀) * (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
                (concreteRhoCell n j c₀ / (n : ℝ)) *
                (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))) =
                ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) * ((1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
                  concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
              have hRho0' : concreteRhoCell n j c₀ ≠ 0 := hRho0.ne'
              have hCancel : (1 / concreteRhoCell n j c₀) * (concreteRhoCell n j c₀ / (n : ℝ)) = (1 : ℝ) / (n : ℝ) := by
                rw [one_div, ← mul_div_assoc, inv_mul_cancel₀ hRho0']
              calc _ = ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) *
                    ((1 / concreteRhoCell n j c₀) * (concreteRhoCell n j c₀ / (n : ℝ))) *
                    (∏ i ∈ r.template.nonRootOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
                      concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by ring
                _ = _ := by rw [hCancel]
            rw [hEqL]
            have hInvN0 : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := div_nonneg zero_le_one hnPos.le
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hCardLe hInvN0) hOpLe
              (Finset.prod_nonneg fun _ _ => mul_nonneg (by unfold band1SigProbStep band1SigProbStepGen; exact Finset.prod_nonneg fun d _ => by split_ifs <;> [ (unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le); (unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)]) (Real.exp_pos _).le)
              (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) hInvN0)
            have h6Ge1 : (1 : ℝ) ≤ 6 ^ (2 * p.Mstk) := one_le_pow₀ (by norm_num)
            have hR0 : 0 ≤ (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) + stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
                ((1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) :=
              mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) hInvN0) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            exact le_trans h1 (le_mul_of_one_le_left hR0 h6Ge1)
          have hAlg : (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) * (((n : ℝ) * qHat₀ / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) =
              (pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * (n : ℝ) * ((1 / concreteRhoCell n j c₀) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) := by
            generalize stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j = V
            generalize concreteRhoCell n j c₀ = ρ at hRho0 ⊢
            field_simp [hQHatPos.ne', hRho0.ne', hnPos.ne'] <;> ring
          have hVR0 := (stkResVRef_le_vScaleExact hn3 M_dir RB2 hm D₀ p.Mstk r j).1
          rw [hAlg, abs_mul, abs_mul, abs_of_pos hnPos, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one hRho0.le) hVR0)]
          have hM1 := mul_le_mul (mul_le_mul_of_nonneg_right hDiffBd hnPos.le) hVRefDivRho (mul_nonneg (div_nonneg zero_le_one hRho0.le) hVR0)
            (mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) (sq_nonneg _)) hErrPickNN) hnPos.le)
          have hEqR : (p.uMax / (n : ℝ) ^ 2) * errPick * (n : ℝ) * (6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j) =
              (p.uMax / (n : ℝ)) * errPick * 6 ^ (2 * p.Mstk) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by
            generalize stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j = V
            generalize (6 : ℝ) ^ (2 * p.Mstk) = s6
            field_simp [hnPos.ne'] <;> ring
          exact hEqR ▸ hM1
        · push Not at hCNE
          have hVR0 : stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j = 0 := by
            have hEmp : stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun g hg => by
                have hMem := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hg).2.2.2.1 (midSlot ⟨0, by omega⟩) (by simp [midSlot]))
                exact Finset.notMem_empty _ ((Finset.card_eq_zero.mp hCNE) ▸ hMem)
            unfold stkResVRef; rw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
          rw [hVR0, mul_zero, mul_zero, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) hnPos.le) hErrPickNN) (pow_nonneg (by norm_num) _)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
      · have hEmp : placedMids = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; have := x.2; omega)
          exact hPl0 (hx0 ▸ (Finset.mem_filter.mp hx).2)
        rw [hEmp, Finset.sum_empty, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) hnPos.le) hErrPickNN) (pow_nonneg (by norm_num) _)) (stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j)
    -- Exact algebraic identity for Case 1 (`r.len.1 = 0`):
    have hProDev0 : promoDev = (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) st) -
        stkResPromoLin r j * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j := by
      dsimp [promoDev]; rw [hLin.1]; unfold stkResDev; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
      rw [stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) hLen0]
    have hCreDev0 : creDev = (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
          pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st) -
        stkResCreateLin r j * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j -
        ∑ j_mid ∈ placedMids,
          let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j := by
      dsimp only [creDev]; rw [hLin.2.1]; unfold stkResDev
      have hTVU : ∀ j_mid σ, stkResTV hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j st =
          stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j :=
        fun j_mid σ => stkResTV_of_len_zero hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) hLen0 j st
      dsimp only; simp_rw [hTVU, Finset.sum_sub_distrib, mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [hCEDev]
    dsimp only at hRawR
    simp_rw [hRawRSimp, hWCount1, one_mul] at hRawR
    have hLeafEq : leafB3Res = ∑ f ∈ stkResValidSet hn p.R0 M_dir RB2 hm D₀ p.Mstk r st, ∑ i ∈ r.template.nonRootOpenSlots,
        (band3DelProb spec j st (f i) - concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j (f i) * (Real.log (n : ℝ) / (n : ℝ))) := by
      dsimp [leafB3Res]; rw [hTailOp0]
    have hId1 : (μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
        (stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j)) -
        (-stkResHExit hn M_dir RB2 r j * stkResDev hn M_dir RB2 hm D₀ p.Mstk r j st + promoDev + creDev - leafB3Res) =
        (μ.condExp ℱ j (fun ω' => stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st) ω -
          (-stkResHExit hn M_dir RB2 r j * stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk r st +
           (∑ i ∈ r.template.nonRootOpenSlots, ∑ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
             band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
               stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResDemoteSig r i d) st) +
           (∑ j_mid ∈ placedMids, let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
             pickC c₀ * ∑ σ : Band1StateSig p.R0, stkResRawCount hn p.R0 M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) st) - leafB3Res)) -
        ((stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
          (-stkResHExit hn M_dir RB2 r j + stkResCreateLin r j + stkResPromoLin r j) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) +
        (∑ j_mid ∈ placedMids,
          let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
          (pickC c₀ - u₀ / ((n : ℝ) ^ 2 * qHat₀)) *
            ∑ σ : Band1StateSig p.R0, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResUnplace r j_mid σ) j) := by
      rw [hProDev0, hCreDev0]; unfold stkResDev; rw [hTV0]; ring
    rw [← hLeafEq] at hRawR
    rw [hId1]
    have hTri3 : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c =>
      le_trans (abs_add_le (a - b) c) (add_le_add (abs_sub a b) le_rfl)
    refine le_trans (hTri3 _ _ _) ?_
    have hV0 := stkResVScale_nonneg hn M_dir RB2 hm D₀ p.Mstk r j
    have hExPick : (p.uMax / (n : ℝ)) * errPick * 6 ^ (2 * p.Mstk) ≤ pickErr := by
      dsimp only [pickErr]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (le_trans zero_le_one p.huMax_ge1) hnPos.le) hErrPickNN)
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7680000) hCstkAll) h24M0]
    have hExDet : C_PQB * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ detErr := by
      dsimp only [detErr]
      have h25 : 0 ≤ 25 * C_stk_all * ((24 : ℝ) ^ p.Mstk + 1) := mul_nonneg (mul_nonneg (by norm_num) hCstkAll) h24M0
      exact le_mul_of_one_le_right hCPQB0 (by linarith)
    have hExPref : (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j ≤ prefFac * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (add_nonneg hStayNN hCreNN) hPrefGe1) hV0
    have hPickM := mul_le_mul_of_nonneg_right hExPick hV0
    have hDetM := mul_le_mul_of_nonneg_right hExDet hV0
    have hCross0 := mul_nonneg hCrossNN hV0
    have hQuad0 := mul_nonneg hQuadNN hV0
    have hRaw_le := le_trans hRawR hExPref
    have hPQB_le : |(stkResVRef hn M_dir RB2 hm D₀ p.Mstk r (j + 1) - stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j) -
          (-stkResHExit hn M_dir RB2 r j + stkResCreateLin r j + stkResPromoLin r j) * stkResVRef hn M_dir RB2 hm D₀ p.Mstk r j| ≤
        detErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j :=
      le_trans hPQB hDetM
    have hPick_le := le_trans hPick0 hPickM
    have hGoalExp : (prefFac * (stayErr + creErr) + crossLinErr + pickErr + detErr + quadB3Err) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j =
        prefFac * (stayErr + creErr) * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        crossLinErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        pickErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        detErr * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j +
        quadB3Err * stkResVScale hn M_dir RB2 hm D₀ p.Mstk r j := by ring
    linarith [hRaw_le, hPQB_le, hPick_le, hCross0, hQuad0, hGoalExp]

/-! #### 5d. Section 6.1 Simple-Leaf Stacking (`r.pathLen < p.Mstk`), Lemma 6.6 Outer-Leaf Fourier/Arithmetic Closure (`r.pathLen = p.Mstk`), and Master Supermartingale Drift `condExp_stkResPostZProc_le_zero` -/


end NoThreeInLine.Closure
