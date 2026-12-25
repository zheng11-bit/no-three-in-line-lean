import NoThreeInLine.Closure.ConcreteStkDriftPart1

/-! Subtemplates, vanishing at a placed slot, and post-activation barriers.
These statements are independent of the last-slot drift calculation. -/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

set_option maxRecDepth 8192
attribute [local implicit_reducible] StkResIdx.pathLen

/-- Structural prefix/target embedding relation `StkResTargetRel r_ref r_tgt`: satisfied by BOTH
    `r_tgt = r_ref` (`Raw`) AND `r_tgt = stkResPrefix r_ref hLen` (`TV`), transporting
    `IsGoodStkIdx`, non-retirement, placed-cell liveness/Phase-1 consistency, `k₀` upper bound,
    and `hInvProd` from `r_ref` to `r_tgt` in one stroke! -/
structure StkResTargetRel {n M_dir m_micro D₀ : ℕ}
    (r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) : Prop where
  hRootEq : r_tgt.root = r_ref.root
  hLenLe : r_tgt.len.1 ≤ r_ref.len.1
  hMidEq : ∀ j : Fin r_tgt.pathLen,
    r_tgt.template.midPlaced j = r_ref.template.midPlaced ⟨j.1, by unfold StkResIdx.pathLen at *; omega⟩
  hRegEq : ∀ i : Fin (2 * r_tgt.pathLen + 1),
    r_tgt.template.region i = r_ref.template.region ⟨i.1, by unfold StkResIdx.pathLen at *; omega⟩
  hSigEq : ∀ i : Fin (2 * r_tgt.pathLen + 1),
    r_tgt.template.sig i = r_ref.template.sig ⟨i.1, by unfold StkResIdx.pathLen at *; omega⟩

lemma stkResTargetRel_refl {n M_dir m_micro D₀ : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk) :
    StkResTargetRel r r :=
  ⟨rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma stkResTargetRel_prefix {n M_dir m_micro D₀ : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen : 1 ≤ r.len.1) :
    StkResTargetRel r (stkResPrefix r hLen) :=
  ⟨rfl, by dsimp [stkResPrefix]; omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma StkResTargetRel.embed_isPlaced {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) (i : Fin (2 * r_tgt.pathLen + 1)) :
    r_tgt.template.isPlaced i =
      r_ref.template.isPlaced ⟨i.1, by have := hRel.hLenLe; unfold StkResIdx.pathLen at *; omega⟩ := by
  unfold Band3PathTemplateRes.isPlaced
  split_ifs with hOdd
  · exact hRel.hMidEq ⟨i.1 / 2, by have := i.2; omega⟩
  · rfl

lemma StkResTargetRel.isGood {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) (hGood : IsGoodStkIdx r_ref) :
    IsGoodStkIdx r_tgt := by
  constructor
  · intro i hi
    rw [hRel.hRegEq i]
    exact hGood.1 _ hi
  · intro hPl
    have hMid := hRel.hMidEq ⟨0, by unfold StkResIdx.pathLen; omega⟩
    have hReg := hRel.hRegEq ⟨1, by unfold StkResIdx.pathLen; omega⟩
    exact (congrArg (fun z => z.1.isLeft) hReg).trans (hGood.2 (hMid.symm.trans hPl))

lemma StkResTargetRel.not_retired {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) {k : ℕ}
    {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hNR : ¬ stkResRetired r_ref k st) :
    ¬ stkResRetired r_tgt k st := fun hR => by
  apply hNR
  rcases hR with hRoot | ⟨i, hiOp, hBad⟩
  · left; rwa [← hRel.hRootEq]
  · right
    let i' : Fin (2 * r_ref.pathLen + 1) := ⟨i.1, by have := hRel.hLenLe; unfold StkResIdx.pathLen at *; omega⟩
    refine ⟨i', ?_, ?_⟩
    · simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
        Finset.mem_filter, Finset.mem_univ, true_and] at hiOp ⊢
      exact ⟨(hRel.embed_isPlaced i).symm.trans hiOp.1, hiOp.2⟩
    · have he : r_tgt.template.region i = r_ref.template.region i' := hRel.hRegEq i
      rw [he] at hBad
      exact hBad

lemma StkResTargetRel.placed_mem_ref {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) {i : Fin (2 * r_tgt.pathLen + 1)}
    (hi : i ∈ r_tgt.template.nonRootPlacedSlots) :
    (⟨i.1, by have := hRel.hLenLe; unfold StkResIdx.pathLen at *; omega⟩ : Fin (2 * r_ref.pathLen + 1)) ∈
      r_ref.template.nonRootPlacedSlots := by
  simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
    Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨(hRel.embed_isPlaced i).symm.trans hi.1, hi.2⟩

lemma StkResTargetRel.open_mem_ref {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) {i : Fin (2 * r_tgt.pathLen + 1)}
    (hi : i ∈ r_tgt.template.nonRootOpenSlots) :
    (⟨i.1, by have := hRel.hLenLe; unfold StkResIdx.pathLen at *; omega⟩ : Fin (2 * r_ref.pathLen + 1)) ∈
      r_ref.template.nonRootOpenSlots := by
  simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
    Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨(hRel.embed_isPlaced i).symm.trans hi.1, hi.2⟩

lemma StkResTargetRel.k0_le {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) :
    stkResK0 r_tgt ≤ stkResK0 r_ref := by
  unfold stkResK0
  refine Finset.sup_le fun i hi => ?_
  rw [hRel.hRegEq i]
  exact Finset.le_sup (f := fun i' => paperRefinedCellEntryTick n certScheduleBaseActual.R0
    (band3RegionResCell (r_ref.template.region i'))) (hRel.placed_mem_ref hi)

lemma StkResTargetRel.invProd {n M_dir m_micro D₀ : ℕ}
    {r_ref r_tgt : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk}
    (hRel : StkResTargetRel r_ref r_tgt) {k : ℕ} {B_inv : ℝ}
    (hInvRef :
      let p := certScheduleBaseActual
      let S1 := r_ref.template.nonRootOpenSlots.sigma fun i =>
        Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_ref.template.sig i d = true
      (∀ i ∈ r_ref.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r_ref.template.region i))) ∧
      (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r_ref.template.region e.1)) e.2) ∧
      (∀ (P_sub : Finset (Fin (2 * r_ref.pathLen + 1)))
         (S1_sub : Finset (Σ _ : Fin (2 * r_ref.pathLen + 1), PaperBand1DirIdx p.R0)),
        P_sub ⊆ r_ref.template.nonRootPlacedSlots → S1_sub ⊆ S1 →
        (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r_ref.template.region i))) *
        (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r_ref.template.region e.1)) e.2) ≤ B_inv)) :
    let p := certScheduleBaseActual
    let S1 := r_tgt.template.nonRootOpenSlots.sigma fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_tgt.template.sig i d = true
    (∀ i ∈ r_tgt.template.nonRootPlacedSlots, 0 < concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) ∧
    (∀ e ∈ S1, 0 < concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) ∧
    (∀ (P_sub : Finset (Fin (2 * r_tgt.pathLen + 1)))
       (S1_sub : Finset (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0)),
      P_sub ⊆ r_tgt.template.nonRootPlacedSlots → S1_sub ⊆ S1 →
      (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) *
      (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) ≤ B_inv) := by
  intro p S1
  let emb : Fin (2 * r_tgt.pathLen + 1) → Fin (2 * r_ref.pathLen + 1) :=
    fun i => ⟨i.1, by have := hRel.hLenLe; unfold StkResIdx.pathLen at *; omega⟩
  have hEmbInj : Function.Injective emb := fun a b h =>
    Fin.ext (show (emb a).val = (emb b).val from congrArg Fin.val h)
  let embS : (Σ _ : Fin (2 * r_tgt.pathLen + 1), PaperBand1DirIdx p.R0) →
      (Σ _ : Fin (2 * r_ref.pathLen + 1), PaperBand1DirIdx p.R0) := fun e => ⟨emb e.1, e.2⟩
  have hEmbSInj : Function.Injective embS := fun a b h => by
    cases a; cases b; dsimp [embS] at h; have h1 : _ := congrArg Sigma.fst h
    have h2 : _ := hEmbInj h1; subst h2; cases h; rfl
  refine ⟨fun i hi => by rw [hRel.hRegEq i]; exact hInvRef.1 (emb i) (hRel.placed_mem_ref hi),
    fun e he => by
      rcases Finset.mem_sigma.mp he with ⟨h1, h2⟩
      rw [hRel.hRegEq e.1]
      exact hInvRef.2.1 (embS e) (Finset.mem_sigma.mpr ⟨hRel.open_mem_ref h1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hRel.hSigEq e.1]; exact (Finset.mem_filter.mp h2).2⟩⟩),
    fun P_sub S1_sub hPSub hS1Sub => ?_⟩
  have hPImg : P_sub.image emb ⊆ r_ref.template.nonRootPlacedSlots := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hRel.placed_mem_ref (hPSub hi)
  have hSImg : S1_sub.image embS ⊆ r_ref.template.nonRootOpenSlots.sigma (fun i =>
      Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => r_ref.template.sig i d = true) := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    rcases Finset.mem_sigma.mp (hS1Sub he) with ⟨h1, h2⟩
    exact Finset.mem_sigma.mpr ⟨hRel.open_mem_ref h1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hRel.hSigEq e.1]; exact (Finset.mem_filter.mp h2).2⟩⟩
  have hP : (∏ i ∈ P_sub, 1 / concreteRhoCell n k (band3RegionResCell (r_tgt.template.region i))) =
      ∏ i ∈ P_sub.image emb, 1 / concreteRhoCell n k (band3RegionResCell (r_ref.template.region i)) := by
    rw [Finset.prod_image (fun a _ b _ h => hEmbInj h)]
    exact Finset.prod_congr rfl fun i _ => by rw [hRel.hRegEq i]
  have hS : (∏ e ∈ S1_sub, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r_tgt.template.region e.1)) e.2) =
      ∏ e ∈ S1_sub.image embS, 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (r_ref.template.region e.1)) e.2 := by
    rw [Finset.prod_image (fun a _ b _ h => hEmbSInj h)]
    exact Finset.prod_congr rfl fun e _ => by dsimp [embS]; rw [hRel.hRegEq e.1]
  rw [hP, hS]
  exact hInvRef.2.2 _ _ hPImg hSImg

/-- **POST-ACTIVATION `I_stk` STOPPING RULE (`ruleStkResPostActual`)**:
    Fires at tick `k ≤ N` iff some `IsGoodStkIdx r` with live placed slots and sign `sgn ∈ {true, false}`
    has `stkResKAct q r < k` and `0 ≤ stkResPostZProc q r sgn k pref`. -/
noncomputable def ruleStkResPostActual {n : ℕ} (hn : 0 < n) (M_dir RB2 m_micro D₀ : ℕ)
    (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ))) :=
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  fun k pref =>
    ∃ r : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk,
      ∃ sgn : Bool,
        IsGoodStkIdx r ∧
        (∀ i ∈ r.template.nonRootPlacedSlots,
          paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))) ∧
        stkResKAct (N := N) q r < k.1 ∧
        0 ≤ stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn k pref

/-- Lift vanishing of the raw count and deterministic reference at one placed
slot to vanishing of the deviation, including its prefix-dependent center. -/
lemma stkResDev_vanish_of_placed {n M_dir RB2 m_micro D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    {i₀ : Fin (2 * r.pathLen + 1)} (hi0 : i₀ ∈ r.template.nonRootPlacedSlots)
    {k : ℕ} {st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hvanish : ∀ s : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk,
      ∀ i ∈ s.template.nonRootPlacedSlots, s.template.region i = r.template.region i₀ →
        stkResRawCount hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ certScheduleBaseActual.Mstk s st = 0 ∧
        stkResVRef hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk s k = 0) :
    stkResDev hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st = 0 := by
  have hPl : r.template.isPlaced i₀ = true := by
    simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    exact hi0.1
  obtain ⟨hRaw, hRef⟩ := hvanish r i₀ hi0 rfl
  unfold stkResDev
  rw [hRaw]
  suffices h : stkResTV hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k st = 0 by
    rw [h, sub_self]
  unfold stkResTV
  split_ifs with hLen
  swap
  · exact hRef
  -- Every placed slot is a midpoint. It belongs to the prefix or the last triple.
  obtain ⟨t, ht⟩ : ∃ t : Fin (r.len.1 + 1), i₀ = midSlot t := by
    have hOdd : i₀.1 % 2 = 1 := by
      by_contra h
      unfold Band3PathTemplateRes.isPlaced at hPl
      rw [dif_neg h] at hPl
      contradiction
    have hLt : i₀.1 < 2 * (r.len.1 + 1) + 1 := i₀.2
    refine ⟨⟨i₀.1 / 2, by omega⟩, Fin.ext ?_⟩
    change i₀.1 = 2 * (i₀.1 / 2) + 1
    omega
  rw [ht, Band3PathTemplateRes.isPlaced_midSlot] at hPl
  rw [ht] at hvanish
  by_cases h : t.1 < r.len.1
  · let pre := stkResPrefix r hLen
    let tp : Fin (pre.len.1 + 1) := ⟨t.1, by dsimp only [pre, stkResPrefix]; omega⟩
    have hPre : midSlot tp ∈ pre.template.nonRootPlacedSlots := by
      simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Band3PathTemplateRes.isPlaced_midSlot]
      exact ⟨hPl, Nat.succ_ne_zero _⟩
    have hz := (hvanish pre (midSlot tp) hPre rfl).1
    rw [stkResRawCount_eq_card_validSet, Nat.cast_eq_zero, Finset.card_eq_zero] at hz
    dsimp only [pre] at hz
    rw [hz, Finset.sum_empty]
  · have htLast : t = Fin.last r.len.1 := Fin.ext (by rw [Fin.val_last]; omega)
    rw [htLast] at hvanish hPl
    refine Finset.sum_eq_zero fun f _ => ?_
    let tail := stkResTail1 r hLen (f (Fin.last (2 * ((stkResPrefix r hLen).len.1 + 1))))
    have hTail : midSlot (0 : Fin 1) ∈ tail.template.nonRootPlacedSlots := by
      simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
        Finset.mem_filter, Finset.mem_univ, true_and, Band3PathTemplateRes.isPlaced_midSlot]
      exact ⟨hPl, Nat.succ_ne_zero _⟩
    exact (hvanish tail (midSlot (0 : Fin 1)) hTail rfl).2

/-- Exact vanishing of `stkResDev r k (ω k)` whenever ANY placed slot of `r` is non-live, on ANY
    positive-probability trajectory `ω` (with ZERO extra hypotheses)! -/
lemma stkResDev_eq_zero_of_nonlive_placed {n M_dir RB2 m_micro D₀ : ℕ}
    (hn : 0 < n) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    {i₀ : Fin (2 * r.pathLen + 1)} (hi0 : i₀ ∈ r.template.nonRootPlacedSlots)
    (hNotLive : ¬ paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i₀)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) :
    stkResDev hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k.1 (ω k) = 0 := by
  apply stkResDev_vanish_of_placed hn hm r hi0
  intro s i hi he
  exact stkRes_eq_zero_of_nonlive_placed hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk
    s i hi (by rw [he]; exact hNotLive) ω hProb k

set_option maxHeartbeats 900000 in
/-- Exact extraction of post-activation `|stkResDev| ≤ stkResBarrierExact` from `¬ ruleStkResPostActual`
    on any positive-probability trajectory `ω`! -/
lemma stkResPost_barrier_of_not_post {n M_dir RB2 m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hm : 0 < m_micro) (q : certScheduleBaseActual.DEMParams)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hGood : IsGoodStkIdx r)
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1))
    (hkActLt : stkResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < k.1)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) →
      FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotRet : ¬ stkResRetired r k.1 (ω k))
    (hNotPost : ¬ ruleStkResPostActual (by omega : 0 < n) M_dir RB2 m_micro D₀ hm q k (pathPrefix ω k)) :
    let hn : 0 < n := by omega
    |stkResDev hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k.1 (ω k)| ≤
      stkResBarrierExact q hn M_dir RB2 hm D₀ certScheduleBaseActual.Mstk r k.1 := by
  intro hn
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  have hBNN : 0 ≤ stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r k.1 := by
    unfold stkResBarrierExact stkResWCrit stkResPostGVVScaleExact stkResVScaleExact stkResVScaleFull stkBeta0Prod stkResFV
    have hVS0 := (stkResVScale_pos hn3 M_dir RB2 hm D₀ p.Mstk r k.1).le
    have hCV0 := (stkCV_pos q (by omega : 2 ≤ n) r.pathLen).le
    have hEC0 := (egloEClock_pos p n k.1).le
    have hB0 : ∀ c d, 0 ≤ band1Beta0Step M_dir n k.1 c d := fun _ _ => (Real.exp_pos _).le
    have hB1 : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n k.1 c d := fun _ _ => concreteBeta1Cell_nonneg M_dir n k.1 _ _
    have hVSEx0 : 0 ≤ (stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k.1 *
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k.1 (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n k.1 (band3RegionResCell (r.template.region i)) d)) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false),
          band1Beta0Step M_dir n k.1 d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hVS0 (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg _ _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB1 _ _))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB0 _ _)
    have hW0 : 0 ≤ stkCV q n r.pathLen * egloEClock p n k.1 * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) *
        Real.exp (conK2Post q * ((k.1 : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.nonRootPlacedSlots, localAmp (conK1Post q) (Real.log (n : ℝ))
          (concreteRhoCell n k.1 (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n k.1 (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n k.1 (band3RegionResCell (r.template.region i)) d) *
          (concreteBeta1Cell M_dir n k.1 (band3RegionResCell (r.template.region i)) d + 1)) *
        stkResVScale hn M_dir RB2 hm D₀ p.Mstk r k.1 *
        (∏ i ∈ r.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = false),
          band1Beta0Step M_dir n k.1 d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCV0 hEC0)
        (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (concreteRhoCell_nonneg _ _) zero_le_one)))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (hB1 _ _) zero_le_one))) hVS0)
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hB0 _ _)
    exact add_nonneg (mul_nonneg (mul_nonneg hCV0 hEC0) hVSEx0) (mul_nonneg (by norm_num) (mul_nonneg conBeta0Inv_pos.le hW0))
  by_cases hPlLive : ∀ i ∈ r.template.nonRootPlacedSlots,
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i))
  · have hAllNotRet : ∀ m : Fin (k.1 + 1), ¬ stkResRetired r m.1 (pathPrefix ω k m) := fun m hRetM => by
      apply hNotRet
      rcases hRetM with hRoot | ⟨i, hiOp, hBad⟩
      · left
        have hLe : (⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt_succ k.2))⟩ : Fin (N + 1)) ≤ k :=
          Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ m.2)
        exact fullThreeBandKernel_placed_mono_fin_of_prob_pos
          (concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1) ω hProb hLe hRoot
      · right; rcases hBad with hNL | hLt
        · exact ⟨i, hiOp, Or.inl hNL⟩
        · exact ⟨i, hiOp, Or.inr (lt_of_lt_of_le hLt (Nat.le_of_lt_succ m.2))⟩
    have hPerSgn : ∀ sgn : Bool,
        (if sgn then stkResDev hn M_dir RB2 hm D₀ p.Mstk r k.1 (ω k)
         else -stkResDev hn M_dir RB2 hm D₀ p.Mstk r k.1 (ω k)) ≤
        stkResBarrierExact q hn M_dir RB2 hm D₀ p.Mstk r k.1 := fun sgn => by
      have hZEq := (stkResPostZProc_identities q hn M_dir RB2 hm D₀ p.Mstk r sgn).2.1
        k (pathPrefix ω k) hkActLt.le hAllNotRet
      have hZLt : stkResPostZProc q hn M_dir RB2 hm D₀ p.Mstk r sgn k (pathPrefix ω k) < 0 :=
        not_le.mp fun hGe => hNotPost ⟨r, sgn, hGood, hPlLive, hkActLt, hGe⟩
      rw [hZEq] at hZLt
      have hLast : pathPrefix ω k (Fin.last k.1) = ω k := by unfold pathPrefix; congr 1
      rw [hLast] at hZLt; unfold stkResPostRawG at hZLt
      exact (sub_neg.mp hZLt).le
    have hT := hPerSgn true; have hF := hPerSgn false
    simp only [↓reduceIte, Bool.false_eq_true] at hT hF
    exact abs_le.mpr ⟨neg_le.mp hF, hT⟩
  · push Not at hPlLive
    rcases hPlLive with ⟨i₀, hi0, hNL⟩
    rw [stkResDev_eq_zero_of_nonlive_placed hn hm r hi0 hNL ω hProb k, abs_zero]
    exact hBNN

end NoThreeInLine.Closure
