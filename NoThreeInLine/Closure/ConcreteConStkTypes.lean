import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkEnsembleInst
import NoThreeInLine.Closure.ConcreteGloRSTailSetup

/-!
# Residue-Refined Concrete `E_con`, `E_con^+`, and `E_stk` Ensembles & Depth-1 Bijections (`ConcreteConStkTypes`)

Extends `ConcreteConEnsembleInst` and `ConcreteStkEnsembleInst` cleanly to include optional
`(ℤ / D₀ ℤ)²` residue restrictions (`Band3RegionRes`) so that ALL SIX depth-1 count families of
`ConcreteGloRSTailSetup.EgloRSDepth1StkBound` (`hStk3`, `hStk2`, `hStk2Res`, `hStkS3`, `hStkS2`,
`hStkS2Res`) are literal depth-1 members of `StkResIdx` — with **ZERO `sorry`, ZERO `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`**!

Exports:
1. `Band3RegionRes R0 M_dir m_micro D₀` (`Band3Region × Option (Fin D₀ × Fin D₀)`), `band3RegionResPts`,
   and `Band3PathTemplateRes`;
2. Residue-refined 3-tier boundary ensemble `ConResIdx` (`EconResIdx`, `EconPlusResIdx`),
   exact retirement-zero property `conResRawCount_eq_zero_of_bdyLine_closed`, and microscopic bridge
   `isBand3StateValidRes_iff_microscopic`;
3. Residue-refined rooted stacking ensemble `StkResIdx`, microscopic bridge
   `isStkStateValidRes_iff_microscopic`, and **BOTH** exact depth-1 bijections:
   - `stkResRawCount_depth1Open_eq_band3CollinearPairs` (open-open: `hStk3`, `hStk2`, `hStk2Res`),
   - `stkResRawCount_depth1Placed_eq_band3CollinearPairs` (placed-open: `hStkS3`, `hStkS2`, `hStkS2Res`);
4. Per-cell entry tick `paperRefinedCellEntryTick` (`unifiedStepCellDensity = 0` for `k ≤ entryTick`),
   exact static-geometry reference counts `conResVRef`/`stkResVRef`, amplifiers `conResGV`/`stkResGV`,
   `conResDeltaV`/`stkResDeltaV`, and activation ticks `conResK0`/`conResKAct`, `stkResK0`/`stkResKAct`.
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Residue-Refined Band-3 Regions & Path Templates -/

/-- A concrete Band-3 region (`Band3Region`) optionally restricted to a `(ℤ / D₀ ℤ)²` residue class.
    Automatically `Fintype`! -/
abbrev Band3RegionRes (R0 M_dir m_micro D₀ : ℕ) :=
  Band3Region R0 M_dir m_micro × Option (Fin D₀ × Fin D₀)

/-- Parent refined macro cell of a `Band3RegionRes`. -/
def band3RegionResCell {R0 M_dir m_micro D₀ : ℕ} (reg : Band3RegionRes R0 M_dir m_micro D₀) :
    PaperRefinedCell R0 :=
  band3RegionCell reg.1

/-- Lattice points belonging to a `Band3RegionRes`. -/
noncomputable def band3RegionResPts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) :
    Band3RegionRes R0 M_dir m_micro D₀ → Finset (Fin n × Fin n)
  | (reg, none) => band3RegionPts hn R0 M_dir hm reg
  | (reg, some r) => residueSubFinset D₀ (band3RegionPts hn R0 M_dir hm reg) r

lemma band3RegionResPts_subset_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) (reg : Band3RegionRes R0 M_dir m_micro D₀) :
    band3RegionResPts hn R0 M_dir hm D₀ reg ⊆ paperRefinedCellPts hn R0 M_dir (band3RegionResCell reg) := by
  rcases reg with ⟨r0, opt⟩
  cases opt with
  | none => exact band3RegionPts_subset_cell hn R0 M_dir hm r0
  | some r =>
    exact Finset.Subset.trans (Finset.filter_subset _ _) (band3RegionPts_subset_cell hn R0 M_dir hm r0)

lemma stateLabeledOpenSet_residueSubFinset_eq {n R0 : ℕ} (D₀ : ℕ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) (r : Fin D₀ × Fin D₀) :
    stateLabeledOpenSet st (residueSubFinset D₀ A r) σ =
      residueSubFinset D₀ (stateLabeledOpenSet st A σ) r := by
  ext z
  simp only [stateLabeledOpenSet, residueSubFinset, Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Concrete `m`-triple Band-3 simple-path template with optional `(ℤ / D₀ ℤ)²` residue labels.
    Matching Section 5.1 verbatim: all spine vertices `2*j` are open (`isPlaced = false`), while each
    midpoint vertex `2*j + 1` (`j < m`) is independently marked placed (`true`) or open (`false`). -/
structure Band3PathTemplateRes (R0 M_dir m_micro D₀ m : ℕ) where
  midPlaced : Fin m → Bool
  region : Fin (2 * m + 1) → Band3RegionRes R0 M_dir m_micro D₀
  sig : Fin (2 * m + 1) → Band1StateSig R0

/-- Slot placement indicator: `true` iff `i = 2*j + 1` (`j < m`) and `midPlaced j = true`. -/
def Band3PathTemplateRes.isPlaced {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) (i : Fin (2 * m + 1)) : Bool :=
  if h : i.1 % 2 = 1 then T.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ else false

lemma Band3PathTemplateRes.isPlaced_spineSlot {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) (j : Fin (m + 1)) :
    T.isPlaced (spineSlot j) = false := by
  unfold Band3PathTemplateRes.isPlaced spineSlot
  have hMod : (2 * j.1) % 2 = 0 := by omega
  simp [hMod]

lemma Band3PathTemplateRes.isPlaced_midSlot {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) (j : Fin m) :
    T.isPlaced (midSlot j) = T.midPlaced j := by
  unfold Band3PathTemplateRes.isPlaced midSlot
  have hMod : (2 * j.1 + 1) % 2 = 1 := by omega
  have hDiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp only [hMod, ↓reduceDIte]
  congr 1; exact Fin.ext hDiv

noncomputable instance instFintypeBand3PathTemplateRes (R0 M_dir m_micro D₀ m : ℕ) :
    Fintype (Band3PathTemplateRes R0 M_dir m_micro D₀ m) :=
  Fintype.ofEquiv
    ((Fin m → Bool) × (Fin (2 * m + 1) → Band3RegionRes R0 M_dir m_micro D₀) ×
      (Fin (2 * m + 1) → Band1StateSig R0))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun T => (T.midPlaced, T.region, T.sig)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def Band3PathTemplateRes.placedSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun i => T.isPlaced i = true

def Band3PathTemplateRes.openSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun i => T.isPlaced i = false

lemma Band3PathTemplateRes.placedSlots_card_le {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) :
    T.placedSlots.card ≤ m := by
  have hSub : T.placedSlots ⊆ Finset.univ.image (midSlot (m := m)) := by
    intro i hi
    have hT : T.isPlaced i = true := (Finset.mem_filter.mp hi).2
    have hOdd : i.1 % 2 = 1 := by
      by_contra h
      unfold Band3PathTemplateRes.isPlaced at hT
      simp [h] at hT
    refine Finset.mem_image.mpr ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp [midSlot]; omega)
  exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by simp))

lemma Band3PathTemplateRes.placedSlots_val_ne_zero {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) {i : Fin (2 * m + 1)}
    (hi : i ∈ T.placedSlots) : i.1 ≠ 0 := by
  have hT : T.isPlaced i = true := (Finset.mem_filter.mp hi).2
  intro h0
  have hSp : i = spineSlot (0 : Fin (m + 1)) := Fin.ext (by simpa [spineSlot] using h0)
  rw [hSp, T.isPlaced_spineSlot] at hT; cases hT

lemma Band3PathTemplateRes.placedSlots_val_ne_last {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) {i : Fin (2 * m + 1)}
    (hi : i ∈ T.placedSlots) : i.1 ≠ 2 * m := by
  have hT : T.isPlaced i = true := (Finset.mem_filter.mp hi).2
  intro hL
  have hSp : i = spineSlot (Fin.last m) := Fin.ext (by simpa [spineSlot] using hL)
  rw [hSp, T.isPlaced_spineSlot] at hT; cases hT

noncomputable def Band3PathTemplateRes.state1Count {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : ℕ :=
  ∑ i ∈ T.openSlots, (Finset.univ.filter fun d : PaperBand1DirIdx R0 => T.sig i d = true).card

def Band3PathTemplateRes.nonRootPlacedSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : Finset (Fin (2 * m + 1)) :=
  T.placedSlots.filter fun i => i.1 ≠ 0

lemma Band3PathTemplateRes.nonRootPlacedSlots_eq_placedSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) :
    T.nonRootPlacedSlots = T.placedSlots := by
  ext i; simp only [nonRootPlacedSlots, Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hi => T.placedSlots_val_ne_zero hi

def Band3PathTemplateRes.nonRootOpenSlots {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : Finset (Fin (2 * m + 1)) :=
  T.openSlots.filter fun i => i.1 ≠ 0

lemma Band3PathTemplateRes.nonRootOpenSlots_card_ge {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) :
    m ≤ T.nonRootOpenSlots.card := by
  have hSub : (Finset.univ : Finset (Fin m)).image (fun j : Fin m => spineSlot j.succ) ⊆ T.nonRootOpenSlots := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.isPlaced_spineSlot j.succ⟩,
      by dsimp [spineSlot]; omega⟩
  have hInj : Function.Injective (fun j : Fin m => spineSlot j.succ) := fun j₁ j₂ h => by
    have := congrArg Fin.val h; dsimp [spineSlot] at this; exact Fin.ext (by omega)
  have hCard : ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => spineSlot j.succ)).card = m := by
    rw [Finset.card_image_of_injective _ hInj]; simp
  exact le_trans (le_of_eq hCard.symm) (Finset.card_le_card hSub)

noncomputable def Band3PathTemplateRes.nonRootState1Count {R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m) : ℕ :=
  ∑ i ∈ T.nonRootOpenSlots, (Finset.univ.filter fun d : PaperBand1DirIdx R0 => T.sig i d = true).card

/-- Static geometric predicate for an `m`-triple Band-3 simple-path realization with residue regions
    and Section 5.1 Band-1 pair exclusion on all pairs not both pinned (`isPinned`). -/
def IsBand3GeoPathRes {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPinned : Fin (2 * m + 1) → Prop)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop)
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  Function.Injective f ∧
  bdyPred f ∧
  (∀ i : Fin (2 * m + 1), ¬ isPinned i → f i ∈ band3RegionResPts hn R0 M_dir hm D₀ (T.region i)) ∧
  (∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (isPinned i ∧ isPinned j) → R0 < bdyLineHeight (f i, f j)) ∧
  (∀ j : Fin m,
    Collinear (toZ (f (spineSlot j.castSucc))) (toZ (f (midSlot j))) (toZ (f (spineSlot j.succ))) ∧
    RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
  (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.castSucc))) ∨
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.succ))))

noncomputable def band3GeoRealizationsRes {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPinned : Fin (2 * m + 1) → Prop)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop) :
    Finset (Fin (2 * m + 1) → Fin n × Fin n) :=
  Finset.univ.filter (IsBand3GeoPathRes hn R0 M_dir RB2 hm D₀ T isPinned bdyPred)

def IsBand3StateValidRes {n R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPinned : Fin (2 * m + 1) → Prop)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  (∀ i : Fin (2 * m + 1), ¬ isPinned i → T.isPlaced i = true → f i ∈ st.placed) ∧
  (∀ i : Fin (2 * m + 1), ¬ isPinned i → T.isPlaced i = false →
    f i ∈ st.openSet ∧ siteStateSig st (f i) = T.sig i)

noncomputable def band3PathCountRes {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPinned : Fin (2 * m + 1) → Prop)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  ∑ f ∈ band3GeoRealizationsRes hn R0 M_dir RB2 hm D₀ T isPinned bdyPred,
    if IsBand3StateValidRes T isPinned st f then (1 : ℝ) else 0

theorem isBand3StateValidRes_iff_microscopic {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) {m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (isPinned : Fin (2 * m + 1) → Prop)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (f : Fin (2 * m + 1) → Fin n × Fin n) :
    let freeOp := T.openSlots.filter fun i => ¬ isPinned i
    let freePl := T.placedSlots.filter fun i => ¬ isPinned i
    IsBand3StateValidRes T isPinned st f ↔
      (∀ z ∈ freeOp.image f, z ∈ st.openSet) ∧
      (∀ u ∈ freePl.image f, u ∈ st.placed) ∧
      (∀ i ∈ freeOp, ∀ d : PaperBand1DirIdx R0, T.sig i d = true →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
      (∀ i ∈ freeOp, ∀ d : PaperBand1DirIdx R0, T.sig i d = false →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 0) := by
  intro freeOp freePl
  constructor
  · intro ⟨hPl, hOp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiO, hiNP⟩
      exact (hOp i hiNP (Finset.mem_filter.mp hiO).2).1
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiP, hiNP⟩
      exact hPl i hiNP (Finset.mem_filter.mp hiP).2
    · intro i hi d hd
      rcases Finset.mem_filter.mp hi with ⟨hiO, hiNP⟩
      have hSig := (hOp i hiNP (Finset.mem_filter.mp hiO).2).2
      have hd1 : siteStateSig st (f i) d = true := by rw [hSig]; exact hd
      unfold siteStateSig at hd1
      exact congrArg Fin.val (of_decide_eq_true hd1)
    · intro i hi d hd
      rcases Finset.mem_filter.mp hi with ⟨hiO, hiNP⟩
      have hMem := (hOp i hiNP (Finset.mem_filter.mp hiO).2).1
      have hSig := (hOp i hiNP (Finset.mem_filter.mp hiO).2).2
      have hd0 : siteStateSig st (f i) d = false := by rw [hSig]; exact hd
      unfold siteStateSig at hd0
      have hNe1 : (st.lineState (band1LineOfPtDir d (f i))).1 ≠ 1 := by
        intro hEq1
        exact of_decide_eq_false hd0 (Fin.ext hEq1)
      have hLt3 : (st.lineState (band1LineOfPtDir d (f i))).1 < 3 := (st.lineState _).2
      have hLe1 : (st.lineState (band1LineOfPtDir d (f i))).1 ≤ 1 := by
        by_contra hGt
        have hEq2 : st.lineState (band1LineOfPtDir d (f i)) = 2 := Fin.ext (by omega)
        have hDisj := hInv.1 (band1LineOfPtDir d (f i)) hEq2
        have hPtL : f i ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts (band1LineOfPtDir d (f i)) :=
          mem_latticeLinePts_band1LineOfPtDir d (f i)
        exact Finset.disjoint_left.mp hDisj hMem hPtL
      omega
  · intro ⟨hOp, hPl, hS1, hS0⟩
    refine ⟨fun i hiNP hP => hPl (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, hiNP⟩, rfl⟩), fun i hiNP hO => ?_⟩
    have hiF : i ∈ freeOp := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, hiNP⟩
    refine ⟨hOp (f i) (Finset.mem_image.mpr ⟨i, hiF, rfl⟩), ?_⟩
    funext d
    unfold siteStateSig
    cases hTd : T.sig i d
    · rw [decide_eq_false_iff_not]; intro h; have hV := congrArg Fin.val h; have := hS0 i hiF d hTd; omega
    · rw [decide_eq_true_eq]; exact Fin.ext (hS1 i hiF d hTd)

/-! ### 2. Residue-Refined `ConResIdx`, `EconResIdx`, `EconPlusResIdx` & Retirement -/

inductive ConResIdx (n R0 M_dir m_micro D₀ M : ℕ) : Type
  | tier0 (v z : Fin n × Fin n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ M)
  | tier1 (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1))
  | tier2 (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2))

noncomputable instance instFintypeConResIdx (n R0 M_dir m_micro D₀ M : ℕ) :
    Fintype (ConResIdx n R0 M_dir m_micro D₀ M) :=
  Fintype.ofEquiv
    (((Fin n × Fin n) × (Fin n × Fin n) × Band3PathTemplateRes R0 M_dir m_micro D₀ M) ⊕
     ((Band3BdyLineIdx n × (Fin n × Fin n) × Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1)) ⊕
      (Band3BdyLineIdx n × Band3BdyLineIdx n × Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2))))
    { toFun := fun x => match x with
        | Sum.inl (v, z, T) => ConResIdx.tier0 v z T
        | Sum.inr (Sum.inl (L₁, z, T)) => ConResIdx.tier1 L₁ z T
        | Sum.inr (Sum.inr (L₁, L₂, T)) => ConResIdx.tier2 L₁ L₂ T
      invFun := fun r => match r with
        | ConResIdx.tier0 v z T => Sum.inl (v, z, T)
        | ConResIdx.tier1 L₁ z T => Sum.inr (Sum.inl (L₁, z, T))
        | ConResIdx.tier2 L₁ L₂ T => Sum.inr (Sum.inr (L₁, L₂, T))
      left_inv := fun x => by rcases x with ⟨v, z, T⟩ | (⟨L₁, z, T⟩ | ⟨L₁, L₂, T⟩) <;> rfl
      right_inv := fun r => by cases r <;> rfl }

abbrev EconResIdx (n R0 M_dir m_micro D₀ M_stk : ℕ) := ConResIdx n R0 M_dir m_micro D₀ M_stk

abbrev EconPlusResIdx (n R0 M_dir m_micro D₀ M_aux M_stk : ℕ) :=
  (dM : Fin (M_stk - M_aux)) × ConResIdx n R0 M_dir m_micro D₀ (M_aux + dM.1)

def ConResIdx.pathLen {n R0 M_dir m_micro D₀ M : ℕ} : ConResIdx n R0 M_dir m_micro D₀ M → ℕ
  | .tier0 _ _ _ => M
  | .tier1 _ _ _ => M - 1
  | .tier2 _ _ _ => M - 2

def ConResIdx.template {n R0 M_dir m_micro D₀ M : ℕ} (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    Band3PathTemplateRes R0 M_dir m_micro D₀ r.pathLen :=
  match r with
  | .tier0 _ _ T => T
  | .tier1 _ _ T => T
  | .tier2 _ _ T => T

def conResBdyPred {n R0 M_dir m_micro D₀ M : ℕ} (RB2 R_bdy : ℕ) (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
  match r with
  | .tier0 v z _ => fun f =>
      v ≠ z ∧ f (spineSlot (0 : Fin (M + 1))) = v ∧ f (spineSlot (Fin.last M)) = z
  | .tier1 L₁ z _ => fun f =>
      IsValidBdyLine RB2 R_bdy L₁ ∧
      f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ bdyLinePts L₁ ∧
      f (spineSlot (Fin.last (M - 1))) = z ∧
      (∀ j : Fin (M - 1), ¬ (f (spineSlot j.castSucc) ∈ bdyLinePts L₁ ∧ f (spineSlot j.succ) ∈ bdyLinePts L₁))
  | .tier2 L₁ L₂ _ => fun f =>
      IsValidBdyLine RB2 R_bdy L₁ ∧ IsValidBdyLine RB2 R_bdy L₂ ∧
      f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ bdyLinePts L₁ ∧
      f (spineSlot (Fin.last (M - 2))) ∈ bdyLinePts L₂ ∧
      (∀ j : Fin (M - 2),
        ¬ (f (spineSlot j.castSucc) ∈ bdyLinePts L₁ ∧ f (spineSlot j.succ) ∈ bdyLinePts L₁) ∧
        ¬ (f (spineSlot j.castSucc) ∈ bdyLinePts L₂ ∧ f (spineSlot j.succ) ∈ bdyLinePts L₂))

def ConResIdx.isPinnedSlot {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : Fin (2 * r.pathLen + 1) → Prop :=
  match r with
  | .tier0 _ _ _ => fun i => i.1 = 0 ∨ i.1 = 2 * M
  | .tier1 _ _ _ => fun i => i.1 = 2 * (M - 1)
  | .tier2 _ _ _ => fun _ => False

noncomputable def ConResIdx.freeOpenSlots {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : Finset (Fin (2 * r.pathLen + 1)) :=
  r.template.openSlots.filter fun i => ¬ r.isPinnedSlot i

noncomputable def ConResIdx.freePlacedSlots {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : Finset (Fin (2 * r.pathLen + 1)) :=
  r.template.placedSlots.filter fun i => ¬ r.isPinnedSlot i

lemma ConResIdx.freePlacedSlots_eq_placedSlots {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    r.freePlacedSlots = r.template.placedSlots := by
  ext i
  simp only [freePlacedSlots, Finset.mem_filter, and_iff_left_iff_imp]
  intro hi
  cases r with
  | tier0 _ _ T =>
    rintro (h0 | hL)
    · exact T.placedSlots_val_ne_zero hi h0
    · exact T.placedSlots_val_ne_last hi hL
  | tier1 _ _ T =>
    intro hL; exact T.placedSlots_val_ne_last hi hL
  | tier2 _ _ _ => exact False.elim

lemma ConResIdx.freeOpenSlots_card_ge {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    M - 1 ≤ r.freeOpenSlots.card := by
  have hMem : ∀ {α : Type} (s : Finset α) (p : α → Prop) (inst : DecidablePred p) (a : α),
      a ∈ s → p a → a ∈ @Finset.filter α p inst s := fun s p inst a hs hp => by
    letI := inst; exact Finset.mem_filter.mpr ⟨hs, hp⟩
  cases r with
  | tier0 v z T =>
    by_cases hM : M = 0
    · subst hM; exact Nat.zero_le _
    · have hSub : (Finset.univ : Finset (Fin (M - 1))).image
          (fun j : Fin (M - 1) => spineSlot (⟨j.1 + 1, by omega⟩ : Fin (M + 1))) ⊆
          (ConResIdx.tier0 (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M)
            v z T).freeOpenSlots := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        unfold ConResIdx.freeOpenSlots
        apply hMem
        · dsimp only [ConResIdx.template]; unfold Band3PathTemplateRes.openSlots
          apply hMem
          · exact Finset.mem_univ _
          · exact T.isPlaced_spineSlot _
        · intro hP
          simp only [ConResIdx.isPinnedSlot, spineSlot] at hP
          have := j.2; omega
      have hInj : Function.Injective
          (fun j : Fin (M - 1) => spineSlot (⟨j.1 + 1, by omega⟩ : Fin (M + 1))) := fun j₁ j₂ h => by
        have := congrArg Fin.val h; dsimp [spineSlot] at this; exact Fin.ext (by omega)
      have hC : ((Finset.univ : Finset (Fin (M - 1))).image
          (fun j : Fin (M - 1) => spineSlot (⟨j.1 + 1, by omega⟩ : Fin (M + 1)))).card = M - 1 := by
        rw [Finset.card_image_of_injective _ hInj]; simp
      exact le_trans (le_of_eq hC.symm) (Finset.card_le_card hSub)
  | tier1 L₁ z T =>
    have hSub : (Finset.univ : Finset (Fin (M - 1))).image
        (fun j : Fin (M - 1) => spineSlot j.castSucc) ⊆
        (ConResIdx.tier1 (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M)
          L₁ z T).freeOpenSlots := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      unfold ConResIdx.freeOpenSlots
      apply hMem
      · dsimp only [ConResIdx.template]; unfold Band3PathTemplateRes.openSlots
        apply hMem
        · exact Finset.mem_univ _
        · exact T.isPlaced_spineSlot _
      · intro hP
        simp only [ConResIdx.isPinnedSlot, spineSlot, Fin.val_castSucc] at hP
        have := j.2; omega
    have hInj : Function.Injective (fun j : Fin (M - 1) => spineSlot j.castSucc) := fun j₁ j₂ h => by
      have := congrArg Fin.val h; dsimp [spineSlot] at this; exact Fin.ext (by omega)
    have hC : ((Finset.univ : Finset (Fin (M - 1))).image
        (fun j : Fin (M - 1) => spineSlot j.castSucc)).card = M - 1 := by
      rw [Finset.card_image_of_injective _ hInj]; simp
    exact le_trans (le_of_eq hC.symm) (Finset.card_le_card hSub)
  | tier2 L₁ L₂ T =>
    have hSub : (Finset.univ : Finset (Fin ((M - 2) + 1))).image (fun j => spineSlot j) ⊆
        (ConResIdx.tier2 (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) (M := M)
          L₁ L₂ T).freeOpenSlots := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      unfold ConResIdx.freeOpenSlots
      apply hMem
      · dsimp only [ConResIdx.template]; unfold Band3PathTemplateRes.openSlots
        apply hMem
        · exact Finset.mem_univ _
        · exact T.isPlaced_spineSlot _
      · intro hP; exact hP
    have hInj : Function.Injective (fun j : Fin ((M - 2) + 1) => spineSlot j) := fun j₁ j₂ h => by
      have := congrArg Fin.val h; dsimp [spineSlot] at this; exact Fin.ext (by omega)
    have hC : ((Finset.univ : Finset (Fin ((M - 2) + 1))).image (fun j => spineSlot j)).card = (M - 2) + 1 := by
      rw [Finset.card_image_of_injective _ hInj]; simp
    have hLe : M - 1 ≤ (M - 2) + 1 := by omega
    exact le_trans hLe (le_trans (le_of_eq hC.symm) (Finset.card_le_card hSub))

noncomputable def ConResIdx.freeState1Count {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : ℕ :=
  ∑ i ∈ r.freeOpenSlots, (Finset.univ.filter fun d : PaperBand1DirIdx R0 => r.template.sig i d = true).card

noncomputable def conResGeo {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n) :=
  band3GeoRealizationsRes hn R0 M_dir RB2 hm D₀ r.template r.isPinnedSlot (conResBdyPred RB2 R_bdy r)

noncomputable def conResRawCount {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  band3PathCountRes hn R0 M_dir RB2 hm D₀ r.template r.isPinnedSlot (conResBdyPred RB2 R_bdy r) st

/-- Prefix-adapted retirement rule `J_V` for `ConResIdx`: fires once any free open slot's macro cell
    passes its exit tick, any pinned root is placed, or a Tier-1/2 boundary line closes (`≥ 2` placed). -/
def conResRetireRule {n N R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    (∃ i ∈ r.freeOpenSlots,
      paperRefinedCellExitTick n R0 (band3RegionResCell (r.template.region i)) < k.1) ∨
    match r with
    | .tier0 v z _ => v ∈ st.placed ∨ z ∈ st.placed
    | .tier1 L₁ z _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ z ∈ st.placed
    | .tier2 L₁ L₂ _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ 2 ≤ (st.placed ∩ bdyLinePts L₂).card

theorem conResRawCount_eq_zero_of_bdyLine_closed {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ} (hM2 : 2 ≤ M)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (hInv : StateInvariant k st.toProcessState) :
    (∀ (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 1)),
      2 ≤ (st.placed ∩ bdyLinePts L₁).card →
      conResRawCount hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier1 L₁ z T) st = 0) ∧
    (∀ (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2)),
      2 ≤ (st.placed ∩ bdyLinePts L₁).card →
      conResRawCount hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T) st = 0) ∧
    (∀ (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplateRes R0 M_dir m_micro D₀ (M - 2)),
      2 ≤ (st.placed ∩ bdyLinePts L₂).card →
      conResRawCount hn R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier2 L₁ L₂ T) st = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ z T hClosed
    unfold conResRawCount band3PathCountRes
    refine Finset.sum_eq_zero fun f hf => ?_
    have hBdy := (Finset.mem_filter.mp hf).2.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hNP : ¬ (ConResIdx.tier1 L₁ z T).isPinnedSlot (spineSlot (0 : Fin ((M - 1) + 1))) := by
        simp only [ConResIdx.isPinnedSlot, spineSlot, Fin.val_zero]; omega
      have hMem : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
        Finset.mem_inter.mpr ⟨(hV.2 _ hNP (T.isPlaced_spineSlot _)).1, hBdy.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl
  · intro L₁ L₂ T hClosed
    unfold conResRawCount band3PathCountRes
    refine Finset.sum_eq_zero fun f hf => ?_
    have hBdy := (Finset.mem_filter.mp hf).2.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hMem : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
        Finset.mem_inter.mpr ⟨(hV.2 _ id (T.isPlaced_spineSlot _)).1, hBdy.2.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl
  · intro L₁ L₂ T hClosed
    unfold conResRawCount band3PathCountRes
    refine Finset.sum_eq_zero fun f hf => ?_
    have hBdy := (Finset.mem_filter.mp hf).2.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.2.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hMem : f (spineSlot (Fin.last (M - 2))) ∈ st.openSet ∩ bdyLinePts L₂ :=
        Finset.mem_inter.mpr ⟨(hV.2 _ id (T.isPlaced_spineSlot _)).1, hBdy.2.2.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl

/-! ### 3. Residue-Refined Rooted Stacking Ensemble `StkResIdx` & ALL 6 Depth-1 Bijections -/

structure StkResIdx (n R0 M_dir m_micro D₀ M_stk : ℕ) where
  root : Fin n × Fin n
  len : Fin M_stk
  template : Band3PathTemplateRes R0 M_dir m_micro D₀ (len.1 + 1)

noncomputable instance instFintypeStkResIdx (n R0 M_dir m_micro D₀ M_stk : ℕ) :
    Fintype (StkResIdx n R0 M_dir m_micro D₀ M_stk) :=
  Fintype.ofEquiv
    ((Fin n × Fin n) × (l : Fin M_stk) × Band3PathTemplateRes R0 M_dir m_micro D₀ (l.1 + 1))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun r => (r.root, ⟨r.len, r.template⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def StkResIdx.pathLen {n R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : ℕ :=
  r.len.1 + 1

def IsStkGeoPathRes {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) : Prop :=
  Function.Injective f ∧
  f (spineSlot (0 : Fin (r.len.1 + 2))) = r.root ∧
  (∀ i : Fin (2 * (r.len.1 + 1) + 1), i.1 ≠ 0 →
    f i ∈ band3RegionResPts hn R0 M_dir hm D₀ (r.template.region i)) ∧
  (∀ i j : Fin (2 * (r.len.1 + 1) + 1), i ≠ j → R0 < bdyLineHeight (f i, f j)) ∧
  (∀ j : Fin (r.len.1 + 1),
    Collinear (toZ (f (spineSlot j.castSucc))) (toZ (f (midSlot j))) (toZ (f (spineSlot j.succ))) ∧
    RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
  (∀ j₁ j₂ : Fin (r.len.1 + 1), j₁ ≠ j₂ →
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.castSucc))) ∨
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.succ))))

noncomputable def stkGeoRealizationsRes {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    Finset (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) :=
  Finset.univ.filter (IsStkGeoPathRes hn R0 M_dir RB2 hm D₀ M_stk r)

def IsStkStateValidRes {n R0 M_dir m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  (∀ i : Fin (2 * m + 1), i.1 ≠ 0 → T.isPlaced i = true → f i ∈ st.placed) ∧
  (∀ i : Fin (2 * m + 1), i.1 ≠ 0 → T.isPlaced i = false →
    f i ∈ st.openSet ∧ siteStateSig st (f i) = T.sig i)

noncomputable def stkResRawCount {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  ∑ f ∈ stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r,
    if IsStkStateValidRes r.template st f then (1 : ℝ) else 0

def stkResRetireRule {n N R0 M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref =>
    r.root ∈ (pref (Fin.last k.1)).placed ∨
    ∃ i ∈ r.template.nonRootOpenSlots,
      paperRefinedCellExitTick n R0 (band3RegionResCell (r.template.region i)) < k.1

theorem isStkStateValidRes_iff_microscopic {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) {m_micro D₀ m : ℕ}
    (T : Band3PathTemplateRes R0 M_dir m_micro D₀ m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (f : Fin (2 * m + 1) → Fin n × Fin n) :
    IsStkStateValidRes T st f ↔
      (∀ z ∈ T.nonRootOpenSlots.image f, z ∈ st.openSet) ∧
      (∀ u ∈ T.nonRootPlacedSlots.image f, u ∈ st.placed) ∧
      (∀ i ∈ T.nonRootOpenSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = true →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
      (∀ i ∈ T.nonRootOpenSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = false →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 0) := by
  let T0 : Band3PathTemplate R0 M_dir m_micro m :=
    { isPlaced := T.isPlaced, region := fun i => (T.region i).1, sig := T.sig }
  exact isStkStateValid_iff_microscopic hn R0 M_dir RB2 C0 uMax eta1 T0 st hInv f

/-- Depth-1 open-open `StkResIdx`: covers `hStk3`, `hStk2`, `hStk2Res` of `EgloRSDepth1StkBound`! -/
def stkResDepth1OpenIdx {n R0 M_dir m_micro D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (reg₁ reg₂ : Band3RegionRes R0 M_dir m_micro D₀)
    (σ₁ σ₂ : Band1StateSig R0) : StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := v
  len := ⟨0, hM⟩
  template :=
    { midPlaced := fun _ => false
      region := fun i => if i.1 = 2 then reg₂ else reg₁
      sig := fun i => if i.1 = 2 then σ₂ else σ₁ }

/-- Depth-1 placed-open `StkResIdx`: covers `hStkS3`, `hStkS2`, `hStkS2Res` of `EgloRSDepth1StkBound`! -/
def stkResDepth1PlacedIdx {n R0 M_dir m_micro D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (c₁ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (reg₂ : Band3RegionRes R0 M_dir m_micro D₀)
    (σ₂ : Band1StateSig R0) : StkResIdx n R0 M_dir m_micro D₀ M_stk where
  root := v
  len := ⟨0, hM⟩
  template :=
    { midPlaced := fun _ => true
      region := fun i => if i.1 = 2 then reg₂ else (Sum.inl c₁, none)
      sig := fun _ => σ₂ }

/-- Exact depth-1 static geometric bijection: `|(stkGeoRealizationsRes r)| = band3CollinearPairs RB2 v A₁ A₂`! -/
private theorem stkGeoRealizationsRes_depth1_card_eq_band3CollinearPairs
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : R0 ≤ RB2) {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLen0 : r.len.1 = 0)
    (P₁ P₂ : Fin n × Fin n → Prop) :
    ((stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        P₁ (f ⟨1, by omega⟩) ∧ P₂ (f ⟨2, by omega⟩)).card =
      band3CollinearPairs RB2 r.root
        ((band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩)).filter P₁)
        ((band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)).filter P₂) := by
  unfold band3CollinearPairs
  refine Finset.card_bij (fun f _ => (f ⟨1, by omega⟩, f ⟨2, by omega⟩)) ?_ ?_ ?_
  · intro f hf
    have hMem := Finset.mem_filter.mp hf
    have hGeo := (Finset.mem_filter.mp hMem.1).2
    rcases hGeo with ⟨hInj, hRoot, hReg, _, hTrip, _⟩
    have hf0 : f ⟨0, by omega⟩ = r.root := hRoot
    have hvw : r.root ≠ f ⟨1, by omega⟩ := fun h => by
      have := Fin.mk.inj (hInj (hf0.trans h)); omega
    have hvz : r.root ≠ f ⟨2, by omega⟩ := fun h => by
      have := Fin.mk.inj (hInj (hf0.trans h)); omega
    have hwz : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
      have := Fin.mk.inj (hInj h); omega
    have hT0 := hTrip ⟨0, by omega⟩
    have hCol : Collinear (toZ r.root) (toZ (f ⟨1, by omega⟩)) (toZ (f ⟨2, by omega⟩)) := by
      have hC := hT0.1
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      have h1 : midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, h1, h2, hf0] at hC; exact hC
    have hBdyH : RB2 < rInfVec (primVec (((f ⟨2, by omega⟩).1 : ℤ) - (r.root.1 : ℤ),
        ((f ⟨2, by omega⟩).2 : ℤ) - (r.root.2 : ℤ))) := by
      have hH := hT0.2
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, h2, hf0] at hH; exact hH
    have hu1 : (((f ⟨2, by omega⟩).1 : ℤ) - (r.root.1 : ℤ), ((f ⟨2, by omega⟩).2 : ℤ) - (r.root.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvz
      have h1 : ((f ⟨2, by omega⟩).1 : ℤ) = (r.root.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : ((f ⟨2, by omega⟩).2 : ℤ) = (r.root.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : (((f ⟨1, by omega⟩).1 : ℤ) - (r.root.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (r.root.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvw
      have h1 : ((f ⟨1, by omega⟩).1 : ℤ) = (r.root.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : ((f ⟨1, by omega⟩).2 : ℤ) = (r.root.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 (((f ⟨2, by omega⟩).1 : ℤ) - (r.root.1 : ℤ), ((f ⟨2, by omega⟩).2 : ℤ) - (r.root.2 : ℤ))
        (((f ⟨1, by omega⟩).1 : ℤ) - (r.root.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (r.root.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hH1 := (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hBdyH
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hReg ⟨1, by omega⟩ Nat.one_ne_zero, hMem.2.1⟩,
       Finset.mem_filter.mpr ⟨hReg ⟨2, by omega⟩ (Nat.succ_ne_zero 1), hMem.2.2⟩⟩,
      hvw, hvz, hwz, hCol, hH1⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hRoot1 : f₁ ⟨0, by omega⟩ = r.root := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1
    have hRoot2 : f₂ ⟨0, by omega⟩ = r.root := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1
    have hEq1 : f₁ ⟨1, by omega⟩ = f₂ ⟨1, by omega⟩ := (Prod.mk.inj hEq).1
    have hEq2 : f₁ ⟨2, by omega⟩ = f₂ ⟨2, by omega⟩ := (Prod.mk.inj hEq).2
    funext i
    have hiLt : i.1 < 3 := by have := i.2; omega
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; exact hRoot1.trans hRoot2.symm
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; exact hEq1
    · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]; exact hEq2
  · intro wz hwz
    have hM := Finset.mem_filter.mp hwz
    rcases Finset.mem_product.mp hM.1 with ⟨h1M, h2M⟩
    rcases Finset.mem_filter.mp h1M with ⟨h1Reg, h1P⟩
    rcases Finset.mem_filter.mp h2M with ⟨h2Reg, h2P⟩
    rcases hM.2 with ⟨hvw, hvz, hne, hCol, hH1⟩
    let f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n := fun i =>
      if i.1 = 0 then r.root else if i.1 = 1 then wz.1 else wz.2
    refine ⟨f, ?_, rfl⟩
    have hInj : Function.Injective f := by
      intro i j hij
      have hi : i.1 < 3 := by have := i.2; omega
      have hj : j.1 < 3 := by have := j.2; omega
      dsimp only [f] at hij
      split_ifs at hij with hi0 hj0 hi1 hj1
      · exact Fin.ext (by omega)
      · exact (hvw hij).elim
      · exact (hvz hij).elim
      · exact (hvw hij.symm).elim
      · exact Fin.ext (by omega)
      · exact (hne hij).elim
      · exact (hvz hij.symm).elim
      · exact (hne hij.symm).elim
      · exact Fin.ext (by omega)
    have hu1 : ((wz.1.1 : ℤ) - (r.root.1 : ℤ), (wz.1.2 : ℤ) - (r.root.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvw
      have h1 : (wz.1.1 : ℤ) = (r.root.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (wz.1.2 : ℤ) = (r.root.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : ((wz.2.1 : ℤ) - (r.root.1 : ℤ), (wz.2.2 : ℤ) - (r.root.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvz
      have h1 : (wz.2.1 : ℤ) = (r.root.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (wz.2.2 : ℤ) = (r.root.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 ((wz.1.1 : ℤ) - (r.root.1 : ℤ), (wz.1.2 : ℤ) - (r.root.2 : ℤ))
        ((wz.2.1 : ℤ) - (r.root.1 : ℤ), (wz.2.2 : ℤ) - (r.root.2 : ℤ)) = 0 :=
      (collinear_iff_det2_eq_zero _ _ _).mp hCol
    have hH2 : RB2 < bdyLineHeight (r.root, wz.2) := by
      unfold bdyLineHeight Process.toZ
      exact (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hH1
    have hPairB1 : ∀ i j : Fin (2 * (r.len.1 + 1) + 1), i ≠ j → R0 < bdyLineHeight (f i, f j) := by
      intro i j hij
      have hNePt : f i ≠ f j := fun h => hij (hInj h)
      have hVij : (((f j).1 : ℤ) - ((f i).1 : ℤ), ((f j).2 : ℤ) - ((f i).2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hNePt
        have h1 : ((f j).1 : ℤ) = ((f i).1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : ((f j).2 : ℤ) = ((f i).2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hDetIJ : det2 ((wz.1.1 : ℤ) - (r.root.1 : ℤ), (wz.1.2 : ℤ) - (r.root.2 : ℤ))
          (((f j).1 : ℤ) - ((f i).1 : ℤ), ((f j).2 : ℤ) - ((f i).2 : ℤ)) = 0 := by
        have hi : i.1 < 3 := by have := i.2; omega
        have hj : j.1 < 3 := by have := j.2; omega
        unfold det2 at hDet ⊢; dsimp only [f]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hiC | hiC | hiC <;>
        rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with hjC | hjC | hjC <;>
        simp [hiC, hjC] <;> linarith
      have hEqH : bdyLineHeight (f i, f j) = rInfVec (primVec ((wz.1.1 : ℤ) - (r.root.1 : ℤ), (wz.1.2 : ℤ) - (r.root.2 : ℤ))) := by
        unfold bdyLineHeight Process.toZ; exact (primVec_rInf_eq_of_det2_zero hu1 hVij hDetIJ).symm
      rw [hEqH]; exact lt_of_le_of_lt hRB2 hH1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, h1P, h2P⟩
    refine ⟨hInj, rfl, ?_, hPairB1, ?_, fun j₁ j₂ hNe => (hNe (Fin.ext (by have := j₁.2; have := j₂.2; omega))).elim⟩
    · intro i hi0
      have hi : i.1 < 3 := by have := i.2; omega
      rcases (by omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
      · have hiEq : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hiEq]; exact h1Reg
      · have hiEq : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hiEq]; exact h2Reg
    · intro j
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
      subst hj0
      have h0 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      have h1 : midSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)) = ⟨1, by omega⟩ := Fin.ext rfl
      have h2 : spineSlot (⟨0, by omega⟩ : Fin (r.len.1 + 1)).succ = ⟨2, by omega⟩ := Fin.ext rfl
      rw [h0, h1, h2]; exact ⟨hCol, hH2⟩

/-- **EXACT DEPTH-1 OPEN-OPEN BIJECTION** (`hStk3`, `hStk2`, `hStk2Res` of `EgloRSDepth1StkBound`)! -/
theorem stkResRawCount_depth1Open_eq_band3CollinearPairs
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : R0 ≤ RB2)
    {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (reg₁ reg₂ : Band3RegionRes R0 M_dir m_micro D₀)
    (σ₁ σ₂ : Band1StateSig R0)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk (stkResDepth1OpenIdx hM v reg₁ reg₂ σ₁ σ₂) st =
      (band3CollinearPairs RB2 v
        (stateLabeledOpenSet st (band3RegionResPts hn R0 M_dir hm D₀ reg₁) σ₁)
        (stateLabeledOpenSet st (band3RegionResPts hn R0 M_dir hm D₀ reg₂) σ₂) : ℝ) := by
  let r := stkResDepth1OpenIdx (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) hM v reg₁ reg₂ σ₁ σ₂
  have hSumCard : stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk r st =
      (((stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter
        (IsStkStateValidRes r.template st)).card : ℝ) := by
    unfold stkResRawCount; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hSumCard]; congr 1
  have hFiltEq : (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter (IsStkStateValidRes r.template st) =
      (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (f ⟨1, by omega⟩ ∈ st.openSet ∧ siteStateSig st (f ⟨1, by omega⟩) = σ₁) ∧
        (f ⟨2, by omega⟩ ∈ st.openSet ∧ siteStateSig st (f ⟨2, by omega⟩) = σ₂) := by
    ext f; simp only [Finset.mem_filter, IsStkStateValidRes]
    refine and_congr_right fun _ => ?_
    constructor
    · intro ⟨_, hOp⟩
      exact ⟨hOp ⟨1, by omega⟩ Nat.one_ne_zero (by simp [r, stkResDepth1OpenIdx, Band3PathTemplateRes.isPlaced]),
        hOp ⟨2, by omega⟩ (Nat.succ_ne_zero 1) (by simp [r, stkResDepth1OpenIdx, Band3PathTemplateRes.isPlaced])⟩
    · intro ⟨h1, h2⟩
      refine ⟨fun i _ hT => by unfold Band3PathTemplateRes.isPlaced at hT; simp [r, stkResDepth1OpenIdx] at hT, fun i hi0 _ => ?_⟩
      have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1OpenIdx] at *; omega
      rcases (by omega : i.1 = 1 ∨ i.1 = 2) with h1i | h2i
      · have hiEq : i = ⟨1, by omega⟩ := Fin.ext h1i; rw [hiEq]; exact h1
      · have hiEq : i = ⟨2, by omega⟩ := Fin.ext h2i; rw [hiEq]; exact h2
  rw [hFiltEq]
  have hBij := stkGeoRealizationsRes_depth1_card_eq_band3CollinearPairs hn R0 M_dir RB2 hRB2 hm r rfl
    (fun z => z ∈ st.openSet ∧ siteStateSig st z = σ₁)
    (fun z => z ∈ st.openSet ∧ siteStateSig st z = σ₂)
  refine Eq.trans ?_ (hBij.trans (congrArg₂ (band3CollinearPairs RB2 r.root) ?_ ?_))
  · congr 1; ext f; simp only [Finset.mem_filter]
  · have hR : r.template.region ⟨1, by omega⟩ = reg₁ := by simp [r, stkResDepth1OpenIdx]
    ext z; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]; rw [hR]; tauto
  · have hR : r.template.region ⟨2, by omega⟩ = reg₂ := by simp [r, stkResDepth1OpenIdx]
    ext z; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]; rw [hR]; tauto

/-- **EXACT DEPTH-1 PLACED-OPEN BIJECTION** (`hStkS3`, `hStkS2`, `hStkS2Res` of `EgloRSDepth1StkBound`)! -/
theorem stkResRawCount_depth1Placed_eq_band3CollinearPairs
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : R0 ≤ RB2)
    {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (c₁ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (reg₂ : Band3RegionRes R0 M_dir m_micro D₀)
    (σ₂ : Band1StateSig R0)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk (stkResDepth1PlacedIdx hM v c₁ reg₂ σ₂) st =
      (band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c₁.1)
        (stateLabeledOpenSet st (band3RegionResPts hn R0 M_dir hm D₀ reg₂) σ₂) : ℝ) := by
  let r := stkResDepth1PlacedIdx (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) (D₀ := D₀) hM v c₁ reg₂ σ₂
  have hSumCard : stkResRawCount hn R0 M_dir RB2 hm D₀ M_stk r st =
      (((stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter
        (IsStkStateValidRes r.template st)).card : ℝ) := by
    unfold stkResRawCount; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hSumCard]; congr 1
  have hFiltEq : (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter (IsStkStateValidRes r.template st) =
      (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).filter fun f =>
        (f ⟨1, by omega⟩ ∈ st.placed) ∧
        (f ⟨2, by omega⟩ ∈ st.openSet ∧ siteStateSig st (f ⟨2, by omega⟩) = σ₂) := by
    ext f; simp only [Finset.mem_filter, IsStkStateValidRes]
    refine and_congr_right fun _ => ?_
    constructor
    · intro ⟨hPl, hOp⟩
      exact ⟨hPl ⟨1, by omega⟩ Nat.one_ne_zero (by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced]),
        hOp ⟨2, by omega⟩ (Nat.succ_ne_zero 1) (by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced])⟩
    · intro ⟨h1, h2⟩
      refine ⟨fun i hi0 hT => ?_, fun i hi0 hF => ?_⟩
      · have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
        have hiOdd : i.1 % 2 = 1 := by
          by_contra h
          unfold Band3PathTemplateRes.isPlaced at hT
          simp [h] at hT
        have hiEq : i = ⟨1, by omega⟩ := Fin.ext (show i.1 = 1 by omega); rw [hiEq]; exact h1
      · have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
        have hiNe1 : i.1 ≠ 1 := by
          intro hEq1
          have hEqI : i = ⟨1, by omega⟩ := Fin.ext hEq1; rw [hEqI] at hF
          simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
        have hiEq : i = ⟨2, by omega⟩ := Fin.ext (show i.1 = 2 by omega); rw [hiEq]; exact h2
  rw [hFiltEq]
  have hBij := stkGeoRealizationsRes_depth1_card_eq_band3CollinearPairs hn R0 M_dir RB2 hRB2 hm r rfl
    (fun z => z ∈ st.placed) (fun z => z ∈ st.openSet ∧ siteStateSig st z = σ₂)
  refine Eq.trans ?_ (hBij.trans (congrArg₂ (band3CollinearPairs RB2 r.root) ?_ ?_))
  · congr 1; ext f; simp only [Finset.mem_filter]
  · have hR : r.template.region ⟨1, by omega⟩ = (Sum.inl c₁, none) := by simp [r, stkResDepth1PlacedIdx]
    ext z; simp only [Finset.mem_filter, Finset.mem_inter]; rw [hR]; simp only [band3RegionResPts, band3RegionPts]; tauto
  · have hR : r.template.region ⟨2, by omega⟩ = reg₂ := by simp [r, stkResDepth1PlacedIdx]
    ext z; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]; rw [hR]; tauto

/-- Exact depth-1 static geometric count identity for BOTH open-open and placed-open! -/
theorem stkGeoRealizationsRes_depth1_card_eq
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hRB2 : R0 ≤ RB2) {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ}
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (hLen0 : r.len.1 = 0) :
    (stkGeoRealizationsRes hn R0 M_dir RB2 hm D₀ M_stk r).card =
      band3CollinearPairs RB2 r.root
        (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩))
        (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)) := by
  have h := stkGeoRealizationsRes_depth1_card_eq_band3CollinearPairs hn R0 M_dir RB2 hRB2 hm r hLen0
    (fun _ => True) (fun _ => True)
  simpa using h

/-! ### 4. Per-Cell Entry Tick, Reference Counts, Amplifiers & Activation Ticks -/

/-- Deterministic stage entry tick `t_enter(c)` of refined cell `c` (symmetric with `paperRefinedCellExitTick`). -/
noncomputable def paperRefinedCellEntryTick (n R0 : ℕ) (c : PaperRefinedCell R0) : ℕ :=
  match c.phase1Slice with
  | some j => certTick (unifiedCumMassNumNat j.1) n
  | none =>
    let sCell := gridTreeGet certStageGrid c.coarseCell.2.1 c.coarseCell.1.1
    if 0 < sCell then certTick (unifiedCumMassNumNat (10000 + sCell - 1)) n else 0

/-- Exact Band-1 state-`1` occupancy `β_d^{(1)}(t_k, b_d(c))` at step `k` for refined cell `c` and direction `d`. -/
noncomputable def concreteBeta1Cell {R0 : ℕ} (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (d : PaperBand1DirIdx R0) : ℝ :=
  band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) M_dir n k d.1 (c.band1Band d)

/-- Exact step-aligned cumulative continuum density `ρ̃_k(c)` for refined cell `c`. -/
noncomputable def concreteRhoCell {R0 : ℕ} (n k : ℕ) (c : PaperRefinedCell R0) : ℝ :=
  unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k c

/-- Exact live-window survival envelope `q̂_sl(t_k, c)` at `certScheduleBaseActual`. -/
noncomputable def concreteQSlCell {n : ℕ} (hn : 0 < n) (M_dir RB2 k : ℕ)
    (c : PaperRefinedCell certScheduleBaseActual.R0) : ℝ :=
  let p := certScheduleBaseActual
  concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k c

/-- Exact static-geometry product reference count `v_ref(r; k)` for `r : ConResIdx`! -/
noncomputable def conResVRef {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  ((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
    (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
    (∏ i ∈ r.freeOpenSlots,
      band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))

/-- Section 5.1 Eqs. (66), (70), (76) geometric floor `G_floor(r)` for `ConResIdx`:
    exact 4-cycle scale `500 * τ_max(4 n²) * n² (ln n)² * (n² ln n)^{pathLen - 2}` (times boundary line factors),
    matching `|conResGeo r| = O_M(G_floor r)` AND `N_C * G_floor(tier0) = O(τ_max(4 n²) ln n) * stkResGeoFloor`
    while guaranteeing `conResVScale r k ≥ n^6` for all `M ≥ M_aux`! -/
noncomputable def conResGeoFloor {n R0 M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n R0 M_dir m_micro D₀ M) : ℝ :=
  match r with
  | .tier0 _ _ _ =>
    500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 2)
  | .tier1 L₁ _ _ =>
    (2 * (n : ℝ) / ((bdyLineHeight L₁ : ℝ) + 1)) *
      500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 3)
  | .tier2 L₁ L₂ _ =>
    (2 * (n : ℝ) ^ 2 / (((bdyLineHeight L₁ : ℝ) + 1) * ((bdyLineHeight L₂ : ℝ) + 1))) *
      500 * (tauMax (4 * n ^ 2) : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (M - 4)

/-- Concrete scale envelope `v_scale(r; k)` for `r : ConResIdx` (Section 5.1 Eqs. (66), (70), (76))! -/
noncomputable def conResVScale {n : ℕ} (hn : 0 < n) (M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ : ℕ) {M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  (((conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
    (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
    (∏ i ∈ r.freeOpenSlots,
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))

/-- Exact static-geometry product reference count `v_ref(r; k)` for `r : StkResIdx`! -/
noncomputable def stkResVRef {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) *
    (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
    (∏ i ∈ r.template.nonRootOpenSlots,
      band1SigProbStep M_dir n k (band3RegionResCell (r.template.region i)) (r.template.sig i) *
      concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))

/-- Exact depth-1 `stkResVRef` formula matching `EgloRSDepth1StkBound.hStk3`, `hStk2`, `hStk2Res`! -/
theorem stkResVRef_depth1Open_eq {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    (hRB2 : certScheduleBaseActual.R0 ≤ RB2)
    {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n) (reg₁ reg₂ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (σ₁ σ₂ : Band1StateSig certScheduleBaseActual.R0) (k : ℕ) :
    stkResVRef hn M_dir RB2 hm D₀ M_stk (stkResDepth1OpenIdx hM v reg₁ reg₂ σ₁ σ₂) k =
      (band3CollinearPairs RB2 v
        (band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₁)
        (band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₂) : ℝ) *
      (band1SigProbStep M_dir n k (band3RegionResCell reg₁) σ₁ *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₁)) *
      (band1SigProbStep M_dir n k (band3RegionResCell reg₂) σ₂ *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := by
  let r := stkResDepth1OpenIdx (n := n) (R0 := certScheduleBaseActual.R0) (M_dir := M_dir)
    (m_micro := m_micro) (D₀ := D₀) hM v reg₁ reg₂ σ₁ σ₂
  change stkResVRef hn M_dir RB2 hm D₀ M_stk r k = _
  unfold stkResVRef
  have hCard := stkGeoRealizationsRes_depth1_card_eq hn certScheduleBaseActual.R0 M_dir RB2 hRB2 hm r rfl
  have hPl : r.template.nonRootPlacedSlots = ∅ := by
    ext i
    simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hT, _⟩
    unfold Band3PathTemplateRes.isPlaced at hT
    simp [r, stkResDepth1OpenIdx] at hT
  have hOp : r.template.nonRootOpenSlots = ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
    ext i
    simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1OpenIdx] at *; omega
    have hPlF : r.template.isPlaced i = false := by
      unfold Band3PathTemplateRes.isPlaced; simp [r, stkResDepth1OpenIdx]
    rw [hPlF]
    constructor
    · intro ⟨_, hi0⟩
      rcases (by omega : i.1 = 1 ∨ i.1 = 2) with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    · rintro (h1 | h2)
      · rw [h1]; exact ⟨rfl, Nat.one_ne_zero⟩
      · rw [h2]; exact ⟨rfl, Nat.succ_ne_zero 1⟩
  have hNe12 : (⟨1, by omega⟩ : Fin (2 * (r.len.1 + 1) + 1)) ≠ ⟨2, by omega⟩ := by
    intro h; have := Fin.mk.inj h; omega
  rw [hCard, hPl, Finset.prod_empty, mul_one, hOp, Finset.prod_pair hNe12]
  simp [r, stkResDepth1OpenIdx]
  ring

/-- Exact depth-1 `stkResVRef` formula matching `EgloRSDepth1StkBound.hStkS3`, `hStkS2`, `hStkS2Res`! -/
theorem stkResVRef_depth1Placed_eq {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    (hRB2 : certScheduleBaseActual.R0 ≤ RB2)
    {m_micro : ℕ} (hm : 0 < m_micro) {D₀ M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (c₁ : {c : PaperRefinedCell certScheduleBaseActual.R0 // c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir})
    (reg₂ : Band3RegionRes certScheduleBaseActual.R0 M_dir m_micro D₀)
    (σ₂ : Band1StateSig certScheduleBaseActual.R0) (k : ℕ) :
    stkResVRef hn M_dir RB2 hm D₀ M_stk (stkResDepth1PlacedIdx hM v c₁ reg₂ σ₂) k =
      (concreteRhoCell n k c₁.1 / (n : ℝ)) *
      (band3CollinearPairs RB2 v
        (paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁.1)
        (band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ reg₂) : ℝ) *
      (band1SigProbStep M_dir n k (band3RegionResCell reg₂) σ₂ *
        concreteQSlCell hn M_dir RB2 k (band3RegionResCell reg₂)) := by
  let r := stkResDepth1PlacedIdx (n := n) (R0 := certScheduleBaseActual.R0) (M_dir := M_dir)
    (m_micro := m_micro) (D₀ := D₀) hM v c₁ reg₂ σ₂
  change stkResVRef hn M_dir RB2 hm D₀ M_stk r k = _
  unfold stkResVRef
  have hCard := stkGeoRealizationsRes_depth1_card_eq hn certScheduleBaseActual.R0 M_dir RB2 hRB2 hm r rfl
  have hPl : r.template.nonRootPlacedSlots = ({⟨1, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
    ext i
    simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
    constructor
    · intro ⟨hT, _⟩
      have hiOdd : i.1 % 2 = 1 := by
        by_contra h; unfold Band3PathTemplateRes.isPlaced at hT; simp [h] at hT
      exact Fin.ext (show i.1 = 1 by omega)
    · intro h1; rw [h1]
      exact ⟨by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.one_ne_zero⟩
  have hOp : r.template.nonRootOpenSlots = ({⟨2, by omega⟩} : Finset (Fin (2 * (r.len.1 + 1) + 1))) := by
    ext i
    simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hi : i.1 < 3 := by have := i.2; dsimp [r, stkResDepth1PlacedIdx] at *; omega
    constructor
    · intro ⟨hF, h0⟩
      have hiNe1 : i.1 ≠ 1 := by
        intro hEq1
        have hEqI : i = ⟨1, by omega⟩ := Fin.ext hEq1; rw [hEqI] at hF
        simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced] at hF
      exact Fin.ext (show i.1 = 2 by omega)
    · intro h2; rw [h2]
      exact ⟨by simp [r, stkResDepth1PlacedIdx, Band3PathTemplateRes.isPlaced], Nat.succ_ne_zero 1⟩
  have hR1 : r.template.region ⟨1, by omega⟩ = (Sum.inl c₁, none) := by simp [r, stkResDepth1PlacedIdx]
  have hR2 : r.template.region ⟨2, by omega⟩ = reg₂ := by simp [r, stkResDepth1PlacedIdx]
  have hS2 : r.template.sig ⟨2, by omega⟩ = σ₂ := by simp [r, stkResDepth1PlacedIdx]
  have hRoot : r.root = v := rfl
  have hPts1 : band3RegionResPts hn certScheduleBaseActual.R0 M_dir hm D₀ (Sum.inl c₁, none) =
      paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c₁.1 := rfl
  have hCell1 : band3RegionResCell (m_micro := m_micro) (D₀ := D₀) (Sum.inl c₁, none) = c₁.1 := rfl
  rw [hCard, hPl, Finset.prod_singleton, hOp, Finset.prod_singleton, hR1, hR2, hS2, hRoot, hPts1, hCell1]
  ring

/-- Geometric floor `G_floor(r)` for `StkResIdx`: preserves the `egloScaleB n m_micro` micro-subcell
    scaling at slots `1` and `2` across ALL depths `1 ≤ m ≤ M_stk` so `stkResGeoFloor (stkResExtendChild r ...) =
    stkResGeoFloor r * (n^2 * ln n)` holds identically for both macro and micro depth-1 roots! -/
noncomputable def stkResGeoFloor {n : ℕ} (R0 M_dir m_micro D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : ℝ :=
  if (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight then
    egloScaleB n m_micro * Real.log (n : ℝ) * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1
  else
    (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.pathLen

/-- Depth-1 geometric prefix count `G_0(r) = |band3CollinearPairs RB2 r.root (reg 1) (reg 2)|`. -/
noncomputable def stkResDepth1Geo {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : ℝ :=
  (band3CollinearPairs RB2 r.root
    (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩))
    (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)) : ℝ)

/-- Geometric envelope `G_env(r)` for `StkResIdx`: equals `stkResGeoFloor r` at depth 1 (`r.len.1 = 0`),
    and adds `G_0(r) * (n^2 * ln n)^{r.len.1}` at depth `≥ 2` so `stkResVScale` is simultaneously
    closed under `stkResExtendChild` (no `m_micro^2` blowup), `stkResPrefix`/`stkResTV` induction
    (no `m_micro` blowup), and `stkResMacroize`! -/
noncomputable def stkResGeoEnv {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) : ℝ :=
  (if r.len.1 = 0 then 0 else
    stkResDepth1Geo hn R0 M_dir RB2 hm D₀ M_stk r * (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1) +
  stkResGeoFloor R0 M_dir m_micro D₀ M_stk r

lemma stkResGeoFloor_le_geoEnv {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    stkResGeoFloor R0 M_dir m_micro D₀ M_stk r ≤
      stkResGeoEnv hn R0 M_dir RB2 hm D₀ M_stk r := by
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold stkResGeoEnv stkResDepth1Geo
  have hExtra : 0 ≤ if r.len.1 = 0 then 0 else
      (band3CollinearPairs RB2 r.root
        (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨1, by omega⟩))
        (band3RegionResPts hn R0 M_dir hm D₀ (r.template.region ⟨2, by omega⟩)) : ℝ) *
      (((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ r.len.1 := by
    split_ifs <;> positivity
  linarith

lemma stkResGeoEnv_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) :
    0 ≤ stkResGeoEnv hn R0 M_dir RB2 hm D₀ M_stk r := by
  have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hFl0 : 0 ≤ stkResGeoFloor R0 M_dir m_micro D₀ M_stk r := by
    unfold stkResGeoFloor
    split_ifs
    · unfold egloScaleB; positivity
    · positivity
  exact le_trans hFl0 (stkResGeoFloor_le_geoEnv hn R0 M_dir RB2 hm D₀ M_stk r)

lemma stkResGeoEnv_of_len_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n R0 M_dir m_micro D₀ M_stk) (h0 : r.len.1 = 0) :
    stkResGeoEnv hn R0 M_dir RB2 hm D₀ M_stk r =
      stkResGeoFloor R0 M_dir m_micro D₀ M_stk r := by
  unfold stkResGeoEnv; rw [if_pos h0, zero_add]

/-- Concrete scale envelope `v_scale(r; k)` for `r : StkResIdx` matching `EgloRSDepth1StkBound`! -/
noncomputable def stkResVScale {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  (((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r).card : ℝ) +
    stkResGeoEnv hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r) *
  (∏ i ∈ r.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
  (∏ i ∈ r.template.nonRootOpenSlots,
    concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)))

lemma stkResVScale_nonneg {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) :
    0 ≤ stkResVScale hn M_dir RB2 hm D₀ M_stk r k := by
  unfold stkResVScale
  exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
    (stkResGeoEnv_nonneg hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk r))
    (Finset.prod_nonneg fun _ _ => by positivity))
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Exact Section 5.2 Eq. (108)–(112) turn-on amplifier `g_V(k)` for `StkResIdx` (`P_{g_V} = 1`). -/
noncomputable def stkResGV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  stkCV q n r.pathLen * egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.nonRootPlacedSlots,
      localAmp q.K1 ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (1 + 1 / concreteRhoCell n k (band3RegionResCell (T.region i)))) *
    (∏ i ∈ T.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp q.K1 ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d))

/-- Exact Section 5.2 bulk error scale `f_V(k) = c_V * e(t_k)` for `StkResIdx`. -/
noncomputable def stkResFV (q : certScheduleBaseActual.DEMParams) (n m k : ℕ) : ℝ :=
  stkCV q n m * egloEClock certScheduleBaseActual n k

/-- Exact Section 5.2 combined inhomogeneous error scale `δ_V(k) = f_V(k) + 2 g_V(k)` for `StkResIdx`. -/
noncomputable def stkResDeltaV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) (k : ℕ) : ℝ :=
  stkResFV q n r.pathLen k + 2 * stkResGV q r k

/-- Exact Section 5.2 turn-on amplifier `g_V(k)` for `ConResIdx` (`c_V = 1`, `P_{g_V} = 1`). -/
noncomputable def conResGV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  let p := certScheduleBaseActual
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.placedSlots,
      localAmp q.K1 ln_n (concreteRhoCell n k (band3RegionResCell (T.region i))) *
        (1 + 1 / concreteRhoCell n k (band3RegionResCell (T.region i)))) *
    (∏ i ∈ r.freeOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => T.sig i d = true),
        localAmp q.K1 ln_n (concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d) *
          (1 + 1 / concreteBeta1Cell M_dir n k (band3RegionResCell (T.region i)) d))

/-- Exact Section 5.2 bulk error scale `f_V(k) = e(t_k)^{1/100}` (`P_V = 1/100`) for `ConResIdx`. -/
noncomputable def conResFV (n k : ℕ) : ℝ :=
  (egloEClock certScheduleBaseActual n k) ^ ((1 : ℝ) / 100)

/-- Exact Section 5.2 combined inhomogeneous error scale `δ_V(k) = f_V(k) + 2 g_V(k)` for `ConResIdx`. -/
noncomputable def conResDeltaV (q : certScheduleBaseActual.DEMParams)
    {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (k : ℕ) : ℝ :=
  conResFV n k + 2 * conResGV q r k

/-- Latest placed-cell turn-on tick `k_0(r)` (Definition 5.3) for `ConResIdx` (`0` if `placedSlots = ∅`). -/
noncomputable def conResK0 {n M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) : ℕ :=
  r.template.placedSlots.sup fun i =>
    paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))

/-- Latest non-root placed-cell turn-on tick `k_0(r)` (Definition 5.3) for `StkResIdx`. -/
noncomputable def stkResK0 {n M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) : ℕ :=
  r.template.nonRootPlacedSlots.sup fun i =>
    paperRefinedCellEntryTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))

/-- Activation tick `k_act(r)` (Definition 5.3) for `ConResIdx`: `0` if `k_0 = 0 ∧ s_pl = 0 ∧ s_1 = 0`,
    otherwise the smallest `k ∈ [k_0 + 1, N]` with `conResGV q r k ≤ 1 / egloL n` (or `N`). -/
noncomputable def conResKAct (q : certScheduleBaseActual.DEMParams)
    {n N M_dir m_micro D₀ M : ℕ}
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) : ℕ :=
  if conResK0 r = 0 ∧ r.template.placedSlots.card = 0 ∧ r.freeState1Count = 0 then 0
  else
    let S := (Finset.range (N + 1)).filter fun k =>
      conResK0 r + 1 ≤ k ∧ conResGV q r k ≤ 1 / egloL n
    if h : S.Nonempty then S.min' h else N

/-- Activation tick `k_act(r)` (Definition 5.3) for `StkResIdx`. -/
noncomputable def stkResKAct (q : certScheduleBaseActual.DEMParams)
    {n N M_dir m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk) : ℕ :=
  if stkResK0 r = 0 ∧ r.template.nonRootPlacedSlots.card = 0 ∧ r.template.nonRootState1Count = 0 then 0
  else
    let S := (Finset.range (N + 1)).filter fun k =>
      stkResK0 r + 1 ≤ k ∧ stkResGV q r k ≤ 1 / egloL n
    if h : S.Nonempty then S.min' h else N

end NoThreeInLine.Closure
