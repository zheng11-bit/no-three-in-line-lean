import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteConSeqParams

/-!
# Concrete `SeqGrid` Hypergraph-Polynomial Compiler & Deterministic Sandwiches (`ConcreteConSeqPoly`)

Compiles the exact microscopic upper & lower sandwiches of `ConcreteConWindowBridge`
(`seqGridSample_upper_microscopic_sandwich` and `seqGridSample_lower_microscopic_sandwich`)
into genuine `HypergraphPoly` polynomials on `Fin (Fintype.card (SeqGridHiIdx ...))` and
`Fin (Fintype.card (SeqGridLoIdx ...))` with **ZERO `sorry`, ZERO `native_decide`, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Exact Disjoint-Cell Active-Open Coordinate Maps**:
   - `seqGridActiveOpen spec st₀ A_win`: union of `st₀.openSet ∩ spec.cellPts c` over `c ∈ A_win`;
   - `hiPtCoord`, `hiWitCoord`: canonical coordinate lookups into `Fin (Fintype.card (SeqGridHiIdx ...))`;
   - `loPtCoord`, `loWitCoord`, `loThinCoord`: canonical independent-split coordinate lookups into
     `Fin (Fintype.card (SeqGridLoIdx ...))` (`b = false` → lower `X_lo`/`virtLo`, `b = true` → increment `X_mid`/`virtDel`);
   - Exact pointwise `bitReal` identities and `≤` split inequalities (`bitReal_seqGridPtHi_eq_coord`,
     `bitReal_seqGridWitHi_eq_coord`, `bitReal_seqGridPtLo_eq_coord`, `bitReal_seqGridPtHi_le_lo_split`,
     `bitReal_seqGridWitHi_le_lo_split`, `bitReal_seqGridThinHi_eq_coord`)!
2. **Exact Multilinear Monomial Compilation (`prod_bitReal_of_finset_eq_prod_image`)**:
   - Compiles ANY product of `bitReal (seqGridPtHi/Lo)` and `bitReal (seqGridWitHi/Lo)` over arbitrary
     finsets into `∏ i ∈ edge, bitReal (ω i)` (automatically deduplicating colliding coordinates via
     `prod_bitReal_mul_eq_prod_union` and filtering out inactive real sites whose `bitReal = 0`!);
3. **Master Upper & Lower `SeqGrid` `HypergraphPoly` Compilers**:
   - `compile_seqGrid_upper_polys`: compiles `Y_+^{dist}`, `Y_+^{diag}`, and optional `Y_+^{prom}` into
     `(H_hi : Fin 3 → ..., w_hi : Fin 3 → ...)` with exact `partialExpect` formulas, degree bounds, and
     deterministic upper sandwich `∑ f ∈ Base.filter realValid, wt f ≤ poly 0 + poly 1 + poly 2`;
   - `compile_seqGrid_lower_polys`: compiles `Y_-^{dist}` and all 6 microscopic loss terms
     (`D1`, `D2_one`, `D2_zero`, `D2_rej`, `D34`, `D5`) into `(H_lo : Fin 7 → ..., w_lo : Fin 7 → ...)`
     with exact `partialExpect` formulas, degree bounds, and deterministic lower sandwich
     `poly 0 - ∑ j : Fin 6, poly j.succ ≤ V_real`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Process NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Disjoint-Cell Active-Open Coordinate Maps into `SeqGridHiIdx` and `SeqGridLoIdx` -/

/-- Union of frozen open sites across all cells `c ∈ A_win`. -/
noncomputable def seqGridActiveOpen {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) : Finset (Fin n × Fin n) :=
  A_win.biUnion fun c => st₀.openSet ∩ spec.cellPts c

lemma mem_seqGridActiveOpen_iff {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) (x : Fin n × Fin n) :
    x ∈ seqGridActiveOpen spec st₀ A_win ↔
      ∃ c : {c : C // c ∈ A_win}, x ∈ st₀.openSet ∩ spec.cellPts c.1 := by
  unfold seqGridActiveOpen
  simp only [Finset.mem_biUnion, Subtype.exists, exists_prop]

/-- Witness `w : SeqGridWit n L_idx m₁` is active in `A_win` (either a virtual coin or a real site in `seqGridActiveOpen`). -/
def seqGridWitActive {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (A_win : Finset C) {m₁ : ℕ} : SeqGridWit n L_idx m₁ → Prop
  | Sum.inl x => x ∈ seqGridActiveOpen spec st₀ A_win
  | Sum.inr _ => True

/-- Canonical `Fin (card SeqGridHiIdx)` coordinate of a real site `x ∈ seqGridActiveOpen`. -/
noncomputable def hiPtCoord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) (x : Fin n × Fin n)
    (hx : x ∈ seqGridActiveOpen spec st₀ A_win) :
    Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) :=
  let hEx := (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hx
  seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inl ⟨Classical.choose hEx, ⟨x, Classical.choose_spec hEx⟩⟩)

/-- Canonical `Fin (card SeqGridHiIdx)` coordinate of an active witness `w : SeqGridWit`. -/
noncomputable def hiWitCoord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) :
    (w : SeqGridWit n L_idx m₁) → seqGridWitActive spec st₀ A_win w →
      Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))
  | Sum.inl x, hx => hiPtCoord spec st₀ m₁ A_win x hx
  | Sum.inr tl, _ => seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl tl))

/-- Canonical `Fin (card SeqGridLoIdx)` coordinate of a real site `x ∈ seqGridActiveOpen`
    (`isMid = false` → `X_lo`, `isMid = true` → `X_mid`). -/
noncomputable def loPtCoord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) (isMid : Bool) (x : Fin n × Fin n)
    (hx : x ∈ seqGridActiveOpen spec st₀ A_win) :
    Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) :=
  let hEx := (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hx
  let cx : (c : {c : C // c ∈ A_win}) × {y : Fin n × Fin n // y ∈ st₀.openSet ∩ spec.cellPts c.1} :=
    ⟨Classical.choose hEx, ⟨x, Classical.choose_spec hEx⟩⟩
  seqGridLoEquivFin spec st₀ m₁ A_win (Sum.inl (if isMid then Sum.inr cx else Sum.inl cx))

/-- Canonical `Fin (card SeqGridLoIdx)` coordinate of an active witness `w : SeqGridWit`
    (`isDel = false` → `X_lo`/`virtLo`, `isDel = true` → `X_mid`/`virtDel`). -/
noncomputable def loWitCoord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) (isDel : Bool) :
    (w : SeqGridWit n L_idx m₁) → seqGridWitActive spec st₀ A_win w →
      Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))
  | Sum.inl x, hx => loPtCoord spec st₀ m₁ A_win isDel x hx
  | Sum.inr tl, _ =>
    seqGridLoEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl (if isDel then Sum.inr tl else Sum.inl tl)))

/-- Canonical `Fin (card SeqGridLoIdx)` coordinate of the thinning indicator `thinHi p`. -/
noncomputable def loThinCoord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) (p : Fin n × Fin n) :
    Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) :=
  seqGridLoEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr p))

lemma seqGridPtHi_eq_false_of_notMem_activeOpen {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {x : Fin n × Fin n} (hx : x ∉ seqGridActiveOpen spec st₀ A_win) :
    seqGridPtHi s x = false := by
  unfold seqGridPtHi
  rw [decide_eq_false_iff_not]
  rintro ⟨c, hxC, _⟩
  exact hx ((mem_seqGridActiveOpen_iff spec st₀ A_win x).mpr ⟨c, hxC⟩)

lemma seqGridPtLo_eq_false_of_notMem_activeOpen {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {x : Fin n × Fin n} (hx : x ∉ seqGridActiveOpen spec st₀ A_win) :
    seqGridPtLo s x = false := by
  unfold seqGridPtLo
  rw [decide_eq_false_iff_not]
  rintro ⟨c, hxC, _⟩
  exact hx ((mem_seqGridActiveOpen_iff spec st₀ A_win x).mpr ⟨c, hxC⟩)

lemma seqGridWitHi_eq_false_of_not_active {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {w : SeqGridWit n L_idx m₁} (hw : ¬ seqGridWitActive spec st₀ A_win w) :
    seqGridWitHi s w = false := by
  cases w with
  | inl x => exact seqGridPtHi_eq_false_of_notMem_activeOpen s hw
  | inr tl => exact (hw trivial).elim

lemma seqGridWitLo_eq_false_of_not_active {n : ℕ} {C L_idx : Type*} [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {w : SeqGridWit n L_idx m₁} (hw : ¬ seqGridWitActive spec st₀ A_win w) :
    seqGridWitLo s w = false := by
  cases w with
  | inl x => exact seqGridPtLo_eq_false_of_notMem_activeOpen s hw
  | inr tl => exact (hw trivial).elim

lemma bitReal_seqGridPtHi_eq_coord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {x : Fin n × Fin n} (hx : x ∈ seqGridActiveOpen spec st₀ A_win) :
    bitReal (seqGridPtHi s x) = bitReal (seqGridPiHiFin s (hiPtCoord spec st₀ m₁ A_win x hx)) := by
  have hId := (seqGridPt_coord_identities hDisj s x).1
  rw [hId]
  set hEx := (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hx
  set c₀ := Classical.choose hEx
  have hc₀ : x ∈ st₀.openSet ∩ spec.cellPts c₀.1 := Classical.choose_spec hEx
  rw [Finset.sum_eq_single c₀]
  · simp only [hc₀, ↓reduceDIte, seqGridPiHiFin, hiPtCoord, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  · intro c _ hne
    have hNot : ¬ (x ∈ st₀.openSet ∩ spec.cellPts c.1) := fun hIn =>
      hne (Subtype.ext (by
        by_contra hNe
        exact Finset.disjoint_left.mp (hDisj c.1 c.2 c₀.1 c₀.2 hNe)
          (Finset.mem_inter.mp hIn).2 (Finset.mem_inter.mp hc₀).2))
    simp only [hNot, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ c₀)).elim

lemma bitReal_seqGridWitHi_eq_coord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {w : SeqGridWit n L_idx m₁} (hw : seqGridWitActive spec st₀ A_win w) :
    bitReal (seqGridWitHi s w) = bitReal (seqGridPiHiFin s (hiWitCoord spec st₀ m₁ A_win w hw)) := by
  cases w with
  | inl x => exact bitReal_seqGridPtHi_eq_coord hDisj s hw
  | inr tl => simp [seqGridWitHi, hiWitCoord, seqGridPiHiFin]

lemma bitReal_seqGridPtLo_eq_coord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {x : Fin n × Fin n} (hx : x ∈ seqGridActiveOpen spec st₀ A_win) :
    bitReal (seqGridPtLo s x) = bitReal (seqGridPiLoFin s (loPtCoord spec st₀ m₁ A_win false x hx)) := by
  have hId := (seqGridPt_coord_identities hDisj s x).2.1
  rw [hId]
  set hEx := (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hx
  set c₀ := Classical.choose hEx
  have hc₀ : x ∈ st₀.openSet ∩ spec.cellPts c₀.1 := Classical.choose_spec hEx
  rw [Finset.sum_eq_single c₀]
  · simp only [hc₀, ↓reduceDIte, seqGridPiLoFin, loPtCoord, Bool.false_eq_true, ↓reduceIte,
      Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  · intro c _ hne
    have hNot : ¬ (x ∈ st₀.openSet ∩ spec.cellPts c.1) := fun hIn =>
      hne (Subtype.ext (by
        by_contra hNe
        exact Finset.disjoint_left.mp (hDisj c.1 c.2 c₀.1 c₀.2 hNe)
          (Finset.mem_inter.mp hIn).2 (Finset.mem_inter.mp hc₀).2))
    simp only [hNot, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ c₀)).elim

lemma bitReal_seqGridWitLo_eq_coord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {w : SeqGridWit n L_idx m₁} (hw : seqGridWitActive spec st₀ A_win w) :
    bitReal (seqGridWitLo s w) = bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win false w hw)) := by
  cases w with
  | inl x => exact bitReal_seqGridPtLo_eq_coord hDisj s hw
  | inr tl => simp [seqGridWitLo, loWitCoord, seqGridPiLoFin]

lemma bitReal_seqGridPtHi_le_lo_split {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {x : Fin n × Fin n} (hx : x ∈ seqGridActiveOpen spec st₀ A_win) :
    bitReal (seqGridPtHi s x) ≤
      ∑ b : Bool, bitReal (seqGridPiLoFin s (loPtCoord spec st₀ m₁ A_win b x hx)) := by
  have hLe := (seqGridPt_coord_identities hDisj s x).2.2
  refine le_trans hLe ?_
  set hEx := (mem_seqGridActiveOpen_iff spec st₀ A_win x).mp hx
  set c₀ := Classical.choose hEx
  have hc₀ : x ∈ st₀.openSet ∩ spec.cellPts c₀.1 := Classical.choose_spec hEx
  rw [Finset.sum_eq_single c₀]
  · rw [Fintype.sum_bool]
    simp only [hc₀, ↓reduceDIte, seqGridPiLoFin, loPtCoord, ↓reduceIte, Bool.false_eq_true,
      Function.comp_apply, Equiv.symm_apply_apply]
    linarith
  · intro c _ hne
    have hNot : ¬ (x ∈ st₀.openSet ∩ spec.cellPts c.1) := fun hIn =>
      hne (Subtype.ext (by
        by_contra hNe
        exact Finset.disjoint_left.mp (hDisj c.1 c.2 c₀.1 c₀.2 hNe)
          (Finset.mem_inter.mp hIn).2 (Finset.mem_inter.mp hc₀).2))
    simp only [hNot, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ c₀)).elim

lemma bitReal_seqGridWitHi_le_lo_split {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {w : SeqGridWit n L_idx m₁} (hw : seqGridWitActive spec st₀ A_win w) :
    bitReal (seqGridWitHi s w) ≤
      ∑ b : Bool, bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win b w hw)) := by
  cases w with
  | inl x => exact bitReal_seqGridPtHi_le_lo_split hDisj s hw
  | inr tl =>
    rw [Fintype.sum_bool]
    have hOr := bitReal_or_le_add (s.virtLo tl.1 tl.2) (s.virtDel tl.1 tl.2)
    simpa [seqGridWitHi, seqGridPiHi, loWitCoord, seqGridPiLoFin, seqGridPiLo, add_comm] using hOr

lemma bitReal_seqGridThinHi_eq_coord {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid) (p : Fin n × Fin n) :
    bitReal (seqGridThinHi s p) = bitReal (seqGridPiLoFin s (loThinCoord spec st₀ m₁ A_win p)) := by
  simp [seqGridThinHi, seqGridPiHi, loThinCoord, seqGridPiLoFin, seqGridPiLo]

/-! ### 2. Idempotent Monomial Image Product Identity -/

/-- Collapses a product `∏ a ∈ S, bitReal (ω (g a))` over ANY finset `S` into `∏ i ∈ S.image g, bitReal (ω i)`
    using Boolean idempotence `bitReal b * bitReal b = bitReal b`! -/
theorem prod_bitReal_eq_prod_image {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (g : α → ι) (ω : ι → Bool) :
    (∏ a ∈ S, bitReal (ω (g a))) = ∏ i ∈ S.image g, bitReal (ω i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.image_insert]
    by_cases hMem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hMem]
      rw [← Finset.mul_prod_erase (s.image g) (fun i => bitReal (ω i)) hMem]
      rw [← mul_assoc, bitReal_mul_self]
    · rw [Finset.prod_insert hMem]

/-! ### 3. Generic Active-Pair Edge Builders for `SeqGridHiIdx` and `SeqGridLoIdx` -/

/-- Exact `SeqGridHiIdx` hyperedge for a configuration `f` with newly placed sites `P ⊆ activeOpen`
    and active witness tuple `w : Fin m_l1 → SeqGridWit`. -/
noncomputable def seqGridHiEdge {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) {m_l1 : ℕ}
    (P : Finset (Fin n × Fin n)) (w : Fin m_l1 → SeqGridWit n L_idx m₁) :
    Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) :=
  (P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win)).image
      (fun u => if h : u.1 ∈ seqGridActiveOpen spec st₀ A_win then hiPtCoord spec st₀ m₁ A_win u.1 h else
        seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr u.1))) ∪
  ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e))).image
      (fun e => if h : seqGridWitActive spec st₀ A_win (w e) then hiWitCoord spec st₀ m₁ A_win (w e) h else
        match w e with
        | Sum.inl u => seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr u))
        | Sum.inr tl => seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl tl)))

lemma seqGridHiEdge_card_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) {m_l1 : ℕ}
    (P : Finset (Fin n × Fin n)) (w : Fin m_l1 → SeqGridWit n L_idx m₁) :
    (seqGridHiEdge spec st₀ m₁ A_win P w).card ≤ P.card + m_l1 := by
  unfold seqGridHiEdge
  calc _ ≤ ((P.attach.filter _).image _).card + ((Finset.univ.filter _).image _).card := Finset.card_union_le _ _
    _ ≤ (P.attach.filter _).card + (Finset.univ.filter _).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ P.attach.card + (Finset.univ : Finset (Fin m_l1)).card :=
          Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    _ = P.card + m_l1 := by simp

/-- Exact evaluation of `seqGridHiEdge` on any active `(P, w)` under pairwise-disjoint cells! -/
theorem prod_seqGridHiEdge_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 : ℕ} {P : Finset (Fin n × Fin n)} {w : Fin m_l1 → SeqGridWit n L_idx m₁}
    (hPAct : ∀ u ∈ P, u ∈ seqGridActiveOpen spec st₀ A_win)
    (hWAct : ∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (w e)) :
    (∏ u ∈ P, bitReal (seqGridPtHi s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))) =
    ∏ i ∈ seqGridHiEdge spec st₀ m₁ A_win P w, bitReal (seqGridPiHiFin s i) := by
  have hLeft : (∏ u ∈ P, bitReal (seqGridPtHi s u)) =
      ∏ i ∈ (P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win)).image
        (fun u => if h : u.1 ∈ seqGridActiveOpen spec st₀ A_win then hiPtCoord spec st₀ m₁ A_win u.1 h else
          seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr u.1))),
        bitReal (seqGridPiHiFin s i) := by
    rw [← prod_bitReal_eq_prod_image]
    have hFilt : P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win) = P.attach :=
      Finset.filter_true_of_mem fun u _ => hPAct u.1 u.2
    rw [hFilt]
    conv_lhs => rw [← Finset.prod_attach P (fun u => bitReal (seqGridPtHi s u))]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hu := hPAct u.1 u.2
    simp only [hu, ↓reduceDIte]
    exact bitReal_seqGridPtHi_eq_coord hDisj s hu
  have hRight : (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))) =
      ∏ i ∈ ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e))).image
        (fun e => if h : seqGridWitActive spec st₀ A_win (w e) then hiWitCoord spec st₀ m₁ A_win (w e) h else
          match w e with
          | Sum.inl u => seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inr u))
          | Sum.inr tl => seqGridHiEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl tl))),
        bitReal (seqGridPiHiFin s i) := by
    rw [← prod_bitReal_eq_prod_image]
    have hFilt : (Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e)) = Finset.univ :=
      Finset.filter_true_of_mem fun e _ => hWAct e
    rw [hFilt]
    refine Finset.prod_congr rfl fun e _ => ?_
    have he := hWAct e
    simp only [he, ↓reduceDIte]
    exact bitReal_seqGridWitHi_eq_coord hDisj s he
  rw [hLeft, hRight, prod_bitReal_mul_eq_prod_union]
  rfl

/-- Exact `SeqGridLoIdx` base hyperedge (`X_lo` + `virtLo`) for a configuration `(P, w)`. -/
noncomputable def seqGridLoBaseEdge {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) {m_l1 : ℕ}
    (P : Finset (Fin n × Fin n)) (w : Fin m_l1 → SeqGridWit n L_idx m₁) :
    Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
  (P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win)).image
      (fun u => if h : u.1 ∈ seqGridActiveOpen spec st₀ A_win then loPtCoord spec st₀ m₁ A_win false u.1 h else
        loThinCoord spec st₀ m₁ A_win u.1) ∪
  ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e))).image
      (fun e => if h : seqGridWitActive spec st₀ A_win (w e) then loWitCoord spec st₀ m₁ A_win false (w e) h else
        match w e with
        | Sum.inl u => loThinCoord spec st₀ m₁ A_win u
        | Sum.inr tl => seqGridLoEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl (Sum.inl tl))))

lemma seqGridLoBaseEdge_card_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (m₁ : ℕ) (A_win : Finset C) {m_l1 : ℕ}
    (P : Finset (Fin n × Fin n)) (w : Fin m_l1 → SeqGridWit n L_idx m₁) :
    (seqGridLoBaseEdge spec st₀ m₁ A_win P w).card ≤ P.card + m_l1 := by
  unfold seqGridLoBaseEdge
  calc _ ≤ ((P.attach.filter _).image _).card + ((Finset.univ.filter _).image _).card := Finset.card_union_le _ _
    _ ≤ (P.attach.filter _).card + (Finset.univ.filter _).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ P.attach.card + (Finset.univ : Finset (Fin m_l1)).card :=
          Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    _ = P.card + m_l1 := by simp

theorem prod_seqGridLoBaseEdge_eq {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq C]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 : ℕ} {P : Finset (Fin n × Fin n)} {w : Fin m_l1 → SeqGridWit n L_idx m₁}
    (hPAct : ∀ u ∈ P, u ∈ seqGridActiveOpen spec st₀ A_win)
    (hWAct : ∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (w e)) :
    (∏ u ∈ P, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) =
    ∏ i ∈ seqGridLoBaseEdge spec st₀ m₁ A_win P w, bitReal (seqGridPiLoFin s i) := by
  have hLeft : (∏ u ∈ P, bitReal (seqGridPtLo s u)) =
      ∏ i ∈ (P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win)).image
        (fun u => if h : u.1 ∈ seqGridActiveOpen spec st₀ A_win then loPtCoord spec st₀ m₁ A_win false u.1 h else
          loThinCoord spec st₀ m₁ A_win u.1),
        bitReal (seqGridPiLoFin s i) := by
    rw [← prod_bitReal_eq_prod_image]
    have hFilt : P.attach.filter (fun u => u.1 ∈ seqGridActiveOpen spec st₀ A_win) = P.attach :=
      Finset.filter_true_of_mem fun u _ => hPAct u.1 u.2
    rw [hFilt]
    conv_lhs => rw [← Finset.prod_attach P (fun u => bitReal (seqGridPtLo s u))]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hu := hPAct u.1 u.2
    simp only [hu, ↓reduceDIte]
    exact bitReal_seqGridPtLo_eq_coord hDisj s hu
  have hRight : (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) =
      ∏ i ∈ ((Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e))).image
        (fun e => if h : seqGridWitActive spec st₀ A_win (w e) then loWitCoord spec st₀ m₁ A_win false (w e) h else
          match w e with
          | Sum.inl u => loThinCoord spec st₀ m₁ A_win u
          | Sum.inr tl => seqGridLoEquivFin spec st₀ m₁ A_win (Sum.inr (Sum.inl (Sum.inl tl)))),
        bitReal (seqGridPiLoFin s i) := by
    rw [← prod_bitReal_eq_prod_image]
    have hFilt : (Finset.univ : Finset (Fin m_l1)).filter (fun e => seqGridWitActive spec st₀ A_win (w e)) = Finset.univ :=
      Finset.filter_true_of_mem fun e _ => hWAct e
    rw [hFilt]
    refine Finset.prod_congr rfl fun e _ => ?_
    have he := hWAct e
    simp only [he, ↓reduceDIte]
    exact bitReal_seqGridWitLo_eq_coord hDisj s he
  rw [hLeft, hRight, prod_bitReal_mul_eq_prod_union]
  rfl

/-! ### 4. Exact Upper 3-Polynomial & Lower 7-Polynomial Compilers on `SeqGridSample` -/

/-- **EXACT UPPER `HypergraphPoly` COMPILER (`compile_seqGrid_upper_polys`)**:
    Given ANY upper microscopic configuration family `(Base, wt, placedNewPts, reqLine1, exclPts)`
    (plus an optional promotion monomial family `(I_prom, wt_prom, edge_prom)` for `t₀ > 0`),
    produces genuine `(H_hi : Fin 3 → ..., w_hi : Fin 3 → ...)` on `Fin (card SeqGridHiIdx)` with
    exact `partialExpect` identities, degree bounds, and deterministic upper sandwich! -/
theorem compile_seqGrid_upper_polys
    {n : ℕ} {C L_idx Cfg PromIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq PromIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 d_base : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_base)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_prom : Finset PromIdx) (wt_prom : PromIdx → ℝ) (hwt_prom : ∀ a ∈ I_prom, 0 ≤ wt_prom a)
    (edge_prom : PromIdx → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))))
    (hDegProm : ∀ a ∈ I_prom, (edge_prom a).card ≤ d_base) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : Cfg × (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_dist := (Base.sigma fun f => distinctWitTuples (candWit f)).filter (fun fw => pairAct (fw.1, fw.2))
    let I_diag := (Base.sigma fun f => (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w)).filter
      (fun fw => pairAct (fw.1, fw.2))
    let edgeFW : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) →
        Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) :=
      fun fw => seqGridHiEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    let H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))) :=
      ![I_dist.image edgeFW, I_diag.image edgeFW, I_prom.image edge_prom]
    let w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ :=
      ![fun e => ∑ fw ∈ I_dist.filter (fun fw => edgeFW fw = e), wt fw.1,
        fun e => ∑ fw ∈ I_diag.filter (fun fw => edgeFW fw = e), wt fw.1,
        fun e => ∑ a ∈ I_prom.filter (fun a => edge_prom a = e), wt_prom a]
    (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧
    (∀ j, ∀ e ∈ H_hi j, e.card ≤ d_base) ∧
    (∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ) A,
      partialExpect pHi (H_hi 0) (w_hi 0) A =
        ∑ fw ∈ I_dist.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ∧
    (∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ) A,
      partialExpect pHi (H_hi 1) (w_hi 1) A =
        ∑ fw ∈ I_diag.filter (fun fw => A ⊆ edgeFW fw), wt fw.1 * ∏ i ∈ edgeFW fw \ A, pHi i) ∧
    (∀ (pHi : Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)) → ℝ) A,
      partialExpect pHi (H_hi 2) (w_hi 2) A =
        ∑ a ∈ I_prom.filter (fun a => A ⊆ edge_prom a), wt_prom a * ∏ i ∈ edge_prom a \ A, pHi i) ∧
    (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
      let actHi : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
        (∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) *
        (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e)))
      (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f), wt f * actHi f w) =
        hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) ∧
      (∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w), wt f * actHi f w) =
        hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) ∧
      (∑ a ∈ I_prom, wt_prom a * ∏ i ∈ edge_prom a, bitReal (seqGridPiHiFin s i)) =
        hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) := by
  intro candWit pairAct I_dist I_diag edgeFW H_hi w_hi
  have h0 := sum_weighted_edge_eq_hypergraphPoly I_dist (fun fw => wt fw.1) edgeFW
  have h1 := sum_weighted_edge_eq_hypergraphPoly I_diag (fun fw => wt fw.1) edgeFW
  have h2 := sum_weighted_edge_eq_hypergraphPoly I_prom wt_prom edge_prom
  have hZeroNotAct : ∀ (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
      (f : Cfg) (w : Fin m_l1 → SeqGridWit n L_idx m₁), ¬ pairAct (f, w) →
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtHi s u)) *
      (∏ e : Fin m_l1, bitReal (seqGridWitHi s (w e))) = 0 := by
    intro s f w hNot
    dsimp only [pairAct] at hNot
    by_cases hP : ∀ u ∈ placedNewPts f, u ∈ seqGridActiveOpen spec st₀ A_win
    · have hW : ¬ ∀ e, seqGridWitActive spec st₀ A_win (w e) := fun hw => hNot ⟨hP, hw⟩
      push Not at hW; rcases hW with ⟨e, he⟩
      have hZ : ∏ e' : Fin m_l1, bitReal (seqGridWitHi s (w e')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by rw [seqGridWitHi_eq_false_of_not_active s he]; rfl)
      rw [hZ, mul_zero]
    · push Not at hP; rcases hP with ⟨u, huP, huNot⟩
      have hZ : ∏ u' ∈ placedNewPts f, bitReal (seqGridPtHi s u') = 0 :=
        Finset.prod_eq_zero huP (by rw [seqGridPtHi_eq_false_of_notMem_activeOpen s huNot]; rfl)
      rw [hZ, zero_mul]
  refine ⟨?_, ?_, h0.2.1, h1.2.1, h2.2.1, ?_⟩
  · intro j
    fin_cases j
    · exact h0.2.2.1 fun fw hfw => hwt fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    · exact h1.2.2.1 fun fw hfw => hwt fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    · exact h2.2.2.1 hwt_prom
  · intro j
    fin_cases j
    · exact h0.2.2.2 d_base fun fw hfw =>
        le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _)
          (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1)
    · exact h1.2.2.2 d_base fun fw hfw =>
        le_trans (seqGridHiEdge_card_le spec st₀ m₁ A_win _ _)
          (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1)
    · exact h2.2.2.2 d_base hDegProm
  · intro s actHi
    refine ⟨?_, ?_, h2.1 (seqGridPiHiFin s)⟩
    · change _ = hypergraphPoly (I_dist.image edgeFW) (fun e => ∑ fw ∈ I_dist.filter (fun fw => edgeFW fw = e), wt fw.1) (seqGridPiHiFin s)
      rw [← h0.1 (seqGridPiHiFin s)]
      have hSig : (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f), wt f * actHi f w) =
          ∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)), wt fw.1 * actHi fw.1 fw.2 :=
        (Finset.sum_sigma Base (fun f => distinctWitTuples (candWit f)) (fun fw => wt fw.1 * actHi fw.1 fw.2)).symm
      rw [hSig]
      have hFiltEq : (∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)), wt fw.1 * actHi fw.1 fw.2) =
          ∑ fw ∈ I_dist, wt fw.1 * actHi fw.1 fw.2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
        have hNA : ¬ pairAct (fw.1, fw.2) := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
        dsimp only [actHi]; rw [hZeroNotAct s fw.1 fw.2 hNA, mul_zero]
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun fw hfw => ?_
      rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
      congr 1; exact prod_seqGridHiEdge_eq hDisj s hP hW
    · change _ = hypergraphPoly (I_diag.image edgeFW) (fun e => ∑ fw ∈ I_diag.filter (fun fw => edgeFW fw = e), wt fw.1) (seqGridPiHiFin s)
      rw [← h1.1 (seqGridPiHiFin s)]
      have hSig : (∑ f ∈ Base, ∑ w ∈ (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w), wt f * actHi f w) =
          ∑ fw ∈ Base.sigma (fun f => (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w)), wt fw.1 * actHi fw.1 fw.2 :=
        (Finset.sum_sigma Base (fun f => (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w))
          (fun fw => wt fw.1 * actHi fw.1 fw.2)).symm
      rw [hSig]
      have hFiltEq : (∑ fw ∈ Base.sigma (fun f => (Fintype.piFinset (candWit f)).filter (fun w => ¬ Function.Injective w)), wt fw.1 * actHi fw.1 fw.2) =
          ∑ fw ∈ I_diag, wt fw.1 * actHi fw.1 fw.2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
        have hNA : ¬ pairAct (fw.1, fw.2) := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
        dsimp only [actHi]; rw [hZeroNotAct s fw.1 fw.2 hNA, mul_zero]
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun fw hfw => ?_
      rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
      congr 1; exact prod_seqGridHiEdge_eq hDisj s hP hW

/-- **EXACT LOWER `(K_loss + 1)`-POLYNOMIAL COMPILER (`compile_seqGrid_lower_base_and_losses`)**:
    Compiles `Y_-^{dist}` (`j = 0`) AND ANY `K_loss` nonnegative weighted-edge loss families
    `(I_loss j, wt_loss j, edge_loss j)` (obtained by splitting `lossD1..lossD5` via
    `bitReal_seqGridPtHi_le_lo_split`, `bitReal_seqGridWitHi_le_lo_split`, and
    `bitReal_seqGridThinHi_eq_coord`!) directly into `(H_lo : Fin (K_loss + 1) → ..., w_lo)`! -/
theorem compile_seqGrid_lower_base_and_losses
    {n : ℕ} {C L_idx Cfg LossIdx : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx]
    [DecidableEq Cfg] [DecidableEq LossIdx]
    (spec : ThreeBandSpec n C L_idx) (st₀ : FullProcessState n L_idx)
    (R_rej k₀ m₁ mFull : ℕ) (A_win : Finset C)
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    (L_lo L_mid : {c : C // c ∈ A_win} → ℕ)
    {m_l1 K_loss d_max : ℕ}
    (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (hCardP : ∀ f ∈ Base, (placedNewPts f).card + m_l1 ≤ d_max)
    (reqLine1 : Cfg → Fin m_l1 → L_idx)
    (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (I_loss : Fin K_loss → Finset LossIdx)
    (wt_loss : Fin K_loss → LossIdx → ℝ)
    (hwt_loss : ∀ j, ∀ a ∈ I_loss j, 0 ≤ wt_loss j a)
    (edge_loss : Fin K_loss → LossIdx → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))))
    (hDegLoss : ∀ j, ∀ a ∈ I_loss j, (edge_loss j a).card ≤ d_max) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : Cfg × (Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter (fun fw => pairAct (fw.1, fw.2))
    let edgeBase : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun fw => seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2
    let H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))) :=
      Fin.cons (I_base.image edgeBase) (fun j => (I_loss j).image (edge_loss j))
    let w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ :=
      Fin.cons
        (fun e => ∑ fw ∈ I_base.filter (fun fw => edgeBase fw = e), wt fw.1)
        (fun j e => ∑ a ∈ (I_loss j).filter (fun a => edge_loss j a = e), wt_loss j a)
    (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧
    (∀ j, ∀ e ∈ H_lo j, e.card ≤ d_max) ∧
    (∀ (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ) A,
      partialExpect pLo (H_lo 0) (w_lo 0) A =
        ∑ fw ∈ I_base.filter (fun fw => A ⊆ edgeBase fw), wt fw.1 * ∏ i ∈ edgeBase fw \ A, pLo i) ∧
    (∀ (j : Fin K_loss) (pLo : Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)) → ℝ) A,
      partialExpect pLo (H_lo j.succ) (w_lo j.succ) A =
        ∑ a ∈ (I_loss j).filter (fun a => A ⊆ edge_loss j a), wt_loss j a * ∏ i ∈ edge_loss j a \ A, pLo i) ∧
    (∀ s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid,
      let actLo : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → ℝ := fun f w =>
        (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
        (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))
      (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f), wt f * actLo f w) =
        hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) ∧
      (∀ j : Fin K_loss,
        (∑ a ∈ I_loss j, wt_loss j a * ∏ i ∈ edge_loss j a, bitReal (seqGridPiLoFin s i)) =
          hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s))) := by
  intro candWit pairAct I_base edgeBase H_lo w_lo
  have hBase := sum_weighted_edge_eq_hypergraphPoly I_base (fun fw => wt fw.1) edgeBase
  have hLoss := fun j : Fin K_loss => sum_weighted_edge_eq_hypergraphPoly (I_loss j) (wt_loss j) (edge_loss j)
  have hZeroNotAct : ∀ (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
      (f : Cfg) (w : Fin m_l1 → SeqGridWit n L_idx m₁), ¬ pairAct (f, w) →
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) *
      (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) = 0 := by
    intro s f w hNot
    dsimp only [pairAct] at hNot
    by_cases hP : ∀ u ∈ placedNewPts f, u ∈ seqGridActiveOpen spec st₀ A_win
    · have hW : ¬ ∀ e, seqGridWitActive spec st₀ A_win (w e) := fun hw => hNot ⟨hP, hw⟩
      push Not at hW; rcases hW with ⟨e, he⟩
      have hZ : ∏ e' : Fin m_l1, bitReal (seqGridWitLo s (w e')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by rw [seqGridWitLo_eq_false_of_not_active s he]; rfl)
      rw [hZ, mul_zero]
    · push Not at hP; rcases hP with ⟨u, huP, huNot⟩
      have hZ : ∏ u' ∈ placedNewPts f, bitReal (seqGridPtLo s u') = 0 :=
        Finset.prod_eq_zero huP (by rw [seqGridPtLo_eq_false_of_notMem_activeOpen s huNot]; rfl)
      rw [hZ, zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact hBase.2.2.1 fun fw hfw => hwt fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
    · intro j'; exact (hLoss j').2.2.1 (hwt_loss j')
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact hBase.2.2.2 d_max fun fw hfw =>
        le_trans (seqGridLoBaseEdge_card_le spec st₀ m₁ A_win _ _)
          (hCardP fw.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1)
    · intro j'; exact (hLoss j').2.2.2 d_max (hDegLoss j')
  · intro pLo A; simpa [H_lo, w_lo] using hBase.2.1 pLo A
  · intro j pLo A; simpa [H_lo, w_lo] using (hLoss j).2.1 pLo A
  · intro s actLo
    refine ⟨?_, fun j => by simpa [H_lo, w_lo] using (hLoss j).1 (seqGridPiLoFin s)⟩
    change _ = hypergraphPoly (I_base.image edgeBase) (fun e => ∑ fw ∈ I_base.filter (fun fw => edgeBase fw = e), wt fw.1) (seqGridPiLoFin s)
    rw [← hBase.1 (seqGridPiLoFin s)]
    have hSig : (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f), wt f * actLo f w) =
        ∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)), wt fw.1 * actLo fw.1 fw.2 :=
      (Finset.sum_sigma Base (fun f => distinctWitTuples (candWit f)) (fun fw => wt fw.1 * actLo fw.1 fw.2)).symm
    rw [hSig]
    have hFiltEq : (∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)), wt fw.1 * actLo fw.1 fw.2) =
        ∑ fw ∈ I_base, wt fw.1 * actLo fw.1 fw.2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
      have hNA : ¬ pairAct (fw.1, fw.2) := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
      dsimp only [actLo]; rw [hZeroNotAct s fw.1 fw.2 hNA, mul_zero]
    rw [hFiltEq]
    refine Finset.sum_congr rfl fun fw hfw => ?_
    rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
    congr 1; exact prod_seqGridLoBaseEdge_eq hDisj s hP hW

/-! ### 5. Exact Independent-Split Loss Majorants for `lossD1..lossD5` -/

set_option maxHeartbeats 800000 in
/-- Monomial upper bound for `lossD1` (thinning on `openPts f ∪ mustPts f w`):
    exact `SeqGridLoIdx` monomials adding `loThinCoord p` to `seqGridLoBaseEdge`! -/
theorem lossD1_eq_compiled_sum
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx] [DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 : ℕ} (Base : Finset Cfg) (wt : Cfg → ℝ)
    (placedNewPts openPts : Cfg → Finset (Fin n × Fin n))
    (reqLine1 : Cfg → Fin m_l1 → L_idx) (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n)) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let mustPts : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (Fin n × Fin n) :=
      fun f w => placedNewPts f ∪ realWitPts seqGridWitRealPt w
    let pairAct : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter pairAct
    let I_D1 := I_base.sigma fun fw => openPts fw.1 ∪ mustPts fw.1 fw.2
    let edgeD1 : (Σ _ : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁), Fin n × Fin n) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x => insert (loThinCoord spec st₀ m₁ A_win x.2) (seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
    (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
      wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
      (∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p))) =
    ∑ x ∈ I_D1, wt x.1.1 * ∏ i ∈ edgeD1 x, bitReal (seqGridPiLoFin s i) := by
  intro candWit mustPts pairAct I_base I_D1 edgeD1
  have hZeroNotAct : ∀ (f : Cfg) (w : Fin m_l1 → SeqGridWit n L_idx m₁), ¬ pairAct ⟨f, w⟩ →
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) = 0 := by
    intro f w hNot
    dsimp only [pairAct] at hNot
    by_cases hP : ∀ u ∈ placedNewPts f, u ∈ seqGridActiveOpen spec st₀ A_win
    · have hW : ¬ ∀ e, seqGridWitActive spec st₀ A_win (w e) := fun hw => hNot ⟨hP, hw⟩
      push Not at hW; rcases hW with ⟨e, he⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [seqGridWitLo_eq_false_of_not_active s he]; rfl), mul_zero]
    · push Not at hP; rcases hP with ⟨u, huP, huNot⟩
      rw [Finset.prod_eq_zero huP (by rw [seqGridPtLo_eq_false_of_notMem_activeOpen s huNot]; rfl), zero_mul]
  calc (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ p ∈ openPts f ∪ mustPts f w, bitReal (seqGridThinHi s p)))
      = ∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)),
          wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
          (∑ p ∈ openPts fw.1 ∪ mustPts fw.1 fw.2, bitReal (seqGridThinHi s p)) :=
        (Finset.sum_sigma Base (fun f => distinctWitTuples (candWit f)) (fun fw =>
          wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
          (∑ p ∈ openPts fw.1 ∪ mustPts fw.1 fw.2, bitReal (seqGridThinHi s p)))).symm
    _ = ∑ fw ∈ I_base,
          wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
          (∑ p ∈ openPts fw.1 ∪ mustPts fw.1 fw.2, bitReal (seqGridThinHi s p)) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
        have hNA : ¬ pairAct fw := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
        rw [hZeroNotAct fw.1 fw.2 hNA, mul_zero, zero_mul]
    _ = ∑ fw ∈ I_base, ∑ p ∈ openPts fw.1 ∪ mustPts fw.1 fw.2,
          wt fw.1 * (∏ i ∈ edgeD1 ⟨fw, p⟩, bitReal (seqGridPiLoFin s i)) := by
        refine Finset.sum_congr rfl fun fw hfw => ?_
        rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc, prod_seqGridLoBaseEdge_eq hDisj s hP hW, bitReal_seqGridThinHi_eq_coord s p]
        congr 1
        have hUnion : ({loThinCoord spec st₀ m₁ A_win p} : Finset _) ∪
            seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 = edgeD1 ⟨fw, p⟩ := by
          ext i; simp [edgeD1]
        rw [← hUnion, ← prod_bitReal_mul_eq_prod_union, Finset.prod_singleton, mul_comm]
    _ = ∑ x ∈ I_D1, wt x.1.1 * ∏ i ∈ edgeD1 x, bitReal (seqGridPiLoFin s i) :=
        (Finset.sum_sigma I_base (fun fw => openPts fw.1 ∪ mustPts fw.1 fw.2)
          (fun x => wt x.1.1 * ∏ i ∈ edgeD1 x, bitReal (seqGridPiLoFin s i))).symm

/-- Generic single-extra-witness independent split (`bitReal (witHi u) ≤ bitReal (witLo u) + bitReal (witDel u)`):
    covers `lossD2_one`, `lossD2_zero`, `lossD3` (old-new), and `lossD5` in ONE reusable theorem! -/
theorem loss_singleWit_le_compiled_sum
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx] [DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 : ℕ} (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (reqLine1 : Cfg → Fin m_l1 → L_idx) (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (extraWits : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) → Finset (SeqGridWit n L_idx m₁)) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter pairAct
    let I_ext := I_base.sigma fun fw =>
      ((extraWits fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool)
    let edgeExt : (Σ _ : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁), SeqGridWit n L_idx m₁ × Bool) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x =>
        (if h : seqGridWitActive spec st₀ A_win x.2.1 then
          {loWitCoord spec st₀ m₁ A_win x.2.2 x.2.1 h}
        else ∅) ∪ seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2
    (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
      wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
      (∑ u ∈ extraWits f w, bitReal (seqGridWitHi s u))) ≤
    ∑ x ∈ I_ext, wt x.1.1 * ∏ i ∈ edgeExt x, bitReal (seqGridPiLoFin s i) := by
  intro candWit pairAct I_base I_ext edgeExt
  have hZeroNotAct : ∀ (f : Cfg) (w : Fin m_l1 → SeqGridWit n L_idx m₁), ¬ pairAct ⟨f, w⟩ →
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) = 0 := by
    intro f w hNot
    dsimp only [pairAct] at hNot
    by_cases hP : ∀ u ∈ placedNewPts f, u ∈ seqGridActiveOpen spec st₀ A_win
    · have hW : ¬ ∀ e, seqGridWitActive spec st₀ A_win (w e) := fun hw => hNot ⟨hP, hw⟩
      push Not at hW; rcases hW with ⟨e, he⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [seqGridWitLo_eq_false_of_not_active s he]; rfl), mul_zero]
    · push Not at hP; rcases hP with ⟨u, huP, huNot⟩
      rw [Finset.prod_eq_zero huP (by rw [seqGridPtLo_eq_false_of_notMem_activeOpen s huNot]; rfl), zero_mul]
  calc (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (∑ u ∈ extraWits f w, bitReal (seqGridWitHi s u)))
      = ∑ fw ∈ I_base,
          wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
          (∑ u ∈ (extraWits fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win), bitReal (seqGridWitHi s u)) := by
        have hSig : (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
              wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
              (∑ u ∈ extraWits f w, bitReal (seqGridWitHi s u))) =
            ∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)),
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (∑ u ∈ extraWits fw.1 fw.2, bitReal (seqGridWitHi s u)) :=
          (Finset.sum_sigma Base (fun f => distinctWitTuples (candWit f)) (fun fw =>
            wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
            (∑ u ∈ extraWits fw.1 fw.2, bitReal (seqGridWitHi s u)))).symm
        rw [hSig]
        have hDrop : (∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)),
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (∑ u ∈ extraWits fw.1 fw.2, bitReal (seqGridWitHi s u))) =
            ∑ fw ∈ I_base,
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (∑ u ∈ extraWits fw.1 fw.2, bitReal (seqGridWitHi s u)) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
          have hNA : ¬ pairAct fw := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
          rw [hZeroNotAct fw.1 fw.2 hNA, mul_zero, zero_mul]
        rw [hDrop]
        refine Finset.sum_congr rfl fun fw _ => ?_
        congr 1; symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hNot => ?_
        have hNA : ¬ seqGridWitActive spec st₀ A_win u := fun hA => hNot (Finset.mem_filter.mpr ⟨hu, hA⟩)
        rw [seqGridWitHi_eq_false_of_not_active s hNA]; rfl
    _ ≤ ∑ fw ∈ I_base, ∑ ub ∈ ((extraWits fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool),
          wt fw.1 * ∏ i ∈ edgeExt ⟨fw, ub⟩, bitReal (seqGridPiLoFin s i) := by
        refine Finset.sum_le_sum fun fw hfw => ?_
        have hfwB : fw.1 ∈ Base := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have huAct : seqGridWitActive spec st₀ A_win u := (Finset.mem_filter.mp hu).2
        have hBaseNN : 0 ≤ wt fw.1 * ((∏ u' ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u')) *
            (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) :=
          mul_nonneg (hwt fw.1 hfwB) (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
            (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
        have hSplit := mul_le_mul_of_nonneg_left (bitReal_seqGridWitHi_le_lo_split hDisj s huAct) hBaseNN
        refine le_trans hSplit ?_
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
        rw [mul_assoc, prod_seqGridLoBaseEdge_eq hDisj s hP hW]
        congr 1
        have hEd : edgeExt ⟨fw, (u, b)⟩ =
            {loWitCoord spec st₀ m₁ A_win b u huAct} ∪
              seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2 := by
          dsimp only [edgeExt]; rw [dif_pos huAct]
        rw [hEd, ← prod_bitReal_mul_eq_prod_union, Finset.prod_singleton, mul_comm]
    _ = ∑ x ∈ I_ext, wt x.1.1 * ∏ i ∈ edgeExt x, bitReal (seqGridPiLoFin s i) :=
        (Finset.sum_sigma I_base
          (fun fw => ((extraWits fw.1 fw.2).filter (seqGridWitActive spec st₀ A_win)) ×ˢ (Finset.univ : Finset Bool))
          (fun x => wt x.1.1 * ∏ i ∈ edgeExt x, bitReal (seqGridPiLoFin s i))).symm

/-- Generic double-extra-witness independent split (`bitReal (witHi w₁) * bitReal (witHi w₂)`):
    covers `lossD2_rej` and `lossD4` (new-new collisions) in ONE reusable theorem! -/
theorem loss_doubleWit_le_compiled_sum
    {n : ℕ} {C L_idx Cfg : Type*} [Fintype L_idx] [DecidableEq C] [DecidableEq L_idx] [DecidableEq Cfg]
    {spec : ThreeBandSpec n C L_idx} {st₀ : FullProcessState n L_idx}
    {R_rej k₀ m₁ mFull : ℕ} {A_win : Finset C}
    (hDisj : ∀ c₁ ∈ A_win, ∀ c₂ ∈ A_win, c₁ ≠ c₂ → Disjoint (spec.cellPts c₁) (spec.cellPts c₂))
    {L_lo L_mid : {c : C // c ∈ A_win} → ℕ}
    (s : SeqGridSample spec st₀ R_rej k₀ m₁ mFull A_win L_lo L_mid)
    {m_l1 : ℕ} (Base : Finset Cfg) (wt : Cfg → ℝ) (hwt : ∀ f ∈ Base, 0 ≤ wt f)
    (placedNewPts : Cfg → Finset (Fin n × Fin n))
    (reqLine1 : Cfg → Fin m_l1 → L_idx) (exclPts : Cfg → Fin m_l1 → Finset (Fin n × Fin n))
    (extraPairs : Cfg → (Fin m_l1 → SeqGridWit n L_idx m₁) →
      Finset (SeqGridWit n L_idx m₁ × SeqGridWit n L_idx m₁))
    (scaleC : ℝ) (hScale0 : 0 ≤ scaleC) :
    let candWit : Cfg → Fin m_l1 → Finset (SeqGridWit n L_idx m₁) :=
      fun f e => seqGridCandWit spec st₀ m₁ (reqLine1 f e) (exclPts f e)
    let pairAct : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁) → Prop := fun fw =>
      (∀ u ∈ placedNewPts fw.1, u ∈ seqGridActiveOpen spec st₀ A_win) ∧
      (∀ e : Fin m_l1, seqGridWitActive spec st₀ A_win (fw.2 e))
    let I_base := (Base.sigma fun f => distinctWitTuples (candWit f)).filter pairAct
    let I_dbl := I_base.sigma fun fw =>
      ((extraPairs fw.1 fw.2).filter fun pr =>
        seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
    let edgeDbl :
        (Σ _ : (Σ _ : Cfg, Fin m_l1 → SeqGridWit n L_idx m₁),
          (SeqGridWit n L_idx m₁ × SeqGridWit n L_idx m₁) × (Bool × Bool)) →
        Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) :=
      fun x =>
        (if h1 : seqGridWitActive spec st₀ A_win x.2.1.1 then
          {loWitCoord spec st₀ m₁ A_win x.2.2.1 x.2.1.1 h1} else ∅) ∪
        ((if h2 : seqGridWitActive spec st₀ A_win x.2.1.2 then
          {loWitCoord spec st₀ m₁ A_win x.2.2.2 x.2.1.2 h2} else ∅) ∪
        seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts x.1.1) x.1.2)
    (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
      wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
      (scaleC * ∑ pr ∈ extraPairs f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) ≤
    ∑ x ∈ I_dbl, (scaleC * wt x.1.1) * ∏ i ∈ edgeDbl x, bitReal (seqGridPiLoFin s i) := by
  intro candWit pairAct I_base I_dbl edgeDbl
  have hZeroNotAct : ∀ (f : Cfg) (w : Fin m_l1 → SeqGridWit n L_idx m₁), ¬ pairAct ⟨f, w⟩ →
      (∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e))) = 0 := by
    intro f w hNot
    dsimp only [pairAct] at hNot
    by_cases hP : ∀ u ∈ placedNewPts f, u ∈ seqGridActiveOpen spec st₀ A_win
    · have hW : ¬ ∀ e, seqGridWitActive spec st₀ A_win (w e) := fun hw => hNot ⟨hP, hw⟩
      push Not at hW; rcases hW with ⟨e, he⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [seqGridWitLo_eq_false_of_not_active s he]; rfl), mul_zero]
    · push Not at hP; rcases hP with ⟨u, huP, huNot⟩
      rw [Finset.prod_eq_zero huP (by rw [seqGridPtLo_eq_false_of_notMem_activeOpen s huNot]; rfl), zero_mul]
  calc (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
          wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
          (scaleC * ∑ pr ∈ extraPairs f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)))
      = ∑ fw ∈ I_base,
          (scaleC * wt fw.1) * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
          (∑ pr ∈ (extraPairs fw.1 fw.2).filter (fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2),
            bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := by
        have hSig : (∑ f ∈ Base, ∑ w ∈ distinctWitTuples (candWit f),
              wt f * ((∏ u ∈ placedNewPts f, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (w e)))) *
              (scaleC * ∑ pr ∈ extraPairs f w, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) =
            ∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)),
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (scaleC * ∑ pr ∈ extraPairs fw.1 fw.2, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) :=
          (Finset.sum_sigma Base (fun f => distinctWitTuples (candWit f)) (fun fw =>
            wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
            (scaleC * ∑ pr ∈ extraPairs fw.1 fw.2, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)))).symm
        rw [hSig]
        have hDrop : (∑ fw ∈ Base.sigma (fun f => distinctWitTuples (candWit f)),
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (scaleC * ∑ pr ∈ extraPairs fw.1 fw.2, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2))) =
            ∑ fw ∈ I_base,
              wt fw.1 * ((∏ u ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u)) * (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) *
              (scaleC * ∑ pr ∈ extraPairs fw.1 fw.2, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun fw hfw hNot => ?_
          have hNA : ¬ pairAct fw := fun hA => hNot (Finset.mem_filter.mpr ⟨hfw, hA⟩)
          rw [hZeroNotAct fw.1 fw.2 hNA, mul_zero, zero_mul]
        rw [hDrop]
        refine Finset.sum_congr rfl fun fw _ => ?_
        have hFilt : (∑ pr ∈ extraPairs fw.1 fw.2, bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)) =
            ∑ pr ∈ (extraPairs fw.1 fw.2).filter (fun pr => seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2),
              bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun pr hpr hNot => ?_
          have hNA : ¬ (seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) :=
            fun hA => hNot (Finset.mem_filter.mpr ⟨hpr, hA⟩)
          by_cases h1 : seqGridWitActive spec st₀ A_win pr.1
          · have h2 : ¬ seqGridWitActive spec st₀ A_win pr.2 := fun h => hNA ⟨h1, h⟩
            rw [seqGridWitHi_eq_false_of_not_active s h2]; simp [bitReal]
          · rw [seqGridWitHi_eq_false_of_not_active s h1]; simp [bitReal]
        rw [hFilt]; ring
    _ ≤ ∑ fw ∈ I_base, ∑ prb ∈ ((extraPairs fw.1 fw.2).filter fun pr =>
            seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ
            ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)),
          (scaleC * wt fw.1) * ∏ i ∈ edgeDbl ⟨fw, prb⟩, bitReal (seqGridPiLoFin s i) := by
        refine Finset.sum_le_sum fun fw hfw => ?_
        have hfwB : fw.1 ∈ Base := (Finset.mem_sigma.mp (Finset.mem_filter.mp hfw).1).1
        rcases (Finset.mem_filter.mp hfw).2 with ⟨hP, hW⟩
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum fun pr hpr => ?_
        rcases (Finset.mem_filter.mp hpr).2 with ⟨h1, h2⟩
        have hBaseNN : 0 ≤ (scaleC * wt fw.1) * ((∏ u' ∈ placedNewPts fw.1, bitReal (seqGridPtLo s u')) *
            (∏ e : Fin m_l1, bitReal (seqGridWitLo s (fw.2 e)))) :=
          mul_nonneg (mul_nonneg hScale0 (hwt fw.1 hfwB))
            (mul_nonneg (Finset.prod_nonneg fun _ _ => bitReal_nonneg _)
              (Finset.prod_nonneg fun _ _ => bitReal_nonneg _))
        have hProdLe : bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2) ≤
            ∑ bb ∈ (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool),
              bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win bb.1 pr.1 h1)) *
              bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win bb.2 pr.2 h2)) := by
          have hS1 := bitReal_seqGridWitHi_le_lo_split hDisj s h1
          have hS2 := bitReal_seqGridWitHi_le_lo_split hDisj s h2
          calc bitReal (seqGridWitHi s pr.1) * bitReal (seqGridWitHi s pr.2)
              ≤ (∑ b₁ : Bool, bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win b₁ pr.1 h1))) *
                (∑ b₂ : Bool, bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win b₂ pr.2 h2))) :=
                mul_le_mul hS1 hS2 (bitReal_nonneg _) (Finset.sum_nonneg fun _ _ => bitReal_nonneg _)
            _ = ∑ bb ∈ (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool),
                  bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win bb.1 pr.1 h1)) *
                  bitReal (seqGridPiLoFin s (loWitCoord spec st₀ m₁ A_win bb.2 pr.2 h2)) := by
                rw [Finset.sum_product, Finset.sum_mul_sum]
        refine le_trans (mul_le_mul_of_nonneg_left hProdLe hBaseNN) ?_
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun bb _ => ?_)
        rw [mul_assoc, prod_seqGridLoBaseEdge_eq hDisj s hP hW]
        congr 1
        have hEd : edgeDbl ⟨fw, (pr, bb)⟩ =
            {loWitCoord spec st₀ m₁ A_win bb.1 pr.1 h1} ∪
            ({loWitCoord spec st₀ m₁ A_win bb.2 pr.2 h2} ∪
              seqGridLoBaseEdge spec st₀ m₁ A_win (placedNewPts fw.1) fw.2) := by
          dsimp only [edgeDbl]; rw [dif_pos h1, dif_pos h2]
        rw [hEd, ← prod_bitReal_mul_eq_prod_union, ← prod_bitReal_mul_eq_prod_union,
            Finset.prod_singleton, Finset.prod_singleton]
        ring
    _ = ∑ x ∈ I_dbl, (scaleC * wt x.1.1) * ∏ i ∈ edgeDbl x, bitReal (seqGridPiLoFin s i) :=
        (Finset.sum_sigma I_base
          (fun fw => ((extraPairs fw.1 fw.2).filter fun pr =>
            seqGridWitActive spec st₀ A_win pr.1 ∧ seqGridWitActive spec st₀ A_win pr.2) ×ˢ
            ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)))
          (fun x => (scaleC * wt x.1.1) * ∏ i ∈ edgeDbl x, bitReal (seqGridPiLoFin s i))).symm

end NoThreeInLine.Closure
