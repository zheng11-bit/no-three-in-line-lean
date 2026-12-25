import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.DEM.Ensembles
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteConWindowBridge
import NoThreeInLine.Closure.ConcreteGloRSAndDrift

/-!
# Concrete `I_con` 3-Tier Boundary Ensemble (`E_con`), Upper-Envelope Family (`E_con^+`) & Full First-Failure Tail (`ConcreteConEnsembleInst`)

Completes **Step 4 (`I_con`)** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Shared Concrete Band-3 Simple-Path Templates & State-Labeled Realizations (reused by `E_con`, `E_con^+`, and `E_stk`)**:
   - `Band3Region R0 M_dir m_micro`: finite region type in `C_+ ∪ C_sub` (macro cells in `paperRefinedCellFinset R0 M_dir`
     or their `m_micro × m_micro` micro-subcells), automatically `Fintype`;
   - `Band3BdyLineIdx n := (Fin n × Fin n) × (Fin n × Fin n)` with `bdyLinePts` and primitive height `bdyLineHeight`;
   - `Band3PathTemplate R0 M_dir m_micro m`: concrete `m`-triple simple-path template with `2 m + 1` vertex slots,
     placed/open flags (`placedSlots`, `openSlots`), region assignments, and `2^D` Band-1 state signatures `sig`;
   - `IsBand3GeoPath`, `band3GeoRealizations`, `IsBand3StateValid`, and `band3PathCount`: exact discrete counts
     matching Section 5 of the manuscript verbatim;
   - **`isBand3StateValid_iff_microscopic`**: exact equivalence between `IsBand3StateValid` and the
     four microscopic conditions of `ConcreteConWindowBridge.seqGridSample_upper/lower_microscopic_sandwich`!
2. **Concrete 3-Tier `E_con` / `E_con^+` Index Types, Retirement Stopping (`conTierRetireRule`), and Amplifiers**:
   - `ConTierIdx n R0 M_dir m_micro M` (Tier 0 `N_V(v, z)`, Tier 1 `N_line(L₁, z)`, Tier 2 `N_line2(L₁, L₂)`),
     `EconIdx` (`M = M_stk`), and `EconPlusIdx` (`M ∈ [M_aux, M_stk - 1]`);
   - **`conTierRawCount_eq_zero_of_bdyLine_closed`**: proves verbatim Section 5's retirement property that whenever
     a Tier-1/2 boundary line `L_a` closes (`2 ≤ |st.placed ∩ L_a|`) on a `StateInvariant` state,
     `st.openSet ∩ L_a = ∅` and hence `conTierRawCount = 0` identically;
   - Concrete Section 5.2–5.3 amplifiers (`conTierGV`, `conTierFV`, `conTierDeltaV`), activation steps
     (`conTierActStep`), and retired-frozen processes `retiredFrozenPrefProc`.
3. **Generalized Three-Term Upper-Barrier Decomposition & `E_con^+` Freedman Tail (Theorem 8.3)**:
   - `predRealizationCount_threeTerm_decomp`: exact `1_{live} * ((X st' - B') - (X st - B)) = Δin - Δcomp - Δout`
     with `Δin ≥ 0, Δout ≥ 0` for ANY Band-1 state-labeled realization predicate + retirement freezing
     (requiring ZERO worst-case downward cap on `Δout`!);
   - `concretePaperSpecFull_predUpperBarrier_tail`: instantiates `stopped_upperBarrier_freedman_family`
     directly on `concretePaperSpecFull` for `ruleConUpActual`!
4. **Direct `SeqGridSample` → `concretePaperSpecFull_frozenWindow_tail_coupled` Engine (Theorem 8.5)**:
   - `concretePaperSpecFull_seqGrid_frozenWindow_tail`: plugs `SeqGridSample`, `seqGridProbSpace`,
     `seqGridProbSpace_glue_marginal_eq_condPrefix`, `seqGridProbSpace_hi_pad_marginal_eq`,
     `seqGridProbSpace_lo_pad_marginal_eq`, `seqGridFailEvent_prob_le`, and `padHypergraph_preserves_all`
     directly into `ConcreteConDischarge.concretePaperSpecFull_frozenWindow_tail_coupled` —
     eliminating the existential coupling-space construction for ALL frozen windows (`E_con`, `E_stk`, `E_glo`)!
5. **Post-Activation `ruleConPostActual` & Unified `ruleConActual` First-Failure Tail**:
   - Defines `ruleConWinActual`, `ruleConUpActual`, `ruleConPostActual`, and
     `ruleConActual := orFailureRule ruleConWinActual (orFailureRule ruleConUpActual ruleConPostActual)`,
     and proves `concretePaperSpecFull_conActual_firstFailure_tail`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Shared Concrete Band-3 Simple-Path Templates & State-Labeled Realizations -/

/-- A finite concrete region in `C_+ ∪ C_sub`: either a refined macro cell in `paperRefinedCellFinset R0 M_dir`
    or one of its `m_micro × m_micro` micro-subcells. Automatically `Fintype`! -/
abbrev Band3Region (R0 M_dir m_micro : ℕ) :=
  {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir} ⊕
  ({c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir} × Fin m_micro × Fin m_micro)

/-- Parent refined macro cell of a `Band3Region`. -/
def band3RegionCell {R0 M_dir m_micro : ℕ} : Band3Region R0 M_dir m_micro → PaperRefinedCell R0
  | Sum.inl c => c.1
  | Sum.inr ⟨c, _, _⟩ => c.1

/-- Lattice points belonging to a `Band3Region`. -/
noncomputable def band3RegionPts {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) : Band3Region R0 M_dir m_micro → Finset (Fin n × Fin n)
  | Sum.inl c => paperRefinedCellPts hn R0 M_dir c.1
  | Sum.inr ⟨c, ix, iy⟩ => microSubCellPts hn R0 M_dir hm ⟨c.1, ix, iy⟩

lemma band3RegionPts_subset_cell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (reg : Band3Region R0 M_dir m_micro) :
    band3RegionPts hn R0 M_dir hm reg ⊆ paperRefinedCellPts hn R0 M_dir (band3RegionCell reg) := by
  cases reg with
  | inl c => exact Finset.Subset.refl _
  | inr B => exact microSubCellPts_subset_cell hn R0 M_dir hm ⟨B.1.1, B.2.1, B.2.2⟩

/-- Finite boundary-line index on `[0, n)²` (for Tier-1 and Tier-2 endpoints of `E_con` / `E_con^+`),
    specified by an ordered pair of grid points `(p, q)` with `p ≠ q`. -/
abbrev Band3BdyLineIdx (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

/-- Lattice points on the boundary line spanned by `L = (p, q)`. -/
noncomputable def bdyLinePts {n : ℕ} (L : Band3BdyLineIdx n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
    Collinear (toZ L.1) (toZ L.2) (toZ z)

/-- Primitive `ℓ_∞` height `r_∞(L)` of the boundary line `L = (p, q)`. -/
def bdyLineHeight {n : ℕ} (L : Band3BdyLineIdx n) : ℕ :=
  rInfVec (primVec ((toZ L.2).1 - (toZ L.1).1, (toZ L.2).2 - (toZ L.1).2))

/-- Predicate asserting that `L` is a valid medium-height boundary line `RB2 < r_∞(L) ≤ R_bdy`. -/
def IsValidBdyLine {n : ℕ} (RB2 R_bdy : ℕ) (L : Band3BdyLineIdx n) : Prop :=
  L.1 ≠ L.2 ∧ RB2 < bdyLineHeight L ∧ bdyLineHeight L ≤ R_bdy

/-- **KEY GEOMETRIC LEMMA (`collinear_of_three_mem_bdyLinePts`)**:
    Any three points `u, w, z ∈ bdyLinePts L` (for `L.1 ≠ L.2`) are collinear! -/
lemma collinear_of_three_mem_bdyLinePts {n : ℕ} {L : Band3BdyLineIdx n} (hNe : L.1 ≠ L.2)
    {u w z : Fin n × Fin n}
    (hu : u ∈ bdyLinePts L) (hw : w ∈ bdyLinePts L) (hz : z ∈ bdyLinePts L) :
    Collinear (toZ u) (toZ w) (toZ z) := by
  have hLNe : toZ L.1 ≠ toZ L.2 := fun h => hNe (toZ_injective h)
  have h1 : Collinear (toZ L.1) (toZ L.2) (toZ u) := (Finset.mem_filter.mp hu).2
  have h2 : Collinear (toZ L.1) (toZ L.2) (toZ w) := (Finset.mem_filter.mp hw).2
  have h3 : Collinear (toZ L.1) (toZ L.2) (toZ z) := (Finset.mem_filter.mp hz).2
  unfold Collinear at h1 h2 h3 ⊢
  set a1 := (toZ L.1).1; set a2 := (toZ L.1).2
  set b1 := (toZ L.2).1; set b2 := (toZ L.2).2
  set u1 := (toZ u).1; set u2 := (toZ u).2
  set w1 := (toZ w).1; set w2 := (toZ w).2
  set z1 := (toZ z).1; set z2 := (toZ z).2
  have h1' : (b1 - a1) * (u2 - a2) - (b2 - a2) * (u1 - a1) = 0 := sub_eq_zero.mpr h1
  have h2' : (b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1) = 0 := sub_eq_zero.mpr h2
  have h3' : (b1 - a1) * (z2 - a2) - (b2 - a2) * (z1 - a1) = 0 := sub_eq_zero.mpr h3
  have hD : (b1 - a1) ≠ 0 ∨ (b2 - a2) ≠ 0 := by
    by_contra hNot; push Not at hNot
    apply hLNe; exact Prod.ext (by omega) (by omega)
  rcases hD with hdx | hdy
  · have hMul : (b1 - a1) * ((w1 - u1) * (z2 - u2) - (w2 - u2) * (z1 - u1)) = 0 := by
      have hId : (b1 - a1) * ((w1 - u1) * (z2 - u2) - (w2 - u2) * (z1 - u1)) =
          (w1 - u1) * ((b1 - a1) * (z2 - a2) - (b2 - a2) * (z1 - a1))
          - (z1 - u1) * ((b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1))
          + (z1 - w1) * ((b1 - a1) * (u2 - a2) - (b2 - a2) * (u1 - a1)) := by ring
      rw [hId, h1', h2', h3']; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hdx)
  · have hMul : (b2 - a2) * ((w1 - u1) * (z2 - u2) - (w2 - u2) * (z1 - u1)) = 0 := by
      have hId : (b2 - a2) * ((w1 - u1) * (z2 - u2) - (w2 - u2) * (z1 - u1)) =
          (w2 - u2) * ((b1 - a1) * (z2 - a2) - (b2 - a2) * (z1 - a1))
          - (z2 - u2) * ((b1 - a1) * (w2 - a2) - (b2 - a2) * (w1 - a1))
          + (z2 - w2) * ((b1 - a1) * (u2 - a2) - (b2 - a2) * (u1 - a1)) := by ring
      rw [hId, h1', h2', h3']; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hdy)

/-- **EXACT RETIREMENT-ZERO PROPERTY FOR CLOSED BOUNDARY LINES (`openSet_inter_bdyLinePts_empty_of_closed`)**:
    Whenever `st` satisfies `StateInvariant k st.toProcessState` and a valid line `L` (`L.1 ≠ L.2`)
    already contains at least `2` placed points (`2 ≤ (st.placed ∩ bdyLinePts L).card`), NO open site
    of `st` can lie on `L`! -/
theorem openSet_inter_bdyLinePts_empty_of_closed {n k : ℕ} {L_idx : Type*}
    {st : FullProcessState n L_idx} (hInv : StateInvariant k st.toProcessState)
    {L : Band3BdyLineIdx n} (hNe : L.1 ≠ L.2)
    (hClosed : 2 ≤ (st.placed ∩ bdyLinePts L).card) :
    st.openSet ∩ bdyLinePts L = ∅ := by
  rcases Finset.one_lt_card.mp (by omega : 1 < (st.placed ∩ bdyLinePts L).card) with
    ⟨u, hu, w, hw, huw⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have huPl : u ∈ st.placed := (Finset.mem_inter.mp hu).1
  have huL : u ∈ bdyLinePts L := (Finset.mem_inter.mp hu).2
  have hwPl : w ∈ st.placed := (Finset.mem_inter.mp hw).1
  have hwL : w ∈ bdyLinePts L := (Finset.mem_inter.mp hw).2
  have hzOpen : z ∈ st.openSet := (Finset.mem_inter.mp hz).1
  have hzL : z ∈ bdyLinePts L := (Finset.mem_inter.mp hz).2
  have hCol : Collinear (toZ u) (toZ w) (toZ z) := collinear_of_three_mem_bdyLinePts hNe huL hwL hzL
  exact hInv.2.2.1 z hzOpen u huPl w hwPl huw hCol

/-- Concrete `m`-triple Band-3 simple-path template `T ∈ T_m` (Section 5 of the manuscript):
    - `2 * m + 1` vertices: spine `z_0, ..., z_m` at even indices `2 j`, triple mid-vertices `u_0, ..., u_{m-1}`
      at odd indices `2 j + 1`;
    - Each slot carries `isPlaced : Bool`, `region : Band3Region R0 M_dir m_micro`, and Band-1 state signature
      `sig : Band1StateSig R0` (used for open slots). -/
structure Band3PathTemplate (R0 M_dir m_micro m : ℕ) where
  isPlaced : Fin (2 * m + 1) → Bool
  region : Fin (2 * m + 1) → Band3Region R0 M_dir m_micro
  sig : Fin (2 * m + 1) → Band1StateSig R0

noncomputable instance instFintypeBand3PathTemplate (R0 M_dir m_micro m : ℕ) :
    Fintype (Band3PathTemplate R0 M_dir m_micro m) :=
  Fintype.ofEquiv
    ((Fin (2 * m + 1) → Bool) × (Fin (2 * m + 1) → Band3Region R0 M_dir m_micro) ×
      (Fin (2 * m + 1) → Band1StateSig R0))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun T => (T.isPlaced, T.region, T.sig)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Spine vertex index `2 * j : Fin (2 * m + 1)` for `j : Fin (m + 1)`. -/
def spineSlot {m : ℕ} (j : Fin (m + 1)) : Fin (2 * m + 1) :=
  ⟨2 * j.1, by have := j.2; omega⟩

/-- Mid-triple vertex index `2 * j + 1 : Fin (2 * m + 1)` for `j : Fin m`. -/
def midSlot {m : ℕ} (j : Fin m) : Fin (2 * m + 1) :=
  ⟨2 * j.1 + 1, by have := j.2; omega⟩

/-- Set of placed vertex slots `S(T)` in template `T`. -/
def Band3PathTemplate.placedSlots {R0 M_dir m_micro m : ℕ} (T : Band3PathTemplate R0 M_dir m_micro m) :
    Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun i => T.isPlaced i = true

/-- Set of open vertex slots `O(T)` in template `T`. -/
def Band3PathTemplate.openSlots {R0 M_dir m_micro m : ℕ} (T : Band3PathTemplate R0 M_dir m_micro m) :
    Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun i => T.isPlaced i = false

/-- Total number `s_1(T)` of required state-`1` Band-1 directions across all open slots of `T`. -/
noncomputable def Band3PathTemplate.state1Count {R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m) : ℕ :=
  ∑ i ∈ T.openSlots, (Finset.univ.filter fun d : PaperBand1DirIdx R0 => T.sig i d = true).card

/-- Static geometric predicate for an `m`-triple Band-3 simple-path realization `f : Fin (2 * m + 1) → [0, n)²`:
    injective vertices, region memberships, Band-3 collinearity (`r_∞ > RB2`) on every triple,
    distinct supporting lines across triples, plus the tier boundary constraint `bdyPred f`! -/
def IsBand3GeoPath {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop)
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  Function.Injective f ∧
  bdyPred f ∧
  (∀ i : Fin (2 * m + 1), f i ∈ band3RegionPts hn R0 M_dir hm (T.region i)) ∧
  (∀ j : Fin m,
    Collinear (toZ (f (spineSlot j.castSucc))) (toZ (f (midSlot j))) (toZ (f (spineSlot j.succ))) ∧
    RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
  (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.castSucc))) ∨
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.succ))))

/-- Finite set of all static geometric realizations of `(T, bdyPred)` on `[0, n)²`. -/
noncomputable def band3GeoRealizations {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop) :
    Finset (Fin (2 * m + 1) → Fin n × Fin n) :=
  Finset.univ.filter (IsBand3GeoPath hn R0 M_dir RB2 hm T bdyPred)

/-- Dynamic state-labeled realization validity in state `st`:
    every placed slot lies in `st.placed`, and every open slot lies in `st.openSet` with exact
    Band-1 state signature `siteStateSig st (f i) = T.sig i`! -/
def IsBand3StateValid {n R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  (∀ i : Fin (2 * m + 1), T.isPlaced i = true → f i ∈ st.placed) ∧
  (∀ i : Fin (2 * m + 1), T.isPlaced i = false →
    f i ∈ st.openSet ∧ siteStateSig st (f i) = T.sig i)

/-- Exact concrete realization count `V(st)` of `(T, bdyPred)` in state `st` (Section 5)! -/
noncomputable def band3PathCount {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm T bdyPred,
    if IsBand3StateValid T st f then (1 : ℝ) else 0

lemma band3PathCount_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (bdyPred : (Fin (2 * m + 1) → Fin n × Fin n) → Prop)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    0 ≤ band3PathCount hn R0 M_dir RB2 hm T bdyPred st :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **EXACT MICROSCOPIC BRIDGE FOR `IsBand3StateValid` (`isBand3StateValid_iff_microscopic`)**:
    Under `FullBand1Invariant spec st` (so every open site has every incident Band-1 line in state `0` or `1`),
    `IsBand3StateValid T st f` holds iff:
    1. Every open vertex `z ∈ openPts` is in `st.openSet`;
    2. Every placed vertex `u ∈ placedPts` is in `st.placed`;
    3. Every required state-`1` Band-1 line `band1LineOfPtDir d (f i)` (`T.sig i d = true`) has state `1`;
    4. Every required state-`0` Band-1 line `band1LineOfPtDir d (f i)` (`T.sig i d = false`) has state `0`!
    This connects `band3PathCount` DIRECTLY to `ConcreteConWindowBridge.seqGridSample_upper/lower_microscopic_sandwich`! -/
theorem isBand3StateValid_iff_microscopic {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {m_micro m : ℕ} (T : Band3PathTemplate R0 M_dir m_micro m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (f : Fin (2 * m + 1) → Fin n × Fin n) :
    IsBand3StateValid T st f ↔
      (∀ z ∈ T.openSlots.image f, z ∈ st.openSet) ∧
      (∀ u ∈ T.placedSlots.image f, u ∈ st.placed) ∧
      (∀ i ∈ T.openSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = true →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
      (∀ i ∈ T.openSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = false →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 0) := by
  have hLt2 : ∀ z ∈ st.openSet, ∀ d : PaperBand1DirIdx R0,
      (st.lineState (band1LineOfPtDir d z)).1 < 2 := by
    intro z hz d
    by_contra hGe
    have hEq2 : st.lineState (band1LineOfPtDir d z) = 2 :=
      Fin.ext (by have := (st.lineState (band1LineOfPtDir d z)).2; omega)
    have hZMem : z ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts
        (band1LineOfPtDir d z) :=
      mem_latticeLinePts_band1LineOfPtDir d z
    exact Finset.disjoint_left.mp (hInv.1 (band1LineOfPtDir d z) hEq2) hz hZMem
  constructor
  · rintro ⟨hPl, hOp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact (hOp i (Finset.mem_filter.mp hi).2).1
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact hPl i (Finset.mem_filter.mp hi).2
    · intro i hi d hdT
      have hSig := congrFun (hOp i (Finset.mem_filter.mp hi).2).2 d
      unfold siteStateSig at hSig
      rw [hdT] at hSig
      exact congrArg Fin.val (decide_eq_true_eq.mp hSig)
    · intro i hi d hdF
      have hOpen := (hOp i (Finset.mem_filter.mp hi).2).1
      have hSig := congrFun (hOp i (Finset.mem_filter.mp hi).2).2 d
      unfold siteStateSig at hSig
      rw [hdF] at hSig
      have hNe1 : st.lineState (band1LineOfPtDir d (f i)) ≠ 1 := decide_eq_false_iff_not.mp hSig
      have hNe1Val : (st.lineState (band1LineOfPtDir d (f i))).1 ≠ 1 :=
        fun h => hNe1 (Fin.ext h)
      have hL2 := hLt2 (f i) hOpen d
      omega
  · rintro ⟨hOp, hPl, hL1, hL0⟩
    refine ⟨?_, ?_⟩
    · intro i hiT
      exact hPl (f i) (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩))
    · intro i hiF
      have hiMem : i ∈ T.openSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiF⟩
      refine ⟨hOp (f i) (Finset.mem_image_of_mem f hiMem), ?_⟩
      funext d
      unfold siteStateSig
      cases hd : T.sig i d
      · exact decide_eq_false (fun h => by
          have hV := congrArg Fin.val h
          rw [hL0 i hiMem d hd] at hV
          exact Nat.zero_ne_one hV)
      · exact decide_eq_true (Fin.ext (hL1 i hiMem d hd))

/-! ### 2. Concrete 3-Tier `E_con` / `E_con^+` Index Types, Retirement & Amplifiers -/

/-- Concrete 3-tier boundary index of length parameter `M` (`M ≥ 2`):
    - Tier 0 (`N_V(v, z)`): length `M`, both endpoints `(v, z)` pinned;
    - Tier 1 (`N_line(L₁, z)`): length `M - 1`, `z_0 ∈ L₁` and `z_{M-1} = z` pinned;
    - Tier 2 (`N_line2(L₁, L₂)`): length `M - 2`, `z_0 ∈ L₁` and `z_{M-2} ∈ L₂`. -/
inductive ConTierIdx (n R0 M_dir m_micro M : ℕ) : Type
  | tier0 (v z : Fin n × Fin n) (T : Band3PathTemplate R0 M_dir m_micro M)
  | tier1 (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n) (T : Band3PathTemplate R0 M_dir m_micro (M - 1))
  | tier2 (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplate R0 M_dir m_micro (M - 2))

noncomputable instance instFintypeConTierIdx (n R0 M_dir m_micro M : ℕ) :
    Fintype (ConTierIdx n R0 M_dir m_micro M) :=
  Fintype.ofEquiv
    (((Fin n × Fin n) × (Fin n × Fin n) × Band3PathTemplate R0 M_dir m_micro M) ⊕
     ((Band3BdyLineIdx n × (Fin n × Fin n) × Band3PathTemplate R0 M_dir m_micro (M - 1)) ⊕
      (Band3BdyLineIdx n × Band3BdyLineIdx n × Band3PathTemplate R0 M_dir m_micro (M - 2))))
    { toFun := fun x => match x with
        | Sum.inl (v, z, T) => ConTierIdx.tier0 v z T
        | Sum.inr (Sum.inl (L₁, z, T)) => ConTierIdx.tier1 L₁ z T
        | Sum.inr (Sum.inr (L₁, L₂, T)) => ConTierIdx.tier2 L₁ L₂ T
      invFun := fun r => match r with
        | ConTierIdx.tier0 v z T => Sum.inl (v, z, T)
        | ConTierIdx.tier1 L₁ z T => Sum.inr (Sum.inl (L₁, z, T))
        | ConTierIdx.tier2 L₁ L₂ T => Sum.inr (Sum.inr (L₁, L₂, T))
      left_inv := fun x => by rcases x with ⟨v, z, T⟩ | (⟨L₁, z, T⟩ | ⟨L₁, L₂, T⟩) <;> rfl
      right_inv := fun r => by cases r <;> rfl }

/-- Top-length 3-tier boundary ensemble index `E_con = E_con^{(M_stk)}`. -/
abbrev EconIdx (n R0 M_dir m_micro M_stk : ℕ) := ConTierIdx n R0 M_dir m_micro M_stk

/-- Intermediate-length upper-envelope ensemble index `E_con^+ = ⋃_{M ∈ [M_aux, M_stk - 1]} E_con^{+,(M)}`. -/
abbrev EconPlusIdx (n R0 M_dir m_micro M_aux M_stk : ℕ) :=
  (dM : Fin (M_stk - M_aux)) × ConTierIdx n R0 M_dir m_micro (M_aux + dM.1)

/-- Path length `m(r)` of a `ConTierIdx`. -/
def ConTierIdx.pathLen {n R0 M_dir m_micro M : ℕ} : ConTierIdx n R0 M_dir m_micro M → ℕ
  | .tier0 _ _ _ => M
  | .tier1 _ _ _ => M - 1
  | .tier2 _ _ _ => M - 2

/-- Boundary constraint predicate `bdyPred` for a `ConTierIdx` (enforcing pinned roots, endpoint line
    memberships, and hyperedge lines distinct from `L₁, L₂`!). -/
def conTierBdyPred {n R0 M_dir m_micro M : ℕ} (RB2 R_bdy : ℕ) (r : ConTierIdx n R0 M_dir m_micro M) :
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

/-- Extracts the underlying `Band3PathTemplate` of a `ConTierIdx`. -/
def ConTierIdx.template {n R0 M_dir m_micro M : ℕ} (r : ConTierIdx n R0 M_dir m_micro M) :
    Band3PathTemplate R0 M_dir m_micro r.pathLen :=
  match r with
  | .tier0 _ _ T => T
  | .tier1 _ _ T => T
  | .tier2 _ _ T => T

/-- Raw concrete count `V(st)` of a `ConTierIdx` in state `st`! -/
noncomputable def conTierRawCount {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {M : ℕ}
    (r : ConTierIdx n R0 M_dir m_micro M)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  band3PathCount hn R0 M_dir RB2 hm r.template (conTierBdyPred RB2 R_bdy r) st

/-- **EXACT TIER-1 / TIER-2 BOUNDARY-LINE CLOSURE ZEROING (`conTierRawCount_eq_zero_of_bdyLine_closed`)**:
    Matches Section 5 verbatim: whenever a Tier-1 boundary line `L₁` (or Tier-2 boundary line `L₁`/`L₂`)
    closes (`2 ≤ |st.placed ∩ L_a|`) and the corresponding endpoint slot is open (`isPlaced = false`),
    `conTierRawCount = 0` IDENTICALLY on any `StateInvariant` state `st`! -/
theorem conTierRawCount_eq_zero_of_bdyLine_closed {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) {M : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (hInv : StateInvariant k st.toProcessState) :
    (∀ (L₁ : Band3BdyLineIdx n) (z : Fin n × Fin n) (T : Band3PathTemplate R0 M_dir m_micro (M - 1)),
      T.isPlaced (spineSlot (0 : Fin ((M - 1) + 1))) = false →
      2 ≤ (st.placed ∩ bdyLinePts L₁).card →
      conTierRawCount hn R0 M_dir RB2 R_bdy hm (ConTierIdx.tier1 L₁ z T) st = 0) ∧
    (∀ (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplate R0 M_dir m_micro (M - 2)),
      T.isPlaced (spineSlot (0 : Fin ((M - 2) + 1))) = false →
      2 ≤ (st.placed ∩ bdyLinePts L₁).card →
      conTierRawCount hn R0 M_dir RB2 R_bdy hm (ConTierIdx.tier2 L₁ L₂ T) st = 0) ∧
    (∀ (L₁ L₂ : Band3BdyLineIdx n) (T : Band3PathTemplate R0 M_dir m_micro (M - 2)),
      T.isPlaced (spineSlot (Fin.last (M - 2))) = false →
      2 ≤ (st.placed ∩ bdyLinePts L₂).card →
      conTierRawCount hn R0 M_dir RB2 R_bdy hm (ConTierIdx.tier2 L₁ L₂ T) st = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ z T hOp0 hClosed
    unfold conTierRawCount band3PathCount
    refine Finset.sum_eq_zero fun f hf => ?_
    have hGeo := (Finset.mem_filter.mp hf).2
    have hBdy := hGeo.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hOpen := (hV.2 (spineSlot (0 : Fin ((M - 1) + 1))) hOp0).1
      have hMem : f (spineSlot (0 : Fin ((M - 1) + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
        Finset.mem_inter.mpr ⟨hOpen, hBdy.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl
  · intro L₁ L₂ T hOp0 hClosed
    unfold conTierRawCount band3PathCount
    refine Finset.sum_eq_zero fun f hf => ?_
    have hGeo := (Finset.mem_filter.mp hf).2
    have hBdy := hGeo.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hOpen := (hV.2 (spineSlot (0 : Fin ((M - 2) + 1))) hOp0).1
      have hMem : f (spineSlot (0 : Fin ((M - 2) + 1))) ∈ st.openSet ∩ bdyLinePts L₁ :=
        Finset.mem_inter.mpr ⟨hOpen, hBdy.2.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl
  · intro L₁ L₂ T hOpLast hClosed
    unfold conTierRawCount band3PathCount
    refine Finset.sum_eq_zero fun f hf => ?_
    have hGeo := (Finset.mem_filter.mp hf).2
    have hBdy := hGeo.2.1
    have hEmp := openSet_inter_bdyLinePts_empty_of_closed hInv hBdy.2.1.1 hClosed
    split_ifs with hV
    · exfalso
      have hOpen := (hV.2 (spineSlot (Fin.last (M - 2))) hOpLast).1
      have hMem : f (spineSlot (Fin.last (M - 2))) ∈ st.openSet ∩ bdyLinePts L₂ :=
        Finset.mem_inter.mpr ⟨hOpen, hBdy.2.2.2.1⟩
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    · rfl

/-- Exact Section 7 retirement predicate `conTierRetiredAt spec k st r`:
    fires at step `k` when any open-vertex cell of `r` has exited `A_live(k)`, any pinned root
    has entered `st.placed`, or (for Tier 1/2) a boundary line `L_a` has closed (`|st.placed ∩ L_a| ≥ 2`)! -/
def conTierRetiredAt {n R0 M_dir RB2 m_micro M : ℕ} (_hn : 0 < n) (_C0 _uMax _eta1 : ℝ)
    (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (r : ConTierIdx n R0 M_dir m_micro M) : Prop :=
  (∃ i ∈ r.template.openSlots, paperRefinedCellExitTick n R0 (band3RegionCell (r.template.region i)) < k) ∨
  match r with
  | .tier0 v z _ => v ∈ st.placed ∨ z ∈ st.placed
  | .tier1 L₁ z _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ z ∈ st.placed
  | .tier2 L₁ L₂ _ => 2 ≤ (st.placed ∩ bdyLinePts L₁).card ∨ 2 ≤ (st.placed ∩ bdyLinePts L₂).card

/-- Exact prefix-adapted retirement stopping rule `J_V` (`conTierRetireRule`) for a `ConTierIdx`! -/
def conTierRetireRule {n N R0 M_dir RB2 m_micro M : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (r : ConTierIdx n R0 M_dir m_micro M) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k pref => conTierRetiredAt hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 k.1 (pref (Fin.last k.1)) r

/-- Restricts a `k`-step prefix `pref : Fin (k + 1) → S` to its `m`-step prefix (`m ≤ k`). -/
def restrictPref {S : Type*} {k : ℕ} (pref : Fin (k + 1) → S) {m : ℕ} (hm : m ≤ k) :
    Fin (m + 1) → S :=
  fun t => pref ⟨t.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ t.2) hm)⟩

lemma restrictPref_pathPrefix {S : Type*} {N : ℕ} (ω : Fin (N + 1) → S)
    {k : Fin (N + 1)} {m : ℕ} (hm : m ≤ k.1) :
    restrictPref (pathPrefix ω k) hm = pathPrefix ω ⟨m, Nat.lt_succ_of_le (le_trans hm (Nat.le_of_lt_succ k.2))⟩ := by
  funext t; rfl

/-- Exact Section 7 Eq. (1) retired-frozen prefix process:
    sums one-step increments `G(i+1) - G(i)` over `k_act ≤ i < k` that have NOT retired by `i + 1`! -/
noncomputable def retiredFrozenPrefProc {S : Type*} {N : ℕ}
    (k_act : ℕ) (rRetire : FailureRule S N)
    (G : (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ) :
    (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ :=
  fun k pref =>
    ∑ i : Fin k.1,
      if k_act ≤ i.1 ∧
          ¬ ∃ m : Fin (i.1 + 2),
              rRetire ⟨m.1, by have := m.2; have := i.2; have := k.2; omega⟩
                (restrictPref pref (m := m.1) (by have := m.2; have := i.2; omega)) then
        G ⟨i.1 + 1, by have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := i.1 + 1) i.2) -
        G ⟨i.1, by have := i.2; have := k.2; omega⟩
            (restrictPref pref (m := i.1) i.2.le)
      else 0

lemma retiredFrozenPrefProc_zero {S : Type*} {N : ℕ}
    (k_act : ℕ) (rRetire : FailureRule S N)
    (G : (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ)
    (pref0 : Fin 1 → S) :
    retiredFrozenPrefProc k_act rRetire G 0 pref0 = 0 := by
  unfold retiredFrozenPrefProc
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

/-- Exact one-step increment identity for `retiredFrozenPrefProc` on any full trajectory `ω`! -/
lemma liftPrefixProc_retiredFrozen_step {S : Type*} {N : ℕ}
    (k_act : ℕ) (rRetire : FailureRule S N)
    (G : (k : Fin (N + 1)) → (Fin (k.1 + 1) → S) → ℝ)
    (j : ℕ) (hj : j < N) (ω : Fin (N + 1) → S) :
    liftPrefixProc (fun _ : Unit => retiredFrozenPrefProc k_act rRetire G) () (j + 1) ω -
    liftPrefixProc (fun _ : Unit => retiredFrozenPrefProc k_act rRetire G) () j ω =
    if k_act ≤ j ∧ j + 1 < prefixStop rRetire ω then
      G ⟨j + 1, Nat.succ_lt_succ hj⟩ (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) -
      G ⟨j, Nat.lt_succ_of_lt hj⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩)
    else 0 := by
  unfold liftPrefixProc retiredFrozenPrefProc
  have hj1 : j + 1 ≤ N := hj
  have hj0 : j ≤ N := hj.le
  simp only [hj1, hj0, ↓reduceDIte]
  rw [Fin.sum_univ_castSucc]
  have hPrefixMatch :
      (∑ i : Fin j,
        if k_act ≤ i.castSucc.1 ∧
            ¬ ∃ m : Fin (i.castSucc.1 + 2),
                rRetire ⟨m.1, by have := m.2; have := i.2; dsimp at *; omega⟩
                  (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m.1) (by have := m.2; have := i.2; dsimp at *; omega)) then
          G ⟨i.castSucc.1 + 1, by have := i.2; dsimp at *; omega⟩
              (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := i.castSucc.1 + 1) (by have := i.2; dsimp at *; omega)) -
          G ⟨i.castSucc.1, by have := i.2; dsimp at *; omega⟩
              (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := i.castSucc.1) (by have := i.2; dsimp at *; omega))
        else 0) =
      ∑ i : Fin j,
        if k_act ≤ i.1 ∧
            ¬ ∃ m : Fin (i.1 + 2),
                rRetire ⟨m.1, by have := m.2; have := i.2; omega⟩
                  (restrictPref (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) (m := m.1) (by have := m.2; have := i.2; dsimp at *; omega)) then
          G ⟨i.1 + 1, by have := i.2; omega⟩
              (restrictPref (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) (m := i.1 + 1) i.2) -
          G ⟨i.1, by have := i.2; omega⟩
              (restrictPref (pathPrefix ω ⟨j, Nat.lt_succ_of_lt hj⟩) (m := i.1) i.2.le)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hPrefixMatch, add_sub_cancel_left]
  have hRetIff :
      (¬ ∃ m : Fin (j + 2),
          rRetire ⟨m.1, by have := m.2; omega⟩
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m.1) (by have := m.2; dsimp at *; omega))) ↔
      j + 1 < prefixStop rRetire ω := by
    have hFF := firstFailure_le_iff (fun t => rRetire t (pathPrefix ω t)) ⟨j + 1, Nat.succ_lt_succ hj⟩
    have hExIff :
        (∃ m : Fin (j + 2),
          rRetire ⟨m.1, by have := m.2; omega⟩
            (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m.1) (by have := m.2; dsimp at *; omega))) ↔
        prefixStop rRetire ω ≤ j + 1 := by
      change _ ↔ firstFailure (fun t => rRetire t (pathPrefix ω t)) ≤ (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (N + 1)).1
      rw [hFF]
      constructor
      · rintro ⟨m, hR⟩
        refine ⟨⟨m.1, by have := m.2; omega⟩, Nat.le_of_lt_succ m.2, ?_⟩
        simpa [restrictPref_pathPrefix] using hR
      · rintro ⟨t, htLe, hR⟩
        refine ⟨⟨t.1, Nat.lt_succ_of_le htLe⟩, ?_⟩
        simpa [restrictPref_pathPrefix] using hR
    rw [hExIff, not_le]
  by_cases hCond : k_act ≤ j ∧ j + 1 < prefixStop rRetire ω
  · have hCond' : k_act ≤ (Fin.last j : Fin (j + 1)).1 ∧
        ¬ ∃ m : Fin ((Fin.last j : Fin (j + 1)).1 + 2),
            rRetire ⟨m.1, by have := m.2; dsimp at *; omega⟩
              (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m.1) (by have := m.2; dsimp at *; omega)) :=
      ⟨hCond.1, hRetIff.mpr hCond.2⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hCond' h, ite_eq_left_iff.mpr fun h => absurd hCond h]
    rfl
  · have hNotCond' : ¬ (k_act ≤ (Fin.last j : Fin (j + 1)).1 ∧
        ¬ ∃ m : Fin ((Fin.last j : Fin (j + 1)).1 + 2),
            rRetire ⟨m.1, by have := m.2; dsimp at *; omega⟩
              (restrictPref (pathPrefix ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (m := m.1) (by have := m.2; dsimp at *; omega))) := by
      rintro ⟨h1, h2⟩; exact hCond ⟨h1, hRetIff.mp h2⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h hNotCond', ite_eq_right_iff.mpr fun h => absurd h hCond]

/-- Exact Section 5.2 Eq. (108)–(112) turn-on amplifier `g_V(k)` for a `ConTierIdx` (`c_V = 1`, `P_{g_V} = 1`),
    using `DEM.localAmp q.K1 (Real.log n)` on placed cells and state-`1` Band-1 open directions! -/
noncomputable def conTierGV (p : ScheduleBase) (q : p.DEMParams) {n R0 M_dir m_micro M : ℕ}
    (r : ConTierIdx n R0 M_dir m_micro M)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ)
    (k : ℕ) : ℝ :=
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.placedSlots,
      localAmp q.K1 ln_n (ρ_cell (band3RegionCell (T.region i)) k) *
        (1 + 1 / ρ_cell (band3RegionCell (T.region i)) k)) *
    (∏ i ∈ T.openSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => T.sig i d = true),
        localAmp q.K1 ln_n (β1_dir (band3RegionCell (T.region i)) d k) *
          (1 + 1 / β1_dir (band3RegionCell (T.region i)) d k))

/-- Exact Section 5.2 bulk error scale `f_V(k) = e(t_k)^{1/100}` (`c_V = 1`, `P_V = δ = 1/100`) for `E_con ∪ E_con^+`. -/
noncomputable def conTierFV (p : ScheduleBase) (n k : ℕ) : ℝ :=
  (egloEClock p n k) ^ ((1 : ℝ) / 100)

/-- Exact Section 5.2 total relative barrier `δ_V(k) = f_V(k) + 2 g_V(k)`. -/
noncomputable def conTierDeltaV (p : ScheduleBase) (q : p.DEMParams) {n R0 M_dir m_micro M : ℕ}
    (r : ConTierIdx n R0 M_dir m_micro M)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ)
    (k : ℕ) : ℝ :=
  conTierFV p n k + 2 * conTierGV p q r ρ_cell β1_dir k

lemma conTierFV_pos (p : ScheduleBase) (n k : ℕ) : 0 < conTierFV p n k :=
  Real.rpow_pos_of_pos (egloEClock_pos p n k) _

lemma conTierGV_pos (p : ScheduleBase) (q : p.DEMParams) {n R0 M_dir m_micro M : ℕ} (hn2 : 2 ≤ n)
    (r : ConTierIdx n R0 M_dir m_micro M)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ)
    (k : ℕ)
    (hρPos : ∀ i ∈ r.template.placedSlots, 0 < ρ_cell (band3RegionCell (r.template.region i)) k)
    (hβPos : ∀ i ∈ r.template.openSlots, ∀ d : PaperBand1DirIdx R0, r.template.sig i d = true →
      0 < β1_dir (band3RegionCell (r.template.region i)) d k) :
    0 < conTierGV p q r ρ_cell β1_dir k := by
  unfold conTierGV
  have h1 : 0 < egloEClock p n k := egloEClock_pos p n k
  have h2 : 0 < (egloL n) ^ (-(3 * (q.Mfac : ℝ))) := Real.rpow_pos_of_pos (egloL_pos hn2) _
  have h3 : 0 < Real.exp (q.K2 * ((k : ℝ) / (n : ℝ))) := Real.exp_pos _
  have h4 : 0 < ∏ i ∈ r.template.placedSlots,
      localAmp q.K1 (Real.log (n : ℝ)) (ρ_cell (band3RegionCell (r.template.region i)) k) *
        (1 + 1 / ρ_cell (band3RegionCell (r.template.region i)) k) :=
    Finset.prod_pos fun i hi => mul_pos (localAmp_pos _ _ _) (by have := hρPos i hi; positivity)
  have h5 : 0 < ∏ i ∈ r.template.openSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => r.template.sig i d = true),
        localAmp q.K1 (Real.log (n : ℝ)) (β1_dir (band3RegionCell (r.template.region i)) d k) *
          (1 + 1 / β1_dir (band3RegionCell (r.template.region i)) d k) :=
    Finset.prod_pos fun i hi => Finset.prod_pos fun d hd =>
      mul_pos (localAmp_pos _ _ _) (by have := hβPos i hi d (Finset.mem_filter.mp hd).2; positivity)
  positivity

/-- Exact Section 5.3 activation step `k_act(V)` (`Definition 5.3`): smallest `k ∈ [k₀ + 1, N]` with
    `g_V(k) ≤ L(n)⁻¹` (or `0` if `k₀ = 0` and `s_pl(V) = s_1(V) = 0`)! -/
noncomputable def conTierActStep (p : ScheduleBase) (q : p.DEMParams) {n N R0 M_dir m_micro M : ℕ}
    (r : ConTierIdx n R0 M_dir m_micro M) (k₀ : ℕ)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ) : ℕ :=
  if k₀ = 0 ∧ r.template.placedSlots.card = 0 ∧ r.template.state1Count = 0 then 0
  else
    let S := (Finset.range (N + 1)).filter fun k =>
      k₀ + 1 ≤ k ∧ conTierGV p q r ρ_cell β1_dir k ≤ (egloL n)⁻¹
    if hNe : S.Nonempty then S.min' hNe else N

/-! ### 3. Generalized Three-Term Upper-Barrier Decomposition & `E_con^+` Freedman Tail (Theorem 8.3) -/

/-- State-predicate weighted realization count `∑_{f ∈ U} w f * 1_{valid f st}`, supporting arbitrary
    Band-1 state-labeled realization predicates `IsBand3StateValid` directly! -/
noncomputable def predRealizationCount {n : ℕ} {L_idx F : Type*}
    (U : Finset F) (w : F → ℝ) (valid : F → FullProcessState n L_idx → Prop)
    (st : FullProcessState n L_idx) : ℝ :=
  ∑ f ∈ U, if valid f st then w f else 0

/-- **EXACT THREE-TERM DECOMPOSITION FOR ARBITRARY STATE-LABELED REALIZATION COUNTS (`predRealizationCount_threeTerm_decomp`)**:
    For ANY finite configuration family `U`, nonnegative weights `w ≥ 0`, ANY state validity predicate `valid`,
    and ANY decidable retirement indicator `live : Prop` (encoding `{k + 1 < J_U}`):
    `1_{live} * ((X st' - B') - (X st - B)) = Δin - Δcomp - Δout`
    with `Δin ≥ 0` (newly created/promoted realizations) and `Δout ≥ 0` (destroyed realizations),
    requiring **ZERO** worst-case downward jump cap on `Δout`! -/
theorem predRealizationCount_threeTerm_decomp {n : ℕ} {L_idx F : Type*}
    (U : Finset F) (w : F → ℝ) (hw : ∀ f ∈ U, 0 ≤ w f)
    (valid : F → FullProcessState n L_idx → Prop)
    (live : Prop) [Decidable live] (st st' : FullProcessState n L_idx) (B B' : ℝ) :
    let X := predRealizationCount U w valid
    let Δin := if live then ∑ f ∈ U, if ¬ valid f st ∧ valid f st' then w f else 0 else 0
    let Δcomp := if live then B' - B else 0
    let Δout := if live then ∑ f ∈ U, if valid f st ∧ ¬ valid f st' then w f else 0 else 0
    (if live then (X st' - B') - (X st - B) else 0) = Δin - Δcomp - Δout ∧
    0 ≤ Δin ∧ 0 ≤ Δout := by
  intro X Δin Δcomp Δout
  by_cases hL : live
  · simp only [hL, ↓reduceIte, Δin, Δcomp, Δout]
    refine ⟨?_, ?_, ?_⟩
    · have hDiff : X st' - X st =
          (∑ f ∈ U, if ¬ valid f st ∧ valid f st' then w f else 0) -
          (∑ f ∈ U, if valid f st ∧ ¬ valid f st' then w f else 0) := by
        unfold X predRealizationCount
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h1 : valid f st <;> by_cases h2 : valid f st' <;> simp [h1, h2]
      linarith
    · exact Finset.sum_nonneg fun f hf => by split_ifs; exact hw f hf; exact le_rfl
    · exact Finset.sum_nonneg fun f hf => by split_ifs; exact hw f hf; exact le_rfl
  · simp only [hL, ↓reduceIte, Δin, Δcomp, Δout, sub_self, le_rfl, and_self]

/-- **CONCRETE `E_con^+` RETIRED-FROZEN THREE-TERM UPPER-BARRIER FREEDMAN TAIL ON `concretePaperSpecFull` (Theorem 8.3)**:
    Discharges `ruleBarrierExceed Z_up lam` for ANY retired-frozen Band-1 state-labeled realization
    family `U_r` (`Z_up` frozen on `{k + 1 ≥ J_r}` with `Δin - Δcomp - Δout` decomposition, ZERO
    worst-case downward cap on `Δout`) directly via `stopped_upperBarrier_freedman_family`! -/
theorem concretePaperSpecFull_predUpperBarrier_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι F : Type*} [Fintype ι]
    (U : ι → Finset F) (w : ι → F → ℝ) (hw : ∀ r, ∀ f ∈ U r, 0 ≤ w r f)
    (valid : ι → F → FullProcessState n (PaperBand1LineIdx n R0) → Prop)
    (k_act : ι → ℕ)
    (rRetire : ι → FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (B : ι → ℕ → ℝ)
    {B_in B_comp ν_in ν_comp ν_out lam R_F : ℝ}
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamPos : 0 < lam)
    (hRatio : R_F * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam / 3)) ≤ lam ^ 2)
    (hInCapGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω → k_act r ≤ j → j + 1 < prefixStop (rRetire r) ω →
      (∑ f ∈ U r,
        if ¬ valid r f (ω ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ valid r f (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
        then w r f else 0) ≤ B_in)
    (hCompCapGood : ∀ r : ι, ∀ j < N, |B r (j + 1) - B r j| ≤ B_comp)
    (hSuperGood : ∀ r : ι, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω → k_act r ≤ j →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' =>
          if j + 1 < prefixStop (rRetire r) ω' then
            (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
            (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
          else 0) ω ≤ 0)
    (hQuadInGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then
                ∑ f ∈ U r,
                  if ¬ valid r f (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ valid r f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
                  then w r f else 0
              else 0
            else 0) ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then B r (j + 1) - B r j else 0) ^ 2) ω
        else 0) ≤ ν_comp)
    (hQuadOutGood : ∀ r : ι, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then
                ∑ f ∈ U r,
                  if valid r f (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ ¬ valid r f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
                  then w r f else 0
              else 0
            else 0) ^ 2) ω else 0) ≤ ν_out) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let Z_pref : ι → (k : Fin (N + 1)) →
        (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun r => retiredFrozenPrefProc (k_act r) (rRetire r)
        (fun k pref => predRealizationCount (U r) (w r) (valid r) (pref (Fin.last k.1)) - B r k.1)
    let rUp := ruleBarrierExceed Z_pref lam
    μ.probOf (fun ω => prefixStop rUp ω ≤ N ∧ prefixStop rUp ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι : ℝ) * Real.exp (-R_F) := by
  intro spec μ Z_pref rUp
  have hStepEq : ∀ (r : ι) (j : ℕ) (hj : j < N)
      (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      liftPrefixProc Z_pref r (j + 1) ω - liftPrefixProc Z_pref r j ω =
      if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω then
        (predRealizationCount (U r) (w r) (valid r) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
        (predRealizationCount (U r) (w r) (valid r) (ω ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
      else 0 := fun r j hj ω =>
    liftPrefixProc_retiredFrozen_step (k_act r) (rRetire r)
      (fun k pref => predRealizationCount (U r) (w r) (valid r) (pref (Fin.last k.1)) - B r k.1) j hj ω
  let Δin : ι → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun r j ω =>
      if hj : j < N then
        if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω then
          ∑ f ∈ U r,
            if ¬ valid r f (ω ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ valid r f (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
            then w r f else 0
        else 0
      else 0
  let Δcomp : ι → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun r j ω =>
      if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω then B r (j + 1) - B r j else 0
  let Δout : ι → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun r j ω =>
      if hj : j < N then
        if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω then
          ∑ f ∈ U r,
            if valid r f (ω ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ ¬ valid r f (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
            then w r f else 0
        else 0
      else 0
  have hTail := stopped_upperBarrier_freedman_family μ (pathFiltration _ N) N
    (prefixStop rStop) (fun j hj => prefixStop_gt_isMeasurable hj.le rStop)
    (liftPrefixProc Z_pref) Δin Δcomp Δout
    (fun r ω => by
      unfold liftPrefixProc Z_pref
      have h0 : 0 ≤ N := Nat.zero_le N
      simp only [h0, ↓reduceDIte]
      exact retiredFrozenPrefProc_zero _ _ _ _)
    (fun r k hk => liftPrefixProc_isMeasurable Z_pref r k hk)
    hB_in0 hB_comp0 hBpos hνPos hLamPos hRatio
    (fun r j hj ω _ => by
      rw [hStepEq r j hj ω]
      dsimp only [Δin, Δcomp, Δout]
      simp only [hj, ↓reduceDIte]
      exact (predRealizationCount_threeTerm_decomp (U r) (w r) (hw r) (valid r)
        (k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω)
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (B r j) (B r (j + 1))).1)
    (fun r j hj ω _ => by
      dsimp only [Δout]; simp only [hj, ↓reduceDIte]
      exact (predRealizationCount_threeTerm_decomp (U r) (w r) (hw r) (valid r)
        (k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω)
        (ω ⟨j, Nat.lt_succ_of_lt hj⟩) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) (B r j) (B r (j + 1))).2.2)
    (fun r j hj ω hI => by
      dsimp only [Δin]; simp only [hj, ↓reduceDIte]
      split_ifs with hL
      · exact hInCapGood r j hj ω hI hL.1 hL.2
      · exact hB_in0)
    (fun r j hj ω _ => by
      dsimp only [Δcomp]
      split_ifs
      · exact hCompCapGood r j hj
      · rw [abs_zero]; exact hB_comp0)
    (fun r j hj ω hI => by
      have hFn : (fun ω' => liftPrefixProc Z_pref r (j + 1) ω' - liftPrefixProc Z_pref r j ω') =
          (fun ω' =>
            if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
            else 0) := funext fun ω' => hStepEq r j hj ω'
      rw [hFn]
      by_cases hAct : k_act r ≤ j
      · have hRew : (fun ω' =>
            if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
            else 0) =
            (fun ω' =>
              if j + 1 < prefixStop (rRetire r) ω' then
                (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
                (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
              else 0) := funext fun ω' => by simp [hAct]
        rw [hRew]; exact hSuperGood r j hj ω hI hAct
      · have hZero : (fun ω' =>
            if k_act r ≤ j ∧ j + 1 < prefixStop (rRetire r) ω' then
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B r (j + 1)) -
              (predRealizationCount (U r) (w r) (valid r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B r j)
            else 0) = fun _ => 0 := funext fun ω' => by simp [hAct]
        rw [hZero]; unfold FinProbSpace.condExp; split_ifs <;> simp)
    hQuadInGood hQuadCompGood hQuadOutGood
  refine le_trans (μ.probOf_mono ?_) hTail
  rintro ω ⟨hUpN, hUpLe⟩
  have hEx := (firstFailure_le_iff (fun j => rUp j (pathPrefix ω j))
    ⟨prefixStop rUp ω, Nat.lt_succ_of_le hUpN⟩).mp le_rfl
  rcases hEx with ⟨j, hjLe, r, hLam⟩
  refine ⟨r, j.1, Nat.le_of_lt_succ j.2, le_trans (Fin.le_iff_val_le_val.mp hjLe) hUpLe, ?_⟩
  unfold liftPrefixProc
  have hjN : j.1 ≤ N := Nat.le_of_lt_succ j.2
  simp only [hjN, ↓reduceDIte]
  exact hLam

/-! ### 4. Direct `SeqGridSample` → `concretePaperSpecFull_frozenWindow_tail_coupled` Engine (Theorem 8.5) -/

/-- **UNIFIED `SeqGridSample` FROZEN-WINDOW TAIL ENGINE ON `concretePaperSpecFull` (Theorem 8.5)**:
    Eliminates the existential coupling-space construction `(Ω_coup, μ_coup, π_traj, π_hi, π_lo, FailCoup)`
    of `ConcreteConDischarge.concretePaperSpecFull_frozenWindow_tail_coupled` COMPLETELY by plugging in our
    exact zero-TV sequential Bernoulli-grid coupling (`SeqGridSample`, `seqGridProbSpace`,
    `seqGridProbSpace_glue_marginal_eq_condPrefix`, `seqGridProbSpace_hi_pad_marginal_eq`,
    `seqGridProbSpace_lo_pad_marginal_eq`, `seqGridFailEvent_prob_le`, and `padHypergraph_preserves_all`)!
    Reusable verbatim across `E_con` (`ruleConWinActual`), `E_stk`, and `E_glo` (`R_k, S_k`)! -/
theorem concretePaperSpecFull_seqGrid_frozenWindow_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1))
    (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam p_coup : ℝ}
    (hLam : 1 ≤ lam) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hSeqGrid : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let st₀ := pref₀ (Fin.last (k₀ r).1)
      let m₁ := (k₁ r).1 - (k₀ r).1
      ∀ (_hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell R0))
          (hAWin : ∀ t : Fin m₁, spec.A_cur ((k₀ r).1 + t.1) ⊆ A_win)
          (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
          (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
          (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
          (L_lo L_mid : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (p_c : {c : PaperRefinedCell R0 // c ∈ A_win} → ℝ)
          (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
          (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n R0 → ℝ)
          (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
          (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
          (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
          (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
          (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
          (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
          (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
          let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
            L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
          let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
          let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
          μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam ^ d ≤ dev r) ∧
          (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref r| ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_ref r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ ε_D r) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
            (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
              V_pref r (pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)))) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam)) := by
  refine concretePaperSpecFull_frozenWindow_tail_coupled hn R0 M_dir RB2 C0 uMax eta1 rStop
    k₀ k₁ hkLt V_pref v_ref hLam hpCoup0 ε_mean ε_exc ε_D dev ?_
  intro r pref₀ hG spec μ hPos
  let st₀ := pref₀ (Fin.last (k₀ r).1)
  let m₁ := (k₁ r).1 - (k₀ r).1
  let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
  rcases hSeqGrid r pref₀ hG hPos with
    ⟨R_rej, A_win, hAWin, hFNe, hCardHi, hCardLo, L_lo, L_mid, p_c, hpc0, hpc1,
     pVirtLo, pVirtDel, hlo0, hlo1, hdel0, hdel1, pThinHi, ht0, ht1, ρ_min, D_lo, D_hi,
     H_hi, w_hi, H_lo, w_lo, E_hi, E'_hi, E_lo, E'_lo,
     hFailLe, hwHi, hDegHi, hwLo, hDegLo, hE'0Hi, hE'EHi, hE'0Lo, hE'ELo,
     hE0Hi, hE'Hi, hE0Lo, hE'Lo, hDevHi, hDevLo, hMeanHi, hExc, hMeanLo, hErrD, hSandHi, hSandLo⟩
  let eHi := seqGridHiEquivFin spec st₀ m₁ A_win
  let eLo := seqGridLoEquivFin spec st₀ m₁ A_win
  let pHiSmall := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eHi.symm
  let pLoSmall := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ eLo.symm
  have hpHiSmall0 : ∀ i, 0 ≤ pHiSmall i := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).1
  have hpHiSmall1 : ∀ i, pHiSmall i ≤ 1 := fun i =>
    (seqGridProbHi_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eHi.symm i)).2
  have hpLoSmall0 : ∀ i, 0 ≤ pLoSmall i := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).1
  have hpLoSmall1 : ∀ i, pLoSmall i ≤ 1 := fun i =>
    (seqGridProbLo_bounds L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 (eLo.symm i)).2
  let pHiPad := padBernProb hCardHi pHiSmall
  let pLoPad := padBernProb hCardLo pLoSmall
  have hpHiPad0 : ∀ i, 0 ≤ pHiPad i := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).1
  have hpHiPad1 : ∀ i, pHiPad i ≤ 1 := fun i => (padBernProb_bounds hCardHi hpHiSmall0 hpHiSmall1 i).2
  have hpLoPad0 : ∀ i, 0 ≤ pLoPad i := fun i => (padBernProb_bounds hCardLo hpLoSmall0 hpLoSmall1 i).1
  have hpLoPad1 : ∀ i, pLoPad i ≤ 1 := fun i => (padBernProb_bounds hCardLo hpLoSmall0 hpLoSmall1 i).2
  let H_hiPad := fun j => padHypergraph hCardHi (H_hi j)
  let w_hiPad := fun j => padHyperWeight hCardHi (w_hi j)
  let H_loPad := fun j => padHypergraph hCardLo (H_lo j)
  let w_loPad := fun j => padHyperWeight hCardLo (w_lo j)
  have hEmptyHi : ∀ j, partialExpect pHiPad (H_hiPad j) (w_hiPad j) ∅ = partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
    have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall ∅
    change partialExpect (padBernProb hCardHi pHiSmall) (padHypergraph hCardHi (H_hi j)) (padHyperWeight hCardHi (w_hi j)) ∅ = _
    rw [hP]
    split_ifs with hA
    · simp only [Finset.attach_empty, Finset.image_empty]
    · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
  have hEmptyLo : ∀ j, partialExpect pLoPad (H_loPad j) (w_loPad j) ∅ = partialExpect pLoSmall (H_lo j) (w_lo j) ∅ := fun j => by
    have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall ∅
    change partialExpect (padBernProb hCardLo pLoSmall) (padHypergraph hCardLo (H_lo j)) (padHyperWeight hCardLo (w_lo j)) ∅ = _
    rw [hP]
    split_ifs with hA
    · simp only [Finset.attach_empty, Finset.image_empty]
    · exact absurd (fun _ h => (Finset.notMem_empty _ h).elim) hA
  have hExpPadHi : ∀ j,
      (bernProdSpace pHiPad hpHiPad0 hpHiPad1).expect (hypergraphPoly (H_hiPad j) (w_hiPad j)) =
      partialExpect pHiSmall (H_hi j) (w_hi j) ∅ := fun j => by
    rw [expect_hypergraphPoly_eq_partialExpect_empty, hEmptyHi j]
  have hExpPadLo : ∀ j,
      (bernProdSpace pLoPad hpLoPad0 hpLoPad1).expect (hypergraphPoly (H_loPad j) (w_loPad j)) =
      partialExpect pLoSmall (H_lo j) (w_lo j) ∅ := fun j => by
    rw [expect_hypergraphPoly_eq_partialExpect_empty, hEmptyLo j]
  refine ⟨SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid, inferInstance,
    seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe L_lo L_mid
      p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1,
    fun s => gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st),
    SeqGridFailEvent hmLe ρ_min D_lo D_hi,
    pHiPad, hpHiPad0, hpHiPad1, pLoPad, hpLoPad0, hpLoPad1,
    fun s => padBoolVec hCardHi (seqGridPiHiFin s),
    fun s => padBoolVec hCardLo (seqGridPiLoFin s),
    H_hiPad, w_hiPad, H_loPad, w_loPad, E_hi, E'_hi, E_lo, E'_lo,
    ?_, hFailLe, ?_, ?_, ?_, ?_, ?_, ?_, hE'0Hi, hE'EHi, hE'0Lo, hE'ELo,
    ?_, ?_, ?_, ?_, hDevHi, hDevLo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E
    exact seqGridProbSpace_glue_marginal_eq_condPrefix spec N R_rej m₁ (k₀ r) hmLe A_win hAWin
      pref₀ hFNe hPos L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · intro E
    exact seqGridProbSpace_hi_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_hi A_win
      hCardHi hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · intro E
    exact seqGridProbSpace_lo_pad_marginal_eq spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) N_lo A_win
      hCardLo hAWin hFNe L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1 E
  · intro j; exact (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.1 (hwHi j)
  · intro j; exact (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.2.2 d (hDegHi j)
  · intro j; exact (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.1 (hwLo j)
  · intro j; exact (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.2.2 d (hDegLo j)
  · intro j; rw [hEmptyHi j]; exact hE0Hi j
  · intro j A hANe
    have hP := (padHypergraph_preserves_all hCardHi (H_hi j) (w_hi j)).2.1 pHiSmall A
    change partialExpect pHiPad (H_hiPad j) (w_hiPad j) A ≤ E'_hi j
    rw [hP]
    split_ifs with hA
    · refine hE'Hi j _ ?_
      rcases hANe with ⟨a, ha⟩
      exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    · exact hE'0Hi j
  · intro j; rw [hEmptyLo j]; exact hE0Lo j
  · intro j A hANe
    have hP := (padHypergraph_preserves_all hCardLo (H_lo j) (w_lo j)).2.1 pLoSmall A
    change partialExpect pLoPad (H_loPad j) (w_loPad j) A ≤ E'_lo j
    rw [hP]
    split_ifs with hA
    · refine hE'Lo j _ ?_
      rcases hANe with ⟨a, ha⟩
      exact ⟨⟨a.1, hA a ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    · exact hE'0Lo j
  · rw [hExpPadHi 0]; exact hMeanHi
  · rw [hExpPadHi 1, hExpPadHi 2]; exact hExc
  · rw [hExpPadLo 0]; exact hMeanLo
  · simp_rw [hExpPadLo]; exact hErrD
  · intro s hStop hNF
    have h0 := (padHypergraph_preserves_all hCardHi (H_hi 0) (w_hi 0)).1 (seqGridPiHiFin s)
    have h1 := (padHypergraph_preserves_all hCardHi (H_hi 1) (w_hi 1)).1 (seqGridPiHiFin s)
    have h2 := (padHypergraph_preserves_all hCardHi (H_hi 2) (w_hi 2)).1 (seqGridPiHiFin s)
    dsimp only [H_hiPad, w_hiPad]; rw [h0, h1, h2]
    exact hSandHi s hStop hNF
  · intro s hStop hNF
    have h0 := (padHypergraph_preserves_all hCardLo (H_lo 0) (w_lo 0)).1 (seqGridPiLoFin s)
    have hS : ∀ j : Fin K_loss,
        hypergraphPoly (H_loPad j.succ) (w_loPad j.succ) (padBoolVec hCardLo (seqGridPiLoFin s)) =
        hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) :=
      fun j => (padHypergraph_preserves_all hCardLo (H_lo j.succ) (w_lo j.succ)).1 (seqGridPiLoFin s)
    dsimp only [H_loPad, w_loPad]; rw [h0]
    simp_rw [show ∀ j : Fin K_loss,
        hypergraphPoly (padHypergraph hCardLo (H_lo j.succ)) (padHyperWeight hCardLo (w_lo j.succ))
          (padBoolVec hCardLo (seqGridPiLoFin s)) =
        hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s) from hS]
    exact hSandLo s hStop hNF

/-! ### 5. Concrete `ruleConWinActual`, `ruleConUpActual`, `ruleConPostActual` & Unified `ruleConActual` -/

/-- Concrete `E_con` post-activation retired-frozen two-sided critical-window process:
    freezes `|V(st_k) - T V(k)| - δ_V(k) v_ref(k)` at `k_act` and stops updating on `conTierRetireRule`! -/
noncomputable def conPostBarrierProc {n N R0 M_dir RB2 m_micro M_stk : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k_act : EconIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : (r : EconIdx n R0 M_dir m_micro M_stk) → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EconIdx n R0 M_dir m_micro M_stk → ℕ → ℝ)
    (r : EconIdx n R0 M_dir m_micro M_stk) :
    (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  retiredFrozenPrefProc (k_act r) (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 r)
    (fun k pref =>
      |conTierRawCount hn R0 M_dir RB2 R_bdy hm r (pref (Fin.last k.1)) - TV_pref r k pref| -
        deltaV r k.1 * vRef r k.1)

/-- Concrete `E_con^+` retired-frozen linear one-sided upper-barrier process (`M ∈ [M_aux, M_stk - 1]`):
    freezes `U(st_k) - B_U(k)` at `k_act` and stops updating on `conTierRetireRule`! -/
noncomputable def conUpBarrierProc {n N R0 M_dir RB2 m_micro M_aux M_stk : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k_act : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ)
    (B_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ → ℝ)
    (u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk) :
    (k : Fin (N + 1)) → (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  retiredFrozenPrefProc (k_act u) (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2)
    (fun k pref => conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (pref (Fin.last k.1)) - B_up u k.1)

/-- Concrete frozen-window activation failure rule `ruleConWinActual` for `E_con`. -/
noncomputable def ruleConWinActual {n N R0 M_dir RB2 m_micro M_stk : ℕ}
    (hn : 0 < n) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k₁ : EconIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (v_ref tol : EconIdx n R0 M_dir m_micro M_stk → ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleFrozenWindow k₁
    (fun r pref => conTierRawCount hn R0 M_dir RB2 R_bdy hm r (pref (Fin.last (k₁ r).1)))
    v_ref tol

/-- Concrete `E_con^+` linear one-sided upper-barrier failure rule `ruleConUpActual`. -/
noncomputable def ruleConUpActual {n N R0 M_dir RB2 m_micro M_aux M_stk : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k_act : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ)
    (B_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ → ℝ)
    (lam_up : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleBarrierExceed (conUpBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act B_up) lam_up

/-- Concrete `E_con` post-activation critical-window failure rule `ruleConPostActual`. -/
noncomputable def ruleConPostActual {n N R0 M_dir RB2 m_micro M_stk : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k_act : EconIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : (r : EconIdx n R0 M_dir m_micro M_stk) → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EconIdx n R0 M_dir m_micro M_stk → ℕ → ℝ)
    (lam_post : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleBarrierExceed
    (conPostBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act TV_pref deltaV vRef)
    lam_post

/-- **UNIFIED CONCRETE `I_con` FAILURE RULE (`ruleConActual`)**:
    Combines frozen-window activation (`ruleConWinActual`), intermediate-length upper envelope
    (`ruleConUpActual`, `E_con^+`), and post-activation tracking (`ruleConPostActual`, `E_con`)! -/
noncomputable def ruleConActual {n N R0 M_dir RB2 m_micro M_aux M_stk : ℕ}
    (hn : 0 < n) (C0 uMax eta1 : ℝ) (R_bdy : ℕ) (hm : 0 < m_micro)
    (k₁_win : EconIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (v_ref_win tol_win : EconIdx n R0 M_dir m_micro M_stk → ℝ)
    (k_act_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ)
    (B_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ → ℝ) (lam_up : ℝ)
    (k_act_post : EconIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : (r : EconIdx n R0 M_dir m_micro M_stk) → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EconIdx n R0 M_dir m_micro M_stk → ℕ → ℝ) (lam_post : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  orFailureRule
    (ruleConWinActual hn (M_dir := M_dir) (RB2 := RB2) R_bdy hm k₁_win v_ref_win tol_win)
    (orFailureRule
      (ruleConUpActual hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_up B_up lam_up)
      (ruleConPostActual hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef lam_post))

/-- **COMPLETE UNIFIED `I_con` FIRST-FAILURE TAIL ON `concretePaperSpecFull` (`concretePaperSpecFull_conActual_firstFailure_tail`)**:
    Combines:
    1. Theorem 8.5 frozen-window activation via `concretePaperSpecFull_seqGrid_frozenWindow_tail` (exact zero-TV `SeqGridSample`),
    2. Theorem 8.3 `E_con^+` linear three-term upper-barrier Freedman via `concretePaperSpecFull_predUpperBarrier_tail` (ZERO downward cap on `Δout`),
    3. Section 7.3 post-activation `E_con` supermartingale via `concretePaperSpecFull_conPost_firstFailure_tail` (`PV = 1/100`, `DEM.trend_glo_con_nonpos`)! -/
theorem concretePaperSpecFull_conActual_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 R_bdy m_micro M_aux M_stk : ℕ) (hm : 0 < m_micro)
    (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    (p : ScheduleBase) (q : p.DEMParams)
    -- (A) Frozen-window parameters (`ruleConWinActual`, Theorem 8.5 via `SeqGridSample`):
    (k₀_win k₁_win : EconIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (hkLt : ∀ r, k₀_win r < k₁_win r)
    (v_ref_win : EconIdx n R0 M_dir m_micro M_stk → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam_kv p_coup : ℝ}
    (hLamKV : 1 ≤ lam_kv) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : EconIdx n R0 M_dir m_micro M_stk → ℝ)
    (hSeqGrid : ∀ (r : EconIdx n R0 M_dir m_micro M_stk)
      (pref₀ : Fin ((k₀_win r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀_win r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let st₀ := pref₀ (Fin.last (k₀_win r).1)
      let m₁ := (k₁_win r).1 - (k₀_win r).1
      ∀ (_hPos : 0 < prefixFiberProb μ (k₀_win r) pref₀),
        ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell R0))
          (hAWin : ∀ t : Fin m₁, spec.A_cur ((k₀_win r).1 + t.1) ⊆ A_win)
          (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
          (hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
          (hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
          (L_lo L_mid : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (p_c : {c : PaperRefinedCell R0 // c ∈ A_win} → ℝ)
          (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
          (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n R0 → ℝ)
          (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
          (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
          (pThinHi : Fin m₁ → (Fin n × Fin n) → ℝ)
          (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
          (ρ_min : ℝ) (D_lo D_hi : {c : PaperRefinedCell R0 // c ∈ A_win} → ℕ)
          (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
          (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
          (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          let hmLe : m₁ ≤ N - (k₀_win r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁_win r).2) (k₀_win r).1
          let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀_win r).1 m₁ (N - (k₀_win r).1) A_win hAWin hFNe
            L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
          let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridHiEquivFin spec st₀ m₁ A_win).symm
          let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘ (seqGridLoEquivFin spec st₀ m₁ A_win).symm
          μ_grid.probOf (SeqGridFailEvent hmLe ρ_min D_lo D_hi) ≤ p_coup ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect pHi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pHi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect pLo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A, A.Nonempty → partialExpect pLo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam_kv ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam_kv ^ d ≤ dev r) ∧
          (|partialExpect pHi (H_hi 0) (w_hi 0) ∅ - v_ref_win r| ≤ ε_mean r) ∧
          (partialExpect pHi (H_hi 1) (w_hi 1) ∅ + partialExpect pHi (H_hi 2) (w_hi 2) ∅ ≤ ε_exc r) ∧
          (|partialExpect pLo (H_lo 0) (w_lo 0) ∅ - v_ref_win r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss, partialExpect pLo (H_lo j.succ) (w_lo j.succ) ∅) ≤ ε_D r) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀_win r).1 m₁ (N - (k₀_win r).1) A_win L_lo L_mid,
            (k₁_win r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀_win r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            conTierRawCount hn R0 M_dir RB2 R_bdy hm r
              ((gluePrefixSuffix (k₀_win r) pref₀ (fun i => (s.ω_seq i).st)) (k₁_win r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
              hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
          (∀ s : SeqGridSample spec st₀ R_rej (k₀_win r).1 m₁ (N - (k₀_win r).1) A_win L_lo L_mid,
            (k₁_win r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀_win r) pref₀ (fun i => (s.ω_seq i).st)) →
            ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
            hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
              conTierRawCount hn R0 M_dir RB2 R_bdy hm r
                ((gluePrefixSuffix (k₀_win r) pref₀ (fun i => (s.ω_seq i).st)) (k₁_win r))))
    -- (B) `E_con^+` linear three-term upper-barrier parameters (`ruleConUpActual`, Theorem 8.3):
    (k_act_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ)
    (B_up : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → ℕ → ℝ)
    {B_in B_comp ν_in ν_comp ν_out lam_up R_F_up : ℝ}
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamUpPos : 0 < lam_up)
    (hRatioUp : R_F_up * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam_up / 3)) ≤ lam_up ^ 2)
    (hInCapUp : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω → k_act_up u ≤ j →
      j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω →
      (∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
        if ¬ IsBand3StateValid u.2.template (ω ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
            IsBand3StateValid u.2.template (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) f
        then (1 : ℝ) else 0) ≤ B_in)
    (hCompCapUp : ∀ u, ∀ j < N, |B_up u (j + 1) - B_up u j| ≤ B_comp)
    (hSuperUp : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω → k_act_up u ≤ j →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' =>
          if j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
            (conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B_up u (j + 1)) -
            (conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B_up u j)
          else 0) ω ≤ 0)
    (hQuadInUp : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              if k_act_up u ≤ j ∧
                  j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
                  if ¬ IsBand3StateValid u.2.template (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
                      IsBand3StateValid u.2.template (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) f
                  then (1 : ℝ) else 0
              else 0
            else 0) ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompUp : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if k_act_up u ≤ j ∧
                j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
              B_up u (j + 1) - B_up u j else 0) ^ 2) ω
        else 0) ≤ ν_comp)
    (hQuadOutUp : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              if k_act_up u ≤ j ∧
                  j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
                  if IsBand3StateValid u.2.template (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
                      ¬ IsBand3StateValid u.2.template (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) f
                  then (1 : ℝ) else 0
              else 0
            else 0) ^ 2) ω else 0) ≤ ν_out)
    -- (C) Post-activation `E_con` supermartingale parameters (`ruleConPostActual`, `PV = 1/100`):
    (k_act_post : EconIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : (r : EconIdx n R0 M_dir m_micro M_stk) → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EconIdx n R0 M_dir m_micro M_stk → ℕ → ℝ)
    (hES : ∀ r : EconIdx n R0 M_dir m_micro M_stk,
      r.template.placedSlots.card + r.template.state1Count ≤ q.Mfac)
    (hO : ∀ r : EconIdx n R0 M_dir m_micro M_stk, r.template.openSlots.card ≤ q.Mfac)
    (fV gV Ψ' ln_n θLogDeriv rem : EconIdx n R0 M_dir m_micro M_stk → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : EconIdx n R0 M_dir m_micro M_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let Zp := conPostBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Zp r (j + 1) ω' - liftPrefixProc Zp r j ω') ω ≤
      (-(((1 : ℝ) / 100) * p.c0) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((r.template.openSlots.card : ℝ) + 1) * Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (r.template.state1Count : ℝ) * p.Cdir)
          + 2 * ((r.template.placedSlots.card : ℝ) * q.Cstate * p.uMax + (r.template.state1Count : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : EconIdx n R0 M_dir m_micro M_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.60 * ((1 : ℝ) / 100) * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((r.template.openSlots.card : ℝ) + 1) * gV r j ω ≤ 0.25 * ((1 : ℝ) / 100) * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam_post V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamPostEq : lam_post = c_lam * gv)
    (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapPost : ∀ r : EconIdx n R0 M_dir m_micro M_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let Zp := conPostBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef
      liftPrefixProc Zp r (j + 1) ω - liftPrefixProc Zp r j ω ≤ M_step)
    (hQuadPost : ∀ r : EconIdx n R0 M_dir m_micro M_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let Zp := conPostBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Zp r (j + 1) ω' - liftPrefixProc Zp r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol_win : EconIdx n R0 M_dir m_micro M_stk → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rCon := ruleConActual (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm
      k₁_win v_ref_win tol_win k_act_up B_up lam_up k_act_post TV_pref deltaV vRef lam_post
    let R_F_post := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EconIdx n R0 M_dir m_micro M_stk) : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam_kv) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam_kv)) +
      (Fintype.card (EconPlusIdx n R0 M_dir m_micro M_aux M_stk) : ℝ) * Real.exp (-R_F_up) +
      (Fintype.card (EconIdx n R0 M_dir m_micro M_stk) : ℝ) * Real.exp (-R_F_post) := by
  intro spec μ tol_win rCon R_F_post
  let rWin := ruleConWinActual (N := N) hn (M_dir := M_dir) (RB2 := RB2) R_bdy hm k₁_win v_ref_win tol_win
  let rUp := ruleConUpActual (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_up B_up lam_up
  let rPost := ruleConPostActual (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef lam_post
  -- (1) Frozen-window activation tail via `concretePaperSpecFull_seqGrid_frozenWindow_tail`!
  have hTailWin :
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EconIdx n R0 M_dir m_micro M_stk) : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam_kv) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam_kv)) := by
    exact concretePaperSpecFull_seqGrid_frozenWindow_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
      k₀_win k₁_win hkLt
      (fun r pref => conTierRawCount hn R0 M_dir RB2 R_bdy hm r (pref (Fin.last (k₁_win r).1)))
      v_ref_win hLamKV hpCoup0 ε_mean ε_exc ε_D dev hSeqGrid
  -- (2) `E_con^+` linear three-term upper-barrier tail via `concretePaperSpecFull_predUpperBarrier_tail`!
  have hTailUp :
      μ.probOf (fun ω => prefixStop rUp ω ≤ N ∧ prefixStop rUp ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EconPlusIdx n R0 M_dir m_micro M_aux M_stk) : ℝ) * Real.exp (-R_F_up) := by
    let F_all := (u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk) × (Fin (2 * u.2.pathLen + 1) → Fin n × Fin n)
    let U_u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → Finset F_all := fun u =>
      (band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2)).image (fun f => ⟨u, f⟩)
    let w_u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → F_all → ℝ := fun _ _ => 1
    let valid_u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk → F_all →
        FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun _ uf st =>
      IsBand3StateValid uf.1.2.template st uf.2
    have hInj : ∀ u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk,
        Function.Injective (fun f : Fin (2 * u.2.pathLen + 1) → Fin n × Fin n => (⟨u, f⟩ : F_all)) := by
      intro u f₁ f₂ hEq
      have := Sigma.mk.inj_iff.mp hEq
      exact eq_of_heq this.2
    have hCountEq : ∀ (u : EconPlusIdx n R0 M_dir m_micro M_aux M_stk)
        (st : FullProcessState n (PaperBand1LineIdx n R0)),
        predRealizationCount (U_u u) (w_u u) (valid_u u) st =
        conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 st := by
      intro u st
      unfold predRealizationCount conTierRawCount band3PathCount U_u w_u valid_u
      rw [Finset.sum_image (fun f₁ _ f₂ _ h => hInj u h)]
    have hZUpEq :
        (fun u => retiredFrozenPrefProc (k_act_up u)
            (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2)
            (fun k pref => predRealizationCount (U_u u) (w_u u) (valid_u u) (pref (Fin.last k.1)) - B_up u k.1)) =
        conUpBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_up B_up := by
      funext u
      unfold conUpBarrierProc
      have hG :
          (fun (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
            predRealizationCount (U_u u) (w_u u) (valid_u u) (pref (Fin.last k.1)) - B_up u k.1) =
          (fun (k : Fin (N + 1)) (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) =>
            conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (pref (Fin.last k.1)) - B_up u k.1) := by
        funext k pref; rw [hCountEq u (pref (Fin.last k.1))]
      rw [hG]
    have hUpMain := concretePaperSpecFull_predUpperBarrier_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
      U_u w_u (fun _ _ _ => zero_le_one) valid_u k_act_up
      (fun u => conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) B_up
      hB_in0 hB_comp0 hBpos hνPos hLamUpPos hRatioUp
      (fun u j hj ω hI hAct hRet => by
        have hEq : (∑ uf ∈ U_u u,
              if ¬ valid_u u uf (ω ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ valid_u u uf (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
              then w_u u uf else 0) =
            ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
              if ¬ IsBand3StateValid u.2.template (ω ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
                  IsBand3StateValid u.2.template (ω ⟨j + 1, Nat.succ_lt_succ hj⟩) f
              then (1 : ℝ) else 0 := by
          unfold U_u w_u valid_u
          rw [Finset.sum_image (fun f₁ _ f₂ _ h => hInj u h)]
        rw [hEq]; exact hInCapUp u j hj ω hI hAct hRet)
      hCompCapUp
      (fun u j hj ω hI hAct => by
        have hFn : (fun ω' =>
              if j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                (predRealizationCount (U_u u) (w_u u) (valid_u u) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B_up u (j + 1)) -
                (predRealizationCount (U_u u) (w_u u) (valid_u u) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B_up u j)
              else 0) =
            (fun ω' =>
              if j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                (conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B_up u (j + 1)) -
                (conTierRawCount hn R0 M_dir RB2 R_bdy hm u.2 (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B_up u j)
              else 0) := by
          funext ω'; simp_rw [hCountEq]
        rw [hFn]; exact hSuperUp u j hj ω hI hAct)
      (fun u k hk ω hI => by
        have hEq : ∀ j, (fun ω' =>
              (if hj : j < N then
                if k_act_up u ≤ j ∧
                    j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                  ∑ uf ∈ U_u u,
                    if ¬ valid_u u uf (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ valid_u u uf (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
                    then w_u u uf else 0
                else 0
              else 0) ^ 2) =
            (fun ω' =>
              (if hj : j < N then
                if k_act_up u ≤ j ∧
                    j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                  ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
                    if ¬ IsBand3StateValid u.2.template (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
                        IsBand3StateValid u.2.template (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) f
                    then (1 : ℝ) else 0
                else 0
              else 0) ^ 2) := fun j => by
          funext ω'
          split_ifs with hj
          · congr 1; unfold U_u w_u valid_u; rw [Finset.sum_image (fun f₁ _ f₂ _ h => hInj u h)]
          · rfl
          · rfl
        simp_rw [hEq]; exact hQuadInUp u k hk ω hI)
      hQuadCompUp
      (fun u k hk ω hI => by
        have hEq : ∀ j, (fun ω' =>
              (if hj : j < N then
                if k_act_up u ≤ j ∧
                    j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                  ∑ uf ∈ U_u u,
                    if valid_u u uf (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ ¬ valid_u u uf (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
                    then w_u u uf else 0
                else 0
              else 0) ^ 2) =
            (fun ω' =>
              (if hj : j < N then
                if k_act_up u ≤ j ∧
                    j + 1 < prefixStop (conTierRetireRule hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 u.2) ω' then
                  ∑ f ∈ band3GeoRealizations hn R0 M_dir RB2 hm u.2.template (conTierBdyPred RB2 R_bdy u.2),
                    if IsBand3StateValid u.2.template (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) f ∧
                        ¬ IsBand3StateValid u.2.template (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) f
                    then (1 : ℝ) else 0
                else 0
              else 0) ^ 2) := fun j => by
          funext ω'
          split_ifs with hj
          · congr 1; unfold U_u w_u valid_u; rw [Finset.sum_image (fun f₁ _ f₂ _ h => hInj u h)]
          · rfl
          · rfl
        simp_rw [hEq]; exact hQuadOutUp u k hk ω hI)
    dsimp only at hUpMain
    rw [hZUpEq] at hUpMain
    exact hUpMain
  -- (3) Post-activation `E_con` supermartingale tail via `concretePaperSpecFull_conPost_firstFailure_tail`!
  have hTailPost :
      μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EconIdx n R0 M_dir m_micro M_stk) : ℝ) * Real.exp (-R_F_post) := by
    exact concretePaperSpecFull_conPost_firstFailure_tail hn R0 M_dir RB2 C0 uMax eta1 rStop p q
      (conPostBarrierProc (N := N) hn (M_dir := M_dir) (RB2 := RB2) C0 uMax eta1 R_bdy hm k_act_post TV_pref deltaV vRef)
      (fun r pref0 => retiredFrozenPrefProc_zero _ _ _ pref0)
      (fun r => r.template.placedSlots.card)
      (fun r => r.template.openSlots.card)
      (fun r => r.template.state1Count)
      hES hO (fun _ => (1 : ℝ) / 100) (fun _ => by norm_num)
      fV gV Ψ' ln_n θLogDeriv rem hTrendDecomp hTrendHyp
      hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamPostEq hVLe hMLe hCapPost hQuadPost
  -- Combine all three via `probOf_prefixStop_or_firstFailure_le`!
  have h1 := probOf_prefixStop_or_firstFailure_le μ rWin (orFailureRule rUp rPost) rStop
  have h2 := probOf_prefixStop_or_firstFailure_le μ rUp rPost rStop
  change μ.probOf (fun ω =>
      prefixStop (orFailureRule rWin (orFailureRule rUp rPost)) ω ≤ N ∧
      prefixStop (orFailureRule rWin (orFailureRule rUp rPost)) ω ≤ prefixStop rStop ω) ≤ _
  linarith

end NoThreeInLine.Closure
