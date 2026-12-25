import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.DEM.Ensembles
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteConEnsembleInst

/-!
# Concrete `I_stk` Stacking Ensemble (`E_stk`), Depth-1 `Y_k` Bridge, Character Energy & First-Failure Tail (`ConcreteStkEnsembleInst`)

Completes **Step 5 (`I_stk`)** directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Concrete Rooted Simple-Path Stacking Ensemble `EstkIdx` (Section 5.1(2) & 5.2)**:
   - Reuses `Band3Region`, `Band3PathTemplate`, `retiredFrozenPrefProc`, and
     `concretePaperSpecFull_seqGrid_frozenWindow_tail` directly from `ConcreteConEnsembleInst`;
   - Defines `EstkIdx n R0 M_dir m_micro M_stk` (`1 ≤ m ≤ M_stk`, root `v : Fin n × Fin n` pinned at
     `spineSlot 0`, non-root slots carrying placed/open flags and Band-1 signatures `σ`), automatically `Fintype`;
   - Defines `IsStkGeoPath`, `stkGeoRealizations`, `IsStkStateValid`, `stkRawCount`, proves
     `isStkStateValid_iff_microscopic` (exact bridge to `ConcreteConWindowBridge`), and defines
     exact Section 5.2–5.3 amplifiers `stkCV`, `stkGV`, `stkFV`, `stkDeltaV`, and live-cell
     retirement rule `stkRetireRule`.
2. **Exact Depth-1 `Y_k(v; C_w, D, σ)` Bijection & Pointwise `band3DelProb` Bridge**:
   - `stkDepth1Idx`: concrete depth-1 stacking variable `Y_k(v; C_w, D, σ)`;
   - **`stkRawCount_depth1_eq_band3CollinearPairs`**: proves exact equality between `stkRawCount`
     at depth 1 and `band3CollinearPairs RB2 v (st.placed ∩ cellPts c_w) (stateLabeledOpenSet st (regionPts D) σ)`;
   - **`band3KillerSet_card_eq_self_add_sum_stkY`**: proves exact partition of `|band3KillerSet ∩ V_k(c₂)|`
     into self-hit + sum over `(c_w, σ)` of depth-1 `Y_k` counts;
   - **`abs_band3DelProb_sub_alphaDiscDeriv_le_of_stkY`**: proves the exact pointwise Band-3 hazard
     discrepancy bound from depth-1 `Y_k` tracking and macro open-count tracking — directly discharging
     the pointwise Band-3 premise needed by `ConcreteExtBand2SubstAndFinal` (`hHazB3`) and
     `ConcreteGloRSAndDrift.concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY`!
3. **Concrete Stage-Wise `2^D`-State `L²` Character Energy `E_{χ, s'}(k)` (Section 5.1 Eq. (48)–(50) & 7.2(4))**:
   - `CharEnergyIdx D₀ := NonTrivCharIdx D₀ × Bool × Fin 10594` (automatically `Fintype`);
   - `charYVec`, `charTotalW`, `charResidualR` (proving `sum_charResidualR_eq_zero`), and
     `charEnergyStage` (`0 ≤ charEnergyStage`);
   - **`charEnergyStage_controls_weighted_sum`**: instantiates `DEM.weighted_cauchy_schwarz_pointwise`
     to control Band-3 character migration sums (`egloBand3_char_drift_decomp`) directly from `E_{χ, s'}`;
   - **`charEnergyStage_self_stage_psd`** (`ConcreteStkFullWiring.concrete_blaschke_petkantschin_band3`),
     **`charEnergyStage_future_stage_schur`** (`DEM.schur_test_L2` + `DEM.PhiStage_step_ratio`), and
     **`charEnergyStage_pointwise_Qhat_dominance`** (`DEM.pointwise_Qhat_migration_dominance`).
4. **Unified `ruleStkActual` & Complete `I_stk` First-Failure Tail**:
   - Defines `ruleStkWinActual` (`SeqGridSample` frozen activation windows), `ruleStkPostActual`
     (retired-frozen `E_stk` post-activation supermartingale), `ruleStkCharActual` (stage-wise `L²`
     character energy `E_{χ, s'} - Φ_{s'}^2`), and
     `ruleStkActual := orFailureRule ruleStkWinActual (orFailureRule ruleStkPostActual ruleStkCharActual)`,
     proving **`concretePaperSpecFull_stkActual_firstFailure_tail`** directly on `concretePaperSpecFull`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Concrete Rooted Simple-Path Stacking Ensemble `EstkIdx` & Amplifiers -/

/-- Non-root placed vertex slots `S(T \ {z_0})` of a `Band3PathTemplate`. -/
def Band3PathTemplate.nonRootPlacedSlots {R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m) : Finset (Fin (2 * m + 1)) :=
  T.placedSlots.filter fun i => i.1 ≠ 0

/-- Non-root open vertex slots `O(T \ {z_0})` of a `Band3PathTemplate`. -/
def Band3PathTemplate.nonRootOpenSlots {R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m) : Finset (Fin (2 * m + 1)) :=
  T.openSlots.filter fun i => i.1 ≠ 0

/-- Total number `s_1(T \ {z_0})` of state-`1` Band-1 directions across non-root open slots of `T`. -/
noncomputable def Band3PathTemplate.nonRootState1Count {R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m) : ℕ :=
  ∑ i ∈ T.nonRootOpenSlots, (Finset.univ.filter fun d : PaperBand1DirIdx R0 => T.sig i d = true).card

/-- Concrete rooted simple-path stacking ensemble index `V ∈ E_stk` (Section 5.1(2)):
    - `root : Fin n × Fin n` pinned at `spineSlot 0`;
    - `len : Fin M_stk` encoding path length `m = len.1 + 1 ∈ {1, ..., M_stk}`;
    - `template : Band3PathTemplate R0 M_dir m_micro (len.1 + 1)`.
    Automatically `Fintype`! -/
structure EstkIdx (n R0 M_dir m_micro M_stk : ℕ) where
  root : Fin n × Fin n
  len : Fin M_stk
  template : Band3PathTemplate R0 M_dir m_micro (len.1 + 1)

noncomputable instance instFintypeEstkIdx (n R0 M_dir m_micro M_stk : ℕ) :
    Fintype (EstkIdx n R0 M_dir m_micro M_stk) :=
  Fintype.ofEquiv
    ((Fin n × Fin n) × (l : Fin M_stk) × Band3PathTemplate R0 M_dir m_micro (l.1 + 1))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun r => (r.root, ⟨r.len, r.template⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Path length `m = len.1 + 1 ∈ {1, ..., M_stk}` of an `EstkIdx`. -/
def EstkIdx.pathLen {n R0 M_dir m_micro M_stk : ℕ} (r : EstkIdx n R0 M_dir m_micro M_stk) : ℕ :=
  r.len.1 + 1

/-- Static rooted geometric predicate for a stacking-path realization `f : Fin (2 * (len + 1) + 1) → [0, n)²`:
    - `f (spineSlot 0) = r.root`;
    - `Function.Injective f`;
    - every non-root slot `i` (`i.1 ≠ 0`) lies in `band3RegionPts (r.template.region i)`;
    - every triple `(z_j, u_j, z_{j+1})` is collinear with Band-3 primitive height `> RB2`;
    - distinct triples lie on distinct supporting lines. -/
def IsStkGeoPath {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (r : EstkIdx n R0 M_dir m_micro M_stk)
    (f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) : Prop :=
  Function.Injective f ∧
  f (spineSlot (0 : Fin (r.len.1 + 2))) = r.root ∧
  (∀ i : Fin (2 * (r.len.1 + 1) + 1), i.1 ≠ 0 →
    f i ∈ band3RegionPts hn R0 M_dir hm (r.template.region i)) ∧
  (∀ j : Fin (r.len.1 + 1),
    Collinear (toZ (f (spineSlot j.castSucc))) (toZ (f (midSlot j))) (toZ (f (spineSlot j.succ))) ∧
    RB2 < bdyLineHeight (f (spineSlot j.castSucc), f (spineSlot j.succ))) ∧
  (∀ j₁ j₂ : Fin (r.len.1 + 1), j₁ ≠ j₂ →
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.castSucc))) ∨
    ¬ Collinear (toZ (f (spineSlot j₁.castSucc))) (toZ (f (spineSlot j₁.succ))) (toZ (f (spineSlot j₂.succ))))

/-- Finite set of all static geometric realizations of `r : EstkIdx` on `[0, n)²`. -/
noncomputable def stkGeoRealizations {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (r : EstkIdx n R0 M_dir m_micro M_stk) :
    Finset (Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n) :=
  Finset.univ.filter (IsStkGeoPath hn R0 M_dir RB2 hm r)

/-- Dynamic non-root state-labeled validity in state `st` for a stacking path template `T`:
    every non-root placed slot lies in `st.placed`, and every non-root open slot lies in `st.openSet`
    with exact Band-1 state signature `siteStateSig st (f i) = T.sig i`! -/
def IsStkStateValid {n R0 M_dir m_micro m : ℕ}
    (T : Band3PathTemplate R0 M_dir m_micro m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (f : Fin (2 * m + 1) → Fin n × Fin n) : Prop :=
  (∀ i : Fin (2 * m + 1), i.1 ≠ 0 → T.isPlaced i = true → f i ∈ st.placed) ∧
  (∀ i : Fin (2 * m + 1), i.1 ≠ 0 → T.isPlaced i = false →
    f i ∈ st.openSet ∧ siteStateSig st (f i) = T.sig i)

/-- Exact concrete realization count `V(st)` of a rooted stacking variable `r : EstkIdx` in state `st`! -/
noncomputable def stkRawCount {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (r : EstkIdx n R0 M_dir m_micro M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  ∑ f ∈ stkGeoRealizations hn R0 M_dir RB2 hm r,
    if IsStkStateValid r.template st f then (1 : ℝ) else 0

lemma stkRawCount_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (r : EstkIdx n R0 M_dir m_micro M_stk)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    0 ≤ stkRawCount hn R0 M_dir RB2 hm r st :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **EXACT MICROSCOPIC BRIDGE FOR `IsStkStateValid` (`isStkStateValid_iff_microscopic`)**:
    Under `FullBand1Invariant spec st`, `IsStkStateValid T st f` is equivalent to the exact four
    microscopic events of `ConcreteConWindowBridge.seqGridSample_upper/lower_microscopic_sandwich`
    on `T.nonRootOpenSlots` and `T.nonRootPlacedSlots`! -/
theorem isStkStateValid_iff_microscopic {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {m_micro m : ℕ} (T : Band3PathTemplate R0 M_dir m_micro m)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (f : Fin (2 * m + 1) → Fin n × Fin n) :
    IsStkStateValid T st f ↔
      (∀ z ∈ T.nonRootOpenSlots.image f, z ∈ st.openSet) ∧
      (∀ u ∈ T.nonRootPlacedSlots.image f, u ∈ st.placed) ∧
      (∀ i ∈ T.nonRootOpenSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = true →
        (st.lineState (band1LineOfPtDir d (f i))).1 = 1) ∧
      (∀ i ∈ T.nonRootOpenSlots, ∀ d : PaperBand1DirIdx R0, T.sig i d = false →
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
      have hi1 := Finset.mem_filter.mp hi
      have hi2 := Finset.mem_filter.mp hi1.1
      exact (hOp i hi1.2 hi2.2).1
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      have hi1 := Finset.mem_filter.mp hi
      have hi2 := Finset.mem_filter.mp hi1.1
      exact hPl i hi1.2 hi2.2
    · intro i hi d hdT
      have hi1 := Finset.mem_filter.mp hi
      have hi2 := Finset.mem_filter.mp hi1.1
      have hSig := congrFun (hOp i hi1.2 hi2.2).2 d
      unfold siteStateSig at hSig
      rw [hdT] at hSig
      exact congrArg Fin.val (decide_eq_true_eq.mp hSig)
    · intro i hi d hdF
      have hi1 := Finset.mem_filter.mp hi
      have hi2 := Finset.mem_filter.mp hi1.1
      have hOpen := (hOp i hi1.2 hi2.2).1
      have hSig := congrFun (hOp i hi1.2 hi2.2).2 d
      unfold siteStateSig at hSig
      rw [hdF] at hSig
      have hNe1 : st.lineState (band1LineOfPtDir d (f i)) ≠ 1 := decide_eq_false_iff_not.mp hSig
      have hNe1Val : (st.lineState (band1LineOfPtDir d (f i))).1 ≠ 1 :=
        fun h => hNe1 (Fin.ext h)
      have hL2 := hLt2 (f i) hOpen d
      omega
  · rintro ⟨hOp, hPl, hL1, hL0⟩
    refine ⟨?_, ?_⟩
    · intro i hi0 hiT
      have hiMem : i ∈ T.nonRootPlacedSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩, hi0⟩
      exact hPl (f i) (Finset.mem_image_of_mem f hiMem)
    · intro i hi0 hiF
      have hiMem : i ∈ T.nonRootOpenSlots :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiF⟩, hi0⟩
      refine ⟨hOp (f i) (Finset.mem_image_of_mem f hiMem), ?_⟩
      funext d
      unfold siteStateSig
      cases hd : T.sig i d
      · exact decide_eq_false (fun h => by
          have hV := congrArg Fin.val h
          rw [hL0 i hiMem d hd] at hV
          exact Nat.zero_ne_one hV)
      · exact decide_eq_true (Fin.ext (hL1 i hiMem d hd))

/-- Exact Section 5.2 Eq. (117) stacking hierarchy coefficient `c_V = L^{15} B_stk^{M_stk - m}`. -/
noncomputable def stkCV {p : ScheduleBase} (q : p.DEMParams) (n m : ℕ) : ℝ :=
  (egloL n) ^ 15 * (q.Bstk : ℝ) ^ (p.Mstk - m)

lemma stkCV_pos {p : ScheduleBase} (q : p.DEMParams) {n : ℕ} (hn2 : 2 ≤ n) (m : ℕ) :
    0 < stkCV q n m := by
  unfold stkCV
  have hL := egloL_pos hn2
  have hB : (0 : ℝ) < (q.Bstk : ℝ) := by exact_mod_cast q.Bstk_pos
  positivity

/-- Exact Section 5.2 Eq. (108)–(112) turn-on amplifier `g_V(k)` for `r : EstkIdx` (`P_{g_V} = 1`). -/
noncomputable def stkGV (p : ScheduleBase) (q : p.DEMParams) {n R0 M_dir m_micro M_stk : ℕ}
    (r : EstkIdx n R0 M_dir m_micro M_stk)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ)
    (k : ℕ) : ℝ :=
  let L_n := egloL n
  let ln_n := Real.log (n : ℝ)
  let t_k := (k : ℝ) / (n : ℝ)
  let T := r.template
  stkCV q n r.pathLen * egloEClock p n k * L_n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (q.K2 * t_k) *
    (∏ i ∈ T.nonRootPlacedSlots,
      localAmp q.K1 ln_n (ρ_cell (band3RegionCell (T.region i)) k) *
        (1 + 1 / ρ_cell (band3RegionCell (T.region i)) k)) *
    (∏ i ∈ T.nonRootOpenSlots,
      ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx R0 => T.sig i d = true),
        localAmp q.K1 ln_n (β1_dir (band3RegionCell (T.region i)) d k) *
          (1 + 1 / β1_dir (band3RegionCell (T.region i)) d k))

/-- Exact Section 5.2 bulk error scale `f_V(k) = c_V * e(t_k)` (`P_V = 1`) for `E_stk`. -/
noncomputable def stkFV (p : ScheduleBase) (q : p.DEMParams) (n m k : ℕ) : ℝ :=
  stkCV q n m * egloEClock p n k

/-- Exact Section 5.2 combined inhomogeneous error scale `δ_V(k) = f_V(k) + 2 g_V(k)` for `E_stk`. -/
noncomputable def stkDeltaV (p : ScheduleBase) (q : p.DEMParams) {n R0 M_dir m_micro M_stk : ℕ}
    (r : EstkIdx n R0 M_dir m_micro M_stk)
    (ρ_cell : PaperRefinedCell R0 → ℕ → ℝ)
    (β1_dir : PaperRefinedCell R0 → PaperBand1DirIdx R0 → ℕ → ℝ)
    (k : ℕ) : ℝ :=
  stkFV p q n r.pathLen k + 2 * stkGV p q r ρ_cell β1_dir k

/-- Exact live-cell retirement predicate for `r : EstkIdx`: fires once any non-root open vertex's
    parent macro cell has passed its live exit tick `paperRefinedCellExitTick n R0 c < k`! -/
def stkRetiredAt {n R0 M_dir m_micro M_stk : ℕ}
    (k : ℕ) (r : EstkIdx n R0 M_dir m_micro M_stk) : Prop :=
  ∃ i ∈ r.template.nonRootOpenSlots,
    paperRefinedCellExitTick n R0 (band3RegionCell (r.template.region i)) < k

/-- Prefix-adapted retirement stopping rule `J_V` (`stkRetireRule`) for an `EstkIdx`. -/
def stkRetireRule {n N R0 M_dir m_micro M_stk : ℕ}
    (r : EstkIdx n R0 M_dir m_micro M_stk) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k _ => stkRetiredAt k.1 r

/-! ### 2. Exact Depth-1 `Y_k(v; C_w, D, σ)` Bijection & Pointwise `band3DelProb` Bridge -/

/-- Concrete depth-1 stacking variable index `Y_k(v; C_w, D, σ) ∈ E_stk` (Section 5.1(2)):
    root `v` at slot `0`, placed vertex `u_1` in macro cell `c_w` at slot `1`, and open vertex `z_1`
    in region `D` with Band-1 signature `σ` at slot `2`! -/
def stkDepth1Idx {n R0 M_dir m_micro M_stk : ℕ} (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (D : Band3Region R0 M_dir m_micro)
    (σ : Band1StateSig R0) : EstkIdx n R0 M_dir m_micro M_stk where
  root := v
  len := ⟨0, hM⟩
  template :=
    { isPlaced := fun i => decide (i.1 = 1)
      region := fun i => if i.1 = 2 then D else Sum.inl c_w
      sig := fun _ => σ }

/-- **EXACT DEPTH-1 `Y_k` BIJECTION (`stkRawCount_depth1_eq_band3CollinearPairs`)**:
    For every `v`, macro cell `c_w`, region `D`, Band-1 state signature `σ`, and state `st`,
    `stkRawCount` on `stkDepth1Idx hM v c_w D σ` equals `band3CollinearPairs RB2 v` between
    `st.placed ∩ cellPts c_w` and `stateLabeledOpenSet st (regionPts D) σ` **IDENTICALLY**! -/
theorem stkRawCount_depth1_eq_band3CollinearPairs
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro) (hM : 1 ≤ M_stk)
    (v : Fin n × Fin n)
    (c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir})
    (D : Band3Region R0 M_dir m_micro)
    (σ : Band1StateSig R0)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) :
    stkRawCount hn R0 M_dir RB2 hm (stkDepth1Idx hM v c_w D σ) st =
      (band3CollinearPairs RB2 v
        (st.placed ∩ paperRefinedCellPts hn R0 M_dir c_w.1)
        (stateLabeledOpenSet st (band3RegionPts hn R0 M_dir hm D) σ) : ℝ) := by
  let r := stkDepth1Idx (n := n) (R0 := R0) (M_dir := M_dir) (m_micro := m_micro) hM v c_w D σ
  have hSumCard : stkRawCount hn R0 M_dir RB2 hm r st =
      (((stkGeoRealizations hn R0 M_dir RB2 hm r).filter
        (IsStkStateValid r.template st)).card : ℝ) := by
    unfold stkRawCount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hSumCard]
  congr 1
  let LHS := (stkGeoRealizations hn R0 M_dir RB2 hm r).filter (IsStkStateValid r.template st)
  let RHS := ((st.placed ∩ paperRefinedCellPts hn R0 M_dir c_w.1) ×ˢ
      stateLabeledOpenSet st (band3RegionPts hn R0 M_dir hm D) σ).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))
  change LHS.card = RHS.card
  refine Finset.card_bij (fun f _ => (f ⟨1, by omega⟩, f ⟨2, by omega⟩)) ?_ ?_ ?_
  · intro f hf
    have hMem := Finset.mem_filter.mp hf
    have hGeo : IsStkGeoPath hn R0 M_dir RB2 hm r f := (Finset.mem_filter.mp hMem.1).2
    have hVal : IsStkStateValid r.template st f := hMem.2
    rcases hGeo with ⟨hInj, hRoot, hReg, hTrip, _⟩
    have hf0 : f ⟨0, by omega⟩ = v := hRoot
    have h1Reg : f ⟨1, by omega⟩ ∈ paperRefinedCellPts hn R0 M_dir c_w.1 := by
      have hR := hReg ⟨1, by omega⟩ Nat.one_ne_zero
      simpa [r, stkDepth1Idx, band3RegionPts] using hR
    have h2Reg : f ⟨2, by omega⟩ ∈ band3RegionPts hn R0 M_dir hm D := by
      have hR := hReg ⟨2, by omega⟩ (Nat.succ_ne_zero 1)
      simpa [r, stkDepth1Idx] using hR
    have h1Pl : f ⟨1, by omega⟩ ∈ st.placed := hVal.1 ⟨1, by omega⟩ Nat.one_ne_zero (by simp [r, stkDepth1Idx])
    have h2Op : f ⟨2, by omega⟩ ∈ st.openSet ∧ siteStateSig st (f ⟨2, by omega⟩) = σ :=
      hVal.2 ⟨2, by omega⟩ (Nat.succ_ne_zero 1) (by simp [r, stkDepth1Idx])
    have hvw : v ≠ f ⟨1, by omega⟩ := fun h =>
      Nat.zero_ne_one (congrArg Fin.val (hInj (hf0.trans h)))
    have hvz : v ≠ f ⟨2, by omega⟩ := fun h => by
      have h02 : (0 : ℕ) = 2 := congrArg Fin.val (hInj (hf0.trans h))
      omega
    have hwz : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
      have h12 : (1 : ℕ) = 2 := congrArg Fin.val (hInj h)
      omega
    have hT0 := hTrip ⟨0, Nat.zero_lt_one⟩
    have hCol : Collinear (toZ v) (toZ (f ⟨1, by omega⟩)) (toZ (f ⟨2, by omega⟩)) := by
      have hC := hT0.1
      change Collinear (toZ (f ⟨0, by omega⟩)) (toZ (f ⟨1, by omega⟩)) (toZ (f ⟨2, by omega⟩)) at hC
      rwa [hf0] at hC
    have hBdyH : RB2 < rInfVec (primVec (((f ⟨2, by omega⟩).1 : ℤ) - (v.1 : ℤ),
        ((f ⟨2, by omega⟩).2 : ℤ) - (v.2 : ℤ))) := by
      have hH := hT0.2
      change RB2 < bdyLineHeight (f ⟨0, by omega⟩, f ⟨2, by omega⟩) at hH
      rw [hf0] at hH
      exact hH
    have hu1 : (((f ⟨2, by omega⟩).1 : ℤ) - (v.1 : ℤ), ((f ⟨2, by omega⟩).2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvz
      have h1 : ((f ⟨2, by omega⟩).1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : ((f ⟨2, by omega⟩).2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : (((f ⟨1, by omega⟩).1 : ℤ) - (v.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvw
      have h1 : ((f ⟨1, by omega⟩).1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : ((f ⟨1, by omega⟩).2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 (((f ⟨2, by omega⟩).1 : ℤ) - (v.1 : ℤ), ((f ⟨2, by omega⟩).2 : ℤ) - (v.2 : ℤ))
        (((f ⟨1, by omega⟩).1 : ℤ) - (v.1 : ℤ), ((f ⟨1, by omega⟩).2 : ℤ) - (v.2 : ℤ)) = 0 := by
      have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol
      unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
    have hH1 : RB2 < rInfVec (primVec (((f ⟨1, by omega⟩).1 : ℤ) - (v.1 : ℤ),
        ((f ⟨1, by omega⟩).2 : ℤ) - (v.2 : ℤ))) :=
      (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hBdyH
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨h1Pl, h1Reg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h2Op.1, h2Reg⟩, h2Op.2⟩⟩, hvw, hvz, hwz, hCol, hH1⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hRoot1 : f₁ ⟨0, by omega⟩ = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2.1
    have hRoot2 : f₂ ⟨0, by omega⟩ = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2.1
    have hEq1 : f₁ ⟨1, by omega⟩ = f₂ ⟨1, by omega⟩ := (Prod.mk.inj hEq).1
    have hEq2 : f₁ ⟨2, by omega⟩ = f₂ ⟨2, by omega⟩ := (Prod.mk.inj hEq).2
    funext i
    match i with
    | ⟨0, _⟩ => exact hRoot1.trans hRoot2.symm
    | ⟨1, _⟩ => exact hEq1
    | ⟨2, _⟩ => exact hEq2
  · intro wz hwz
    have hM := Finset.mem_filter.mp hwz
    rcases Finset.mem_product.mp hM.1 with ⟨h1M, h2M⟩
    rcases Finset.mem_inter.mp h1M with ⟨h1Pl, h1Reg⟩
    rcases Finset.mem_filter.mp h2M with ⟨h2O, h2Sig⟩
    rcases Finset.mem_inter.mp h2O with ⟨h2Op, h2Reg⟩
    rcases hM.2 with ⟨hvw, hvz, hne, hCol, hH1⟩
    let f : Fin (2 * (r.len.1 + 1) + 1) → Fin n × Fin n := fun i =>
      if i.1 = 0 then v else if i.1 = 1 then wz.1 else wz.2
    refine ⟨f, ?_, rfl⟩
    have hInj : Function.Injective f := by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact (hvw hij).elim
      | ⟨0, _⟩, ⟨2, _⟩ => exact (hvz hij).elim
      | ⟨1, _⟩, ⟨0, _⟩ => exact (hvw hij.symm).elim
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ => exact (hne hij).elim
      | ⟨2, _⟩, ⟨0, _⟩ => exact (hvz hij.symm).elim
      | ⟨2, _⟩, ⟨1, _⟩ => exact (hne hij.symm).elim
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
    have hu1 : ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvw
      have h1 : (wz.1.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (wz.1.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hu2 : ((wz.2.1 : ℤ) - (v.1 : ℤ), (wz.2.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
      intro h0; apply hvz
      have h1 : (wz.2.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
      have h2 : (wz.2.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
      exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
    have hDet : det2 ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ))
        ((wz.2.1 : ℤ) - (v.1 : ℤ), (wz.2.2 : ℤ) - (v.2 : ℤ)) = 0 :=
      (collinear_iff_det2_eq_zero _ _ _).mp hCol
    have hH2 : RB2 < bdyLineHeight (v, wz.2) := by
      unfold bdyLineHeight Process.toZ
      exact (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hH1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, ?_⟩
    · refine ⟨hInj, rfl, ?_, ?_, fun j₁ j₂ hNe => (hNe (Fin.ext (by have := j₁.2; have := j₂.2; dsimp [r, stkDepth1Idx] at *; omega))).elim⟩
      · intro i hi0
        match i with
        | ⟨0, _⟩ => exact (hi0 rfl).elim
        | ⟨1, _⟩ => simpa [f, r, stkDepth1Idx, band3RegionPts] using h1Reg
        | ⟨2, _⟩ => simpa [f, r, stkDepth1Idx] using h2Reg
      · intro j
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.2; dsimp [r, stkDepth1Idx] at *; omega)
        subst hj0
        exact ⟨hCol, hH2⟩
    · refine ⟨?_, ?_⟩
      · intro i hi0 hiT
        match i with
        | ⟨0, _⟩ => exact (hi0 rfl).elim
        | ⟨1, _⟩ => exact h1Pl
        | ⟨2, _⟩ => simp [r, stkDepth1Idx] at hiT
      · intro i hi0 hiF
        match i with
        | ⟨0, _⟩ => exact (hi0 rfl).elim
        | ⟨1, _⟩ => simp [r, stkDepth1Idx] at hiF
        | ⟨2, _⟩ => exact ⟨h2Op, h2Sig⟩

/-- Polymorphic helper: pointwise off-self Band-3 killer cardinality equals `band3CollinearPairs RB2 v st.placed S_w`
    (independent of `certStageGrid` so kernel `whnf` is instant!). -/
private lemma mem_band3KillerSet_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v w : Fin n × Fin n) :
    w ∈ band3KillerSet spec st v ↔
      w ∈ st.openSet ∧ v ∈ geometricBlocked st.placed w ∧
      w ∉ band2KillerSet spec st v ∧ ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l := by
  unfold band3KillerSet
  exact Finset.mem_filter

private lemma band3KillerSet_card_eq_self_add_collinearPairs_gen
    {n k R0 RB2 : ℕ} {C : Type*} (hR0RB2 : R0 ≤ RB2)
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2 : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant spec st) (hInvSt : StateInvariant k st.toProcessState)
    {v : Fin n × Fin n} (hvOpen : v ∈ st.openSet)
    (S_w : Finset (Fin n × Fin n)) (hSwOpen : S_w ⊆ st.openSet) :
    ((band3KillerSet spec st v ∩ S_w).card : ℝ) =
      (if v ∈ band3KillerSet spec st v ∩ S_w then (1 : ℝ) else 0) +
      (band3CollinearPairs RB2 v st.placed S_w : ℝ) := by
  rw [band3KillerSet_card_exact_eq_sum_placed spec st hInvSt hvOpen S_w]
  congr 1
  have hNat :
      (∑ p ∈ st.placed,
        ((band3KillerSet spec st v ∩ S_w).filter
          (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))).card) =
      band3CollinearPairs RB2 v st.placed S_w := by
    have hLhsEq : (∑ p ∈ st.placed,
          ((band3KillerSet spec st v ∩ S_w).filter
            (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))).card) =
        ((st.placed ×ˢ S_w).filter fun pw =>
          pw.2 ∈ band3KillerSet spec st v ∧ pw.2 ≠ v ∧
          Collinear (toZ pw.1) (toZ pw.2) (toZ v)).card := by
      have hPart : ((st.placed ×ˢ S_w).filter fun pw =>
            pw.2 ∈ band3KillerSet spec st v ∧ pw.2 ≠ v ∧
            Collinear (toZ pw.1) (toZ pw.2) (toZ v)) =
          st.placed.biUnion fun p =>
            ((band3KillerSet spec st v ∩ S_w).filter
              (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))).image (fun w => (p, w)) := by
        ext ⟨p, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_inter, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hp, hw⟩, hB3, hne, hC⟩ => ⟨p, hp, w, ⟨⟨hB3, hw⟩, hne, hC⟩, rfl, rfl⟩,
          fun ⟨_, hp', _, ⟨⟨hB3, hw⟩, hne, hC⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨⟨hp', hw⟩, hB3, hne, hC⟩⟩
      rw [hPart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ =>
          (Finset.card_image_of_injective _ fun w₁ w₂ h => (Prod.mk.inj h).2).symm
      · intro p₁ _ p₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro ⟨p, w⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, hE1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hE2⟩
        exact hNe ((Prod.mk.inj hE1).1.trans (Prod.mk.inj hE2).1.symm)
    rw [hLhsEq]
    unfold band3CollinearPairs
    congr 1; ext ⟨p, w⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp, hw⟩, hwB3, hwv, hCol⟩
      have hwOpen : w ∈ st.openSet := hSwOpen hw
      have hDisj : Disjoint st.openSet st.placed := hInvSt.2.1
      have hvp : v ≠ p := fun h => Finset.disjoint_left.mp hDisj (h ▸ hvOpen) hp
      have hpw : p ≠ w := fun h => Finset.disjoint_left.mp hDisj hwOpen (h ▸ hp)
      have hCol' : Collinear (toZ v) (toZ p) (toZ w) := by
        rw [collinear_symm_12, collinear_symm_23]; exact hCol
      rcases band3KillerSet_rInf_gt_RB2_gen spec hLine hB2 st hInv1 hInvSt hvOpen hwB3 hwv with
        ⟨_, _, _, _, _, hR_wv⟩
      have hu1 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hwv
        have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
      have hu2 : ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hvp
        have h1 : (p.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (p.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hDet : det2 ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))
          ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) = 0 := by
        have hc := (collinear_iff_det2_eq_zero _ _ _).mp hCol'
        unfold Process.toZ at hc; unfold det2 at hc ⊢; dsimp only at hc ⊢; linarith
      exact ⟨⟨hp, hw⟩, hvp, hwv.symm, hpw, hCol', (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hR_wv⟩
    · rintro ⟨⟨hp, hw⟩, hvp, hvw, hpw, hCol', hR_pv⟩
      have hwOpen : w ∈ st.openSet := hSwOpen hw
      have hCol : Collinear (toZ p) (toZ w) (toZ v) := by
        rw [collinear_symm_23, collinear_symm_12]; exact hCol'
      have hu1 : ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hvp
        have h1 : (p.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (p.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hu2 : ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) ≠ (0, 0) := by
        intro h0; apply hvw
        have h1 : (w.1 : ℤ) = (v.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
        have h2 : (w.2 : ℤ) = (v.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
        exact Prod.ext (Fin.ext (by exact_mod_cast h1.symm)) (Fin.ext (by exact_mod_cast h2.symm))
      have hDet : det2 ((p.1 : ℤ) - (v.1 : ℤ), (p.2 : ℤ) - (v.2 : ℤ))
          ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 :=
        (collinear_iff_det2_eq_zero _ _ _).mp hCol'
      have hR_wv : RB2 < rInfVec (primVec ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ))) :=
        (primVec_rInf_eq_of_det2_zero hu1 hu2 hDet) ▸ hR_pv
      refine ⟨⟨hp, hw⟩, ?_, hvw.symm, hCol⟩
      rw [mem_band3KillerSet_iff]
      refine ⟨hwOpen, ?_, ?_, ?_⟩
      · unfold geometricBlocked
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ v, Or.inr ⟨p, hp, hCol⟩⟩
      · intro hMemB2
        rcases band2KillerSet_rInf_bounds_gen spec hB2 st hMemB2 with ⟨_, _, _, _, _, _, hLeRB2⟩
        exact Nat.not_lt_of_ge hLeRB2 hR_wv
      · intro l hl hwLine
        have hvLine : v ∈ spec.linePts l := (Finset.mem_filter.mp hl).2.2
        rw [hLine l] at hwLine hvLine
        have hEqL : l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) = l.dir.1 * (v.2 : ℤ) - l.dir.2 * (v.1 : ℤ) := by
          have h1 := (Finset.mem_filter.mp hwLine).2
          have h2 := (Finset.mem_filter.mp hvLine).2
          linarith
        have hDetL : det2 l.dir ((w.1 : ℤ) - (v.1 : ℤ), (w.2 : ℤ) - (v.2 : ℤ)) = 0 := by
          unfold det2; dsimp only; linarith
        have hEqDir := primVec_rInf_eq_of_det2_zero l.dir_ne_zero hu2 hDetL
        have hDirMem : isPaperBand1Dir R0 l.dir := (Finset.mem_filter.mp l.dirIdx.2).2
        have hPrimL : IsPrimitiveVec l.dir := by
          rcases hDirMem with ⟨_, h10 | h01⟩ | ⟨hP, _⟩
          · rw [h10]; unfold IsPrimitiveVec; decide
          · rw [h01]; unfold IsPrimitiveVec; decide
          · exact hP
        have hPrimEq : rInfVec (primVec l.dir) = rInfVec l.dir := by
          unfold primVec gcdVec
          have hG : l.dir.1.natAbs.gcd l.dir.2.natAbs = 1 := hPrimL
          rw [hG]; simp
        have hDirLeR0 : rInfVec l.dir ≤ R0 := by
          rcases hDirMem with ⟨hR1, h10 | h01⟩ | ⟨_, _, hLe, _⟩
          · rw [h10]; unfold rInfVec; simpa using hR1
          · rw [h01]; unfold rInfVec; simpa using hR1
          · exact hLe
        exact Nat.not_lt_of_ge (le_trans (by rw [← hEqDir, hPrimEq]; exact hDirLeR0) hR0RB2) hR_wv
  exact_mod_cast hNat

/-- **EXACT POINTWISE `band3KillerSet` DECOMPOSITION INTO DEPTH-1 `Y_k` VARIABLES (`band3KillerSet_card_eq_self_add_sum_stkY`)**:
    For every open site `v ∈ st.openSet` and macro cell `c₂`, `|band3KillerSet spec st v ∩ V_k(c₂)|`
    equals the self-hit indicator PLUS the exact sum of depth-1 `Y_k(v; c_w, c₂, σ)` counts! -/
theorem band3KillerSet_card_eq_self_add_sum_stkY
    {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro) (hM : 1 ≤ M_stk) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (hCover : ∀ p : Fin n × Fin n, paperRefinedCellOfPt hn R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    {v : Fin n × Fin n} (hvOpen : v ∈ st.openSet)
    (c₂ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    ((band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂.1)).card : ℝ) =
      (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂.1) then (1 : ℝ) else 0) +
      ∑ c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir},
        ∑ σ : Band1StateSig R0,
          stkRawCount hn R0 M_dir RB2 hm (stkDepth1Idx (M_stk := M_stk) hM v c_w (Sum.inl c₂) σ) st := by
  intro spec
  rw [band3KillerSet_card_eq_self_add_collinearPairs_gen hR0RB2 spec (fun _ => rfl) rfl
    st hInv1 hInvSt hvOpen _ Finset.inter_subset_left]
  congr 1
  simp_rw [stkRawCount_depth1_eq_band3CollinearPairs]
  let SubCell := {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  have hPlacedUnion : (Finset.univ : Finset SubCell).biUnion
      (fun c_w => st.placed ∩ paperRefinedCellPts hn R0 M_dir c_w.1) = st.placed := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp =>
      ⟨⟨paperRefinedCellOfPt hn R0 M_dir p, hCover p⟩, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩⟩
  have hOpenUnion : (Finset.univ : Finset (Band1StateSig R0)).biUnion
      (fun σ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂.1) σ) =
      st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂.1 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨siteStateSig st p, hp, rfl⟩⟩
  have hDisjPl : ((Finset.univ : Finset SubCell) : Set SubCell).PairwiseDisjoint
      (fun c_w => st.placed ∩ paperRefinedCellPts hn R0 M_dir c_w.1) := fun a _ b _ hNe =>
    (paperRefinedCellPts_disjoint hn R0 M_dir (fun h => hNe (Subtype.ext h))).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hDisjSig : ((Finset.univ : Finset (Band1StateSig R0)) : Set _).PairwiseDisjoint
      (fun σ => stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂.1) σ) := fun σ₁ _ σ₂ _ hNe => by
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change (band3CollinearPairs RB2 v st.placed (st.openSet ∩ paperRefinedCellPts hn R0 M_dir c₂.1) : ℝ) =
    ∑ c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir},
      ∑ σ : Band1StateSig R0,
        (band3CollinearPairs RB2 v (st.placed ∩ paperRefinedCellPts hn R0 M_dir c_w.1)
          (stateLabeledOpenSet st (paperRefinedCellPts hn R0 M_dir c₂.1) σ) : ℝ)
  rw [← band3CollinearPairs_biUnion RB2 v _ _ hDisjPl _ _ hDisjSig, hPlacedUnion, hOpenUnion]

/-- Deterministic reference value `y_ref(k, v; c_w, c₂, σ)` for depth-1 stacking variable `Y_k`! -/
noncomputable def stkYRef {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (k : ℕ)
    (v : Fin n × Fin n) (c_w c₂ : PaperRefinedCell R0) (σ : Band1StateSig R0) : ℝ :=
  (unifiedStepCellDensityGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) n k c_w / (n : ℝ)) *
    (band1SigProbStep M_dir n k c₂ σ *
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂) *
    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c_w)
      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)

lemma stkYRef_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (k : ℕ)
    (v : Fin n × Fin n) (c_w c₂ : PaperRefinedCell R0) (σ : Band1StateSig R0) :
    0 ≤ stkYRef hn R0 M_dir RB2 C0 uMax eta1 k v c_w c₂ σ := by
  unfold stkYRef
  have hρ := unifiedStepCellDensityGen_nonneg (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k c_w
  have hSig : 0 ≤ band1SigProbStep M_dir n k c₂ σ := by
    unfold band1SigProbStep band1SigProbStepGen
    refine Finset.prod_nonneg fun d _ => ?_
    cases σ d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
    · simp only [↓reduceIte]
      unfold band1Beta1StepGen beta1Of
      exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
  have hQ : 0 ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ := (Real.exp_pos _).le
  positivity

/-- **EXACT POINTWISE `band3DelProb` BOUND FROM DEPTH-1 `Y_k` TRACKING (`abs_band3DelProb_sub_alphaDiscDeriv_le_of_stkY`)**:
    Directly proves that on any `FullBand1Invariant` + `StateInvariant` state with:
    - macro open-cell tracking `|Q_k(c₂) - concreteQRef k c₂| ≤ ε_Q * concreteQRef k c₂` (`ε_Q ≤ 1/2`),
    - depth-1 `Y_k` tracking `|Y_k(v; c_w, c₂, σ) - stkYRef k v c_w c₂ σ| ≤ ε_Y * stkYRef k v c_w c₂ σ`,
    - macro-cell area accuracy `|polyArea c₂ * n² / |cellPts c₂| - 1| ≤ ε_area`,
    the ACTUAL Band-3 site deletion probability `band3DelProb spec k st v` matches
    `concreteAlphaDiscDerivGen ... k v * (ln n / n)` up to the explicit relative error
    `2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area` plus the exact `O(1/n)` self-hit term!
    Directly discharges `hHazB3` in `ConcreteExtBand2SubstAndFinal` and the pointwise Band-3 premise of
    `ConcreteGloRSAndDrift.concretePaperSpecFull_band1LineSubstParamsValid_of_pointwiseY`! -/
theorem abs_band3DelProb_sub_alphaDiscDeriv_le_of_stkY
    {n k : ℕ} (hn2 : 2 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro) (hM : 1 ≤ M_stk) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (hCover : ∀ p : Fin n × Fin n,
      paperRefinedCellOfPt (by omega : 0 < n) R0 M_dir p ∈ paperRefinedCellFinset R0 M_dir)
    (hActiveMem : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      c₂ ∈ paperRefinedCellFinset R0 M_dir)
    {v : Fin n × Fin n} (hvOpen : v ∈ st.openSet)
    {ε_Q ε_Y ε_area : ℝ} (hεQ0 : 0 ≤ ε_Q) (hεQHalf : ε_Q ≤ 1 / 2)
    (hεY0 : 0 ≤ ε_Y) (hεA0 : 0 ≤ ε_area)
    (hAreaAcc : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0 →
      0 < polyArea R0 M_dir c₂ ∧
      |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) /
          ((paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) - 1| ≤ ε_area)
    (hActiveCardNe : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card ≠ 0)
    (hQTrack : ∀ c₂ ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
      |((st.openSet ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c₂).card : ℝ) -
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂| ≤
        ε_Q * concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c₂)
    (hYTrack : ∀ (c₂ : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}),
      c₂.1 ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k →
      ∀ (c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}) (σ : Band1StateSig R0),
        |stkRawCount (by omega : 0 < n) R0 M_dir RB2 hm
            (stkDepth1Idx (M_stk := M_stk) hM v c_w (Sum.inl c₂) σ) st -
          stkYRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k v c_w.1 c₂.1 σ| ≤
        ε_Y * stkYRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k v c_w.1 c₂.1 σ) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let α_rate := concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    |band3DelProb spec k st v - α_rate| ≤
      (2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area) * α_rate +
      ∑ c₂ ∈ spec.A_cur k,
        if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂) then
          spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)
        else 0 := by
  intro hn spec α_rate
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQRefPos : ∀ c₂ ∈ spec.A_cur k,
      0 < concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₂ := fun c₂ hc₂ => by
    unfold concreteQRef concreteQRefGen concreteQHatGen
    have hCardPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hActiveCardNe c₂ hc₂))
    have hProdPos : 0 < ∏ d : PaperBand1DirIdx R0,
        band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          (certStageOfStep n) M_dir n k d.1 (c₂.band1Band d) :=
      Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _
    have hSlPos : 0 < concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂ := Real.exp_pos _
    exact mul_pos hCardPos (mul_pos hProdPos hSlPos)
  have hOpenNe : ∀ c₂ ∈ spec.A_cur k, (st.openSet ∩ spec.cellPts c₂).card ≠ 0 := by
    intro c₂ hc₂ h0
    have h1 := (abs_le.mp (hQTrack c₂ hc₂)).1
    change - (ε_Q * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₂) ≤
      ((st.openSet ∩ spec.cellPts c₂).card : ℝ) - concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₂ at h1
    rw [h0, Nat.cast_zero, zero_sub] at h1
    have hP := hQRefPos c₂ hc₂
    nlinarith
  -- Step 1: Collapse `α_rate = ∑ c₂ ∈ A_cur k, (u(k, c₂) / n²) * ∑ c_w, (ρ̃_k(c_w) / n) * B(c_w, c₂)`!
  let u := unifiedStageCellVelGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n k)
  let ρ := unifiedStepCellDensityGen (R0 := R0) (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) n k
  let B : PaperRefinedCell R0 → PaperRefinedCell R0 → ℝ := fun c₁ c₂ =>
    (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
      (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)
  let idealTerm : PaperRefinedCell R0 → ℝ := fun c₂ =>
    (u c₂ / ((n : ℝ) ^ 2)) * ∑ c_w ∈ paperRefinedCellFinset R0 M_dir, (ρ c_w / (n : ℝ)) * B c_w c₂
  have hAlphaEq : α_rate = ∑ c₂ ∈ spec.A_cur k, idealTerm c₂ := by
    have hCol := concreteAlphaDiscDerivGen_mul_log_div_eq (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn2 R0 M_dir RB2 k v
    change α_rate = (1 / ((n : ℝ) ^ 3)) *
      ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, ∑ c_w ∈ paperRefinedCellFinset R0 M_dir,
        u c₂ * ρ c_w * B c₂ c_w at hCol
    rw [hCol, Finset.mul_sum]
    have hEach : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
        (1 / ((n : ℝ) ^ 3)) * (∑ c_w ∈ paperRefinedCellFinset R0 M_dir, u c₂ * ρ c_w * B c₂ c_w) =
        idealTerm c₂ := fun c₂ _ => by
      dsimp only [idealTerm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c_w _ => ?_
      have hSym : B c₂ c_w = B c_w c₂ := by
        dsimp only [B]; exact_mod_cast band3CollinearPairs_symm RB2 v _ _
      rw [hSym]; ring
    rw [Finset.sum_congr rfl hEach]
    symm
    refine Finset.sum_subset (fun c₂ hc₂ => hActiveMem c₂ hc₂) fun c₂ hcMem hcNot => ?_
    by_cases hCard0 : (paperRefinedCellPts hn R0 M_dir c₂).card = 0
    · have hEmp : paperRefinedCellPts hn R0 M_dir c₂ = ∅ := Finset.card_eq_zero.mp hCard0
      dsimp only [idealTerm]
      have hB0 : ∀ c_w ∈ paperRefinedCellFinset R0 M_dir, (ρ c_w / (n : ℝ)) * B c_w c₂ = 0 := fun c_w _ => by
        dsimp only [B]; rw [hEmp]; unfold band3CollinearPairs; simp
      rw [Finset.sum_eq_zero hB0, mul_zero]
    · have hAreaPos : 0 < polyArea R0 M_dir c₂ := (hAreaAcc c₂ hcMem hCard0).1
      have hu0 : u c₂ = 0 := unifiedStageCellVelGen_eq_zero_of_not_active
        (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass R0 M_dir
        (certStageOfStep n k) hcMem hAreaPos hcNot
      dsimp only [idealTerm]; rw [hu0, zero_div, zero_mul]
  -- Step 2: Express `band3DelProb` as sum over `c₂ ∈ A_cur k` of self-hit + off-self `Y_k` sum!
  have hB3Eq : band3DelProb spec k st v =
      (∑ c₂ ∈ spec.A_cur k,
        if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂) then
          spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)
        else 0) +
      ∑ c₂ ∈ spec.A_cur k,
        (spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) *
          (∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
            if hc₂ : c₂ ∈ paperRefinedCellFinset R0 M_dir then
              if hc_w : c_w ∈ paperRefinedCellFinset R0 M_dir then
                stkRawCount hn R0 M_dir RB2 hm
                  (stkDepth1Idx (M_stk := M_stk) hM v ⟨c_w, hc_w⟩ (Sum.inl ⟨c₂, hc₂⟩) σ) st
              else 0
            else 0) := by
    unfold band3DelProb realHitProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
    have hNe := hOpenNe c₂ hc₂
    rw [ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hc₂M : c₂ ∈ paperRefinedCellFinset R0 M_dir := hActiveMem c₂ hc₂
    have hPart := band3KillerSet_card_eq_self_add_sum_stkY hn R0 M_dir RB2 hR0RB2 hm hM C0 uMax eta1
      st hInv1 hInvSt hCover hvOpen ⟨c₂, hc₂M⟩
    dsimp only at hPart
    have hSumSub : (∑ c_w : {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir},
          ∑ σ : Band1StateSig R0,
            stkRawCount hn R0 M_dir RB2 hm (stkDepth1Idx (M_stk := M_stk) hM v c_w (Sum.inl ⟨c₂, hc₂M⟩) σ) st) =
        ∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
          if hc₂' : c₂ ∈ paperRefinedCellFinset R0 M_dir then
            if hc_w : c_w ∈ paperRefinedCellFinset R0 M_dir then
              stkRawCount hn R0 M_dir RB2 hm
                (stkDepth1Idx (M_stk := M_stk) hM v ⟨c_w, hc_w⟩ (Sum.inl ⟨c₂, hc₂'⟩) σ) st
            else 0
          else 0 := by
      rw [← Finset.sum_attach (s := paperRefinedCellFinset R0 M_dir)]
      refine Finset.sum_congr rfl fun c_w _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [hc₂M, c_w.2, ↓reduceDIte]
    change ((band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂)).card : ℝ) =
      (if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂) then (1 : ℝ) else 0) + _ at hPart
    change spec.pCell k c₂ * (((band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂)).card : ℝ) /
        ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) = _
    rw [hPart, hSumSub]
    split_ifs <;> ring
  -- Step 3: Per-active-cell triangle bound comparing off-self `Y_k` ratio to `idealTerm c₂`!
  have hPerC2 : ∀ c₂ ∈ spec.A_cur k,
      |(spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) *
          (∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
            if hc₂ : c₂ ∈ paperRefinedCellFinset R0 M_dir then
              if hc_w : c_w ∈ paperRefinedCellFinset R0 M_dir then
                stkRawCount hn R0 M_dir RB2 hm
                  (stkDepth1Idx (M_stk := M_stk) hM v ⟨c_w, hc_w⟩ (Sum.inl ⟨c₂, hc₂⟩) σ) st
              else 0
            else 0) - idealTerm c₂| ≤
        (2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area) * idealTerm c₂ := by
    intro c₂ hc₂
    have hc₂M : c₂ ∈ paperRefinedCellFinset R0 M_dir := hActiveMem c₂ hc₂
    set Q := ((st.openSet ∩ spec.cellPts c₂).card : ℝ)
    set qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c₂
    set Y_tot := ∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
      if hc₂' : c₂ ∈ paperRefinedCellFinset R0 M_dir then
        if hc_w : c_w ∈ paperRefinedCellFinset R0 M_dir then
          stkRawCount hn R0 M_dir RB2 hm
            (stkDepth1Idx (M_stk := M_stk) hM v ⟨c_w, hc_w⟩ (Sum.inl ⟨c₂, hc₂'⟩) σ) st
        else 0
      else 0
    set Y_ref := ∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
      stkYRef hn R0 M_dir RB2 C0 uMax eta1 k v c_w c₂ σ
    have hqRefPos : 0 < qRef := hQRefPos c₂ hc₂
    have hQTr : |Q - qRef| ≤ ε_Q * qRef := hQTrack c₂ hc₂
    have hQGe : qRef / 2 ≤ Q := by have := (abs_le.mp hQTr).1; nlinarith
    have hQPos : 0 < Q := by linarith
    have hp0 : 0 ≤ spec.pCell k c₂ := spec.hp0 k c₂ hc₂
    have hYRefNN : 0 ≤ Y_ref :=
      Finset.sum_nonneg fun c_w _ => Finset.sum_nonneg fun σ _ => stkYRef_nonneg hn R0 M_dir RB2 C0 uMax eta1 k v c_w c₂ σ
    have hYDiff : |Y_tot - Y_ref| ≤ ε_Y * Y_ref := by
      dsimp only [Y_tot, Y_ref]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c_w hc_w => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ _ => ?_)
      simp only [hc₂M, hc_w, ↓reduceDIte]
      exact hYTrack ⟨c₂, hc₂M⟩ hc₂ ⟨c_w, hc_w⟩ σ
    -- Compute `(pCell k c₂ / qRef) * Y_ref = (polyArea c₂ * n² / N₂) * idealTerm c₂` identically!
    set N₂ := ((paperRefinedCellPts hn R0 M_dir c₂).card : ℝ)
    have hN2Pos : 0 < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hActiveCardNe c₂ hc₂))
    have hRefRatioEq : (spec.pCell k c₂ / qRef) * Y_ref =
        (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N₂) * idealTerm c₂ := by
      have hpEq : spec.pCell k c₂ = u c₂ * polyArea R0 M_dir c₂ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass R0 M_dir (certStageOfStep n k) hc₂
      set qSl2 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
      set qHat2 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c₂
      have hqHat2Pos : 0 < qHat2 := by
        unfold qHat2 concreteQHatGen
        exact mul_pos (Finset.prod_pos fun d _ => betaTotOf_band1ParamOfLoad_pos _) (Real.exp_pos _)
      have hYRefCollapse : Y_ref = qHat2 * ∑ c_w ∈ paperRefinedCellFinset R0 M_dir, (ρ c_w / (n : ℝ)) * B c_w c₂ := by
        dsimp only [Y_ref]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c_w _ => ?_
        unfold stkYRef
        have hS : (∑ σ : Band1StateSig R0, (ρ c_w / (n : ℝ)) * (band1SigProbStep M_dir n k c₂ σ * qSl2) * B c_w c₂) =
            (∑ σ : Band1StateSig R0, band1SigProbStep M_dir n k c₂ σ) * qSl2 * ((ρ c_w / (n : ℝ)) * B c_w c₂) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hS, sum_band1SigProbStep_eq_prod k c₂]
        change qHat2 * ((ρ c_w / (n : ℝ)) * B c_w c₂) = _
        rfl
      have hqRefEq : qRef = N₂ * qHat2 := rfl
      rw [hpEq, hqRefEq, hYRefCollapse]
      dsimp only [idealTerm]
      field_simp [hN2Pos.ne', hqHat2Pos.ne', hnPos.ne']
    have hIdealNN : 0 ≤ idealTerm c₂ := by
      dsimp only [idealTerm]
      refine mul_nonneg (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (sq_nonneg _))
        (Finset.sum_nonneg fun c_w _ => mul_nonneg (div_nonneg (unifiedStepCellDensityGen_nonneg _ _ _ _ _ _ _) hnPos.le)
          (Nat.cast_nonneg _))
    have hAreaBound : |polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N₂ - 1| ≤ ε_area :=
      (hAreaAcc c₂ hc₂M (hActiveCardNe c₂ hc₂)).2
    have hRatioLe : polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N₂ ≤ 1 + ε_area := by
      linarith [(abs_le.mp hAreaBound).2]
    have hInvLe : 1 / Q ≤ 2 / qRef := by rw [div_le_div_iff₀ hQPos hqRefPos]; linarith
    have hPart1 : |(spec.pCell k c₂ / Q) * Y_tot - (spec.pCell k c₂ / qRef) * Y_ref| ≤
        2 * (ε_Y + ε_Q) * ((spec.pCell k c₂ / qRef) * Y_ref) := by
      have hId : (spec.pCell k c₂ / Q) * Y_tot - (spec.pCell k c₂ / qRef) * Y_ref =
          (spec.pCell k c₂ / Q) * (Y_tot - Y_ref) +
          (spec.pCell k c₂ / qRef) * Y_ref * ((qRef - Q) / Q) := by
        field_simp [hQPos.ne', hqRefPos.ne']; ring
      rw [hId]
      have hT1 : |(spec.pCell k c₂ / Q) * (Y_tot - Y_ref)| ≤
          2 * ε_Y * ((spec.pCell k c₂ / qRef) * Y_ref) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hp0 hQPos.le)]
        calc (spec.pCell k c₂ / Q) * |Y_tot - Y_ref|
            ≤ (spec.pCell k c₂ / Q) * (ε_Y * Y_ref) := mul_le_mul_of_nonneg_left hYDiff (div_nonneg hp0 hQPos.le)
          _ = spec.pCell k c₂ * (1 / Q) * (ε_Y * Y_ref) := by ring
          _ ≤ spec.pCell k c₂ * (2 / qRef) * (ε_Y * Y_ref) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLe hp0) (mul_nonneg hεY0 hYRefNN)
          _ = 2 * ε_Y * ((spec.pCell k c₂ / qRef) * Y_ref) := by ring
      have hT2 : |(spec.pCell k c₂ / qRef) * Y_ref * ((qRef - Q) / Q)| ≤
          2 * ε_Q * ((spec.pCell k c₂ / qRef) * Y_ref) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hp0 hqRefPos.le) hYRefNN),
            abs_div, abs_of_pos hQPos, abs_sub_comm]
        have hFrac : |Q - qRef| / Q ≤ 2 * ε_Q := by
          calc |Q - qRef| / Q ≤ (ε_Q * qRef) / Q := div_le_div_of_nonneg_right (hQTrack c₂ hc₂) hQPos.le
            _ = ε_Q * qRef * (1 / Q) := by ring
            _ ≤ ε_Q * qRef * (2 / qRef) := mul_le_mul_of_nonneg_left hInvLe (mul_nonneg hεQ0 hqRefPos.le)
            _ = 2 * ε_Q := by field_simp [hqRefPos.ne']
        have hM := mul_le_mul_of_nonneg_left hFrac (mul_nonneg (div_nonneg hp0 hqRefPos.le) hYRefNN)
        linarith
      calc _ ≤ |(spec.pCell k c₂ / Q) * (Y_tot - Y_ref)| +
              |(spec.pCell k c₂ / qRef) * Y_ref * ((qRef - Q) / Q)| := abs_add_le _ _
        _ ≤ 2 * ε_Y * ((spec.pCell k c₂ / qRef) * Y_ref) +
              2 * ε_Q * ((spec.pCell k c₂ / qRef) * Y_ref) := add_le_add hT1 hT2
        _ = 2 * (ε_Y + ε_Q) * ((spec.pCell k c₂ / qRef) * Y_ref) := by ring
    have hPart2 : |(spec.pCell k c₂ / qRef) * Y_ref - idealTerm c₂| ≤ ε_area * idealTerm c₂ := by
      rw [hRefRatioEq]
      have hSub : (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N₂) * idealTerm c₂ - idealTerm c₂ =
          (polyArea R0 M_dir c₂ * ((n : ℝ) ^ 2) / N₂ - 1) * idealTerm c₂ := by ring
      rw [hSub, abs_mul, abs_of_nonneg hIdealNN]
      exact mul_le_mul_of_nonneg_right hAreaBound hIdealNN
    have hTri := abs_add_le ((spec.pCell k c₂ / Q) * Y_tot - (spec.pCell k c₂ / qRef) * Y_ref)
      ((spec.pCell k c₂ / qRef) * Y_ref - idealTerm c₂)
    have hRearr : (spec.pCell k c₂ / Q) * Y_tot - idealTerm c₂ =
        ((spec.pCell k c₂ / Q) * Y_tot - (spec.pCell k c₂ / qRef) * Y_ref) +
        ((spec.pCell k c₂ / qRef) * Y_ref - idealTerm c₂) := by ring
    have hScale : 2 * (ε_Y + ε_Q) * ((spec.pCell k c₂ / qRef) * Y_ref) ≤
        2 * (ε_Y + ε_Q) * (1 + ε_area) * idealTerm c₂ := by
      rw [hRefRatioEq]
      have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRatioLe hIdealNN)
        (show 0 ≤ 2 * (ε_Y + ε_Q) by linarith)
      linarith
    rw [hRearr]
    linarith only [hTri, hPart1, hPart2, hScale]
  -- Step 4: Sum `hPerC2` across `c₂ ∈ spec.A_cur k`!
  rw [hB3Eq, hAlphaEq]
  set selfSum := ∑ c₂ ∈ spec.A_cur k,
    if v ∈ band3KillerSet spec st v ∩ (st.openSet ∩ spec.cellPts c₂) then
      spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)
    else 0
  set ySum := ∑ c₂ ∈ spec.A_cur k,
    (spec.pCell k c₂ / ((st.openSet ∩ spec.cellPts c₂).card : ℝ)) *
      (∑ c_w ∈ paperRefinedCellFinset R0 M_dir, ∑ σ : Band1StateSig R0,
        if hc₂ : c₂ ∈ paperRefinedCellFinset R0 M_dir then
          if hc_w : c_w ∈ paperRefinedCellFinset R0 M_dir then
            stkRawCount hn R0 M_dir RB2 hm
              (stkDepth1Idx (M_stk := M_stk) hM v ⟨c_w, hc_w⟩ (Sum.inl ⟨c₂, hc₂⟩) σ) st
          else 0
        else 0)
  have hSelfNN : 0 ≤ selfSum := Finset.sum_nonneg fun c₂ hc₂ => by
    split_ifs
    · exact div_nonneg (spec.hp0 k c₂ hc₂) (Nat.cast_nonneg _)
    · exact le_rfl
  have hDiffSum : |ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂| ≤
      (2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area) * ∑ c₂ ∈ spec.A_cur k, idealTerm c₂ := by
    dsimp only [ySum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerC2)
  have hRearr : selfSum + ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂ =
      selfSum + (ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂) := by ring
  rw [hRearr]
  calc |selfSum + (ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂)|
      ≤ |selfSum| + |ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂| := abs_add_le _ _
    _ = selfSum + |ySum - ∑ c₂ ∈ spec.A_cur k, idealTerm c₂| := by rw [abs_of_nonneg hSelfNN]
    _ ≤ selfSum + (2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area) * ∑ c₂ ∈ spec.A_cur k, idealTerm c₂ :=
        add_le_add le_rfl hDiffSum
    _ = (2 * (ε_Y + ε_Q) * (1 + ε_area) + ε_area) * (∑ c₂ ∈ spec.A_cur k, idealTerm c₂) + selfSum := by ring

/-! ### 3. Concrete Stage-Wise `2^D`-State `L²` Character Energy `E_{χ, s'}(k)` (Section 5.1 Eq. (48)–(50)) -/

/-- Finite index for stage-wise `L²` character energies `(a, isIm, s')` (`a ≠ 0 mod D₀`, Re/Im, stage `s' < 10594`). -/
abbrev CharEnergyIdx (D₀ : ℕ) := NonTrivCharIdx D₀ × Bool × Fin 10594

/-- Total Band-1 survival product `β_C(t_k) = ∏_d β_d(t_k, b_d(C)) > 0`. -/
noncomputable def charBetaTot {R0 : ℕ} (M_dir n k : ℕ) (c : PaperRefinedCell R0) : ℝ :=
  ∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d)

lemma charBetaTot_pos {R0 : ℕ} (M_dir n k : ℕ) (c : PaperRefinedCell R0) :
    0 < charBetaTot M_dir n k c :=
  Finset.prod_pos fun _ _ => betaTotOf_band1ParamOfLoad_pos _

/-- Normalized character mode vector `y_k(B, σ) = Q̂_k^{(σ)}(B; χ) / (N_B * qSl_k(C(B)))` (Section 5.1 Eq. (48)). -/
noncomputable def charYVec {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (a : NonTrivCharIdx D₀) (isIm : Bool) (σ : Band1StateSig R0) : ℝ :=
  let N_B := (microSubCellPts hn R0 M_dir hm B).card
  if N_B = 0 then 0
  else egloQHat hn R0 M_dir hm D₀ st B σ a isIm /
    ((N_B : ℝ) * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k B.cell)

/-- Total normalized character projection `w_k(B) = β_{C(B)}(t_k)⁻¹ ∑_σ y_k(B, σ)` (Section 5.1 Eq. (48)). -/
noncomputable def charTotalW {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (a : NonTrivCharIdx D₀) (isIm : Bool) : ℝ :=
  (∑ σ : Band1StateSig R0, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm σ) /
    charBetaTot M_dir n k B.cell

/-- Transverse zero-sum state residual `r_k(B, σ) = y_k(B, σ) - w_k(B) * v_{C(B)}(t_k, σ)` (Section 5.1 Eq. (48)). -/
noncomputable def charResidualR {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (a : NonTrivCharIdx D₀) (isIm : Bool) (σ : Band1StateSig R0) : ℝ :=
  charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm σ -
    charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm * band1SigProbStep M_dir n k B.cell σ

/-- **EXACT ZERO-SUM TRANSVERSALITY (`1ᵀ r_k(B) ≡ 0`)**: matches Section 5.1 Eq. (48) verbatim! -/
theorem sum_charResidualR_eq_zero {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (B : MicroSubCell R0 m) (a : NonTrivCharIdx D₀) (isIm : Bool) :
    (∑ σ : Band1StateSig R0, charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm σ) = 0 := by
  unfold charResidualR charTotalW
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_band1SigProbStep_eq_prod k B.cell]
  change (∑ σ : Band1StateSig R0, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm σ) -
    ((∑ σ : Band1StateSig R0, charYVec hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st B a isIm σ) /
      charBetaTot M_dir n k B.cell) * charBetaTot M_dir n k B.cell = 0
  have hPos := (charBetaTot_pos M_dir n k B.cell).ne'
  field_simp [hPos]; ring

/-- **EXACT SECTION 5.1 EQ. (48) STAGE-WISE `2^D`-STATE `L²` CHARACTER ENERGY `E_{χ, s'}(k)`**:
    `∑_{c ∈ C_+} u_{s'}(c) ∑_{ij} (N_B / n²) * (w_k(B)² + ‖r_k(B)‖₂²)`! -/
noncomputable def charEnergyStage {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) : ℝ :=
  ∑ c ∈ paperRefinedCellFinset R0 M_dir,
    unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c *
    ∑ ij : Fin m × Fin m,
      (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
        ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
         ∑ σ : Band1StateSig R0,
           (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2)

lemma charEnergyStage_nonneg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) :
    0 ≤ charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
  unfold charEnergyStage
  refine Finset.sum_nonneg fun c _ =>
    mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (Finset.sum_nonneg fun ij _ => ?_)
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **WEIGHTED CAUCHY–SCHWARZ CONTROL OF BAND-3 CHARACTER MIGRATION FROM `charEnergyStage`**
    (Section 7.2(4) — connects `charEnergyStage ≤ Φ_{s'}^2` directly to `egloBand3_char_drift_decomp`!):
    For any macro cell `c` active in stage `s'` (`0 < u_{s'}(c)`) and ANY kernel `K : Fin m × Fin m → ℝ`,
    the squared weighted total character sum `(∑ ij, K ij * (∑ σ, egloQHat ⟨c, ij⟩ σ))^2` is bounded by
    `(∑_{N_B > 0} K(ij)^2 * (N_B * qHat(c)^2 * n^2 / u_{s'}(c))) * charEnergyStage ...`! -/
theorem charEnergyStage_controls_weighted_sum
    {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) {m : ℕ} (hm : 0 < m)
    (C0 uMax eta1 : ℝ) (k : ℕ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (idx : CharEnergyIdx D₀) (c : PaperRefinedCell R0)
    (hcMem : c ∈ paperRefinedCellFinset R0 M_dir)
    (huPos : 0 < unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c)
    (K : Fin m × Fin m → ℝ) :
    let u_s := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass idx.2.2 c
    let qHat := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
    let S_ne := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0
    (∑ ij : Fin m × Fin m,
      K ij * ∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) ^ 2 ≤
    (∑ ij ∈ S_ne,
      (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s)) *
      charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
  intro u_s qHat S_ne
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hβPos : 0 < charBetaTot M_dir n k c := charBetaTot_pos M_dir n k c
  let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  have hqSlPos : 0 < qSl := Real.exp_pos _
  have hqHatEq : qHat = charBetaTot M_dir n k c * qSl := rfl
  -- Restrict sum to nonempty micro-cells `S_ne` (empty micro-cells have `egloQHat = 0`)!
  have hSumRestrict :
      (∑ ij : Fin m × Fin m,
        K ij * ∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) =
      ∑ ij ∈ S_ne,
        (K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat)) *
          charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_ne)]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hNe : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card ≠ 0 := (Finset.mem_filter.mp hij).2
      have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
      unfold charTotalW charYVec
      dsimp only
      have hSumY : (∑ σ : Band1StateSig R0,
            if (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 then (0 : ℝ)
            else egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1 /
              (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qSl)) =
          (∑ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1) /
            (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qSl) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ite_eq_right_iff.mpr fun h => absurd h hNe
      rw [hSumY, hqHatEq]
      field_simp [hNBPos.ne', hqSlPos.ne', hβPos.ne']
    · intro ij _ hNot
      have hZero : (microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card = 0 := by
        by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNe⟩)
      have hEmp : microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩ = ∅ := Finset.card_eq_zero.mp hZero
      have hQ0 : ∀ σ : Band1StateSig R0, egloQHat hn R0 M_dir hm D₀ st ⟨c, ij.1, ij.2⟩ σ idx.1 idx.2.1 = 0 := fun σ => by
        unfold egloQHat stateLabeledOpenSet; rw [hEmp]; simp
      simp [hQ0]
  rw [hSumRestrict]
  -- Apply `DEM.weighted_cauchy_schwarz_pointwise` with weight `w ij = u_s * (N_B / n²)`!
  let w : Fin m × Fin m → ℝ := fun ij =>
    u_s * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2))
  have hwPos : ∀ ij ∈ S_ne, 0 < w ij := fun ij hij => by
    have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hij).2)
    dsimp only [w]; positivity
  have hCS := weighted_cauchy_schwarz_pointwise S_ne w
    (fun ij => K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat))
    (fun ij => charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1)
    hwPos
  have hKSimp :
      (∑ ij ∈ S_ne,
        (K ij * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat)) ^ 2 / w ij) =
      ∑ ij ∈ S_ne,
        (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s) := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hNBPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hij).2)
    dsimp only [w]
    field_simp [huPos.ne', hNBPos.ne', hnPos.ne']
  have hCellEnergyLe :
      (∑ ij ∈ S_ne,
        w ij * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2) ≤
      charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st idx := by
    have h1 : (∑ ij ∈ S_ne,
          w ij * (charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2) ≤
        u_s * ∑ ij : Fin m × Fin m,
          (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
             ∑ σ : Band1StateSig R0,
               (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_ne)
        (fun ij _ _ => mul_nonneg (mul_nonneg huPos.le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (sq_nonneg _))) ?_
      refine Finset.sum_le_sum fun ij _ => ?_
      dsimp only [w]
      have hRNN : 0 ≤ ∑ σ : Band1StateSig R0,
          (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c, ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hFacNN : 0 ≤ u_s * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) :=
        mul_nonneg huPos.le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      nlinarith
    refine le_trans h1 ?_
    unfold charEnergyStage
    exact Finset.single_le_sum
      (f := fun c' =>
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass idx.2.2 c' *
        ∑ ij : Fin m × Fin m,
          (((microSubCellPts hn R0 M_dir hm ⟨c', ij.1, ij.2⟩).card : ℝ) / ((n : ℝ) ^ 2)) *
            ((charTotalW hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c', ij.1, ij.2⟩ idx.1 idx.2.1) ^ 2 +
             ∑ σ : Band1StateSig R0,
               (charResidualR hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k st ⟨c', ij.1, ij.2⟩ idx.1 idx.2.1 σ) ^ 2))
      (fun c' _ => mul_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
      hcMem
  have hKFactorNN : 0 ≤ ∑ ij ∈ S_ne,
      (K ij) ^ 2 * (((microSubCellPts hn R0 M_dir hm ⟨c, ij.1, ij.2⟩).card : ℝ) * qHat ^ 2 * ((n : ℝ) ^ 2) / u_s) :=
    Finset.sum_nonneg fun ij _ => mul_nonneg (sq_nonneg _) (by positivity)
  rw [hKSimp] at hCS
  exact le_trans hCS (mul_le_mul_of_nonneg_left hCellEnergyLe hKFactorNN)

/-- **SELF-STAGE (`s = s'`) BLASCHKE–PETKANTSCHIN PSD LOWER BOUND ON `Fin n × Fin n`**:
    Directly wires `ConcreteStkFullWiring.concrete_blaschke_petkantschin_band3` with the exact
    `2^D`-state Walsh–Fourier character `band1Char` and nonnegative Band-3 line weights! -/
theorem charEnergyStage_self_stage_psd {n R0 : ℕ} {β : Type*} [DecidableEq β]
    (P : Finset (Fin n × Fin n)) (Lines : Finset β)
    (inc : (Fin n × Fin n) → β → Prop) [∀ z L, Decidable (inc z L)]
    (w : β → ℝ) (hw : ∀ L ∈ Lines, 0 ≤ w L)
    (F : (Fin n × Fin n) → ℝ) (sigOf : (Fin n × Fin n) → Band1StateSig R0)
    (χ : PaperBand1DirIdx R0 → Bool) :
    -(∑ z ∈ P, (F z) ^ 2 * ∑ L ∈ Lines, if inc z L then w L else 0) ≤
    ∑ z₂ ∈ P, ∑ z₃ ∈ P,
      if z₂ = z₃ then 0
      else F z₂ * F z₃ * (band1Char χ (sigOf z₃) * band1Char χ (sigOf z₂)) *
        ∑ L ∈ Lines, if inc z₂ L ∧ inc z₃ L then w L else 0 :=
  concrete_blaschke_petkantschin_band3 P Lines inc w hw F sigOf χ

/-- **FUTURE-STAGE (`s' > s`) SCHUR `L² → L²` MIGRATION BOUND FOR `charEnergyStage`**:
    Directly wires `DEM.schur_test_L2` + `DEM.PhiStage_step_ratio` on the finite micro-cell product
    `paperRefinedCellFinset ×ˢ Fin m × Fin m`, proving that cross-stage migration from stage `s < s'`
    into stage `s'` is bounded by `M_schur * √(E_{χ, s}) * √(E_{χ, s'}) ≤ (c₀ / 4) * Φ_{s'}^2`! -/
theorem charEnergyStage_future_stage_schur
    {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (μI : ι₁ → ℝ) (μJ : ι₂ → ℝ) (K : ι₁ → ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    {M_row M_col c0 CM Cfl Crho cS cQ L ePow : ℝ} {s s' : ℕ}
    (hμI : ∀ i ∈ I, 0 ≤ μI i) (hμJ : ∀ j ∈ J, 0 ≤ μJ j)
    (hRow : ∀ i ∈ I, ∑ j ∈ J, μJ j * |K i j| ≤ M_row)
    (hCol : ∀ j ∈ J, ∑ i ∈ I, μI i * |K i j| ≤ M_col)
    (hc0 : 0 < c0) (hCM : 0 < CM) (hRatio : 1 ≤ 4 * CM / c0)
    (hCfl : 0 ≤ Cfl) (hCrho : 0 ≤ Crho) (hcS : 0 ≤ cS) (hcQ : 0 ≤ cQ)
    (hL : 0 < L) (he : 0 ≤ ePow) (hsLt : s < s')
    (hSchurCap : M_row * M_col ≤ CM ^ 2)
    (hEx : ∑ i ∈ I, μI i * (x i) ^ 2 ≤ (PhiStage c0 CM Cfl Crho cS cQ L ePow s) ^ 2)
    (hEy : ∑ j ∈ J, μJ j * (y j) ^ 2 ≤ (PhiStage c0 CM Cfl Crho cS cQ L ePow s') ^ 2) :
    |∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j| ≤
      (c0 / 4) * (PhiStage c0 CM Cfl Crho cS cQ L ePow s') ^ 2 := by
  set Φs := PhiStage c0 CM Cfl Crho cS cQ L ePow s
  set Φs' := PhiStage c0 CM Cfl Crho cS cQ L ePow s'
  have hStep := PhiStage_step_ratio hc0 hCM hRatio hCfl hCrho hcS hcQ hL he hsLt
  have hΦsNN : 0 ≤ Φs := by dsimp only [Φs]; unfold PhiStage; positivity
  have hΦs'NN : 0 ≤ Φs' := by dsimp only [Φs']; unfold PhiStage; positivity
  have hSchur := schur_test_L2 I J μI μJ K x y hμI hμJ hRow hCol
  have hXNN : 0 ≤ ∑ i ∈ I, μI i * (x i) ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hμI i hi) (sq_nonneg _)
  have hYNN : 0 ≤ ∑ j ∈ J, μJ j * (y j) ^ 2 := Finset.sum_nonneg fun j hj => mul_nonneg (hμJ j hj) (sq_nonneg _)
  have hSqLe : (∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j) ^ 2 ≤
      ((c0 / 4) * Φs' ^ 2) ^ 2 := by
    have hCMΦ : CM * Φs ≤ (c0 / 4) * Φs' := by
      have hM := mul_le_mul_of_nonneg_left hStep (by positivity : 0 ≤ c0 / 4)
      have hEq : (c0 / 4) * ((4 * CM / c0) * Φs) = CM * Φs := by field_simp [hc0.ne']
      linarith
    have hProdSq : CM ^ 2 * Φs ^ 2 * Φs' ^ 2 ≤ ((c0 / 4) * Φs' ^ 2) ^ 2 := by
      have h1 : (CM * Φs) ^ 2 ≤ ((c0 / 4) * Φs') ^ 2 := pow_le_pow_left₀ (by positivity) hCMΦ 2
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Φs')
      linarith [show (CM * Φs) ^ 2 * Φs' ^ 2 = CM ^ 2 * Φs ^ 2 * Φs' ^ 2 by ring,
                show ((c0 / 4) * Φs') ^ 2 * Φs' ^ 2 = ((c0 / 4) * Φs' ^ 2) ^ 2 by ring]
    calc (∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j) ^ 2
        ≤ (M_row * M_col) * (∑ i ∈ I, μI i * (x i) ^ 2) * (∑ j ∈ J, μJ j * (y j) ^ 2) := hSchur
      _ ≤ (CM ^ 2 * Φs ^ 2) * Φs' ^ 2 :=
          mul_le_mul (mul_le_mul hSchurCap hEx hXNN (sq_nonneg CM)) hEy hYNN (by positivity)
      _ = CM ^ 2 * Φs ^ 2 * Φs' ^ 2 := by ring
      _ ≤ ((c0 / 4) * Φs' ^ 2) ^ 2 := hProdSq
  have hAbsSq : |∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j| ^ 2 ≤ ((c0 / 4) * Φs' ^ 2) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (∑ i ∈ I, ∑ j ∈ J, μI i * μJ j * K i j * x i * y j),
             show 0 ≤ (c0 / 4) * Φs' ^ 2 by positivity]

/-- **SECTION 7.2(4) POINTWISE `Q̂` MIGRATION DOMINANCE (`c_Q = L^{10} c_S`)**:
    Instantiates `DEM.pointwise_Qhat_migration_dominance` directly at `L = egloL n`! -/
theorem charEnergyStage_pointwise_Qhat_dominance
    {n : ℕ} (hn2 : 2 ≤ n) {c0 CM Cfl Crho cS ePow : ℝ} (s : ℕ) :
    let L := egloL n
    let cQ := L ^ 10 * cS
    L * PhiStage c0 CM Cfl Crho cS cQ L ePow s =
      (4 * CM / c0) ^ s * ((4 * Cfl / c0) / L ^ 9 + (4 * Crho / c0 ^ 2) / L) * (cQ * ePow) :=
  pointwise_Qhat_migration_dominance (egloL_pos hn2) s

/-! ### 4. Unified Concrete `ruleStkActual` & Complete `I_stk` First-Failure Tail -/

/-- Concrete `I_stk` activation-window failure rule `ruleStkWinActual` (`ruleFrozenWindow` on `EstkIdx`). -/
noncomputable def ruleStkWinActual {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (k₁ : EstkIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (v_ref tol : EstkIdx n R0 M_dir m_micro M_stk → ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleFrozenWindow k₁
    (fun r pref => stkRawCount hn R0 M_dir RB2 hm r (pref (Fin.last (k₁ r).1)))
    v_ref tol

/-- Concrete retired-frozen post-activation `E_stk` barrier process `Z_V(k)` (`= 0` at `k = 0`)! -/
noncomputable def stkPostBarrierProc {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (k_act : EstkIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : EstkIdx n R0 M_dir m_micro M_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EstkIdx n R0 M_dir m_micro M_stk → ℕ → ℝ) :
    EstkIdx n R0 M_dir m_micro M_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  fun r =>
    retiredFrozenPrefProc (k_act r) (stkRetireRule r)
      (fun k pref =>
        |stkRawCount hn R0 M_dir RB2 hm r (pref (Fin.last k.1)) - TV_pref r k pref| -
        deltaV r k.1 * vRef r k.1)

/-- Concrete `I_stk` post-activation failure rule `ruleStkPostActual`. -/
noncomputable def ruleStkPostActual {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro)
    (k_act : EstkIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : EstkIdx n R0 M_dir m_micro M_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EstkIdx n R0 M_dir m_micro M_stk → ℕ → ℝ) (lam_stk : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleBarrierExceed (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) lam_stk

/-- Stage-retirement rule for character energy `E_{χ, s'}(k)`: retires once `certStageOfStep n k > s'`! -/
def charEnergyRetireRule {n N R0 D₀ : ℕ} (idx : CharEnergyIdx D₀) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  fun k _ => idx.2.2.1 < (certStageOfStep n k.1).1

/-- Concrete retired-frozen stage-wise `L²` character energy barrier process
    `Z_{χ, s'}(k)` (`= 0` at `k = 0`, frozen after stage `s'` ends)! -/
noncomputable def charEnergyBarrierProc {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) :
    CharEnergyIdx D₀ → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  fun idx =>
    retiredFrozenPrefProc 0 (charEnergyRetireRule idx)
      (fun k pref =>
        charEnergyStage hn R0 M_dir RB2 D₀ hm C0 uMax eta1 k.1 (pref (Fin.last k.1)) idx -
        PhiSq_ref idx k.1)

/-- Concrete `I_stk` stage-wise `L²` character energy failure rule `ruleStkCharActual`. -/
noncomputable def ruleStkCharActual {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m : ℕ} (hm : 0 < m) (C0 uMax eta1 : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  ruleBarrierExceed (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) lam_ch

/-- **ACTUAL UNIFIED `I_stk` FAILURE RULE (`ruleStkActual`)**:
    Combines:
    1. `ruleStkWinActual` (`E_stk` activation windows via `SeqGridSample` Kim–Vu),
    2. `ruleStkPostActual` (`E_stk` post-activation retired-frozen supermartingale),
    3. `ruleStkCharActual` (stage-wise `2^D`-state `L²` character energy `E_{χ, s'}`)! -/
noncomputable def ruleStkActual {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro) (C0 uMax eta1 : ℝ)
    (k₁ : EstkIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (v_ref_win tol_win : EstkIdx n R0 M_dir m_micro M_stk → ℝ)
    (k_act : EstkIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : EstkIdx n R0 M_dir m_micro M_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EstkIdx n R0 M_dir m_micro M_stk → ℕ → ℝ) (lam_stk : ℝ)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ) (lam_ch : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
  orFailureRule
    (ruleStkWinActual hn R0 M_dir RB2 hm k₁ v_ref_win tol_win)
    (orFailureRule
      (ruleStkPostActual hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef lam_stk)
      (ruleStkCharActual hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref lam_ch))

/-- **UNIFIED ACTUAL `I_stk` FIRST-FAILURE TAIL ON `concretePaperSpecFull` (`concretePaperSpecFull_stkActual_firstFailure_tail`)**:
    Discharges ALL THREE actual `I_stk` components directly on
    `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`:
    1. `ruleStkWinActual` via `concretePaperSpecFull_seqGrid_frozenWindow_tail`,
    2. `ruleStkPostActual` via `concretePaperSpecFull_stk_tail_of_certParams`,
    3. `ruleStkCharActual` via `concretePaperSpecFull_charEnergy_firstFailure_tail`! -/
theorem concretePaperSpecFull_stkActual_firstFailure_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 D₀ : ℕ) (hR0 : 1 ≤ R0)
    {m_micro M_stk : ℕ} (hm : 0 < m_micro) (C0 uMax eta1 Cgeo : ℝ) (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    -- Part 1: Activation windows (`ruleStkWinActual`, via `SeqGridSample`)
    (k₀ k₁ : EstkIdx n R0 M_dir m_micro M_stk → Fin (N + 1))
    (hkLt : ∀ r, k₀ r < k₁ r)
    (v_ref_win : EstkIdx n R0 M_dir m_micro M_stk → ℝ)
    {N_hi N_lo K_loss d : ℕ} {lam_kv p_coup : ℝ}
    (hLamKv : 1 ≤ lam_kv) (hpCoup0 : 0 ≤ p_coup)
    (ε_mean ε_exc ε_D dev : EstkIdx n R0 M_dir m_micro M_stk → ℝ)
    (hSeqGrid : ∀ (r : EstkIdx n R0 M_dir m_micro M_stk)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let st₀ := pref₀ (Fin.last (k₀ r).1)
      let m₁ := (k₁ r).1 - (k₀ r).1
      0 < prefixFiberProb μ (k₀ r) pref₀ →
      ∃ (R_rej : ℕ) (A_win : Finset (PaperRefinedCell R0))
        (hAWin : ∀ t : Fin m₁, spec.A_cur ((k₀ r).1 + t.1) ⊆ A_win)
        (hFNe : ∀ c ∈ A_win, (st₀.openSet ∩ spec.cellPts c).Nonempty)
        (_hCardHi : Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win) ≤ N_hi)
        (_hCardLo : Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win) ≤ N_lo)
        (L_lo L_mid : A_win → ℕ)
        (p_c : A_win → ℝ) (hpc0 : ∀ c, 0 ≤ p_c c) (hpc1 : ∀ c, p_c c ≤ 1)
        (pVirtLo pVirtDel : Fin m₁ → PaperBand1LineIdx n R0 → ℝ)
        (hlo0 : ∀ t l, 0 ≤ pVirtLo t l) (hlo1 : ∀ t l, pVirtLo t l ≤ 1)
        (hdel0 : ∀ t l, 0 ≤ pVirtDel t l) (hdel1 : ∀ t l, pVirtDel t l ≤ 1)
        (pThinHi : Fin m₁ → Fin n × Fin n → ℝ)
        (ht0 : ∀ t v, 0 ≤ pThinHi t v) (ht1 : ∀ t v, pThinHi t v ≤ 1)
        (ρ_min : ℝ) (D_lo D_hi : A_win → ℕ)
        (H_hi : Fin 3 → Finset (Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win)))))
        (w_hi : Fin 3 → Finset (Fin (Fintype.card (SeqGridHiIdx spec st₀ m₁ A_win))) → ℝ)
        (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win)))))
        (w_lo : Fin (K_loss + 1) → Finset (Fin (Fintype.card (SeqGridLoIdx spec st₀ m₁ A_win))) → ℝ)
        (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
        let hmLe : m₁ ≤ N - (k₀ r).1 := Nat.sub_le_sub_right (Nat.le_of_lt_succ (k₁ r).2) (k₀ r).1
        let μ_grid := seqGridProbSpace spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win hAWin hFNe
          L_lo L_mid p_c hpc0 hpc1 pVirtLo pVirtDel hlo0 hlo1 hdel0 hdel1 pThinHi ht0 ht1
        let pHi := seqGridProbHi L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
          (seqGridHiEquivFin spec st₀ m₁ A_win).symm
        let pLo := seqGridProbLo L_lo L_mid p_c pVirtLo pVirtDel pThinHi ∘
          (seqGridLoEquivFin spec st₀ m₁ A_win).symm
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
        (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
          (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
          ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
          stkRawCount hn R0 M_dir RB2 hm r ((pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) (Fin.last (k₁ r).1)) ≤
            hypergraphPoly (H_hi 0) (w_hi 0) (seqGridPiHiFin s) +
            hypergraphPoly (H_hi 1) (w_hi 1) (seqGridPiHiFin s) +
            hypergraphPoly (H_hi 2) (w_hi 2) (seqGridPiHiFin s)) ∧
        (∀ s : SeqGridSample spec st₀ R_rej (k₀ r).1 m₁ (N - (k₀ r).1) A_win L_lo L_mid,
          (k₁ r).1 ≤ prefixStop rStop (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) →
          ¬ SeqGridFailEvent hmLe ρ_min D_lo D_hi s →
          hypergraphPoly (H_lo 0) (w_lo 0) (seqGridPiLoFin s) -
            (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (seqGridPiLoFin s)) ≤
            stkRawCount hn R0 M_dir RB2 hm r ((pathPrefix (gluePrefixSuffix (k₀ r) pref₀ (fun i => (s.ω_seq i).st)) (k₁ r)) (Fin.last (k₁ r).1))))
    -- Part 2: Post-activation `E_stk` supermartingale (`ruleStkPostActual`)
    (k_act : EstkIdx n R0 M_dir m_micro M_stk → ℕ)
    (TV_pref : EstkIdx n R0 M_dir m_micro M_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (deltaV vRef : EstkIdx n R0 M_dir m_micro M_stk → ℕ → ℝ)
    (hES : ∀ r : EstkIdx n R0 M_dir m_micro M_stk,
      r.template.nonRootPlacedSlots.card + r.template.nonRootState1Count ≤
        (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r : EstkIdx n R0 M_dir m_micro M_stk,
      r.template.nonRootOpenSlots.card ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (fV gV Ψ'_stk ln_n θLogDeriv rem : EstkIdx n R0 M_dir m_micro M_stk → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r (j + 1) ω' -
                   liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r j ω') ω ≤
      (-(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ'_stk r j ω * ln_n r j ω * fV r j ω +
        (((r.template.nonRootOpenSlots.card : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) *
            Ψ'_stk r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (r.template.nonRootState1Count : ℝ) * p.Cdir)
          + 2 * ((r.template.nonRootPlacedSlots.card : ℝ) * q.Cstate * p.uMax +
                 (r.template.nonRootState1Count : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ'_stk r j ω ∧ Ψ'_stk r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.50 * p.c0 * Ψ'_stk r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((r.template.nonRootOpenSlots.card : ℝ) + 1) * gV r j ω ≤ 0.20 * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam_stk V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow) (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam_stk = c_lam * gv) (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow) (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapStk : ∀ r, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r (j + 1) ω -
      liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r j ω ≤ M_step)
    (hQuadStk : ∀ r, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r (j + 1) ω' -
                        liftPrefixProc (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef) r j ω') ^ 2) ω
        else 0) ≤ V_max)
    -- Part 3: Stage-wise `L²` character energy (`ruleStkCharActual`)
    (PhiSq_ref : CharEnergyIdx D₀ → ℕ → ℝ)
    (c0 CM Cfl Crho cS cQ L : ℝ)
    (hc0 : 0 < c0) (hCMp : 0 < CM) (hRatioCM : 1 ≤ 4 * CM / c0)
    (hCfl : 0 < Cfl) (hCrho : 0 < Crho) (hcS : 0 < cS) (hcQ : 0 < cQ) (hL : 0 < L)
    (ePow Ψ'_ch drift_mig drift_S drift_rho drift_rem barrier_inc :
      CharEnergyIdx D₀ → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hEnergyDecomp : ∀ idx, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx (j + 1) ω' -
                   liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx j ω') ω ≤
      drift_mig idx j ω + drift_S idx j ω + drift_rho idx j ω + drift_rem idx j ω - barrier_inc idx j ω)
    (hEnergyHyp : ∀ idx, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let Φ := PhiStage c0 CM Cfl Crho cS cQ L (ePow idx j ω) idx.2.2.1
      0 < ePow idx j ω ∧ 1 ≤ Ψ'_ch idx j ω ∧
      drift_mig idx j ω ≤ 0.5 * c0 * Ψ'_ch idx j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      drift_S idx j ω ≤ 2 * Cfl * cS * ePow idx j ω * Ψ'_ch idx j ω * (L ^ 2 / (n : ℝ)) * Φ ∧
      drift_rho idx j ω ≤ 2 * (Crho / c0) * cQ * ePow idx j ω * (1 / (n : ℝ)) * Φ ∧
      drift_rem idx j ω ≤ 0.4 * c0 * Ψ'_ch idx j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      2.4 * c0 * Ψ'_ch idx j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ≤ barrier_inc idx j ω)
    {c_χ C_Vc C_Mc PhiSq n_pow_c lam_ch V_max_c M_step_c : ℝ}
    (hcχ : 0 < c_χ) (hCVc : 0 ≤ C_Vc) (hCMc : 0 ≤ C_Mc) (hDenCc : 0 < C_Vc + C_Mc * c_χ / 3)
    (hPhi : 0 < PhiSq) (hnpc : 0 < n_pow_c) (hMpos_c : 0 < M_step_c) (hVpos_c : 0 < V_max_c)
    (hLamEq_c : lam_ch = c_χ * PhiSq)
    (hVLe_c : V_max_c ≤ C_Vc * PhiSq ^ 2 / n_pow_c)
    (hMLe_c : M_step_c ≤ C_Mc * PhiSq / n_pow_c)
    (hCapChar : ∀ idx, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx (j + 1) ω -
      liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx j ω ≤ M_step_c)
    (hQuadChar : ∀ idx, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx (j + 1) ω' -
                        liftPrefixProc (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref) idx j ω') ^ 2) ω
        else 0) ≤ V_max_c) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol_win : EstkIdx n R0 M_dir m_micro M_stk → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rStk := ruleStkActual hn R0 M_dir RB2 D₀ hm C0 uMax eta1
      k₁ v_ref_win tol_win k_act TV_pref deltaV vRef lam_stk PhiSq_ref lam_ch
    let R_stk := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    let R_ch := (c_χ ^ 2 / (2 * (C_Vc + C_Mc * c_χ / 3))) * n_pow_c
    μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EstkIdx n R0 M_dir m_micro M_stk) : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam_kv) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam_kv)) +
      (Fintype.card (EstkIdx n R0 M_dir m_micro M_stk) : ℝ) * Real.exp (-R_stk) +
      (Fintype.card (CharEnergyIdx D₀) : ℝ) * Real.exp (-R_ch) := by
  intro spec μ tol_win rStk R_stk R_ch
  let rWin := ruleStkWinActual hn R0 M_dir RB2 hm k₁ v_ref_win tol_win
  let rPost := ruleStkPostActual hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef lam_stk
  let rChar := ruleStkCharActual (N := N) hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref lam_ch
  -- (1) Activation windows via `concretePaperSpecFull_seqGrid_frozenWindow_tail`!
  have hTailWin :
      μ.probOf (fun ω => prefixStop rWin ω ≤ N ∧ prefixStop rWin ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EstkIdx n R0 M_dir m_micro M_stk) : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam_kv) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam_kv)) :=
    concretePaperSpecFull_seqGrid_frozenWindow_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
      k₀ k₁ hkLt (fun r pref => stkRawCount hn R0 M_dir RB2 hm r (pref (Fin.last (k₁ r).1)))
      v_ref_win hLamKv hpCoup0 ε_mean ε_exc ε_D dev hSeqGrid
  -- (2) Post-activation `E_stk` + stage-wise `L²` character energy via `concretePaperSpecFull_stk_composite_tail`!
  have hTailPostChar :
      μ.probOf (fun ω => prefixStop (orFailureRule rPost rChar) ω ≤ N ∧
          prefixStop (orFailureRule rPost rChar) ω ≤ prefixStop rStop ω) ≤
      (Fintype.card (EstkIdx n R0 M_dir m_micro M_stk) : ℝ) * Real.exp (-R_stk) +
      (Fintype.card (CharEnergyIdx D₀) : ℝ) * Real.exp (-R_ch) :=
    concretePaperSpecFull_stk_composite_tail hn R0 M_dir RB2 hR0 C0 uMax eta1 Cgeo hCgeo rStop
      (stkPostBarrierProc hn R0 M_dir RB2 hm k_act TV_pref deltaV vRef)
      (fun r pref0 => retiredFrozenPrefProc_zero _ _ _ pref0)
      (fun r => r.template.nonRootPlacedSlots.card)
      (fun r => r.template.nonRootOpenSlots.card)
      (fun r => r.template.nonRootState1Count)
      hES hO fV gV Ψ'_stk ln_n θLogDeriv rem hTrendDecomp hTrendHyp
      hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapStk hQuadStk
      (charEnergyBarrierProc hn R0 M_dir RB2 D₀ hm C0 uMax eta1 PhiSq_ref)
      (fun idx pref0 => retiredFrozenPrefProc_zero _ _ _ pref0)
      c0 CM Cfl Crho cS cQ L hc0 hCMp hRatioCM hCfl hCrho hcS hcQ hL
      (fun idx => idx.2.2.1) ePow Ψ'_ch drift_mig drift_S drift_rho drift_rem barrier_inc
      hEnergyDecomp hEnergyHyp hcχ hCVc hCMc hDenCc hPhi hnpc hMpos_c hVpos_c
      hLamEq_c hVLe_c hMLe_c hCapChar hQuadChar
  -- Combine via `probOf_prefixStop_or_firstFailure_le`!
  have hU := probOf_prefixStop_or_firstFailure_le μ rWin (orFailureRule rPost rChar) rStop
  change μ.probOf (fun ω =>
      prefixStop (orFailureRule rWin (orFailureRule rPost rChar)) ω ≤ N ∧
      prefixStop (orFailureRule rWin (orFailureRule rPost rChar)) ω ≤ prefixStop rStop ω) ≤ _
  linarith

end NoThreeInLine.Closure
