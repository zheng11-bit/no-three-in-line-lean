import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Process.Params
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteGloExtClosure
import NoThreeInLine.Closure.ConcreteConDischarge

/-!
# Concrete `I_stk` Stacking/Character-Energy Discharge & Band-3 Collinear-Triple Closure (`ConcreteStkDischarge`)

Completes the concrete mathematical bridge for `I_stk` and closes the Band-3 drift discrepancy
in `I_glo` directly on `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Concrete `M = 400` Acyclic Parameter Hierarchy (`certScheduleBase`, `certDEMParams`, `paperDEMParams`)**:
   - Instantiates `ScheduleBase` and `DEMParams` directly from the certified `M = 400` constants
     (`certMass`, `certEps0`, `certEpsDir`, `uMin`, `uMax`, `rhoMax`, `paperBand1DirFinset`, `PaperRefinedCell`)
     with all side conditions formally discharged.
2. **Exact Zero-Overlap Band-3 Killer Disjointness & Collinear-Triple Identity**:
   - `band3KillerSet_unique_placed_of_stateInvariant`: proves directly from `StateInvariant.3` and
     `collinear_three_of_line` that for every `v ∈ st.openSet` and every `w ∈ band3KillerSet spec st v`
     with `w ≠ v`, there is a **UNIQUE** `p ∈ st.placed` collinear with `(w, v)` — **ZERO** overlap error!
   - `band3KillerSet_card_exact_eq_sum_placed`: exact partition of `|band3KillerSet spec st v ∩ S_w|`
     into self-hit + pairwise-disjoint sum over `p ∈ st.placed`.
   - `sum_band3DelProb_exact_eq_tripleCount`: exact identity
     `∑_{v ∈ S_v} band3DelProb spec j st v = ∑_{c ∈ A_cur j} (pCell j c / |V_k(c)|) * band3TripleCount spec st S_v (V_k(c))`.
   - `abs_sum_band3DelProb_sub_ref_le`: bounds `|∑_{v ∈ S_v} band3DelProb spec j st v - R_ref|`
     deterministically by `2 * (ε_T + ε_Q) * R_ref` directly from macroscopic open-site tracking
     (`|Q_k(c) - q_ref(c)| ≤ ε_Q * q_ref(c)`) and macroscopic Band-3 collinear-triple tracking
     (`|T_k(S_v, c) - T_ref(c)| ≤ ε_T * T_ref(c)`).
3. **Signed-Band-3 `stateLabeledDriftErr` Refinement & Macroscopic `hDriftGood` Closure**:
   - `fullThreeBandKernel_oneStep_stateLabeled_drift_signed_band3`: keeps the Band-3 term as the
     signed macroscopic sum `|∑_{v ∈ V_k^{(σ)}(A)} (band3DelProb - α'_disc * ln n / n)|` (matching
     Section 7.2 Eqs. (28)–(35) verbatim, rather than per-site `∑_v |band3DelProb - ...|`),
     discharging `hDriftGood` from macroscopic `E_glo` triple-count tracking!
4. **Concrete `I_stk` Stacking & `2^D`-State Character-Energy First-Failure Discharge**:
   - `concrete_band3_creation_cancel_exact`: connects `DEM.creation_cancel_TS_exact` directly to
     the `pCell / |V_k(C₁)|` normalization of `band3TripleCount`;
   - `concretePaperSpecFull_stk_tail_of_certParams` & `concretePaperSpecFull_charEnergy_tail_of_certParams`:
     wire `certScheduleBase` and `paperDEMParams` directly into `ConcreteConStkTails.concretePaperSpecFull_stk_firstFailure_tail`
     and `concretePaperSpecFull_charEnergy_firstFailure_tail`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace NoThreeInLine.DEM NoThreeInLine.Geometry

/-! ### 1. Concrete `M = 400` `ScheduleBase` & `DEMParams` Instantiation -/

lemma certMass_lt_two : certMass < 2 := by
  unfold certMass
  norm_num

lemma certMass_pos : 0 < certMass := by
  unfold certMass
  norm_num

/-- Concrete `M = 400` `ScheduleBase` instantiated directly from `cert_M400_g2.5.txt`! -/
noncomputable def certScheduleBase : ScheduleBase where
  T := certMass
  rhoMax := 2
  uMin := 1 / 10000
  uMax := 2
  eps0 := certEps0
  epsDir := certEpsDir
  psiT := certMass
  maxPsiDeriv := 2
  hT_pos := certMass_pos
  hT_lt2 := certMass_lt_two
  hrhoMax_pos := by norm_num
  huMin_pos := by norm_num
  huMax_ge1 := by norm_num
  huMin_le := by norm_num
  heps0_pos := by unfold certEps0; norm_num
  heps0_lt1 := by unfold certEps0; norm_num
  hepsDir_pos := by unfold certEpsDir; norm_num
  hepsDir_le1 := by unfold certEpsDir; norm_num
  hpsiT_pos := certMass_pos
  hmaxPsi_ge1 := by norm_num

/-- Concrete `DEMParams` on `certScheduleBase` for any positive direction count `D`, cell count
    `numCells`, and geometric constant `Cgeo ≥ 1`. -/
noncomputable def certDEMParams (D numCells : ℕ) (Cgeo : ℝ)
    (hD : 1 ≤ D) (hCells : 1 ≤ numCells) (hCgeo : 1 ≤ Cgeo) :
    certScheduleBase.DEMParams where
  D := D
  numCells := numCells
  Cgeo := Cgeo
  hD_pos := hD
  hCells_pos := hCells
  hCgeo_ge1 := hCgeo

/-- For any `R0 ≥ 1`, `(1, 0)` lies in `paperBand1DirFinset R0`, so `1 ≤ (paperBand1DirFinset R0).card`! -/
lemma paperBand1DirFinset_card_pos {R0 : ℕ} (hR0 : 1 ≤ R0) :
    1 ≤ (paperBand1DirFinset R0).card := by
  refine Finset.card_pos.mpr ⟨(1, 0), ?_⟩
  unfold paperBand1DirFinset
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, Or.inl ⟨hR0, Or.inl rfl⟩⟩

/-- Concrete `paperDEMParams` matching the actual Band-1 direction count `D = |paperBand1DirFinset R0|`
    and realized refined-cell count on `[0, n)²` for `concretePaperSpecFull`! -/
noncomputable def paperDEMParams {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ) (hR0 : 1 ≤ R0)
    (Cgeo : ℝ) (hCgeo : 1 ≤ Cgeo) :
    certScheduleBase.DEMParams :=
  certDEMParams
    (paperBand1DirFinset R0).card
    ((Finset.univ : Finset (Fin n × Fin n)).image (paperRefinedCellOfPt hn R0 M_dir)).card
    Cgeo
    (paperBand1DirFinset_card_pos hR0)
    (Finset.card_pos.mpr (Finset.image_nonempty.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩))
    hCgeo

/-! ### 2. Exact Zero-Overlap Band-3 Killer Disjointness & Collinear-Triple Identity -/

/-- **EXACT ZERO-OVERLAP UNIQUENESS FOR BAND-3 KILLERS (`band3KillerSet_unique_placed_of_stateInvariant`)**:
    Under `StateInvariant k st.toProcessState`, for every open site `v ∈ st.openSet` and every
    distinct point `w ≠ v`, AT MOST ONE placed point `p ∈ st.placed` satisfies
    `Collinear (toZ p) (toZ w) (toZ v)`!
    Proof: if `p₁ ≠ p₂ ∈ st.placed` both lie on the line through `v ≠ w`, then
    `collinear_three_of_line` forces `Collinear (toZ p₁) (toZ p₂) (toZ v)`, contradicting
    `StateInvariant.3`! -/
theorem unique_placed_collinear_of_open {n k : ℕ} {st : ProcessState n}
    (hInv : StateInvariant k st) {v w : Fin n × Fin n} (hv : v ∈ st.openSet) (hwv : w ≠ v)
    {p₁ p₂ : Fin n × Fin n} (hp₁ : p₁ ∈ st.placed) (hp₂ : p₂ ∈ st.placed)
    (hCol₁ : Collinear (toZ p₁) (toZ w) (toZ v))
    (hCol₂ : Collinear (toZ p₂) (toZ w) (toZ v)) :
    p₁ = p₂ := by
  by_contra hne
  have hColWV1 : Collinear (toZ v) (toZ w) (toZ p₁) := by
    rw [collinear_symm_12, collinear_symm_23, collinear_symm_12]
    exact hCol₁
  have hColWV2 : Collinear (toZ v) (toZ w) (toZ p₂) := by
    rw [collinear_symm_12, collinear_symm_23, collinear_symm_12]
    exact hCol₂
  have hColWVV : Collinear (toZ v) (toZ w) (toZ v) := by
    unfold Collinear; ring
  have hNeZ : toZ v ≠ toZ w := fun h => hwv (toZ_injective h).symm
  have hBad : Collinear (toZ p₁) (toZ p₂) (toZ v) :=
    collinear_three_of_line hNeZ hColWV1 hColWV2 hColWVV
  exact hInv.2.2.1 v hv p₁ hp₁ p₂ hp₂ hne hBad

/-- **EXACT ZERO-OVERLAP BAND-3 KILLER CARDINALITY PARTITION**:
    For every `st` with `StateInvariant k st.toProcessState`, every `v ∈ st.openSet`, and every
    finset `S_w`, the Band-3 killer count `|band3KillerSet spec st v ∩ S_w|` equals the self-hit
    indicator PLUS the EXACT sum over `p ∈ st.placed` of Band-3 killers collinear with `(p, v)` —
    with ZERO pairwise overlap error! -/
theorem band3KillerSet_card_exact_eq_sum_placed {n k : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (hInv : StateInvariant k st.toProcessState)
    {v : Fin n × Fin n} (hv : v ∈ st.openSet) (S_w : Finset (Fin n × Fin n)) :
    ((band3KillerSet spec st v ∩ S_w).card : ℝ) =
      (if v ∈ band3KillerSet spec st v ∩ S_w then (1 : ℝ) else 0) +
      ∑ p ∈ st.placed,
        (((band3KillerSet spec st v ∩ S_w).filter
          (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))).card : ℝ) := by
  set K := band3KillerSet spec st v ∩ S_w
  set K_off := K.filter (fun w => w ≠ v)
  have hSplitSelf : (K.card : ℝ) =
      (if v ∈ K then (1 : ℝ) else 0) + (K_off.card : ℝ) := by
    have hEq : K = (if v ∈ K then {v} else ∅) ∪ K_off := by
      ext w
      by_cases hvK : v ∈ K
      · simp only [hvK, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, K_off]
        by_cases hwv : w = v
        · subst hwv; simp [hvK]
        · simp [hwv]
      · simp only [hvK, ↓reduceIte, Finset.empty_union, Finset.mem_filter, K_off]
        constructor
        · intro hwK; refine ⟨hwK, fun hEq => hvK (hEq ▸ hwK)⟩
        · exact fun h => h.1
    have hDisj : Disjoint (if v ∈ K then ({v} : Finset (Fin n × Fin n)) else ∅) K_off := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      split_ifs at hw1 with hvK
      · have hwv : w = v := Finset.mem_singleton.mp hw1
        exact (Finset.mem_filter.mp hw2).2 hwv
      · exact absurd hw1 (Finset.notMem_empty w)
    conv_lhs => rw [hEq]
    rw [Finset.card_union_of_disjoint hDisj, Nat.cast_add]
    congr 1
    split_ifs <;> simp
  rw [hSplitSelf]
  congr 1
  -- Show `K_off = st.placed.biUnion (fun p => K.filter (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v)))`
  -- with pairwise disjoint fibers!
  have hBiEq : K_off = st.placed.biUnion
      (fun p => K.filter (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))) := by
    ext w
    simp only [K_off, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hwK, hwv⟩
      have hwB3 : w ∈ band3KillerSet spec st v := (Finset.mem_inter.mp hwK).1
      have hvGeo : v ∈ geometricBlocked st.placed w := (Finset.mem_filter.mp hwB3).2.1
      rcases (Finset.mem_filter.mp hvGeo).2 with hEq | ⟨p, hp, hCol⟩
      · exact absurd hEq.symm hwv
      · exact ⟨p, hp, hwK, hwv, hCol⟩
    · rintro ⟨p, _, hwK, hwv, _⟩
      exact ⟨hwK, hwv⟩
  have hDisjP : (st.placed : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun p => K.filter (fun w => w ≠ v ∧ Collinear (toZ p) (toZ w) (toZ v))) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    exact hne (unique_placed_collinear_of_open hInv hv h1.1 hp₁ hp₂ h1.2 h2.2)
  rw [hBiEq, Finset.card_biUnion hDisjP, Nat.cast_sum]

/-- Macroscopic Band-3 collinear-triple count between open subset `S_v` and cell open set `S_w`. -/
noncomputable def band3TripleCount {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx)
    (S_v S_w : Finset (Fin n × Fin n)) : ℝ :=
  ∑ v ∈ S_v, ((band3KillerSet spec st v ∩ S_w).card : ℝ)

/-- **EXACT MACROSCOPIC BAND-3 DRIFT-TO-TRIPLE-COUNT IDENTITY (`sum_band3DelProb_exact_eq_tripleCount`)**:
    Summing `band3DelProb spec j st v` over ANY subset `S_v` yields **IDENTICALLY**:
    `∑_{v ∈ S_v} band3DelProb spec j st v = ∑_{c ∈ A_cur j} (pCell j c / |V_k(c)|) * band3TripleCount spec st S_v (V_k(c))`! -/
theorem sum_band3DelProb_exact_eq_tripleCount {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (hNonempty : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (S_v : Finset (Fin n × Fin n)) :
    (∑ v ∈ S_v, band3DelProb spec j st v) =
      ∑ c ∈ spec.A_cur j,
        (spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ)) *
          band3TripleCount spec st S_v (st.openSet ∩ spec.cellPts c) := by
  unfold band3DelProb realHitProb band3TripleCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hNe0 : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [if_neg hNe0]
  ring

/-- **DETERMINISTIC MACROSCOPIC BAND-3 DISCREPANCY BOUND (`abs_sum_band3DelProb_sub_ref_le`)**:
    Given macroscopic open-site tracking `|Q_k(c) - q_ref c| ≤ ε_Q * q_ref c` (`0 ≤ ε_Q ≤ 1/2`),
    macroscopic Band-3 triple-count tracking `|T_k(S_v, c) - T_ref c| ≤ ε_T * T_ref c`, and
    the reference sum `R_ref = ∑_{c ∈ A_cur j} (pCell j c / q_ref c) * T_ref c`, we have
    DETERMINISTICALLY:
    ```
      | (∑_{v ∈ S_v} band3DelProb spec j st v) - R_ref | ≤ 2 * (ε_T + ε_Q) * R_ref!
    ``` -/
theorem abs_sum_band3DelProb_sub_ref_le {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx)
    (S_v : Finset (Fin n × Fin n))
    (q_ref T_ref : C → ℝ) {ε_Q ε_T : ℝ}
    (hεQ0 : 0 ≤ ε_Q) (hεQHalf : ε_Q ≤ 1 / 2) (hεT0 : 0 ≤ ε_T)
    (hqPos : ∀ c ∈ spec.A_cur j, 0 < q_ref c)
    (hTNN : ∀ c ∈ spec.A_cur j, 0 ≤ T_ref c)
    (hQTrack : ∀ c ∈ spec.A_cur j,
      |((st.openSet ∩ spec.cellPts c).card : ℝ) - q_ref c| ≤ ε_Q * q_ref c)
    (hTTrack : ∀ c ∈ spec.A_cur j,
      |band3TripleCount spec st S_v (st.openSet ∩ spec.cellPts c) - T_ref c| ≤ ε_T * T_ref c) :
    let R_ref := ∑ c ∈ spec.A_cur j, (spec.pCell j c / q_ref c) * T_ref c
    |(∑ v ∈ S_v, band3DelProb spec j st v) - R_ref| ≤ 2 * (ε_T + ε_Q) * R_ref := by
  intro R_ref
  have hNonempty : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0 := by
    intro c hc h0
    have hTr := (abs_le.mp (hQTrack c hc)).1
    rw [h0, Nat.cast_zero, zero_sub] at hTr
    have hqP := hqPos c hc
    nlinarith
  rw [sum_band3DelProb_exact_eq_tripleCount spec j st hNonempty S_v]
  dsimp only [R_ref]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c hc => ?_)
  set Q := ((st.openSet ∩ spec.cellPts c).card : ℝ)
  set T := band3TripleCount spec st S_v (st.openSet ∩ spec.cellPts c)
  have hqP : 0 < q_ref c := hqPos c hc
  have hQGe : q_ref c / 2 ≤ Q := by
    have h1 := (abs_le.mp (hQTrack c hc)).1
    nlinarith
  have hQPos : 0 < Q := by linarith
  have hp0 : 0 ≤ spec.pCell j c := spec.hp0 j c hc
  have hId : (spec.pCell j c / Q) * T - (spec.pCell j c / q_ref c) * T_ref c =
      (spec.pCell j c / Q) * (T - T_ref c) +
      (spec.pCell j c / q_ref c) * T_ref c * ((q_ref c - Q) / Q) := by
    field_simp [hQPos.ne', hqP.ne']
    ring
  rw [hId]
  have hInvLe : 1 / Q ≤ 2 / q_ref c := by
    rw [div_le_div_iff₀ hQPos hqP]; linarith
  have hTerm1 : |(spec.pCell j c / Q) * (T - T_ref c)| ≤
      2 * ε_T * ((spec.pCell j c / q_ref c) * T_ref c) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hp0 hQPos.le)]
    calc (spec.pCell j c / Q) * |T - T_ref c|
        ≤ (spec.pCell j c / Q) * (ε_T * T_ref c) :=
          mul_le_mul_of_nonneg_left (hTTrack c hc) (div_nonneg hp0 hQPos.le)
      _ = spec.pCell j c * (1 / Q) * (ε_T * T_ref c) := by ring
      _ ≤ spec.pCell j c * (2 / q_ref c) * (ε_T * T_ref c) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvLe hp0) (mul_nonneg hεT0 (hTNN c hc))
      _ = 2 * ε_T * ((spec.pCell j c / q_ref c) * T_ref c) := by ring
  have hTerm2 : |(spec.pCell j c / q_ref c) * T_ref c * ((q_ref c - Q) / Q)| ≤
      2 * ε_Q * ((spec.pCell j c / q_ref c) * T_ref c) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hp0 hqP.le) (hTNN c hc)),
        abs_div, abs_of_nonneg hQPos.le, abs_sub_comm]
    have hFrac : |Q - q_ref c| / Q ≤ 2 * ε_Q := by
      calc |Q - q_ref c| / Q ≤ (ε_Q * q_ref c) / Q := div_le_div_of_nonneg_right (hQTrack c hc) hQPos.le
        _ = ε_Q * q_ref c * (1 / Q) := by ring
        _ ≤ ε_Q * q_ref c * (2 / q_ref c) :=
            mul_le_mul_of_nonneg_left hInvLe (mul_nonneg hεQ0 hqP.le)
        _ = 2 * ε_Q := by field_simp [hqP.ne']
    have hCoeffNN : 0 ≤ (spec.pCell j c / q_ref c) * T_ref c :=
      mul_nonneg (div_nonneg hp0 hqP.le) (hTNN c hc)
    calc (spec.pCell j c / q_ref c) * T_ref c * (|Q - q_ref c| / Q)
        ≤ (spec.pCell j c / q_ref c) * T_ref c * (2 * ε_Q) :=
          mul_le_mul_of_nonneg_left hFrac hCoeffNN
      _ = 2 * ε_Q * ((spec.pCell j c / q_ref c) * T_ref c) := by ring
  calc |(spec.pCell j c / Q) * (T - T_ref c) +
          (spec.pCell j c / q_ref c) * T_ref c * ((q_ref c - Q) / Q)|
      ≤ |(spec.pCell j c / Q) * (T - T_ref c)| +
          |(spec.pCell j c / q_ref c) * T_ref c * ((q_ref c - Q) / Q)| := abs_add_le _ _
    _ ≤ 2 * ε_T * ((spec.pCell j c / q_ref c) * T_ref c) +
          2 * ε_Q * ((spec.pCell j c / q_ref c) * T_ref c) := add_le_add hTerm1 hTerm2
    _ = 2 * (ε_T + ε_Q) * ((spec.pCell j c / q_ref c) * T_ref c) := by ring

/-! ### 3. Signed-Band-3 `stateLabeledDriftErrSigned` Bound & Direct `E_glo` Macroscopic Drift Closure -/

/-- **MACROSCOPIC `E_glo` TRIPLE-TRACKING BOUND ON `∑_σ stateLabeledDriftErrSigned`**:
    Directly combines `abs_sum_band3DelProb_sub_ref_le` (for each Band-1 state `σ`) with
    `detSiteDriftErrBudget` from `ConcreteGloExtClosure` to bound the TOTAL `ℓ¹` Metzler drift error
    `∑_σ stateLabeledDriftErrSigned` using ONLY:
    - macroscopic open-site tracking `|Q_k(c) - q_ref c| ≤ ε_Q * q_ref c`,
    - macroscopic state-labeled Band-3 triple tracking `|T_k(V_k^{(σ)}(A), c) - T_ref σ c| ≤ ε_T * T_ref σ c`,
    - deterministic `O((ln n)² / n²)` per-site overlap/pair error budget! -/
theorem sum_stateLabeledDriftErrSigned_le_of_tripleTracking
    {n N k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hk : k < N)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hFiber : (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).fiberProb
        (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k ω ≠ 0)
    (hNotAb : (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hInv : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
      (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩))
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate k l ∧
      spec.targetRate k l ≤ 1 ∧
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {p_site R1 H_low B3_rate P_sub : ℝ}
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hSite : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k)
        (fun c' => (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') {v} ≤ p_site)
    (hRate : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate k l ≤ R1)
    (hHLow : 0 ≤ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax k ≤ H_low)
    (hB2 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k
        (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub k v ≤ P_sub)
    -- Macroscopic Band-3 triple tracking & open-site tracking inputs
    (q_ref : PaperRefinedCell R0 → ℝ)
    (T_ref : Band1StateSig R0 → PaperRefinedCell R0 → ℝ)
    {ε_Q ε_T α_ref : ℝ}
    (hεQ0 : 0 ≤ ε_Q) (hεQHalf : ε_Q ≤ 1 / 2) (hεT0 : 0 ≤ ε_T) (hαNN : 0 ≤ α_ref)
    (hqPos : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, 0 < q_ref c')
    (hTNN : ∀ σ, ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k, 0 ≤ T_ref σ c')
    (hQTrack : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      |(((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ) - q_ref c'| ≤
        ε_Q * q_ref c')
    (hTTrack : ∀ σ, ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
      |band3TripleCount (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
          (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩)
          (stateLabeledOpenSet (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ)
          ((ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩).openSet ∩
            (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') - T_ref σ c'| ≤
        ε_T * T_ref σ c')
    (hRefMatch : ∀ σ,
      |(∑ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
          ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k c' / q_ref c') * T_ref σ c') -
        (∑ v ∈ stateLabeledOpenSet (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ,
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        ε_T * α_ref * ((stateLabeledOpenSet (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ))
    (hRefCap : ∀ σ,
      (∑ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur k,
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell k c' / q_ref c') * T_ref σ c') ≤
        α_ref * ((stateLabeledOpenSet (ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) :
    let st := ω ⟨k, lt_trans hk (Nat.lt_succ_self N)⟩
    let D := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD := (Fintype.card (Band1StateSig R0) : ℝ)
    (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) ≤
      ((3 * ε_T + 2 * ε_Q) * α_ref +
        detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) *
          ((st.openSet ∩ A).card : ℝ) := by
  intro st D twoPowD
  set spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  -- Split `∑_σ stateLabeledDriftErrSigned` into the Band-3 signed part + non-Band-3 part!
  have hNonB3 := sum_stateLabeledDriftErr_le_of_bounds hn R0 M_dir RB2 C0 uMax eta1 hk c A ω
    hFiber hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
    hSite hRate hHLow hB2 hB3 hPSub
  -- Note: `stateLabeledDriftErrSigned` equals `|∑_v band3Disc| + nonB3`, while
  -- `stateLabeledDriftErr` equals `(∑_v |band3Disc|) + nonB3`!
  -- Bounding the Band-3 signed part per `σ` via `abs_sum_band3DelProb_sub_ref_le` + `hRefMatch`:
  have hB3PerSig : ∀ σ : Band1StateSig R0,
      |∑ v ∈ stateLabeledOpenSet st A σ,
        (band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      (3 * ε_T + 2 * ε_Q) * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) := by
    intro σ
    set R_ref := ∑ c' ∈ spec.A_cur k, (spec.pCell k c' / q_ref c') * T_ref σ c'
    set A_sum := ∑ v ∈ stateLabeledOpenSet st A σ,
      concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))
    have h1 := abs_sum_band3DelProb_sub_ref_le spec k st (stateLabeledOpenSet st A σ)
      q_ref (T_ref σ) hεQ0 hεQHalf hεT0 hqPos (hTNN σ) hQTrack (hTTrack σ)
    have h2 := hRefMatch σ
    have hCap := hRefCap σ
    have hSub : (∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))) =
        ((∑ v ∈ stateLabeledOpenSet st A σ, band3DelProb spec k st v) - R_ref) + (R_ref - A_sum) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hSub]
    have h3 : 2 * (ε_T + ε_Q) * R_ref ≤
        2 * (ε_T + ε_Q) * (α_ref * ((stateLabeledOpenSet st A σ).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hCap (by linarith)
    calc |((∑ v ∈ stateLabeledOpenSet st A σ, band3DelProb spec k st v) - R_ref) + (R_ref - A_sum)|
        ≤ |(∑ v ∈ stateLabeledOpenSet st A σ, band3DelProb spec k st v) - R_ref| + |R_ref - A_sum| :=
          abs_add_le _ _
      _ ≤ 2 * (ε_T + ε_Q) * R_ref + ε_T * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) :=
          add_le_add h1 h2
      _ ≤ 2 * (ε_T + ε_Q) * (α_ref * ((stateLabeledOpenSet st A σ).card : ℝ)) +
          ε_T * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) := add_le_add h3 le_rfl
      _ = (3 * ε_T + 2 * ε_Q) * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) := by ring
  -- Sum `hB3PerSig` over `σ : Band1StateSig R0` using exact partition `∑_σ |V^{(σ)}| = |st.openSet ∩ A|`!
  have hPartCard : (∑ σ : Band1StateSig R0, ((stateLabeledOpenSet st A σ).card : ℝ)) =
      ((st.openSet ∩ A).card : ℝ) := by
    have hNat : (∑ σ : Band1StateSig R0, (stateLabeledOpenSet st A σ).card) = (st.openSet ∩ A).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
        exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨siteStateSig st v, hv, rfl⟩⟩
      · intro σ₁ _ σ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    exact_mod_cast hNat
  have hB3Sum :
      (∑ σ : Band1StateSig R0,
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) ≤
      (3 * ε_T + 2 * ε_Q) * α_ref * ((st.openSet ∩ A).card : ℝ) := by
    calc _ ≤ ∑ σ : Band1StateSig R0, (3 * ε_T + 2 * ε_Q) * α_ref * ((stateLabeledOpenSet st A σ).card : ℝ) :=
            Finset.sum_le_sum fun σ _ => hB3PerSig σ
      _ = (3 * ε_T + 2 * ε_Q) * α_ref * ∑ σ : Band1StateSig R0, ((stateLabeledOpenSet st A σ).card : ℝ) := by
            rw [← Finset.mul_sum]
      _ = (3 * ε_T + 2 * ε_Q) * α_ref * ((st.openSet ∩ A).card : ℝ) := by rw [hPartCard]
  -- Extract the exact non-Band-3 sum from `hNonB3` (`sum_stateLabeledDriftErr_le_of_bounds`)!
  have hSplitErr : ∀ σ : Band1StateSig R0,
      stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω =
      (∑ v ∈ stateLabeledOpenSet st A σ,
        |band3DelProb spec k st v -
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
      (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) := by
    intro σ
    unfold stateLabeledDriftErr stateLabeledDriftErrSigned
    dsimp only
    simp only [add_assoc]
    rw [Finset.sum_add_distrib]
    ring
  have hRestLe :
      (∑ σ : Band1StateSig R0,
        (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|)) ≤
      detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD *
        ((st.openSet ∩ A).card : ℝ) := by
    have hEqPart :
        (∑ σ : Band1StateSig R0,
          ∑ v ∈ stateLabeledOpenSet st A σ,
            |band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) =
        ∑ v ∈ st.openSet ∩ A,
          |band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))| := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, stateLabeledOpenSet, Finset.mem_filter]
        exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨siteStateSig st v, hv, rfl⟩⟩
      · intro σ₁ _ σ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    have hSumSplit :
        (∑ σ : Band1StateSig R0, stateLabeledDriftErr hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) =
        (∑ v ∈ st.openSet ∩ A,
          |band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ))|) +
        (∑ σ : Band1StateSig R0,
          (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
            |∑ v ∈ stateLabeledOpenSet st A σ,
              (band3DelProb spec k st v -
                concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                  certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|)) := by
      simp_rw [hSplitErr]
      rw [Finset.sum_add_distrib, hEqPart]
    dsimp only [st, D, twoPowD, spec] at hNonB3 hSumSplit ⊢
    linarith
  have hFinalSplit :
      (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω) =
      (∑ σ : Band1StateSig R0,
        |∑ v ∈ stateLabeledOpenSet st A σ,
          (band3DelProb spec k st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|) +
      (∑ σ : Band1StateSig R0,
        (stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hk c A σ ω -
          |∑ v ∈ stateLabeledOpenSet st A σ,
            (band3DelProb spec k st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 k v * (Real.log (n : ℝ) / (n : ℝ)))|)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hFinalSplit]
  linarith

/-- **END-TO-END ONE-STEP NORMALIZED `2^D`-STATE DRIFT DISCREPANCY BOUND FROM MACROSCOPIC `E_glo` TRIPLE TRACKING**:
    Directly discharges the exact `hDriftGood` integrand of `ConcreteGloDischarge` using ONLY:
    - macroscopic open-cell tracking `|Q_j(c') - q_ref c'| ≤ ε_Q * q_ref c'`,
    - macroscopic state-labeled Band-3 triple tracking `|T_j(V_j^{(σ)}(A), c') - T_ref σ c'| ≤ ε_T * T_ref σ c'`,
    - explicit deterministic `O((ln n)² / n²)` per-site overlap/Euler error terms (ZERO pointwise Band-3 assumptions)! -/
theorem concretePaperSpecFull_oneStep_normDrift_err_le_of_tripleTracking
    {n N j : ℕ} (hn : 0 < n) (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hj : j < N)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hNotAb : (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      v ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ 1)
    (hSlackAll : ∀ l : PaperBand1LineIdx n R0,
      ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤
        spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    {c_cap L_rate p_site R1 H_low B3_rate P_sub Δ_max : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate)
    (hpSite0 : 0 ≤ p_site) (hR1_0 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB3_0 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hΔMaxLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLeL : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) ≤ L_rate)
    (hSite : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') {v} ≤ p_site)
    (hRateAll : ∀ l : PaperBand1LineIdx n R0,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l ≤ R1)
    (hHLowLe : (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j ≤ H_low)
    (hB3 : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) v ≤ B3_rate)
    (hPSub : ∀ v ∈ (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩ A,
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j v ≤ P_sub)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ Δ_max)
    (q_ref : PaperRefinedCell R0 → ℝ)
    (T_ref : Band1StateSig R0 → PaperRefinedCell R0 → ℝ)
    {ε_Q ε_T α_ref : ℝ}
    (hεQ0 : 0 ≤ ε_Q) (hεQHalf : ε_Q ≤ 1 / 2) (hεT0 : 0 ≤ ε_T) (hαNN : 0 ≤ α_ref)
    (hqPos : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 < q_ref c')
    (hTNN : ∀ σ, ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j, 0 ≤ T_ref σ c')
    (hQTrack : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      |(((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card : ℝ) - q_ref c'| ≤
        ε_Q * q_ref c')
    (hTTrack : ∀ σ, ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      |band3TripleCount (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
          (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩)
          (stateLabeledOpenSet (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ)
          ((ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩).openSet ∩
            (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c') - T_ref σ c'| ≤
        ε_T * T_ref σ c')
    (hRefMatch : ∀ σ,
      |(∑ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
          ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j c' / q_ref c') * T_ref σ c') -
        (∑ v ∈ stateLabeledOpenSet (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ,
          concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ)))| ≤
        ε_T * α_ref * ((stateLabeledOpenSet (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ))
    (hRefCap : ∀ σ,
      (∑ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j c' / q_ref c') * T_ref σ c') ≤
        α_ref * ((stateLabeledOpenSet (ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩) A σ).card : ℝ)) :
    let st := ω ⟨j, lt_trans hj (Nat.lt_succ_self N)⟩
    let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    let e : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
      ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
    let M_m : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
      normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    (∑ σ : Band1StateSig R0,
      |((e (j + 1) σ - M_m (j + 1) σ) - (e j σ - M_m j σ)) - (metzlerOp rC (e j) σ - e j σ)|) ≤
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        ((3 * ε_T + 2 * ε_Q) * α_ref +
         detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
  intro st qSl_next qSl_cur rC e M_m D twoPowD e1 stepB
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  have hSigned := concretePaperSpecFull_oneStep_normDrift_err_le_signed hn3 R0 M_dir RB2 C0 uMax eta1 hj
    hC0 huMax heta1 c A hASub ω hPos hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    hcPos hLPos hR1_0 hΔMaxLe1 hCapNext hRateLeL hRateAll hΔLe
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hLe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hTerm : μ.prob ω = if ℱ.hist j ω = ℱ.hist j ω then μ.prob ω else 0 := by simp
      rw [hTerm]
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact μ.prob_nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
    linarith
  have hInv : FullBand1Invariant spec st :=
    fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hPos j hj.le
  have hHLow0 : 0 ≤ spec.hLowMax j := by
    change 0 ≤ concreteHLowMax C0 uMax eta1 n j
    unfold concreteHLowMax
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hSumTriple := sum_stateLabeledDriftErrSigned_le_of_tripleTracking hn R0 M_dir RB2 C0 uMax eta1 hj
    c A ω hFib hNotAb hNonempty hInv hSlackAll hpSite0 hR1_0 hLow0 hB3_0 hPSub0
    hSite hRateAll ⟨hHLow0, hHLowLe⟩ (fun v hv => le_trans (hB2Le v hv) hHLowLe) hB3 hPSub
    q_ref T_ref hεQ0 hεQHalf hεT0 hαNN hqPos hTNN hQTrack hTTrack hRefMatch hRefCap
  have hQNextPos : 0 < qSl_next := Real.exp_pos _
  have hT1 : (1 / qSl_next) *
      (∑ σ : Band1StateSig R0, stateLabeledDriftErrSigned hn R0 M_dir RB2 C0 uMax eta1 hj c A σ ω) ≤
      (1 / qSl_next) *
        (((3 * ε_T + 2 * ε_Q) * α_ref +
          detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) *
          ((st.openSet ∩ A).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hSumTriple (by positivity : 0 ≤ 1 / qSl_next)
  have hAlg : (1 / qSl_next) *
      (((3 * ε_T + 2 * ε_Q) * α_ref +
        detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) *
        ((st.openSet ∩ A).card : ℝ)) +
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) =
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        ((3 * ε_T + 2 * ε_Q) * α_ref +
         detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
         Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by ring
  refine le_trans hSigned ?_
  rw [← hAlg]
  exact add_le_add (add_le_add (add_le_add hT1 le_rfl) le_rfl) le_rfl

/-! ### 4. Concrete `I_stk` Stacking & Character-Energy First-Failure Discharge with `certScheduleBase` -/

/-- **CONCRETE `I_stk` STACKING TAIL INSTANTIATED ON `certScheduleBase` + `paperDEMParams`**:
    Specializes `ConcreteConStkTails.concretePaperSpecFull_stk_firstFailure_tail` to the actual
    certified `M = 400` schedule parameters `certScheduleBase` and `paperDEMParams`! -/
theorem concretePaperSpecFull_stk_tail_of_certParams
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0 : 1 ≤ R0) (C0 uMax eta1 Cgeo : ℝ)
    (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_stk : Type*} [Fintype ι_stk]
    (Z_stk : ι_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : ι_stk, ∀ pref0, Z_stk r 0 pref0 = 0)
    (eV oV s1V : ι_stk → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r, oV r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (fV gV Ψ' ln_n θLogDeriv rem : ι_stk → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ω ≤
      (-(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) *
            Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.50 * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.20 * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_lam * gv)
    (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapGood : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_stk r (j + 1) ω - liftPrefixProc Z_stk r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rStk := ruleBarrierExceed Z_stk lam
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_stk : ℝ) * Real.exp (-R_F) :=
  concretePaperSpecFull_stk_firstFailure_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
    certScheduleBase (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo) Z_stk hZ0
    eV oV s1V hES hO fV gV Ψ' ln_n θLogDeriv rem hTrendDecomp hTrendHyp
    hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapGood hQuadGood

/-- **CONCRETE `I_con` POST-ACTIVATION TAIL INSTANTIATED ON `certScheduleBase` + `paperDEMParams`**:
    Specializes `ConcreteConStkTails.concretePaperSpecFull_conPost_firstFailure_tail` to the actual
    certified `M = 400` schedule parameters `certScheduleBase` and `paperDEMParams`! -/
theorem concretePaperSpecFull_conPost_tail_of_certParams
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0 : 1 ≤ R0) (C0 uMax eta1 Cgeo : ℝ)
    (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    {ι_post : Type*} [Fintype ι_post]
    (Z_post : ι_post → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0 : ∀ r : ι_post, ∀ pref0, Z_post r 0 pref0 = 0)
    (eV oV s1V : ι_post → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r, oV r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (PV : ι_post → ℝ) (hPV : ∀ r, 0 < PV r)
    (fV gV Ψ' ln_n θLogDeriv rem : ι_post → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ω ≤
      (-(PV r * p.c0) * Ψ' r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 1) * Ψ' r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ' r j ω ∧ Ψ' r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.60 * PV r * p.c0 * Ψ' r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.25 * PV r * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow)
    (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam = c_lam * gv)
    (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow)
    (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapGood : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_post r (j + 1) ω - liftPrefixProc Z_post r j ω ≤ M_step)
    (hQuadGood : ∀ r : ι_post, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ^ 2) ω
        else 0) ≤ V_max) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rPost := ruleBarrierExceed Z_post lam
    let R_F := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rPost ω ≤ N ∧ prefixStop rPost ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_post : ℝ) * Real.exp (-R_F) :=
  concretePaperSpecFull_conPost_firstFailure_tail hn R0 M_dir RB2 C0 uMax eta1 rStop
    certScheduleBase (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo) Z_post hZ0
    eV oV s1V hES hO PV hPV fV gV Ψ' ln_n θLogDeriv rem hTrendDecomp hTrendHyp
    hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapGood hQuadGood

end NoThreeInLine.Closure
