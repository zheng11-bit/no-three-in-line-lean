import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.MobiusSmooth
import NoThreeInLine.Closure.ConcreteGloRSDrift

/-!
# Concrete `I_glo` Strip Counting, `egloT3` Oscillation & Discrete Möbius Box Bounds (`ConcreteGloRSOscBase`)

Provides the purely discrete, zero-integral geometric building blocks for `ConcreteGloRSOsc`
and `ConcreteGloRSTail`, with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms**:

1. **Linear-Band Characterization of `paperRefinedCellPts` & `microSubCellPts`** (`LinearBand`,
   `paperRefinedCellPts_eq_linearBands`, `microSubCellPts_eq_linearBands`);
2. **Universal Linear-Strip Band-3 Bound (`band3CollinearPairs_strip_univ_le`) & `egloT3`
   Pointwise Oscillation (`egloT3_pointwise_osc_le`)**:
   - Purely elementary `(Q_cut, τ)` split giving `O(n² (1 + ln n) / √m + n² / RB2)` independently
     of `R0, M_dir` and normal direction `(α, β)`!
3. **Sine-Weighted Band-3 Sum (`band3CollinearPairsSin`), Coordinate Symmetry & Character
   Angle-Addition Identities**, plus **Near-Disk (`r_∞ ≤ R_disk`)** and **Range-1 Non-Resonant
   (`RB2 < q ≤ R_2, D₀ ∤ a · e`)** `L¹` bounds (`band3_near_disk_sum_le`, `band3_range1_nonres_sum_le`).
4. **Discrete `(M)`-Grid Translate Comparison (`grid_translate_diff_le`) & Full Möbius Box Bounds
   (`mobius_periodic_box_diff_le`, `mobius_char_box_bound_le`)**:
   - Proves BOTH periodic sublattice difference and nontrivial character box sums directly from
     `MobiusSmooth.complete_block_char_sum_zero` + discrete `d ≤ D_cut`, `D_cut < d ≤ S`, `d > S`
     splitting (ZERO measure theory, ZERO continuum integrals!).
-/

namespace NoThreeInLine.Closure

open scoped BigOperators ArithmeticFunction.Moebius
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Linear-Band Representation of `paperRefinedCellPts` & `microSubCellPts` -/

/-- An integer half-open linear band `{p : ℤ × ℤ | lo ≤ α * p.1 + β * p.2 ∧ α * p.1 + β * p.2 < hi}`
    with nonzero normal `(α, β)`. -/
structure LinearBand where
  α : ℤ
  β : ℤ
  lo : ℤ
  hi : ℤ
  hNe : α ≠ 0 ∨ β ≠ 0

/-- `L_∞` norm of the normal vector of a `LinearBand` (`≥ 1`). -/
def LinearBand.normInf (b : LinearBand) : ℕ := max b.α.natAbs b.β.natAbs

lemma LinearBand.normInf_pos (b : LinearBand) : 0 < b.normInf := by
  unfold LinearBand.normInf
  rcases b.hNe with h | h
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_left _ _)
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_right _ _)

/-- Membership predicate of an integer point `p` in a `LinearBand`. -/
def LinearBand.memZ (b : LinearBand) (p : ℤ × ℤ) : Prop :=
  b.lo ≤ b.α * p.1 + b.β * p.2 ∧ b.α * p.1 + b.β * p.2 < b.hi

/-- Linear normal vector `(α, β)` of `paperBand1InterceptInt d x y = α * x + β * y`. -/
def paperBand1Normal (d : ℤ × ℤ) : ℤ × ℤ :=
  if d = (1, 0) then (0, 1)
  else if d = (0, 1) then (1, 0)
  else (d.2, -d.1)

lemma paperBand1InterceptInt_eq_dot (d : ℤ × ℤ) (x y : ℤ) :
    paperBand1InterceptInt d x y = (paperBand1Normal d).1 * x + (paperBand1Normal d).2 * y := by
  unfold paperBand1InterceptInt paperBand1Normal
  split_ifs <;> ring

lemma paperBand1Normal_ne_zero {R0 : ℕ} (d : PaperBand1DirIdx R0) :
    (paperBand1Normal d.1).1 ≠ 0 ∨ (paperBand1Normal d.1).2 ≠ 0 := by
  have hd := (Finset.mem_filter.mp d.2).2
  unfold paperBand1Normal
  split_ifs with h1 h2
  · right; norm_num
  · left; norm_num
  · rcases hd with ⟨_, hEq | hEq⟩ | ⟨_, _, _, hd2, _⟩
    · exact absurd hEq h1
    · exact absurd hEq h2
    · left; omega

/-- Helper: integer linear band `lo ≤ z < hi` corresponding to `Int.ediv (z * M) n = b` (`0 < n, 0 < M`). -/
lemma int_ediv_mul_eq_iff {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (z b : ℤ) :
    Int.ediv (z * (M : ℤ)) (n : ℤ) = b ↔
      ((b * (n : ℤ) + (M : ℤ) - 1) / (M : ℤ)) ≤ z ∧
      z < (((b + 1) * (n : ℤ) + (M : ℤ) - 1) / (M : ℤ)) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hMZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hDivIff : Int.ediv (z * (M : ℤ)) (n : ℤ) = b ↔
      b * (n : ℤ) ≤ z * (M : ℤ) ∧ z * (M : ℤ) < (b + 1) * (n : ℤ) := by
    constructor
    · intro hEq
      have hdm := Int.emod_add_mul_ediv (z * (M : ℤ)) (n : ℤ)
      have hlo := Int.emod_nonneg (z * (M : ℤ)) hnZ.ne'
      have hhi := Int.emod_lt_of_pos (z * (M : ℤ)) hnZ
      have hEq' : (z * (M : ℤ)) / (n : ℤ) = b := hEq
      rw [hEq'] at hdm
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hdm := Int.emod_add_mul_ediv (z * (M : ℤ)) (n : ℤ)
      have hlo := Int.emod_nonneg (z * (M : ℤ)) hnZ.ne'
      have hhi := Int.emod_lt_of_pos (z * (M : ℤ)) hnZ
      set q := (z * (M : ℤ)) / (n : ℤ)
      have hlt1 : (b - 1) * (n : ℤ) < q * (n : ℤ) := by nlinarith
      have hlt2 : q * (n : ℤ) < (b + 1) * (n : ℤ) := by nlinarith
      have hb1 : b - 1 < q := by nlinarith
      have hb2 : q < b + 1 := by nlinarith
      change q = b; omega
  have hCeil : ∀ (t : ℤ), t ≤ z * (M : ℤ) ↔ (t + (M : ℤ) - 1) / (M : ℤ) ≤ z := fun t => by
    constructor
    · intro h
      have h1 : t + (M : ℤ) - 1 < (z + 1) * (M : ℤ) := by nlinarith
      have hdm := Int.emod_add_mul_ediv (t + (M : ℤ) - 1) (M : ℤ)
      have hlo := Int.emod_nonneg (t + (M : ℤ) - 1) hMZ.ne'
      set q := (t + (M : ℤ) - 1) / (M : ℤ)
      have hlt : q * (M : ℤ) < (z + 1) * (M : ℤ) := by nlinarith
      have hqz : q < z + 1 := by nlinarith
      omega
    · intro h
      have hdm := Int.emod_add_mul_ediv (t + (M : ℤ) - 1) (M : ℤ)
      have hhi := Int.emod_lt_of_pos (t + (M : ℤ) - 1) hMZ
      set q := (t + (M : ℤ) - 1) / (M : ℤ)
      nlinarith
  rw [hDivIff, hCeil (b * (n : ℤ))]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hGe; push Not at hGe
    have := (hCeil ((b + 1) * (n : ℤ))).mpr hGe; omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hGe; push Not at hGe
    have := (hCeil ((b + 1) * (n : ℤ))).mp hGe; omega

/-- Every `paperRefinedCellPts hn R0 M_dir c` (`0 < M_dir`) is the exact intersection of an axis-aligned
    rectangle `[a, b) × [c0, d0)` (`0 ≤ a ≤ b ≤ n`, `0 ≤ c0 ≤ d0 ≤ n`) and `Fintype.card (PaperBand1DirIdx R0)`
    linear bands! -/
theorem paperRefinedCellPts_eq_linearBands {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) :
    ∃ (a b c0 d0 : ℕ) (bands : Fin (Fintype.card (PaperBand1DirIdx R0)) → LinearBand),
      b ≤ n ∧ d0 ≤ n ∧
      ∀ p : Fin n × Fin n,
        p ∈ paperRefinedCellPts hn R0 M_dir c ↔
          a ≤ p.1.1 ∧ p.1.1 < b ∧ c0 ≤ p.2.1 ∧ p.2.1 < d0 ∧
          ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)) := by
  obtain ⟨a, b, c0, d0, hRect⟩ := fixedMacroCellPts_eq_rect hn (refinedMacroKey c)
  let eDir := Fintype.equivFin (PaperBand1DirIdx R0)
  let bandOf : PaperBand1DirIdx R0 → LinearBand := fun d =>
    { α := (paperBand1Normal d.1).1
      β := (paperBand1Normal d.1).2
      lo := (c.band1Band d * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
      hi := ((c.band1Band d + 1) * (n : ℤ) + (M_dir : ℤ) - 1) / (M_dir : ℤ)
      hNe := paperBand1Normal_ne_zero d }
  refine ⟨min a n, min b n, min c0 n, min d0 n, fun i => bandOf (eDir.symm i),
    Nat.min_le_right _ _, Nat.min_le_right _ _, fun p => ?_⟩
  have hp1 : p.1.1 < n := p.1.2
  have hp2 : p.2.1 < n := p.2.2
  have hRectIff : fixedMacroKeyOfReal ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) = refinedMacroKey c ↔
      min a n ≤ p.1.1 ∧ p.1.1 < min b n ∧ min c0 n ≤ p.2.1 ∧ p.2.1 < min d0 n := by
    rw [← mem_fixedMacroCellPts_iff hn (refinedMacroKey c) p, hRect]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> omega
  have hKeyOfPt : refinedMacroKey (paperRefinedCellOfPt hn R0 M_dir p) =
      fixedMacroKeyOfReal ((p.1.1 : ℝ) / (n : ℝ), (p.2.1 : ℝ) / (n : ℝ)) := by
    rw [← paperRefinedCellOfReal_eq_ofPt hn R0 M_dir p]; rfl
  have hCellEqIff : paperRefinedCellOfPt hn R0 M_dir p = c ↔
      refinedMacroKey (paperRefinedCellOfPt hn R0 M_dir p) = refinedMacroKey c ∧
      ∀ d : PaperBand1DirIdx R0, (paperRefinedCellOfPt hn R0 M_dir p).band1Band d = c.band1Band d := by
    constructor
    · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨hK, hB⟩
      have hc1 : (paperRefinedCellOfPt hn R0 M_dir p).coarseCell = c.coarseCell := congrArg Prod.fst hK
      have hc2 : (paperRefinedCellOfPt hn R0 M_dir p).phase1Slice = c.phase1Slice := congrArg Prod.snd hK
      cases hP : paperRefinedCellOfPt hn R0 M_dir p
      cases c
      simp only [hP] at hc1 hc2 hB
      subst hc1; subst hc2; congr; funext d; exact hB d
  simp only [paperRefinedCellPts, Finset.mem_filter, Finset.mem_univ, true_and,
    hCellEqIff, hKeyOfPt, hRectIff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hB i
    have hEq := hB (eDir.symm i)
    dsimp only [paperRefinedCellOfPt] at hEq
    rw [int_ediv_mul_eq_iff hn hM, paperBand1InterceptInt_eq_dot] at hEq
    exact hEq
  · intro hI d
    have hMem := hI (eDir d)
    simp only [Equiv.symm_apply_apply] at hMem
    dsimp only [paperRefinedCellOfPt]
    rw [int_ediv_mul_eq_iff hn hM, paperBand1InterceptInt_eq_dot]
    exact hMem

/-- Every `microSubCellPts hn R0 M_dir hm B` (`0 < M_dir, 0 < m`) is the exact intersection of a box
    `[u₀, u₀ + L₁) × [v₀, v₀ + L₂)` (with `L₁, L₂ ≤ n / m + 1`) and `D` linear bands! -/
theorem microSubCellPts_eq_linearBands {n R0 M_dir m : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hm : 0 < m)
    (B : MicroSubCell R0 m) :
    ∃ (u₀ v₀ L₁ L₂ : ℕ) (bands : Fin (Fintype.card (PaperBand1DirIdx R0)) → LinearBand),
      u₀ + L₁ ≤ n ∧ v₀ + L₂ ≤ n ∧ L₁ ≤ n / m + 1 ∧ L₂ ≤ n / m + 1 ∧
      ∀ p : Fin n × Fin n,
        p ∈ microSubCellPts hn R0 M_dir hm B ↔
          u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
          ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)) := by
  obtain ⟨a, b, c0, d0, bands, hbn, hdn, hCell⟩ := paperRefinedCellPts_eq_linearBands hn hM B.cell
  have hSq := microSquarePts_eq_rect hn hm B.ix B.iy
  rcases hSq with ⟨huN, hvN, _, hL1, _, hL2, hSqEq, _⟩
  set su₀ := (B.ix.1 * n + m - 1) / m
  set su₁ := ((B.ix.1 + 1) * n + m - 1) / m
  set sv₀ := (B.iy.1 * n + m - 1) / m
  set sv₁ := ((B.iy.1 + 1) * n + m - 1) / m
  set uHi := min b su₁
  set uLo := min (max a su₀) uHi
  set vHi := min d0 sv₁
  set vLo := min (max c0 sv₀) vHi
  refine ⟨uLo, vLo, uHi - uLo, vHi - vLo, bands, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · omega
  · omega
  · omega
  · omega
  · rw [mem_microSubCellPts_iff, hCell,
        show microSquareOfPt hn hm p = (B.ix, B.iy) ↔ p ∈ microSquarePts hn hm B.ix B.iy by
          simp [microSquarePts], hSqEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, hB⟩, h5, h6, h7, h8⟩
      exact ⟨by omega, by omega, by omega, by omega, hB⟩
    · rintro ⟨h1, h2, h3, h4, hB⟩
      exact ⟨⟨by omega, by omega, by omega, by omega, hB⟩, by omega, by omega, by omega, by omega⟩

/-! ### 2. Universal Linear-Strip Band-3 Bound (`band3CollinearPairs_strip_univ_le`) & `egloT3` Oscillation -/

/-- Normalized linear strip `{p : Fin n × Fin n | |α * p.1 + β * p.2 - T| ≤ max(|α|,|β|) * W}`! -/
def linearStrip (n : ℕ) (α β T : ℤ) (W : ℕ) : Finset (Fin n × Fin n) :=
  let M : ℤ := (max α.natAbs β.natAbs : ℤ)
  Finset.univ.filter fun p => |α * (p.1.1 : ℤ) + β * (p.2.1 : ℤ) - T| ≤ M * (W : ℤ)

/-- Integer solutions `z ∈ S` to `|a * z - c| ≤ R` (`a ≠ 0`) have cardinality `≤ (2 * R) / |a| + 1`. -/
lemma card_int_abs_mul_sub_le {a c : ℤ} (ha : a ≠ 0) (R : ℕ) (S : Finset ℤ) :
    (S.filter fun z => |a * z - c| ≤ (R : ℤ)).card ≤ (2 * R) / a.natAbs + 1 := by
  let F := S.filter fun z => |a * z - c| ≤ (R : ℤ)
  by_cases hEmp : F = ∅
  · change F.card ≤ _; rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
  · have hNe : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
    set zmin := F.min' hNe
    have hMinMem : zmin ∈ F := Finset.min'_mem F hNe
    set k : ℕ := (2 * R) / a.natAbs
    have hSub : F ⊆ Finset.Icc zmin (zmin + (k : ℤ)) := by
      intro z hz
      have hGe : zmin ≤ z := Finset.min'_le F z hz
      have h1 := (Finset.mem_filter.mp hz).2
      have h2 := (Finset.mem_filter.mp hMinMem).2
      have hDiff : |a * (z - zmin)| ≤ (2 * R : ℤ) := by
        have hEq : a * (z - zmin) = (a * z - c) - (a * zmin - c) := by ring
        rw [hEq]
        have hTri := abs_sub (a * z - c) (a * zmin - c)
        omega
      rw [abs_mul, Int.abs_eq_natAbs a, abs_of_nonneg (by omega : 0 ≤ z - zmin)] at hDiff
      have hNatMul : a.natAbs * (z - zmin).toNat ≤ 2 * R := by
        have hCast : ((a.natAbs * (z - zmin).toNat : ℕ) : ℤ) ≤ ((2 * R : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ z - zmin), Nat.cast_mul, Nat.cast_ofNat]
          exact hDiff
        exact_mod_cast hCast
      have hDiv : (z - zmin).toNat ≤ k :=
        (Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr ha)).mpr (by rw [mul_comm]; exact hNatMul)
      refine Finset.mem_Icc.mpr ⟨hGe, ?_⟩
      have hCastDiv : z - zmin ≤ (k : ℤ) := by
        have := Int.ofNat_le.mpr hDiv
        rwa [Int.toNat_of_nonneg (by omega : 0 ≤ z - zmin)] at this
      omega
    calc F.card
        ≤ (Finset.Icc zmin (zmin + (k : ℤ))).card := Finset.card_le_card hSub
      _ = k + 1 := by
          rw [Int.card_Icc]
          have hE : zmin + (k : ℤ) + 1 - zmin = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hE]; exact Int.toNat_natCast (k + 1)

/-- Any normalized linear strip of half-width `W` in `[0, n)²` has cardinality `≤ (2 * W + 1) * n`! -/
lemma linearStrip_card_le {n : ℕ} {α β : ℤ} (hNe : α ≠ 0 ∨ β ≠ 0) (T : ℤ) (W : ℕ) :
    (linearStrip n α β T W).card ≤ (2 * W + 1) * n := by
  set M : ℕ := max α.natAbs β.natAbs
  have hMPos : 0 < M := by
    rcases hNe with h | h
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_right _ _)
  rcases le_total β.natAbs α.natAbs with hba | hab
  · have hM : M = α.natAbs := max_eq_left hba
    have hαNe : α ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hM; omega
    have hFib : (linearStrip n α β T W).card =
        ∑ y : Fin n, ((Finset.univ : Finset (Fin n)).filter fun x =>
          |α * (x.1 : ℤ) + β * (y.1 : ℤ) - T| ≤ (M : ℤ) * (W : ℤ)).card := by
      unfold linearStrip
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp only [M, Nat.cast_max]
    rw [hFib]
    calc ∑ y : Fin n, _
        ≤ ∑ _y : Fin n, (2 * W + 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          let S := (Finset.univ : Finset (Fin n)).image (fun x : Fin n => (x.1 : ℤ))
          have hInj : ((Finset.univ : Finset (Fin n)).filter fun x =>
                |α * (x.1 : ℤ) + β * (y.1 : ℤ) - T| ≤ (M : ℤ) * (W : ℤ)).card ≤
              (S.filter fun z => |α * z - (T - β * (y.1 : ℤ))| ≤ ((M * W : ℕ) : ℤ)).card := by
            refine Finset.card_le_card_of_injOn (fun x : Fin n => (x.1 : ℤ)) ?_ ?_
            · intro x hx
              have hP := (Finset.mem_filter.mp hx).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
              have hEq : α * (x.1 : ℤ) - (T - β * (y.1 : ℤ)) = α * (x.1 : ℤ) + β * (y.1 : ℤ) - T := by ring
              rw [hEq]; push_cast; exact hP
            · intro x₁ _ x₂ _ hEq; exact Fin.ext (Int.ofNat.inj hEq)
          have hBd := card_int_abs_mul_sub_le (c := T - β * (y.1 : ℤ)) hαNe (M * W) S
          have hDiv : (2 * (M * W)) / α.natAbs = 2 * W := by
            rw [← hM, show 2 * (M * W) = M * (2 * W) by ring, Nat.mul_div_cancel_left _ hMPos]
          exact le_trans hInj (by rw [← hDiv]; exact hBd)
      _ = (2 * W + 1) * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · have hM : M = β.natAbs := max_eq_right hab
    have hβNe : β ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hM; omega
    have hFib : (linearStrip n α β T W).card =
        ∑ x : Fin n, ((Finset.univ : Finset (Fin n)).filter fun y =>
          |α * (x.1 : ℤ) + β * (y.1 : ℤ) - T| ≤ (M : ℤ) * (W : ℤ)).card := by
      unfold linearStrip
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp only [M, Nat.cast_max]
    rw [hFib]
    calc ∑ x : Fin n, _
        ≤ ∑ _x : Fin n, (2 * W + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          let S := (Finset.univ : Finset (Fin n)).image (fun y : Fin n => (y.1 : ℤ))
          have hInj : ((Finset.univ : Finset (Fin n)).filter fun y =>
                |α * (x.1 : ℤ) + β * (y.1 : ℤ) - T| ≤ (M : ℤ) * (W : ℤ)).card ≤
              (S.filter fun z => |β * z - (T - α * (x.1 : ℤ))| ≤ ((M * W : ℕ) : ℤ)).card := by
            refine Finset.card_le_card_of_injOn (fun y : Fin n => (y.1 : ℤ)) ?_ ?_
            · intro y hy
              have hP := (Finset.mem_filter.mp hy).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
              have hEq : β * (y.1 : ℤ) - (T - α * (x.1 : ℤ)) = α * (x.1 : ℤ) + β * (y.1 : ℤ) - T := by ring
              rw [hEq]; push_cast; exact hP
            · intro y₁ _ y₂ _ hEq; exact Fin.ext (Int.ofNat.inj hEq)
          have hBd := card_int_abs_mul_sub_le (c := T - α * (x.1 : ℤ)) hβNe (M * W) S
          have hDiv : (2 * (M * W)) / β.natAbs = 2 * W := by
            rw [← hM, show 2 * (M * W) = M * (2 * W) by ring, Nat.mul_div_cancel_left _ hMPos]
          exact le_trans hInj (by rw [← hDiv]; exact hBd)
      _ = (2 * W + 1) * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Number of integer vectors `d ∈ ℤ × ℤ` with `rInfVec d = q` (`q ≥ 1`) is `≤ 8 * q`. -/
lemma card_vecs_rInfVec_eq_le {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
      rInfVec d = q).card ≤ 8 * q := by
  let S := Finset.Icc (-(q : ℤ)) (q : ℤ)
  let s1 := S.image fun y => ((q : ℤ), y)
  let s2 := S.image fun y => (-(q : ℤ), y)
  let s3 := (Finset.Ioo (-(q : ℤ)) (q : ℤ)).image fun x => (x, (q : ℤ))
  let s4 := (Finset.Ioo (-(q : ℤ)) (q : ℤ)).image fun x => (x, -(q : ℤ))
  have hSub : ((S ×ˢ S).filter fun d => rInfVec d = q) ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hProd, hR⟩
    rcases Finset.mem_product.mp hProd with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    unfold rInfVec at hR
    by_cases h1 : d.1 = (q : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨d.2, hy, Prod.ext h1.symm rfl⟩)))
    · by_cases h2 : d.1 = -(q : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨d.2, hy, Prod.ext h2.symm rfl⟩)))
      · have hxLt : d.1.natAbs < q := by omega
        have hyEq : d.2.natAbs = q := by omega
        have hxIoo : d.1 ∈ Finset.Ioo (-(q : ℤ)) (q : ℤ) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        by_cases h3 : d.2 = (q : ℤ)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨d.1, hxIoo, Prod.ext rfl h3.symm⟩))
        · have h4 : d.2 = -(q : ℤ) := by omega
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.1, hxIoo, Prod.ext rfl h4.symm⟩)
  have hCardS : S.card = 2 * q + 1 := by dsimp only [S]; rw [Int.card_Icc]; omega
  have hCardIoo : (Finset.Ioo (-(q : ℤ)) (q : ℤ)).card = 2 * q - 1 := by rw [Int.card_Ioo]; omega
  have h1 : s1.card ≤ 2 * q + 1 := le_trans Finset.card_image_le (by omega)
  have h2 : s2.card ≤ 2 * q + 1 := le_trans Finset.card_image_le (by omega)
  have h3 : s3.card ≤ 2 * q - 1 := le_trans Finset.card_image_le (by omega)
  have h4 : s4.card ≤ 2 * q - 1 := le_trans Finset.card_image_le (by omega)
  have hu3 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
  have hu2 := Finset.card_union_le (s1 ∪ s2) s3
  have hu1 := Finset.card_union_le s1 s2
  have hle := Finset.card_le_card hSub
  change ((S ×ˢ S).filter fun d => rInfVec d = q).card ≤ 8 * q
  omega

/-- Number of vectors `d` with `rInfVec d = q` (`q ≥ 1`) that are `τ`-near-parallel to `(α, β) ≠ (0, 0)`
    (`|α d₁ + β d₂| ≤ τ * max(|α|, |β|) * q`, `0 < τ ≤ 1/2`) is `≤ 12 * τ * q + 4`! -/
lemma card_near_parallel_dirs_le {α β : ℤ} (hNe : α ≠ 0 ∨ β ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    {τ : ℝ} (hτPos : 0 < τ) (hτHalf : τ ≤ 1 / 2) :
    let M : ℕ := max α.natAbs β.natAbs
    (((Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
      rInfVec d = q ∧ |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤
      12 * τ * (q : ℝ) + 4 := by
  intro M
  have hMPos : 0 < M := by
    rcases hNe with h | h
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_right _ _)
  have hMPosR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMPos
  have hqPosR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S := Finset.Icc (-(q : ℤ)) (q : ℤ)
  let R : ℕ := Nat.floor (τ * (M : ℝ) * (q : ℝ))
  have hRLe : (R : ℝ) ≤ τ * (M : ℝ) * (q : ℝ) := Nat.floor_le (by positivity)
  have hAbsR : ∀ z : ℤ, |(z : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ) → |z| ≤ (R : ℤ) := fun z hz => by
    have hNat : (z.natAbs : ℝ) ≤ τ * (M : ℝ) * (q : ℝ) := by
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hz
    have hLe : z.natAbs ≤ R := Nat.le_floor hNat
    rw [Int.abs_eq_natAbs]; exact_mod_cast hLe
  -- Helper: bound each of the 4 sides for an arbitrary permutation of `(α, β)` with `|c₂| = M`:
  have hSideBound : ∀ (a b : ℤ) (s : ℤ), max a.natAbs b.natAbs = M → b.natAbs = M → |s| = (q : ℤ) →
      ((S.filter fun z => |((a * s + b * z : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤
        2 * τ * (q : ℝ) + 1 := by
    intro a b s _ hbM _
    have hbNe : b ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hbM; omega
    have hSub : (S.filter fun z => |((a * s + b * z : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)) ⊆
        (S.filter fun z => |b * z - (-(a * s))| ≤ (R : ℤ)) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hLe⟩
      refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
      have hEq : b * z - (-(a * s)) = a * s + b * z := by ring
      rw [hEq]; exact hAbsR _ hLe
    have hCard : (S.filter fun z => |((a * s + b * z : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card ≤
        (2 * R) / M + 1 := by
      have h1 := le_trans (Finset.card_le_card hSub) (card_int_abs_mul_sub_le hbNe R S)
      rwa [hbM] at h1
    have hCast : ((S.filter fun z => |((a * s + b * z : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤
        ((2 * R) / M : ℕ) + (1 : ℝ) := by exact_mod_cast hCard
    have hDiv : (((2 * R) / M : ℕ) : ℝ) ≤ (2 * (R : ℝ)) / (M : ℝ) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := M); push_cast at this; exact this
    have hMul : (2 * (R : ℝ)) / (M : ℝ) ≤ 2 * τ * (q : ℝ) := by
      rw [div_le_iff₀ hMPosR]; linarith
    linarith
  have hOtherSide : ∀ (a b : ℤ) (s : ℤ), max a.natAbs b.natAbs = M → b.natAbs = M → |s| = (q : ℤ) →
      ((S.filter fun z => |((a * z + b * s : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤
        4 * τ * (q : ℝ) + 1 := by
    intro a b s _ hbM hs
    by_cases haSmall : (a.natAbs : ℝ) < (1 - τ) * (M : ℝ)
    · have hEmp : (S.filter fun z => |((a * z + b * s : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz
        push Not
        have hzLe : (z.natAbs : ℝ) ≤ (q : ℝ) := by
          have := Finset.mem_Icc.mp hz; exact_mod_cast (by omega : z.natAbs ≤ q)
        have hbs : |((b * s : ℤ) : ℝ)| = (M : ℝ) * (q : ℝ) := by
          rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs b, hbM, hs,
              Int.cast_natCast, Int.cast_natCast]
        have haz : |((a * z : ℤ) : ℝ)| ≤ (a.natAbs : ℝ) * (q : ℝ) := by
          rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs a, Int.abs_eq_natAbs z,
              Int.cast_natCast, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_left hzLe (Nat.cast_nonneg _)
        have hTri : |((b * s : ℤ) : ℝ)| - |((a * z : ℤ) : ℝ)| ≤ |((a * z + b * s : ℤ) : ℝ)| := by
          have hEq : ((b * s : ℤ) : ℝ) = ((a * z + b * s : ℤ) : ℝ) - ((a * z : ℤ) : ℝ) := by
            rw [Int.cast_add]; ring
          have hSub := abs_sub ((a * z + b * s : ℤ) : ℝ) ((a * z : ℤ) : ℝ)
          rw [← hEq] at hSub; linarith
        have hStrict : (a.natAbs : ℝ) * (q : ℝ) < (1 - τ) * (M : ℝ) * (q : ℝ) :=
          mul_lt_mul_of_pos_right haSmall hqPosR
        linarith [show (M : ℝ) * (q : ℝ) - (1 - τ) * (M : ℝ) * (q : ℝ) = τ * (M : ℝ) * (q : ℝ) by ring]
      rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    · push Not at haSmall
      have haGeHalf : (1 / 2 : ℝ) * (M : ℝ) ≤ (a.natAbs : ℝ) := by nlinarith
      have haPos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith
      have haNe : a ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero, Nat.cast_zero] at haPos; exact lt_irrefl 0 haPos
      have hSub : (S.filter fun z => |((a * z + b * s : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)) ⊆
          (S.filter fun z => |a * z - (-(b * s))| ≤ (R : ℤ)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hLe⟩
        refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
        have hEq : a * z - (-(b * s)) = a * z + b * s := by ring
        rw [hEq]; exact hAbsR _ hLe
      have hCard : (S.filter fun z => |((a * z + b * s : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card ≤
          (2 * R) / a.natAbs + 1 :=
        le_trans (Finset.card_le_card hSub) (card_int_abs_mul_sub_le haNe R S)
      have hCast : ((S.filter fun z => |((a * z + b * s : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤
          (((2 * R) / a.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hCard
      have hDiv : (((2 * R) / a.natAbs : ℕ) : ℝ) ≤ (2 * (R : ℝ)) / (a.natAbs : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := a.natAbs); push_cast at this; exact this
      have hMul : (2 * (R : ℝ)) / (a.natAbs : ℝ) ≤ 4 * τ * (q : ℝ) := by
        rw [div_le_iff₀ haPos]; nlinarith
      linarith
  let F := (S ×ˢ S).filter fun d =>
    rInfVec d = q ∧ |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)
  let s1 := (S.filter fun y => |((α * (q : ℤ) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).image fun y => ((q : ℤ), y)
  let s2 := (S.filter fun y => |((α * (-(q : ℤ)) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).image fun y => (-(q : ℤ), y)
  let s3 := (S.filter fun x => |((α * x + β * (q : ℤ) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).image fun x => (x, (q : ℤ))
  let s4 := (S.filter fun x => |((α * x + β * (-(q : ℤ)) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).image fun x => (x, -(q : ℤ))
  have hSub4 : F ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hProd, hR, hPar⟩
    rcases Finset.mem_product.mp hProd with ⟨hx, hy⟩
    unfold rInfVec at hR
    have hOr : d.1 = (q : ℤ) ∨ d.1 = -(q : ℤ) ∨ d.2 = (q : ℤ) ∨ d.2 = -(q : ℤ) := by
      have hx' := Finset.mem_Icc.mp hx; have hy' := Finset.mem_Icc.mp hy; omega
    rcases hOr with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨d.2, Finset.mem_filter.mpr ⟨hy, by rwa [← h1]⟩, Prod.ext h1.symm rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d.2, Finset.mem_filter.mpr ⟨hy, by rwa [← h2]⟩, Prod.ext h2.symm rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d.1, Finset.mem_filter.mpr ⟨hx, by rwa [← h3]⟩, Prod.ext rfl h3.symm⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d.1, Finset.mem_filter.mpr ⟨hx, by rwa [← h4]⟩, Prod.ext rfl h4.symm⟩)
  have hCard4 : (F.card : ℝ) ≤ (s1.card : ℝ) + (s2.card : ℝ) + (s3.card : ℝ) + (s4.card : ℝ) := by
    have hNat : F.card ≤ s1.card + s2.card + s3.card + s4.card := by
      have hu3 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
      have hu2 := Finset.card_union_le (s1 ∪ s2) s3
      have hu1 := Finset.card_union_le s1 s2
      have hle := Finset.card_le_card hSub4
      omega
    exact_mod_cast hNat
  have hImg1 : (s1.card : ℝ) ≤ ((S.filter fun y => |((α * (q : ℤ) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  have hImg2 : (s2.card : ℝ) ≤ ((S.filter fun y => |((α * (-(q : ℤ)) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  have hImg3 : (s3.card : ℝ) ≤ ((S.filter fun x => |((α * x + β * (q : ℤ) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  have hImg4 : (s4.card : ℝ) ≤ ((S.filter fun x => |((α * x + β * (-(q : ℤ)) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  rcases le_total α.natAbs β.natAbs with hab | hba
  · have hbM : β.natAbs = M := (max_eq_right hab).symm
    have h1 := hSideBound α β (q : ℤ) rfl hbM (abs_of_nonneg (Int.natCast_nonneg q))
    have h2 := hSideBound α β (-(q : ℤ)) rfl hbM (by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg q))
    have h3 := hOtherSide α β (q : ℤ) rfl hbM (abs_of_nonneg (Int.natCast_nonneg q))
    have h4 := hOtherSide α β (-(q : ℤ)) rfl hbM (by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg q))
    linarith
  · have haM : α.natAbs = M := (max_eq_left hba).symm
    have hSwap : ∀ x y : ℤ, α * x + β * y = β * y + α * x := fun x y => add_comm _ _
    have h1 : ((S.filter fun y => |((α * (q : ℤ) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤ 4 * τ * (q : ℝ) + 1 := by
      simpa only [add_comm] using hOtherSide β α (q : ℤ) (max_comm _ _) haM (abs_of_nonneg (Int.natCast_nonneg q))
    have h2 : ((S.filter fun y => |((α * (-(q : ℤ)) + β * y : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤ 4 * τ * (q : ℝ) + 1 := by
      simpa only [add_comm] using hOtherSide β α (-(q : ℤ)) (max_comm _ _) haM (by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg q))
    have h3 : ((S.filter fun x => |((α * x + β * (q : ℤ) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤ 2 * τ * (q : ℝ) + 1 := by
      simpa only [add_comm] using hSideBound β α (q : ℤ) (max_comm _ _) haM (abs_of_nonneg (Int.natCast_nonneg q))
    have h4 : ((S.filter fun x => |((α * x + β * (-(q : ℤ)) : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)).card : ℝ) ≤ 2 * τ * (q : ℝ) + 1 := by
      simpa only [add_comm] using hSideBound β α (-(q : ℤ)) (max_comm _ _) haM (by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg q))
    linarith

/-- Helper: number of lattice points `p ∈ Fin n × Fin n` on the line `v + ℤ · d` (`rInfVec d = q ≥ 1`)
    is `≤ 2 * (n / q) + 1 ≤ 3 * n / q`! -/
lemma card_line_pts_through_pt_dir_le {n q : ℕ} (hq : 1 ≤ q) (v : Fin n × Fin n)
    {d : ℤ × ℤ} (hPrim : IsPrimitiveVec d) (hd : rInfVec d = q) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      det2 d ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)) = 0).card ≤ 2 * (n / q) + 1 := by
  have hSub : (Finset.univ.filter fun p : Fin n × Fin n =>
        det2 d ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)) = 0).card ≤
      (Finset.Icc (-((n / q : ℕ) : ℤ)) ((n / q : ℕ) : ℤ)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin n × Fin n =>
        Int.gcdA d.1 d.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p.2.1 : ℤ) - (v.2.1 : ℤ)))
      ?_ ?_
    · intro p hp
      have hDet := (Finset.mem_filter.mp hp).2
      set t := Int.gcdA d.1 d.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p.2.1 : ℤ) - (v.2.1 : ℤ))
      have hb := Int.gcd_eq_gcd_ab d.1 d.2
      change (Int.gcd d.1 d.2) = 1 at hPrim
      rw [hPrim] at hb; norm_num at hb
      unfold det2 at hDet
      have hx : (p.1.1 : ℤ) - (v.1.1 : ℤ) = t * d.1 := by
        dsimp only [t]; linear_combination ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet
      have hy : (p.2.1 : ℤ) - (v.2.1 : ℤ) = t * d.2 := by
        dsimp only [t]; linear_combination ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet
      have hR : rInfVec ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ)) = t.natAbs * q := by
        rw [hx, hy, ← hd]; unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
      have hLt : t.natAbs * q ≤ n := by
        rw [← hR]; unfold rInfVec; have := p.1.2; have := p.2.2; have := v.1.2; have := v.2.2; omega
      have hLeDiv : t.natAbs ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr hLt
      change t ∈ Finset.Icc (-((n / q : ℕ) : ℤ)) ((n / q : ℕ) : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hDet1 := (Finset.mem_filter.mp hp₁).2
      have hDet2 := (Finset.mem_filter.mp hp₂).2
      have hb := Int.gcd_eq_gcd_ab d.1 d.2
      change (Int.gcd d.1 d.2) = 1 at hPrim
      rw [hPrim] at hb; norm_num at hb
      unfold det2 at hDet1 hDet2
      have hx1 : (p₁.1.1 : ℤ) - (v.1.1 : ℤ) =
          (Int.gcdA d.1 d.2 * ((p₁.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p₁.2.1 : ℤ) - (v.2.1 : ℤ))) * d.1 := by
        linear_combination ((p₁.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet1
      have hy1 : (p₁.2.1 : ℤ) - (v.2.1 : ℤ) =
          (Int.gcdA d.1 d.2 * ((p₁.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p₁.2.1 : ℤ) - (v.2.1 : ℤ))) * d.2 := by
        linear_combination ((p₁.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet1
      have hx2 : (p₂.1.1 : ℤ) - (v.1.1 : ℤ) =
          (Int.gcdA d.1 d.2 * ((p₂.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p₂.2.1 : ℤ) - (v.2.1 : ℤ))) * d.1 := by
        linear_combination ((p₂.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet2
      have hy2 : (p₂.2.1 : ℤ) - (v.2.1 : ℤ) =
          (Int.gcdA d.1 d.2 * ((p₂.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p₂.2.1 : ℤ) - (v.2.1 : ℤ))) * d.2 := by
        linear_combination ((p₂.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet2
      dsimp only at hEq
      rw [hEq] at hx1 hy1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc _ ≤ (Finset.Icc (-((n / q : ℕ) : ℤ)) ((n / q : ℕ) : ℤ)).card := hSub
    _ = 2 * (n / q) + 1 := by rw [Int.card_Icc]; omega

/-- Helper: symmetry `band3CollinearPairs RB2 v S₁ S₂ = band3CollinearPairs RB2 v S₂ S₁`. -/
lemma band3CollinearPairs_swap {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v S₁ S₂ = band3CollinearPairs RB2 v S₂ S₁ := by
  unfold band3CollinearPairs
  refine Finset.card_bij (fun wz _ => (wz.2, wz.1)) ?_ ?_ ?_
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩
  · intro a _ b _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    exact ⟨(wz.2, wz.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩, rfl⟩

/-- Helper: tail harmonic sum `∑_{q = A + 1}^{B} 1 / q² ≤ 1 / A` for `1 ≤ A`. -/
lemma sum_inv_sq_tail_le {A B : ℕ} (hA : 1 ≤ A) :
    (∑ q ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
  have hStep : ∀ q ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
    intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hq1Pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSubEq : 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) = 1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) := by
      have hC : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
      field_simp [hq1Pos.ne', hqPos.ne']; linarith
    rw [hSubEq]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hq1Pos hqPos) ?_
    have hLe : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    nlinarith
  refine le_trans (Finset.sum_le_sum hStep) ?_
  by_cases hAB : B < A + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hTele : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / ((A + k : ℕ) : ℝ) - 1 / ((A + k + 1 : ℕ) : ℝ))) =
        1 / (A : ℝ) - 1 / ((A + m : ℕ) : ℝ) := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hRe : (∑ q ∈ Finset.Icc (A + 1) B, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) =
        ∑ k ∈ Finset.range (B - A), (1 / ((A + k : ℕ) : ℝ) - 1 / ((A + k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun q _ => q - (A + 1)) ?_ ?_ ?_ ?_
      · intro q hq; have := Finset.mem_Icc.mp hq; exact Finset.mem_range.mpr (by omega)
      · intro q₁ hq₁ q₂ hq₂ hEq; have := Finset.mem_Icc.mp hq₁; have := Finset.mem_Icc.mp hq₂; omega
      · intro k hk; have := Finset.mem_range.mp hk
        exact ⟨A + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q hq; have := Finset.mem_Icc.mp hq
        congr 2 <;> congr 1 <;> omega
    rw [hRe, hTele]
    linarith [show (0 : ℝ) ≤ 1 / ((A + (B - A) : ℕ) : ℝ) by positivity]

set_option maxHeartbeats 800000 in
/-- **UNIVERSAL LINEAR-STRIP BAND-3 BOUND (`band3CollinearPairs_strip_univ_le`)**:
    For ANY `n ≥ 2`, `1 ≤ RB2`, `1 ≤ W`, `1 ≤ Q_cut ≤ n`, `0 < τ ≤ 1/2`, ANY nonzero normal
    `(α, β)`, ANY offset `T : ℤ`, and ANY center `v : Fin n × Fin n`:
    ```
      band3CollinearPairs RB2 v (linearStrip n α β T W) univ
        ≤ (2 W + 1) n (2 n / Q_cut + 1)
          + 108 τ n² (1 + ln n) + 36 n² / RB2
          + (48 W n / τ) (1 + ln n) + 24 n Q_cut!
    ```
    COMPLETELY INDEPENDENT OF `α, β, T, R0, M_dir`! -/
theorem band3CollinearPairs_strip_univ_le {n RB2 W Q_cut : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (hQPos : 1 ≤ Q_cut) (hQLe : Q_cut ≤ n) {τ : ℝ} (hτPos : 0 < τ) (hτHalf : τ ≤ 1 / 2)
    {α β : ℤ} (hNe : α ≠ 0 ∨ β ≠ 0) (T : ℤ) (v : Fin n × Fin n) :
    (band3CollinearPairs RB2 v (linearStrip n α β T W) Finset.univ : ℝ) ≤
      ((2 * W + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) / (Q_cut : ℝ) + 1) +
      108 * τ * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) +
      36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) +
      (48 * (W : ℝ) * (n : ℝ) / τ) * (1 + Real.log (n : ℝ)) +
      24 * (n : ℝ) * (Q_cut : ℝ) := by
  set M : ℕ := max α.natAbs β.natAbs
  have hMPos : 0 < M := by
    rcases hNe with h | h
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_right _ _)
  have hMPosR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMPos
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQPosR : (0 : ℝ) < (Q_cut : ℝ) := Nat.cast_pos.mpr hQPos
  have hRB2PosR : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let L := linearStrip n α β T W
  let All := (L ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))
  let S_hi := All.filter fun wz =>
    Q_cut < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))
  let S_par := All.filter fun wz =>
    let d := primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
    rInfVec d ≤ Q_cut ∧ |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (rInfVec d : ℝ)
  let S_tr := All.filter fun wz =>
    let d := primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
    rInfVec d ≤ Q_cut ∧ τ * (M : ℝ) * (rInfVec d : ℝ) < |((α * d.1 + β * d.2 : ℤ) : ℝ)|
  have hSubAll : All ⊆ S_hi ∪ S_par ∪ S_tr := by
    intro wz hwz
    by_cases h1 : Q_cut < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwz, h1⟩))
    · push Not at h1
      set d := primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
      by_cases h2 : |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (rInfVec d : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwz, h1, h2⟩))
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwz, h1, h2⟩)
  have hCardSplit : (band3CollinearPairs RB2 v L Finset.univ : ℝ) ≤
      (S_hi.card : ℝ) + (S_par.card : ℝ) + (S_tr.card : ℝ) := by
    have hNat : All.card ≤ S_hi.card + S_par.card + S_tr.card := by
      have u2 := Finset.card_union_le (S_hi ∪ S_par) S_tr
      have u1 := Finset.card_union_le S_hi S_par
      have hle := Finset.card_le_card hSubAll
      omega
    exact_mod_cast hNat
  -- Part 1: High `q > Q_cut`!
  have hHi : (S_hi.card : ℝ) ≤ ((2 * W + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) / (Q_cut : ℝ) + 1) := by
    have hFib : S_hi.card = ∑ p ∈ L, (S_hi.filter fun wz => wz.1 = p).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun wz hwz => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hwz).1).1).1)]
      refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
    have hPerP : ∀ p ∈ L, (S_hi.filter fun wz => wz.1 = p).card ≤ 2 * (n / Q_cut) + 1 := by
      intro p _
      by_cases hpv : v = p
      · have hEmp : S_hi.filter (fun wz => wz.1 = p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro wz hwz; intro hEq
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hwz).1).2.1 (hpv.trans hEq.symm)
        rw [hEmp, Finset.card_empty]; omega
      · let dp : ℤ × ℤ := ((p.1.1 : ℤ) - (v.1.1 : ℤ), (p.2.1 : ℤ) - (v.2.1 : ℤ))
        have hdpNe : dp ≠ (0, 0) := fun h0 => hpv (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dp] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dp] at this; omega)))
        set e := primVec dp
        set q := rInfVec e
        by_cases hqGt : Q_cut < q
        · have hPrimE : IsPrimitiveVec e := isPrimitiveVec_primVec hdpNe
          have hSubLine : (S_hi.filter fun wz => wz.1 = p).card ≤
              (Finset.univ.filter fun w : Fin n × Fin n =>
                det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0).card := by
            refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
            · intro wz hwz
              rcases Finset.mem_filter.mp hwz with ⟨hS, hEq⟩
              have hCol := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.2.2.2.1
              rw [hEq] at hCol
              have hDet := (collinear_iff_det2_eq_zero _ _ _).mp hCol
              change det2 dp ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 at hDet
              rw [← mul_primVec_eq dp, det2_smul_left] at hDet
              have hGPos : (gcdVec dp : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hdpNe).ne'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mul_eq_zero.mp hDet).resolve_left hGPos⟩
            · intro a ha b hb h2
              exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h2
          have hLineBd := card_line_pts_through_pt_dir_le (by omega : 1 ≤ q) v hPrimE rfl
          have hDivLe : n / q ≤ n / Q_cut := Nat.div_le_div_left hqGt.le hQPos
          omega
        · have hEmp : S_hi.filter (fun wz => wz.1 = p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro wz hwz hEq
            have hGt := (Finset.mem_filter.mp hwz).2
            rw [hEq] at hGt; exact hqGt hGt
          rw [hEmp, Finset.card_empty]; omega
    have hNat : S_hi.card ≤ L.card * (2 * (n / Q_cut) + 1) := by
      rw [hFib]
      calc ∑ p ∈ L, _ ≤ ∑ _p ∈ L, (2 * (n / Q_cut) + 1) := Finset.sum_le_sum hPerP
        _ = L.card * (2 * (n / Q_cut) + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hLCard : (L.card : ℝ) ≤ ((2 * W + 1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast linearStrip_card_le hNe T W
    have hDivR : (2 * ((n / Q_cut : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) / (Q_cut : ℝ) + 1 := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := n) (n := Q_cut)
      linarith [show 2 * ((n : ℝ) / (Q_cut : ℝ)) = 2 * (n : ℝ) / (Q_cut : ℝ) by ring]
    have hR : (S_hi.card : ℝ) ≤ (L.card : ℝ) * (2 * ((n / Q_cut : ℕ) : ℝ) + 1) := by exact_mod_cast hNat
    exact le_trans hR (mul_le_mul hLCard hDivR (by positivity) (by positivity))
  -- Common fiberwise decomposition over primitive directions `d` with `RB2 < rInfVec d ≤ Q_cut`!
  let dirsOf : ℕ → Finset (ℤ × ℤ) := fun q =>
    (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
      IsPrimitiveVec d ∧ rInfVec d = q
  have hDirMem : ∀ wz ∈ All, rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))) ≤ Q_cut →
      let d := primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
      rInfVec d ∈ Finset.Icc (RB2 + 1) Q_cut ∧ d ∈ dirsOf (rInfVec d) := by
    intro wz hwz hqLe d
    rcases Finset.mem_filter.mp hwz with ⟨_, hvp, _, _, _, hB3⟩
    have hdpNe : ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) ≠ (0, 0) := fun h0 =>
      hvp (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; omega)))
    have hPrim : IsPrimitiveVec d := isPrimitiveVec_primVec hdpNe
    have hIn : d ∈ Finset.Icc (-(rInfVec d : ℤ)) (rInfVec d : ℤ) ×ˢ Finset.Icc (-(rInfVec d : ℤ)) (rInfVec d : ℤ) := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
        (unfold rInfVec; omega)
    have hB3' : RB2 < rInfVec d := hB3
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hqLe⟩, Finset.mem_filter.mpr ⟨hIn, hPrim, rfl⟩⟩
  have hLine3 : ∀ q : ℕ, 1 ≤ q → q ≤ n → ((2 * (n / q) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := fun q hq1 hqn => by
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hqLeR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
    have hDiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
    have hOne : (1 : ℝ) ≤ (n : ℝ) / (q : ℝ) := (one_le_div hqPos).mpr hqLeR
    push_cast; linarith [show 2 * ((n : ℝ) / (q : ℝ)) + (n : ℝ) / (q : ℝ) = 3 * (n : ℝ) / (q : ℝ) by ring]
  have hHarmLe : ∀ B : ℕ, B ≤ n → (∑ q ∈ Finset.Icc (RB2 + 1) B, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    intro B hBn
    have hSub : Finset.Icc (RB2 + 1) B ⊆ Finset.Icc 1 n := fun q hq => by
      have := Finset.mem_Icc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
      (harmonic_sum_bounds (by omega : 1 ≤ n)).2
  -- Part 2: Near-parallel low `q` (`S_par`)!
  have hPar : (S_par.card : ℝ) ≤
      108 * τ * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) := by
    let parDirs : ℕ → Finset (ℤ × ℤ) := fun q =>
      (dirsOf q).filter fun d => |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ)
    let Upar := (Finset.Icc (RB2 + 1) Q_cut).biUnion parDirs
    have hMap : ∀ wz ∈ S_par, primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) ∈ Upar := by
      intro wz hwz
      rcases Finset.mem_filter.mp hwz with ⟨hAll, hqLe, hP⟩
      have hM := hDirMem wz hAll hqLe
      exact Finset.mem_biUnion.mpr ⟨_, hM.1, Finset.mem_filter.mpr ⟨hM.2, hP⟩⟩
    have hFib : S_par.card = ∑ d ∈ Upar, (S_par.filter fun wz =>
        primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMap]
      refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
    have hPerD : ∀ q ∈ Finset.Icc (RB2 + 1) Q_cut, ∀ d ∈ parDirs q,
        ((S_par.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card : ℝ) ≤
          9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by
      intro q hq d hd
      have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hqn : q ≤ n := le_trans (Finset.mem_Icc.mp hq).2 hQLe
      have hPrim : IsPrimitiveVec d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1
      have hRq : rInfVec d = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2
      let lineD := Finset.univ.filter fun u : Fin n × Fin n =>
        det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0
      have hSubProd : (S_par.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d) ⊆ lineD ×ˢ lineD := by
        intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hS, hEqD⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hS).1 with ⟨_, hvp, _, _, hCol, _⟩
        set dp : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
        have hdpNe : dp ≠ (0, 0) := fun h0 => hvp (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dp] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dp] at this; omega)))
        have hDet1 : det2 d dp = 0 := by
          rw [← mul_primVec_eq dp, hEqD, det2_smul_right, det2_self, mul_zero]
        have hDet2 : det2 d ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
          change det2 dp ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 at hC
          rw [← mul_primVec_eq dp, hEqD, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdpNe).ne')
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet2⟩⟩
      have hCardLe : (S_par.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card ≤
          lineD.card * lineD.card := by
        rw [← Finset.card_product]; exact Finset.card_le_card hSubProd
      have hL1 : (lineD.card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) :=
        le_trans (Nat.cast_le.mpr (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)) (hLine3 q hq1 hqn)
      calc _ ≤ (lineD.card : ℝ) * (lineD.card : ℝ) := by exact_mod_cast hCardLe
        _ ≤ (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) :=
            mul_le_mul hL1 hL1 (Nat.cast_nonneg _) (by positivity)
        _ = 9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by ring
    have hDisj : ((Finset.Icc (RB2 + 1) Q_cut : Finset ℕ) : Set ℕ).PairwiseDisjoint parDirs := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      have r1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have r2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      exact hne (r1.symm.trans r2)
    rw [hFib, Nat.cast_sum, Finset.sum_biUnion hDisj]
    calc ∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, ∑ d ∈ parDirs q, _
        ≤ ∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, (12 * τ * (q : ℝ) + 4) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
          have hParCard : ((parDirs q).card : ℝ) ≤ 12 * τ * (q : ℝ) + 4 := by
            have hSub : parDirs q ⊆ (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
                rInfVec d = q ∧ |((α * d.1 + β * d.2 : ℤ) : ℝ)| ≤ τ * (M : ℝ) * (q : ℝ) := by
              intro d hd; rcases Finset.mem_filter.mp hd with ⟨hD, hP⟩
              rcases Finset.mem_filter.mp hD with ⟨hBox, _, hR⟩
              exact Finset.mem_filter.mpr ⟨hBox, hR, hP⟩
            exact le_trans (by exact_mod_cast Finset.card_le_card hSub) (card_near_parallel_dirs_le hNe hq1 hτPos hτHalf)
          calc ∑ d ∈ parDirs q, _
              ≤ ∑ _d ∈ parDirs q, (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := Finset.sum_le_sum (hPerD q hq)
            _ = ((parDirs q).card : ℝ) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (12 * τ * (q : ℝ) + 4) * (9 * ((n : ℝ) ^ 2) / ((q : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hParCard (by positivity)
      _ = 108 * τ * ((n : ℝ) ^ 2) * (∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, (1 : ℝ) / (q : ℝ)) +
          36 * ((n : ℝ) ^ 2) * (∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, (1 : ℝ) / ((q : ℝ) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)
          field_simp [hqPos.ne']; ring
      _ ≤ 108 * τ * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) +
          36 * ((n : ℝ) ^ 2) * (1 / (RB2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hHarmLe Q_cut hQLe) (by positivity))
            (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hRB2) (by positivity))
      _ = 108 * τ * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) := by ring
  -- Part 3: Transverse low `q` (`S_tr`)!
  have hTr : (S_tr.card : ℝ) ≤
      (48 * (W : ℝ) * (n : ℝ) / τ) * (1 + Real.log (n : ℝ)) + 24 * (n : ℝ) * (Q_cut : ℝ) := by
    let trDirs : ℕ → Finset (ℤ × ℤ) := fun q =>
      (dirsOf q).filter fun d => τ * (M : ℝ) * (q : ℝ) < |((α * d.1 + β * d.2 : ℤ) : ℝ)|
    let Utr := (Finset.Icc (RB2 + 1) Q_cut).biUnion trDirs
    have hMap : ∀ wz ∈ S_tr, primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) ∈ Utr := by
      intro wz hwz
      rcases Finset.mem_filter.mp hwz with ⟨hAll, hqLe, hT⟩
      have hM := hDirMem wz hAll hqLe
      exact Finset.mem_biUnion.mpr ⟨_, hM.1, Finset.mem_filter.mpr ⟨hM.2, hT⟩⟩
    have hFib : S_tr.card = ∑ d ∈ Utr, (S_tr.filter fun wz =>
        primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMap]
      refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
    have hPerD : ∀ q ∈ Finset.Icc (RB2 + 1) Q_cut, ∀ d ∈ trDirs q,
        ((S_tr.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card : ℝ) ≤
          (2 * (W : ℝ) / (τ * (q : ℝ)) + 1) * (3 * (n : ℝ) / (q : ℝ)) := by
      intro q hq d hd
      have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hqn : q ≤ n := le_trans (Finset.mem_Icc.mp hq).2 hQLe
      have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hPrim : IsPrimitiveVec d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1
      have hRq : rInfVec d = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2
      have hStepGt : τ * (M : ℝ) * (q : ℝ) < |((α * d.1 + β * d.2 : ℤ) : ℝ)| := (Finset.mem_filter.mp hd).2
      set sDot : ℤ := α * d.1 + β * d.2
      have hsPos : (0 : ℝ) < (sDot.natAbs : ℝ) := by
        have hEq : (sDot.natAbs : ℝ) = |(sDot : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hEq]; linarith [show (0 : ℝ) < τ * (M : ℝ) * (q : ℝ) by positivity]
      have hsNe : sDot ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero, Nat.cast_zero] at hsPos; exact lt_irrefl 0 hsPos
      let lineD := Finset.univ.filter fun u : Fin n × Fin n =>
        det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0
      let lineL := lineD.filter fun p => p ∈ L
      have hSubProd : (S_tr.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d) ⊆ lineL ×ˢ lineD := by
        intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hS, hEqD⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hS).1 with ⟨hProd, hvp, _, _, hCol, _⟩
        set dp : ℤ × ℤ := ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ))
        have hdpNe : dp ≠ (0, 0) := fun h0 => hvp (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dp] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dp] at this; omega)))
        have hDet1 : det2 d dp = 0 := by rw [← mul_primVec_eq dp, hEqD, det2_smul_right, det2_self, mul_zero]
        have hDet2 : det2 d ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp hCol
          change det2 dp ((wz.2.1.1 : ℤ) - (v.1.1 : ℤ), (wz.2.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 at hC
          rw [← mul_primVec_eq dp, hEqD, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdpNe).ne')
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet1⟩,
          (Finset.mem_product.mp hProd).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet2⟩⟩
      -- Bound `lineL.card ≤ (2 * M * W) / |sDot| + 1 ≤ 2 W / (τ q) + 1`!
      have hLineL : (lineL.card : ℝ) ≤ 2 * (W : ℝ) / (τ * (q : ℝ)) + 1 := by
        let param : (Fin n × Fin n) → ℤ := fun p =>
          Int.gcdA d.1 d.2 * ((p.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((p.2.1 : ℤ) - (v.2.1 : ℤ))
        let Img := lineL.image param
        have hNat : lineL.card ≤ (2 * (M * W)) / sDot.natAbs + 1 := by
          have hSubImg : lineL.card ≤ (Img.filter fun t =>
              |sDot * t - (T - (α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ)))| ≤ ((M * W : ℕ) : ℤ)).card := by
            refine Finset.card_le_card_of_injOn param ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpD, hpL⟩
              have hDet := (Finset.mem_filter.mp hpD).2
              have hStrip := (Finset.mem_filter.mp hpL).2
              have hb := Int.gcd_eq_gcd_ab d.1 d.2
              change (Int.gcd d.1 d.2) = 1 at hPrim
              rw [hPrim] at hb; norm_num at hb; unfold det2 at hDet
              have hx : (p.1.1 : ℤ) - (v.1.1 : ℤ) = param p * d.1 := by
                dsimp only [param]; linear_combination ((p.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet
              have hy : (p.2.1 : ℤ) - (v.2.1 : ℤ) = param p * d.2 := by
                dsimp only [param]; linear_combination ((p.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, ?_⟩
              have hEq : sDot * param p - (T - (α * (v.1.1 : ℤ) + β * (v.2.1 : ℤ))) =
                  α * (p.1.1 : ℤ) + β * (p.2.1 : ℤ) - T := by
                dsimp only [sDot]; linear_combination -α * hx - β * hy
              rw [hEq]; simp only [M, Nat.cast_mul, Nat.cast_max]; exact hStrip
            · intro p₁ hp₁ p₂ hp₂ hEq
              have hDet1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              have hDet2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
              have hb := Int.gcd_eq_gcd_ab d.1 d.2
              change (Int.gcd d.1 d.2) = 1 at hPrim
              rw [hPrim] at hb; norm_num at hb; unfold det2 at hDet1 hDet2
              have hx1 : (p₁.1.1 : ℤ) - (v.1.1 : ℤ) = param p₁ * d.1 := by
                dsimp only [param]; linear_combination ((p₁.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet1
              have hy1 : (p₁.2.1 : ℤ) - (v.2.1 : ℤ) = param p₁ * d.2 := by
                dsimp only [param]; linear_combination ((p₁.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet1
              have hx2 : (p₂.1.1 : ℤ) - (v.1.1 : ℤ) = param p₂ * d.1 := by
                dsimp only [param]; linear_combination ((p₂.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet2
              have hy2 : (p₂.2.1 : ℤ) - (v.2.1 : ℤ) = param p₂ * d.2 := by
                dsimp only [param]; linear_combination ((p₂.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet2
              rw [hEq] at hx1 hy1
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact le_trans hSubImg (card_int_abs_mul_sub_le hsNe (M * W) Img)
        have hR : (lineL.card : ℝ) ≤ (((2 * (M * W)) / sDot.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
        have hDiv : (((2 * (M * W)) / sDot.natAbs : ℕ) : ℝ) ≤ (2 * (M : ℝ) * (W : ℝ)) / (sDot.natAbs : ℝ) := by
          have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * (M * W)) (n := sDot.natAbs)
          push_cast at h1
          linarith [show 2 * ((M : ℝ) * (W : ℝ)) / (sDot.natAbs : ℝ) = 2 * (M : ℝ) * (W : ℝ) / (sDot.natAbs : ℝ) by ring]
        have hsGe : τ * (M : ℝ) * (q : ℝ) ≤ (sDot.natAbs : ℝ) := by
          have hEq : (sDot.natAbs : ℝ) = |(sDot : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hEq]; exact hStepGt.le
        have hStep : (2 * (M : ℝ) * (W : ℝ)) / (sDot.natAbs : ℝ) ≤ 2 * (W : ℝ) / (τ * (q : ℝ)) := by
          rw [div_le_div_iff₀ hsPos (by positivity : (0 : ℝ) < τ * (q : ℝ))]
          have := mul_le_mul_of_nonneg_left hsGe (by positivity : (0 : ℝ) ≤ 2 * (W : ℝ))
          linarith
        linarith
      have hLineD : (lineD.card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) :=
        le_trans (Nat.cast_le.mpr (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)) (hLine3 q hq1 hqn)
      have hCardLe : (S_tr.filter fun wz =>
            primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card ≤
          lineL.card * lineD.card := by
        rw [← Finset.card_product]; exact Finset.card_le_card hSubProd
      exact le_trans (by exact_mod_cast hCardLe) (mul_le_mul hLineL hLineD (Nat.cast_nonneg _) (by positivity))
    have hDisj : ((Finset.Icc (RB2 + 1) Q_cut : Finset ℕ) : Set ℕ).PairwiseDisjoint trDirs := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      have r1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have r2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      exact hne (r1.symm.trans r2)
    rw [hFib, Nat.cast_sum, Finset.sum_biUnion hDisj]
    calc ∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, ∑ d ∈ trDirs q, _
        ≤ ∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, (8 * (q : ℝ)) * ((2 * (W : ℝ) / (τ * (q : ℝ)) + 1) * (3 * (n : ℝ) / (q : ℝ))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
          have hTrCard : ((trDirs q).card : ℝ) ≤ 8 * (q : ℝ) := by
            have hSub : trDirs q ⊆ (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
                rInfVec d = q := fun d hd => by
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp hd).1 with ⟨hBox, _, hR⟩
              exact Finset.mem_filter.mpr ⟨hBox, hR⟩
            exact_mod_cast le_trans (Finset.card_le_card hSub) (card_vecs_rInfVec_eq_le hq1)
          calc ∑ d ∈ trDirs q, _
              ≤ ∑ _d ∈ trDirs q, ((2 * (W : ℝ) / (τ * (q : ℝ)) + 1) * (3 * (n : ℝ) / (q : ℝ))) := Finset.sum_le_sum (hPerD q hq)
            _ = ((trDirs q).card : ℝ) * ((2 * (W : ℝ) / (τ * (q : ℝ)) + 1) * (3 * (n : ℝ) / (q : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * (q : ℝ)) * ((2 * (W : ℝ) / (τ * (q : ℝ)) + 1) * (3 * (n : ℝ) / (q : ℝ))) :=
                mul_le_mul_of_nonneg_right hTrCard (by positivity)
      _ = (48 * (W : ℝ) * (n : ℝ) / τ) * (∑ q ∈ Finset.Icc (RB2 + 1) Q_cut, (1 : ℝ) / (q : ℝ)) +
          24 * (n : ℝ) * (((Finset.Icc (RB2 + 1) Q_cut).card : ℕ) : ℝ) := by
          rw [Finset.mul_sum, show (24 : ℝ) * (n : ℝ) * (((Finset.Icc (RB2 + 1) Q_cut).card : ℕ) : ℝ) =
              ∑ _q ∈ Finset.Icc (RB2 + 1) Q_cut, (24 * (n : ℝ)) by rw [Finset.sum_const, nsmul_eq_mul]; ring,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)
          field_simp [hqPos.ne', hτPos.ne']; ring
      _ ≤ (48 * (W : ℝ) * (n : ℝ) / τ) * (1 + Real.log (n : ℝ)) + 24 * (n : ℝ) * (Q_cut : ℝ) := by
          have hCardLe : (((Finset.Icc (RB2 + 1) Q_cut).card : ℕ) : ℝ) ≤ (Q_cut : ℝ) := by
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (RB2 + 1) Q_cut).card ≤ Q_cut)
          exact add_le_add (mul_le_mul_of_nonneg_left (hHarmLe Q_cut hQLe) (by positivity))
            (mul_le_mul_of_nonneg_left hCardLe (by positivity))
  linarith only [hCardSplit, hHi, hPar, hTr]

/-- Clean `m`-parameterized strip bound: for `n ≥ 2`, `1 ≤ RB2`, `1 ≤ m ≤ n`, `W ≤ C_W * (n / m + 1)`,
    `band3CollinearPairs RB2 v (linearStrip n α β T W) univ ≤ O(C_W * n² (1 + ln n) / √m + n² / RB2)`! -/
theorem band3CollinearPairs_strip_univ_sqrt_le {n RB2 m W : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {α β : ℤ} (hNe : α ≠ 0 ∨ β ≠ 0) (T : ℤ) (v : Fin n × Fin n) :
    let s : ℝ := Real.sqrt (m : ℝ)
    (band3CollinearPairs RB2 v (linearStrip n α β T W) Finset.univ : ℝ) ≤
      (20 * (W : ℝ) * (n : ℝ) * s + 100 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
       300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) := by
  intro s
  have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsPos : 0 < s := Real.sqrt_pos.mpr hmPosR
  have hsGe1 : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set sqM : ℕ := max 1 (Nat.sqrt m)
  have hSqLe : (sqM : ℝ) ≤ s := by
    have h1 : (Nat.sqrt m : ℝ) ≤ s := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hmPosR.le, sq]; exact_mod_cast Nat.sqrt_le m
    dsimp only [sqM]; rw [Nat.cast_max, Nat.cast_one]; exact max_le hsGe1 h1
  have hSqGe : s / 2 ≤ (sqM : ℝ) := by
    have hLt : s < (Nat.sqrt m : ℝ) + 1 := by
      have hNat : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      have hR : (m : ℝ) < ((Nat.sqrt m : ℝ) + 1) ^ 2 := by exact_mod_cast hNat
      rw [Real.sqrt_lt' (by positivity)]; exact hR
    have h1 : (1 : ℝ) ≤ (sqM : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.sqrt m))
    have h2 : (Nat.sqrt m : ℝ) ≤ (sqM : ℝ) := by exact_mod_cast (le_max_right 1 (Nat.sqrt m))
    linarith
  have hSqPos : 0 < sqM := by dsimp only [sqM]; omega
  set Q_cut : ℕ := max 1 (n / sqM)
  have hQ1 : 1 ≤ Q_cut := le_max_left _ _
  have hQn : Q_cut ≤ n := max_le (by omega) (Nat.div_le_self n sqM)
  have hQLeR : (Q_cut : ℝ) ≤ 2 * (n : ℝ) / s := by
    have hDiv : ((n / sqM : ℕ) : ℝ) ≤ (n : ℝ) / (sqM : ℝ) := Nat.cast_div_le
    have h2 : (n : ℝ) / (sqM : ℝ) ≤ 2 * (n : ℝ) / s := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hSqPos) hsPos]; nlinarith
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) / s := by
      rw [le_div_iff₀ hsPos]
      have hsLeM : s ≤ (m : ℝ) := by nlinarith [Real.sq_sqrt hmPosR.le]
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    dsimp only [Q_cut]; push_cast; exact max_le h1 (le_trans hDiv h2)
  have hQGeR : (n : ℝ) / (2 * s) ≤ (Q_cut : ℝ) := by
    have hsqLeN : sqM ≤ n := le_trans (max_le (by omega) (le_trans (Nat.sqrt_le_self m) hmn)) le_rfl
    have hDivGe : (n : ℝ) / (2 * (sqM : ℝ)) ≤ ((n / sqM : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod n sqM
      have hrm := Nat.mod_lt n hSqPos
      have hGe1 : 1 ≤ n / sqM := (Nat.le_div_iff_mul_le hSqPos).mpr (by omega)
      have hNatLe : n ≤ (n / sqM) * sqM + sqM := by nlinarith
      have hR : (n : ℝ) ≤ ((n / sqM : ℕ) : ℝ) * (sqM : ℝ) + (sqM : ℝ) := by exact_mod_cast hNatLe
      have h1 : (1 : ℝ) ≤ ((n / sqM : ℕ) : ℝ) := by exact_mod_cast hGe1
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hDivS : (n : ℝ) / (2 * s) ≤ (n : ℝ) / (2 * (sqM : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    have hLeQ : ((n / sqM : ℕ) : ℝ) ≤ (Q_cut : ℝ) := by exact_mod_cast (le_max_right 1 (n / sqM))
    linarith
  set τ : ℝ := 1 / (2 * s)
  have hτPos : 0 < τ := by positivity
  have hτHalf : τ ≤ 1 / 2 := by
    dsimp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hMain := band3CollinearPairs_strip_univ_le (W := W) hn2 hRB2 hQ1 hQn hτPos hτHalf hNe T v
  have hQPosR : (0 : ℝ) < (Q_cut : ℝ) := Nat.cast_pos.mpr hQ1
  have hT1 : ((2 * W + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) / (Q_cut : ℝ) + 1) ≤
      20 * (W : ℝ) * (n : ℝ) * s + 10 * ((n : ℝ) ^ 2) / s + 10 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
    have hInvQ : 2 * (n : ℝ) / (Q_cut : ℝ) ≤ 4 * s := by
      rw [div_le_iff₀ hQPosR]
      have := mul_le_mul_of_nonneg_left hQGeR (by positivity : (0 : ℝ) ≤ 4 * s)
      have hEq : 4 * s * ((n : ℝ) / (2 * s)) = 2 * (n : ℝ) := by field_simp [hsPos.ne']; ring
      linarith
    have hF1 : 2 * (n : ℝ) / (Q_cut : ℝ) + 1 ≤ 5 * s := by linarith
    have hCastW : ((2 * W + 1 : ℕ) : ℝ) = 2 * (W : ℝ) + 1 := by push_cast; ring
    rw [hCastW]
    have hProd : (2 * (W : ℝ) + 1) * (n : ℝ) * (2 * (n : ℝ) / (Q_cut : ℝ) + 1) ≤
        (2 * (W : ℝ) + 1) * (n : ℝ) * (5 * s) :=
      mul_le_mul_of_nonneg_left hF1 (by positivity)
    have hsSq : s ≤ (n : ℝ) / s := by
      rw [le_div_iff₀ hsPos, Real.mul_self_sqrt hmPosR.le]; exact_mod_cast hmn
    have hS : 5 * (n : ℝ) * s ≤ 5 * ((n : ℝ) ^ 2) / s := by
      have := mul_le_mul_of_nonneg_left hsSq (by positivity : (0 : ℝ) ≤ 5 * (n : ℝ))
      linarith [show 5 * (n : ℝ) * ((n : ℝ) / s) = 5 * ((n : ℝ) ^ 2) / s by ring]
    have hNN : 0 ≤ 10 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by positivity
    have hWNS : 0 ≤ (W : ℝ) * (n : ℝ) * s := by positivity
    have hN2S : 0 ≤ ((n : ℝ) ^ 2) / s := by positivity
    have h5Eq : 5 * ((n : ℝ) ^ 2) / s = 5 * (((n : ℝ) ^ 2) / s) := by ring
    have h10Eq : 10 * ((n : ℝ) ^ 2) / s = 10 * (((n : ℝ) ^ 2) / s) := by ring
    linarith [hProd, hS, hNN, hWNS, hN2S, h5Eq, h10Eq,
      show (2 * (W : ℝ) + 1) * (n : ℝ) * (5 * s) = 10 * ((W : ℝ) * (n : ℝ) * s) + 5 * (n : ℝ) * s by ring,
      show 20 * (W : ℝ) * (n : ℝ) * s = 20 * ((W : ℝ) * (n : ℝ) * s) by ring]
  have hT2 : 108 * τ * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) =
      54 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by dsimp only [τ]; field_simp [hsPos.ne']; ring
  have hT3 : (48 * (W : ℝ) * (n : ℝ) / τ) * (1 + Real.log (n : ℝ)) =
      96 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) := by dsimp only [τ]; field_simp [hsPos.ne']; ring
  have hT4 : 24 * (n : ℝ) * (Q_cut : ℝ) ≤ 48 * ((n : ℝ) ^ 2) / s := by
    have := mul_le_mul_of_nonneg_left hQLeR (by positivity : (0 : ℝ) ≤ 24 * (n : ℝ))
    linarith [show 24 * (n : ℝ) * (2 * (n : ℝ) / s) = 48 * ((n : ℝ) ^ 2) / s by ring]
  have hBaseLe : ((n : ℝ) ^ 2) / s ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
    refine div_le_div_of_nonneg_right ?_ hsPos.le
    nlinarith [sq_nonneg (n : ℝ)]
  have hComb : 10 * ((n : ℝ) ^ 2) / s + 48 * ((n : ℝ) ^ 2) / s ≤
      58 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
    have := mul_le_mul_of_nonneg_left hBaseLe (by norm_num : (0 : ℝ) ≤ 58)
    linarith [show 58 * (((n : ℝ) ^ 2) / s) = 10 * ((n : ℝ) ^ 2) / s + 48 * ((n : ℝ) ^ 2) / s by ring,
              show 58 * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s) = 58 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring]
  have hN2Log : 0 ≤ ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by positivity
  have hSumLog : 10 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
      54 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
      58 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s ≤
      300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
    have hD : 300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s -
        (10 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
         54 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
         58 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s) =
        178 * (((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s) := by ring
    linarith
  have hWN : 0 ≤ (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) := by positivity
  have hWN96 : 96 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) ≤
      100 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) := by
    have hD : 100 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) -
        96 * (W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) =
        4 * ((W : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ))) := by ring
    linarith
  linarith only [hMain, hT1, hT2, hT3, hT4, hComb, hSumLog, hWN96]

/-- Helper: boundary collar of a `paperRefinedCellPts` under shift by `≤ L`:
    any `p ∈ paperRefinedCellPts c` such that `p + Δ ∉ paperRefinedCellPts c` (with `|Δ₁|, |Δ₂| ≤ L`)
    belongs to one of `4 + 2 * D` normalized linear strips of half-width `2 * L`! -/
lemma mem_collar_of_cell_shift {n R0 M_dir L : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) {p : Fin n × Fin n} (hp : p ∈ paperRefinedCellPts hn R0 M_dir c)
    (dx dy : ℤ) (hdx : |dx| ≤ (L : ℤ)) (hdy : |dy| ≤ (L : ℤ))
    (hOut : ¬ (∃ q : Fin n × Fin n, (q.1.1 : ℤ) = (p.1.1 : ℤ) + dx ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) + dy ∧
      q ∈ paperRefinedCellPts hn R0 M_dir c)) :
    let hB := paperRefinedCellPts_eq_linearBands hn hM c
    let a := hB.choose
    let b := hB.choose_spec.choose
    let c0 := hB.choose_spec.choose_spec.choose
    let d0 := hB.choose_spec.choose_spec.choose_spec.choose
    let bands := hB.choose_spec.choose_spec.choose_spec.choose_spec.choose
    p ∈ linearStrip n 1 0 (a : ℤ) (2 * L) ∪ linearStrip n 1 0 (b : ℤ) (2 * L) ∪
        linearStrip n 0 1 (c0 : ℤ) (2 * L) ∪ linearStrip n 0 1 (d0 : ℤ) (2 * L) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
          linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) := by
  intro hB a b c0 d0 bands
  have hSpec := hB.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hbn : b ≤ n := hSpec.1
  have hdn : d0 ≤ n := hSpec.2.1
  have hIff := hSpec.2.2
  have hpMem := (hIff p).mp hp
  rcases hpMem with ⟨hpa, hpb, hpc0, hpd0, hpBands⟩
  have hdx1 := (abs_le.mp hdx).1; have hdx2 := (abs_le.mp hdx).2
  have hdy1 := (abs_le.mp hdy).1; have hdy2 := (abs_le.mp hdy).2
  by_cases hx1 : (a : ℤ) ≤ (p.1.1 : ℤ) + dx
  · by_cases hx2 : (p.1.1 : ℤ) + dx < (b : ℤ)
    · by_cases hy1 : (c0 : ℤ) ≤ (p.2.1 : ℤ) + dy
      · by_cases hy2 : (p.2.1 : ℤ) + dy < (d0 : ℤ)
        · let q : Fin n × Fin n :=
            (⟨((p.1.1 : ℤ) + dx).toNat, by omega⟩, ⟨((p.2.1 : ℤ) + dy).toNat, by omega⟩)
          have hq1 : (q.1.1 : ℤ) = (p.1.1 : ℤ) + dx := Int.toNat_of_nonneg (by omega)
          have hq2 : (q.2.1 : ℤ) = (p.2.1 : ℤ) + dy := Int.toNat_of_nonneg (by omega)
          have hNotMem : q ∉ paperRefinedCellPts hn R0 M_dir c := fun hq => hOut ⟨q, hq1, hq2, hq⟩
          rw [hIff q] at hNotMem
          have hBandFail : ∃ i, ¬ (bands i).memZ ((q.1.1 : ℤ), (q.2.1 : ℤ)) := by
            by_contra hAll; push Not at hAll
            exact hNotMem ⟨by omega, by omega, by omega, by omega, hAll⟩
          rcases hBandFail with ⟨i, hiFail⟩
          have hiP : (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)) := hpBands i
          unfold LinearBand.memZ at hiP hiFail
          dsimp only at hiP hiFail
          rw [hq1, hq2] at hiFail
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
          set M := max (bands i).α.natAbs (bands i).β.natAbs
          have hDelta : |(bands i).α * dx + (bands i).β * dy| ≤ (M : ℤ) * ((2 * L : ℕ) : ℤ) := by
            have h1 : |(bands i).α * dx| ≤ (M : ℤ) * (L : ℤ) := by
              rw [abs_mul, Int.abs_eq_natAbs]
              exact mul_le_mul (by exact_mod_cast le_max_left _ _) hdx (abs_nonneg _) (Int.natCast_nonneg _)
            have h2 : |(bands i).β * dy| ≤ (M : ℤ) * (L : ℤ) := by
              rw [abs_mul, Int.abs_eq_natAbs]
              exact mul_le_mul (by exact_mod_cast le_max_right _ _) hdy (abs_nonneg _) (Int.natCast_nonneg _)
            have hTri := abs_add_le ((bands i).α * dx) ((bands i).β * dy)
            push_cast; linarith
          have hShift : (bands i).α * ((p.1.1 : ℤ) + dx) + (bands i).β * ((p.2.1 : ℤ) + dy) =
              ((bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ)) + ((bands i).α * dx + (bands i).β * dy) := by ring
          rw [hShift] at hiFail
          have hD1 := (abs_le.mp hDelta).1; have hD2 := (abs_le.mp hDelta).2
          have hMNN : (0 : ℤ) ≤ (M : ℤ) * ((2 * L : ℕ) : ℤ) := by positivity
          have hMCast : (max ((bands i).α.natAbs : ℤ) ((bands i).β.natAbs : ℤ)) = (M : ℤ) := by
            dsimp only [M]; rw [Nat.cast_max]
          by_cases hLo : (bands i).lo ≤ (bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) + ((bands i).α * dx + (bands i).β * dy)
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
            rw [hMCast]
            refine abs_le.mpr ⟨?_, ?_⟩
            · have hHiFail : (bands i).hi ≤ (bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) + ((bands i).α * dx + (bands i).β * dy) := by omega
              linarith
            · linarith [hiP.2, hMNN]
          · apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
            rw [hMCast]
            refine abs_le.mpr ⟨?_, ?_⟩
            · linarith [hiP.1, hMNN]
            · omega
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          simp only [zero_mul, zero_add, one_mul, Int.natAbs_zero, Int.natAbs_one,
            Nat.cast_zero, Nat.cast_one, max_eq_right zero_le_one, Nat.cast_mul, Nat.cast_ofNat]
          exact abs_le.mpr ⟨by omega, by omega⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        simp only [zero_mul, zero_add, one_mul, Int.natAbs_zero, Int.natAbs_one,
          Nat.cast_zero, Nat.cast_one, max_eq_right zero_le_one, Nat.cast_mul, Nat.cast_ofNat]
        exact abs_le.mpr ⟨by omega, by omega⟩
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      simp only [zero_mul, add_zero, one_mul, Int.natAbs_zero, Int.natAbs_one,
        Nat.cast_zero, Nat.cast_one, max_eq_left zero_le_one, Nat.cast_mul, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by omega, by omega⟩
  · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    simp only [zero_mul, add_zero, one_mul, Int.natAbs_zero, Int.natAbs_one,
      Nat.cast_zero, Nat.cast_one, max_eq_left zero_le_one, Nat.cast_mul, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- Helper: Band-3 count over a finite union of sets is `≤` the sum of Band-3 counts. -/
lemma band3CollinearPairs_union_left_le {n : ℕ} (RB2 : ℕ) (v : Fin n × Fin n)
    (A B S : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v (A ∪ B) S ≤
      band3CollinearPairs RB2 v A S + band3CollinearPairs RB2 v B S := by
  unfold band3CollinearPairs
  have hSub : ((A ∪ B) ×ˢ S).filter (fun wz => v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
      Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))) ⊆
      ((A ×ˢ S).filter fun wz => v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
        Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
        RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))) ∪
      ((B ×ˢ S).filter fun wz => v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
        Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
        RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (v.1.1 : ℤ), (wz.1.2.1 : ℤ) - (v.2.1 : ℤ)))) := by
    intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, hP⟩
    rcases Finset.mem_product.mp hProd with ⟨hAB, hS⟩
    rcases Finset.mem_union.mp hAB with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hS⟩, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hS⟩, hP⟩)
  exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)

lemma band3CollinearPairs_biUnion_left_le {n : ℕ} {ι : Type*} (RB2 : ℕ) (v : Fin n × Fin n)
    (I : Finset ι) (f : ι → Finset (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    band3CollinearPairs RB2 v (I.biUnion f) S ≤ ∑ i ∈ I, band3CollinearPairs RB2 v (f i) S := by
  induction I using Finset.induction_on with
  | empty => simp [band3CollinearPairs]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (band3CollinearPairs_union_left_le RB2 v (f a) (s.biUnion f) S) (Nat.add_le_add_left ih _)

/-- Bound on `band3CollinearPairs RB2 v (collar of c of width 2 * L) univ`! -/
lemma band3CollinearPairs_cellCollar_le {n R0 M_dir RB2 m L : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm1 : 1 ≤ m) (hmn : m ≤ n) (c : PaperRefinedCell R0) (v : Fin n × Fin n) :
    let hB := paperRefinedCellPts_eq_linearBands (by omega : 0 < n) hM c
    let a := hB.choose
    let b := hB.choose_spec.choose
    let c0 := hB.choose_spec.choose_spec.choose
    let d0 := hB.choose_spec.choose_spec.choose_spec.choose
    let bands := hB.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let collar := linearStrip n 1 0 (a : ℤ) (2 * L) ∪ linearStrip n 1 0 (b : ℤ) (2 * L) ∪
        linearStrip n 0 1 (c0 : ℤ) (2 * L) ∪ linearStrip n 0 1 (d0 : ℤ) (2 * L) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
          linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L))
    let s : ℝ := Real.sqrt (m : ℝ)
    (band3CollinearPairs RB2 v collar Finset.univ : ℝ) ≤
      (4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
        (20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s + 100 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
         300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) := by
  intro hB a b c0 d0 bands collar s
  set B_strip : ℝ :=
    20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s + 100 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
    300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)
  have hU1 := band3CollinearPairs_union_left_le RB2 v
    (linearStrip n 1 0 (a : ℤ) (2 * L) ∪ linearStrip n 1 0 (b : ℤ) (2 * L) ∪
     linearStrip n 0 1 (c0 : ℤ) (2 * L) ∪ linearStrip n 0 1 (d0 : ℤ) (2 * L))
    ((Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion fun i =>
      linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
      linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ
  have hU2 := band3CollinearPairs_union_left_le RB2 v
    (linearStrip n 1 0 (a : ℤ) (2 * L) ∪ linearStrip n 1 0 (b : ℤ) (2 * L) ∪
     linearStrip n 0 1 (c0 : ℤ) (2 * L)) (linearStrip n 0 1 (d0 : ℤ) (2 * L)) Finset.univ
  have hU3 := band3CollinearPairs_union_left_le RB2 v
    (linearStrip n 1 0 (a : ℤ) (2 * L) ∪ linearStrip n 1 0 (b : ℤ) (2 * L))
    (linearStrip n 0 1 (c0 : ℤ) (2 * L)) Finset.univ
  have hU4 := band3CollinearPairs_union_left_le RB2 v
    (linearStrip n 1 0 (a : ℤ) (2 * L)) (linearStrip n 1 0 (b : ℤ) (2 * L)) Finset.univ
  have hBi := band3CollinearPairs_biUnion_left_le RB2 v
    (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0))))
    (fun i => linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
      linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ
  have hSumBands : ((∑ i : Fin (Fintype.card (PaperBand1DirIdx R0)),
        band3CollinearPairs RB2 v
          (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
           linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ : ℕ) : ℝ) ≤
      (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) * B_strip := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin (Fintype.card (PaperBand1DirIdx R0)), _
        ≤ ∑ _i : Fin (Fintype.card (PaperBand1DirIdx R0)), (2 * B_strip) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hu := band3CollinearPairs_union_left_le RB2 v
            (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L))
            (linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ
          have h1 := band3CollinearPairs_strip_univ_sqrt_le hn2 hRB2 hm1 hmn (bands i).hNe (bands i).lo v (W := 2 * L)
          have h2 := band3CollinearPairs_strip_univ_sqrt_le hn2 hRB2 hm1 hmn (bands i).hNe (bands i).hi v (W := 2 * L)
          have hR : ((band3CollinearPairs RB2 v
                (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
                 linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ : ℕ) : ℝ) ≤
              (band3CollinearPairs RB2 v (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L)) Finset.univ : ℝ) +
              (band3CollinearPairs RB2 v (linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ : ℝ) := by
            exact_mod_cast hu
          linarith
      _ = (2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) * B_strip := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1 := band3CollinearPairs_strip_univ_sqrt_le (α := 1) (β := 0) (W := 2 * L) hn2 hRB2 hm1 hmn (Or.inl one_ne_zero) (a : ℤ) v
  have h2 := band3CollinearPairs_strip_univ_sqrt_le (α := 1) (β := 0) (W := 2 * L) hn2 hRB2 hm1 hmn (Or.inl one_ne_zero) (b : ℤ) v
  have h3 := band3CollinearPairs_strip_univ_sqrt_le (α := 0) (β := 1) (W := 2 * L) hn2 hRB2 hm1 hmn (Or.inr one_ne_zero) (c0 : ℤ) v
  have h4 := band3CollinearPairs_strip_univ_sqrt_le (α := 0) (β := 1) (W := 2 * L) hn2 hRB2 hm1 hmn (Or.inr one_ne_zero) (d0 : ℤ) v
  have hAllR : (band3CollinearPairs RB2 v collar Finset.univ : ℝ) ≤
      (band3CollinearPairs RB2 v (linearStrip n 1 0 (a : ℤ) (2 * L)) Finset.univ : ℝ) +
      (band3CollinearPairs RB2 v (linearStrip n 1 0 (b : ℤ) (2 * L)) Finset.univ : ℝ) +
      (band3CollinearPairs RB2 v (linearStrip n 0 1 (c0 : ℤ) (2 * L)) Finset.univ : ℝ) +
      (band3CollinearPairs RB2 v (linearStrip n 0 1 (d0 : ℤ) (2 * L)) Finset.univ : ℝ) +
      ((∑ i : Fin (Fintype.card (PaperBand1DirIdx R0)),
        band3CollinearPairs RB2 v
          (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
           linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ : ℕ) : ℝ) := by
    have hNat : band3CollinearPairs RB2 v collar Finset.univ ≤
        band3CollinearPairs RB2 v (linearStrip n 1 0 (a : ℤ) (2 * L)) Finset.univ +
        band3CollinearPairs RB2 v (linearStrip n 1 0 (b : ℤ) (2 * L)) Finset.univ +
        band3CollinearPairs RB2 v (linearStrip n 0 1 (c0 : ℤ) (2 * L)) Finset.univ +
        band3CollinearPairs RB2 v (linearStrip n 0 1 (d0 : ℤ) (2 * L)) Finset.univ +
        ∑ i : Fin (Fintype.card (PaperBand1DirIdx R0)),
          band3CollinearPairs RB2 v
            (linearStrip n (bands i).α (bands i).β (bands i).lo (2 * L) ∪
             linearStrip n (bands i).α (bands i).β (bands i).hi (2 * L)) Finset.univ := by
      dsimp only [collar]; omega
    exact_mod_cast hNat
  linarith

/-- **EXACT POINTWISE `egloT3` MICRO-CELL OSCILLATION (`egloT3_pointwise_osc_le`)**:
    For EVERY `n ≥ 2`, `0 < M_dir`, `1 ≤ RB2`, `1 ≤ m ≤ n`, macro cells `c₁, c₂`, micro-subcell `B₃`,
    and ANY `v ∈ microSubCellPts B₃`:
    ```
      |band3CollinearPairs RB2 v C₁ C₂ - egloT3 c₁ c₂ B₃|
        ≤ (8 + 4 D) * (540 * n² * (1 + ln n) / √m + 36 * n² / RB2)!
    ```
    ZERO continuum integrals, ZERO `M_dir` dependence! -/
theorem egloT3_pointwise_osc_le {n R0 M_dir RB2 m : ℕ} (hn2 : 2 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m)
    {v : Fin n × Fin n} (hv : v ∈ microSubCellPts (by omega : 0 < n) R0 M_dir hm1 B₃) :
    let hn : 0 < n := by omega
    let s : ℝ := Real.sqrt (m : ℝ)
    |(band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁)
        (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
      egloT3 hn R0 M_dir RB2 hm1 c₁ c₂ B₃| ≤
      (8 + 4 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
        (540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) := by
  intro hn s
  have hmPosR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsPos : 0 < s := Real.sqrt_pos.mpr hmPosR
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set L : ℕ := n / m
  have hLBound : 20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s + 100 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) +
      300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) ≤
      540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ) := by
    have hLDiv : (L : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hLS : (L : ℝ) * s ≤ (n : ℝ) / s := by
      calc (L : ℝ) * s ≤ ((n : ℝ) / (m : ℝ)) * s := mul_le_mul_of_nonneg_right hLDiv hsPos.le
        _ = (n : ℝ) / s := by
            have hs2 : s * s = (m : ℝ) := Real.mul_self_sqrt hmPosR.le
            field_simp [hsPos.ne', hmPosR.ne']; linarith [hs2]
    have hLNS : ((2 * L : ℕ) : ℝ) * (n : ℝ) * s ≤ 2 * ((n : ℝ) ^ 2) / s := by
      have hC : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; rfl
      rw [hC]
      have := mul_le_mul_of_nonneg_left hLS (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      linarith [show 2 * (n : ℝ) * ((n : ℝ) / s) = 2 * ((n : ℝ) ^ 2) / s by ring]
    have h1 : 20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s ≤ 40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
      have hA : 20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s ≤ 40 * ((n : ℝ) ^ 2) / s := by
        have := mul_le_mul_of_nonneg_left hLNS (by norm_num : (0 : ℝ) ≤ 20)
        linarith [show 20 * (((2 * L : ℕ) : ℝ) * (n : ℝ) * s) = 20 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s by ring,
                  show 20 * (2 * ((n : ℝ) ^ 2) / s) = 40 * ((n : ℝ) ^ 2) / s by ring]
      have hB : 40 * ((n : ℝ) ^ 2) / s ≤ 40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
        refine div_le_div_of_nonneg_right ?_ hsPos.le; nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have h2 : 100 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) ≤
        200 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s := by
      have := mul_le_mul_of_nonneg_right hLNS (by positivity : (0 : ℝ) ≤ 100 * (1 + Real.log (n : ℝ)))
      linarith [show (((2 * L : ℕ) : ℝ) * (n : ℝ) * s) * (100 * (1 + Real.log (n : ℝ))) =
          100 * ((2 * L : ℕ) : ℝ) * (n : ℝ) * s * (1 + Real.log (n : ℝ)) by ring,
        show (2 * ((n : ℝ) ^ 2) / s) * (100 * (1 + Real.log (n : ℝ))) =
          200 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring]
    linarith [show 40 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
        200 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s +
        300 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s =
        540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s by ring]
  -- Step 1: One-sided pairwise shift bound for any `u, u' ∈ microSubCellPts B₃`!
  have hOneSide : ∀ u ∈ microSubCellPts hn R0 M_dir hm1 B₃, ∀ u' ∈ microSubCellPts hn R0 M_dir hm1 B₃,
      (band3CollinearPairs RB2 u (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
      (band3CollinearPairs RB2 u' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) ≤
        (8 + 4 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
          (540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) := by
    intro u hu u' hu'
    have hDiff := microSubCellPts_coord_diff_le hn R0 M_dir hm1 B₃ hu hu'
    set dx : ℤ := (u'.1.1 : ℤ) - (u.1.1 : ℤ)
    set dy : ℤ := (u'.2.1 : ℤ) - (u.2.1 : ℤ)
    have hdx : |dx| ≤ (L : ℤ) := by dsimp only [dx, L]; rw [abs_sub_comm]; exact hDiff.1
    have hdy : |dy| ≤ (L : ℤ) := by dsimp only [dy, L]; rw [abs_sub_comm]; exact hDiff.2
    let C₁ := paperRefinedCellPts hn R0 M_dir c₁
    let C₂ := paperRefinedCellPts hn R0 M_dir c₂
    let hB1 := paperRefinedCellPts_eq_linearBands hn hM c₁
    let col1 := linearStrip n 1 0 (hB1.choose : ℤ) (2 * L) ∪ linearStrip n 1 0 (hB1.choose_spec.choose : ℤ) (2 * L) ∪
        linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose : ℤ) (2 * L) ∪
        linearStrip n 0 1 (hB1.choose_spec.choose_spec.choose_spec.choose : ℤ) (2 * L) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          let bi := hB1.choose_spec.choose_spec.choose_spec.choose_spec.choose i
          linearStrip n bi.α bi.β bi.lo (2 * L) ∪ linearStrip n bi.α bi.β bi.hi (2 * L))
    let hB2 := paperRefinedCellPts_eq_linearBands hn hM c₂
    let col2 := linearStrip n 1 0 (hB2.choose : ℤ) (2 * L) ∪ linearStrip n 1 0 (hB2.choose_spec.choose : ℤ) (2 * L) ∪
        linearStrip n 0 1 (hB2.choose_spec.choose_spec.choose : ℤ) (2 * L) ∪
        linearStrip n 0 1 (hB2.choose_spec.choose_spec.choose_spec.choose : ℤ) (2 * L) ∪
        (Finset.univ : Finset (Fin (Fintype.card (PaperBand1DirIdx R0)))).biUnion (fun i =>
          let bi := hB2.choose_spec.choose_spec.choose_spec.choose_spec.choose i
          linearStrip n bi.α bi.β bi.lo (2 * L) ∪ linearStrip n bi.α bi.β bi.hi (2 * L))
    -- Every `(p, w)` in `Band3(u; C₁, C₂)` either shifts injectively into `Band3(u'; C₁, C₂)`, or has `p ∈ col1` or `w ∈ col2`!
    let Au := (C₁ ×ˢ C₂).filter fun wz => u ≠ wz.1 ∧ u ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
      Collinear (toZ u) (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (u.1.1 : ℤ), (wz.1.2.1 : ℤ) - (u.2.1 : ℤ)))
    let Au' := (C₁ ×ˢ C₂).filter fun wz => u' ≠ wz.1 ∧ u' ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
      Collinear (toZ u') (toZ wz.1) (toZ wz.2) ∧
      RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (u'.1.1 : ℤ), (wz.1.2.1 : ℤ) - (u'.2.1 : ℤ)))
    let Good := Au.filter fun wz =>
      (∃ q₁ ∈ C₁, (q₁.1.1 : ℤ) = (wz.1.1.1 : ℤ) + dx ∧ (q₁.2.1 : ℤ) = (wz.1.2.1 : ℤ) + dy) ∧
      (∃ q₂ ∈ C₂, (q₂.1.1 : ℤ) = (wz.2.1.1 : ℤ) + dx ∧ (q₂.2.1 : ℤ) = (wz.2.2.1 : ℤ) + dy)
    have hGoodLe : Good.card ≤ Au'.card := by
      refine Finset.card_le_card_of_injOn
        (fun wz =>
          (if h1 : ∃ q₁ ∈ C₁, (q₁.1.1 : ℤ) = (wz.1.1.1 : ℤ) + dx ∧ (q₁.2.1 : ℤ) = (wz.1.2.1 : ℤ) + dy then h1.choose else wz.1,
           if h2 : ∃ q₂ ∈ C₂, (q₂.1.1 : ℤ) = (wz.2.1.1 : ℤ) + dx ∧ (q₂.2.1 : ℤ) = (wz.2.2.1 : ℤ) + dy then h2.choose else wz.2))
        ?_ ?_
      · intro wz hwz
        rcases Finset.mem_filter.mp hwz with ⟨hAu, hEx1, hEx2⟩
        rcases Finset.mem_filter.mp hAu with ⟨_, h1, h2, h3, hCol, hB3⟩
        dsimp only
        rw [dif_pos hEx1, dif_pos hEx2]
        rcases hEx1.choose_spec with ⟨hq1C, hq1x, hq1y⟩
        rcases hEx2.choose_spec with ⟨hq2C, hq2x, hq2y⟩
        have hd1x : (hEx1.choose.1.1 : ℤ) - (u'.1.1 : ℤ) = (wz.1.1.1 : ℤ) - (u.1.1 : ℤ) := by dsimp only [dx] at hq1x; omega
        have hd1y : (hEx1.choose.2.1 : ℤ) - (u'.2.1 : ℤ) = (wz.1.2.1 : ℤ) - (u.2.1 : ℤ) := by dsimp only [dy] at hq1y; omega
        have hd2x : (hEx2.choose.1.1 : ℤ) - (u'.1.1 : ℤ) = (wz.2.1.1 : ℤ) - (u.1.1 : ℤ) := by dsimp only [dx] at hq2x; omega
        have hd2y : (hEx2.choose.2.1 : ℤ) - (u'.2.1 : ℤ) = (wz.2.2.1 : ℤ) - (u.2.1 : ℤ) := by dsimp only [dy] at hq2y; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1C, hq2C⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro hEq; apply h1
          have hxEq := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) hEq
          have hyEq := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) hEq
          dsimp only at hxEq hyEq
          have hx : (u.1.1 : ℤ) = (wz.1.1.1 : ℤ) := by linarith
          have hy : (u.2.1 : ℤ) = (wz.1.2.1 : ℤ) := by linarith
          exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
        · intro hEq; apply h2
          have hxEq := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) hEq
          have hyEq := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) hEq
          dsimp only at hxEq hyEq
          have hx : (u.1.1 : ℤ) = (wz.2.1.1 : ℤ) := by linarith
          have hy : (u.2.1 : ℤ) = (wz.2.2.1 : ℤ) := by linarith
          exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
        · intro hEq; apply h3
          have hxEq := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) hEq
          have hyEq := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) hEq
          dsimp only at hxEq hyEq
          have hx : (wz.1.1.1 : ℤ) = (wz.2.1.1 : ℤ) := by linarith
          have hy : (wz.1.2.1 : ℤ) = (wz.2.2.1 : ℤ) := by linarith
          exact Prod.ext (Fin.ext (Int.ofNat.inj hx)) (Fin.ext (Int.ofNat.inj hy))
        · unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; rw [hd1x, hd1y, hd2x, hd2y]; exact hCol
        · rw [hd1x, hd1y]; exact hB3
      · intro a ha b hb hEq
        rcases Finset.mem_filter.mp ha with ⟨_, ha1, ha2⟩
        rcases Finset.mem_filter.mp hb with ⟨_, hb1, hb2⟩
        dsimp only at hEq
        rw [dif_pos ha1, dif_pos ha2, dif_pos hb1, dif_pos hb2] at hEq
        have e1 := congrArg Prod.fst hEq; have e2 := congrArg Prod.snd hEq
        have ax := ha1.choose_spec.2.1; have ay := ha1.choose_spec.2.2
        have bx := hb1.choose_spec.2.1; have by_ := hb1.choose_spec.2.2
        have cx := ha2.choose_spec.2.1; have cy := ha2.choose_spec.2.2
        have ex := hb2.choose_spec.2.1; have ey := hb2.choose_spec.2.2
        have e1x := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) e1
        have e1y := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) e1
        have e2x := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) e2
        have e2y := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) e2
        have h1x : (a.1.1.1 : ℤ) = (b.1.1.1 : ℤ) := by linarith
        have h1y : (a.1.2.1 : ℤ) = (b.1.2.1 : ℤ) := by linarith
        have h2x : (a.2.1.1 : ℤ) = (b.2.1.1 : ℤ) := by linarith
        have h2y : (a.2.2.1 : ℤ) = (b.2.2.1 : ℤ) := by linarith
        exact Prod.ext (Prod.ext (Fin.ext (Int.ofNat.inj h1x)) (Fin.ext (Int.ofNat.inj h1y)))
          (Prod.ext (Fin.ext (Int.ofNat.inj h2x)) (Fin.ext (Int.ofNat.inj h2y)))
    have hBadLe : (Au \ Good).card ≤
        band3CollinearPairs RB2 u col1 Finset.univ + band3CollinearPairs RB2 u Finset.univ col2 := by
      let B1 := (col1 ×ˢ (Finset.univ : Finset (Fin n × Fin n))).filter fun wz =>
        u ≠ wz.1 ∧ u ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ u) (toZ wz.1) (toZ wz.2) ∧
        RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (u.1.1 : ℤ), (wz.1.2.1 : ℤ) - (u.2.1 : ℤ)))
      let B2 := ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ col2).filter fun wz =>
        u ≠ wz.1 ∧ u ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧ Collinear (toZ u) (toZ wz.1) (toZ wz.2) ∧
        RB2 < rInfVec (primVec ((wz.1.1.1 : ℤ) - (u.1.1 : ℤ), (wz.1.2.1 : ℤ) - (u.2.1 : ℤ)))
      have hSub : Au \ Good ⊆ B1 ∪ B2 := by
        intro wz hwz
        rcases Finset.mem_sdiff.mp hwz with ⟨hAu, hNotG⟩
        rcases Finset.mem_filter.mp hAu with ⟨hProd, hP⟩
        rcases Finset.mem_product.mp hProd with ⟨hw1, hw2⟩
        by_cases h1 : ∃ q₁ ∈ C₁, (q₁.1.1 : ℤ) = (wz.1.1.1 : ℤ) + dx ∧ (q₁.2.1 : ℤ) = (wz.1.2.1 : ℤ) + dy
        · have hNot2 : ¬ (∃ q₂ : Fin n × Fin n, (q₂.1.1 : ℤ) = (wz.2.1.1 : ℤ) + dx ∧
              (q₂.2.1 : ℤ) = (wz.2.2.1 : ℤ) + dy ∧ q₂ ∈ C₂) := fun ⟨q₂, hx, hy, hq⟩ =>
            hNotG (Finset.mem_filter.mpr ⟨hAu, h1, ⟨q₂, hq, hx, hy⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
            mem_collar_of_cell_shift hn hM c₂ hw2 dx dy hdx hdy hNot2⟩, hP⟩)
        · have hNot1 : ¬ (∃ q₁ : Fin n × Fin n, (q₁.1.1 : ℤ) = (wz.1.1.1 : ℤ) + dx ∧
              (q₁.2.1 : ℤ) = (wz.1.2.1 : ℤ) + dy ∧ q₁ ∈ C₁) := fun ⟨q₁, hx, hy, hq⟩ => h1 ⟨q₁, hq, hx, hy⟩
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨mem_collar_of_cell_shift hn hM c₁ hw1 dx dy hdx hdy hNot1, Finset.mem_univ _⟩, hP⟩)
      exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le B1 B2)
    have hNatDiff : Au.card ≤ Au'.card + (Au \ Good).card := by
      have hSub : Au ⊆ Good ∪ (Au \ Good) := fun x hx => by
        by_cases h : x ∈ Good
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      have := le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
      omega
    have hCol1Bd := band3CollinearPairs_cellCollar_le (L := L) hn2 hM hRB2 hm1 hmn c₁ u
    have hCol2Bd := band3CollinearPairs_cellCollar_le (L := L) hn2 hM hRB2 hm1 hmn c₂ u
    rw [band3CollinearPairs_swap RB2 u Finset.univ col2] at hBadLe
    have hR : (Au.card : ℝ) - (Au'.card : ℝ) ≤
        (band3CollinearPairs RB2 u col1 Finset.univ : ℝ) + (band3CollinearPairs RB2 u col2 Finset.univ : ℝ) := by
      have h1 : (Au.card : ℝ) ≤ (Au'.card : ℝ) + ((Au \ Good).card : ℝ) := by exact_mod_cast hNatDiff
      have h2 : ((Au \ Good).card : ℝ) ≤ (band3CollinearPairs RB2 u col1 Finset.univ : ℝ) +
          (band3CollinearPairs RB2 u col2 Finset.univ : ℝ) := by exact_mod_cast hBadLe
      linarith
    have hC1 : (band3CollinearPairs RB2 u col1 Finset.univ : ℝ) ≤
        (4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
          (540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) :=
      le_trans hCol1Bd (mul_le_mul_of_nonneg_left hLBound (by positivity))
    have hC2 : (band3CollinearPairs RB2 u col2 Finset.univ : ℝ) ≤
        (4 + 2 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
          (540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ)) :=
      le_trans hCol2Bd (mul_le_mul_of_nonneg_left hLBound (by positivity))
    change (Au.card : ℝ) - (Au'.card : ℝ) ≤ _
    linarith
  -- Step 2: Average over `v' ∈ microSubCellPts B₃`!
  have hB3Pos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm1 B₃).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv⟩)
  unfold egloT3 egloBTrip
  rw [if_neg hB3Pos.ne']
  set M_err : ℝ := (8 + 4 * (Fintype.card (PaperBand1DirIdx R0) : ℝ)) *
    (540 * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) / s + 36 * ((n : ℝ) ^ 2) / (RB2 : ℝ))
  have hEq : (band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
      (∑ v' ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        (band3CollinearPairs RB2 v' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ)) /
      ((microSubCellPts hn R0 M_dir hm1 B₃).card : ℝ) =
      (∑ v' ∈ microSubCellPts hn R0 M_dir hm1 B₃,
        ((band3CollinearPairs RB2 v (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) -
         (band3CollinearPairs RB2 v' (paperRefinedCellPts hn R0 M_dir c₁) (paperRefinedCellPts hn R0 M_dir c₂) : ℝ))) /
      ((microSubCellPts hn R0 M_dir hm1 B₃).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hB3Pos.ne']
  rw [hEq, abs_div, abs_of_pos hB3Pos, div_le_iff₀ hB3Pos]
  calc |∑ v' ∈ microSubCellPts hn R0 M_dir hm1 B₃, _|
      ≤ ∑ v' ∈ microSubCellPts hn R0 M_dir hm1 B₃, |_ - _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v' ∈ microSubCellPts hn R0 M_dir hm1 B₃, M_err := Finset.sum_le_sum fun v' hv' =>
        abs_le.mpr ⟨by have := hOneSide v' hv' v hv; linarith, hOneSide v hv v' hv'⟩
    _ = M_err * ((microSubCellPts hn R0 M_dir hm1 B₃).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### 3. Sine-Weighted Band-3 Sum, Angle Addition, Near-Disk & Range-1 Non-Resonant Bounds -/

/-- Exact Section 3.4 / Section 5.1 sine-weighted Band-3 collinear pair sum `Im T_χ`:
    for `useFirst = true`, weights each `(p, w) ∈ Band3(v; S₁, S₂)` by `sin(2π a · (v - p) / D₀)`;
    for `useFirst = false`, weights each `(p, w) ∈ Band3(v; S₁, S₂)` by `sin(2π a · (v - w) / D₀)`. -/
noncomputable def band3CollinearPairsSin {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useFirst : Bool) : ℝ :=
  ∑ wz ∈ (S₁ ×ˢ S₂).filter (fun wz =>
    v ≠ wz.1 ∧ v ≠ wz.2 ∧ wz.1 ≠ wz.2 ∧
    Collinear (toZ v) (toZ wz.1) (toZ wz.2) ∧
    RB2 < rInfVec (primVec ((wz.1.1 : ℤ) - (v.1 : ℤ), (wz.1.2 : ℤ) - (v.2 : ℤ)))),
    Real.sin (2 * Real.pi *
      (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - ((if useFirst then wz.1 else wz.2).1.1 : ℤ)) +
        (a.1.2 : ℤ) * ((v.2.1 : ℤ) - ((if useFirst then wz.1 else wz.2).2.1 : ℤ))) : ℝ) / (D₀ : ℝ))

lemma band3CollinearPairsCos_swap {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useFirst : Bool) :
    band3CollinearPairsCos D₀ a RB2 v S₁ S₂ useFirst =
      band3CollinearPairsCos D₀ a RB2 v S₂ S₁ (!useFirst) := by
  unfold band3CollinearPairsCos
  refine Finset.sum_bij (fun wz _ => (wz.2, wz.1)) ?_ ?_ ?_ ?_
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩
  · intro x _ y _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    exact ⟨(wz.2, wz.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩, rfl⟩
  · intro wz _; cases useFirst <;> rfl

lemma band3CollinearPairsSin_swap {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (RB2 : ℕ)
    (v : Fin n × Fin n) (S₁ S₂ : Finset (Fin n × Fin n)) (useFirst : Bool) :
    band3CollinearPairsSin D₀ a RB2 v S₁ S₂ useFirst =
      band3CollinearPairsSin D₀ a RB2 v S₂ S₁ (!useFirst) := by
  unfold band3CollinearPairsSin
  refine Finset.sum_bij (fun wz _ => (wz.2, wz.1)) ?_ ?_ ?_ ?_
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩
  · intro x _ y _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro wz hwz
    rcases Finset.mem_filter.mp hwz with ⟨hProd, h1, h2, h3, hCol, hB3⟩
    rcases Finset.mem_product.mp hProd with ⟨hw, hz⟩
    have hCol' : Collinear (toZ v) (toZ wz.2) (toZ wz.1) := by unfold Collinear at hCol ⊢; linarith
    have hEq := rInfVec_primVec_eq_of_collinear h1 h2 hCol
    exact ⟨(wz.2, wz.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, h2, h1, h3.symm, hCol', by rwa [← hEq]⟩, rfl⟩
  · intro wz _; cases useFirst <;> rfl

/-- Exact character angle-addition identity:
    `wt(v) = wt(w) * cos(2π a · (v - w) / D₀) + (if isIm then 1 else -1) * wt'(w) * sin(2π a · (v - w) / D₀)`! -/
lemma egloCharWeight_add_decomp {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (v w : Fin n × Fin n) :
    egloCharWeight D₀ a isIm v =
      egloCharWeight D₀ a isIm w *
        Real.cos (2 * Real.pi * (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
          (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) +
      (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w *
        Real.sin (2 * Real.pi * (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
          (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ))) : ℝ) / (D₀ : ℝ)) := by
  set θw : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * (w.1.1 : ℤ) + (a.1.2 : ℤ) * (w.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)
  set θd : ℝ := 2 * Real.pi * (((a.1.1 : ℤ) * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) +
    (a.1.2 : ℤ) * ((v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ) : ℝ) / (D₀ : ℝ)
  have hSum : 2 * Real.pi * (((a.1.1 : ℤ) * (v.1.1 : ℤ) + (a.1.2 : ℤ) * (v.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) =
      θw + θd := by
    dsimp only [θw, θd]; push_cast; ring
  have hRe : ∀ u : Fin n × Fin n,
      (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ u)).re =
        Real.cos (2 * Real.pi * (((a.1.1 : ℤ) * (u.1.1 : ℤ) + (a.1.2 : ℤ) * (u.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)) := fun u => by
    unfold addChar2D Process.toZ; exact Complex.exp_ofReal_mul_I_re _
  have hIm : ∀ u : Fin n × Fin n,
      (addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) (Process.toZ u)).im =
        Real.sin (2 * Real.pi * (((a.1.1 : ℤ) * (u.1.1 : ℤ) + (a.1.2 : ℤ) * (u.2.1 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ)) := fun u => by
    unfold addChar2D Process.toZ; exact Complex.exp_ofReal_mul_I_im _
  unfold egloCharWeight
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hRe, hIm]
    rw [hSum, Real.cos_add]; dsimp only [θw, θd]; push_cast; ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hRe, hIm]
    rw [hSum, Real.sin_add]; dsimp only [θw, θd]; push_cast; ring

/-- Exact `band3CollinearPairs` angle-addition identity at fixed `w`:
    `∑_{v ∈ B₃} wt(v) * T(v; C₁, {w}) = wt(w) * ∑_{v ∈ B₃} T_cos(v; C₁, {w}) ± wt'(w) * ∑_{v ∈ B₃} T_sin(v; C₁, {w})`! -/
lemma sum_charWeight_band3Pairs_eq {n : ℕ} (D₀ : ℕ) (a : NonTrivCharIdx D₀) (isIm : Bool)
    (RB2 : ℕ) (S₁ B₃ : Finset (Fin n × Fin n)) (w : Fin n × Fin n) :
    (∑ v ∈ B₃, egloCharWeight D₀ a isIm v * (band3CollinearPairs RB2 v S₁ {w} : ℝ)) =
      egloCharWeight D₀ a isIm w * (∑ v ∈ B₃, band3CollinearPairsCos D₀ a RB2 v S₁ {w} false) +
      (if isIm then (1 : ℝ) else -1) * egloCharWeight D₀ a (!isIm) w *
        (∑ v ∈ B₃, band3CollinearPairsSin D₀ a RB2 v S₁ {w} false) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold band3CollinearPairs band3CollinearPairsCos band3CollinearPairsSin
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun wz hwz => ?_
  have hwEq : wz.2 = w := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hwz).1).2
  simp only [Nat.cast_one, mul_one, Bool.false_eq_true, ↓reduceIte, hwEq]
  exact egloCharWeight_add_decomp D₀ a isIm v w

/-- **Piece 0 (Near-Disk Bound)**:
    Total number of Band-3 collinear triples `(p, w, v) ∈ univ × univ × B₃` with `rInfVec (v - w) ≤ R_disk`
    is `≤ 48 * |B₃| * n * R_disk * (1 + ln n)`! -/
theorem band3_near_disk_sum_le {n RB2 R_disk : ℕ} (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2)
    (hRD : R_disk ≤ n) (B₃ : Finset (Fin n × Fin n)) :
    (∑ v ∈ B₃,
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
        rInfVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ R_disk).card : ℝ)) ≤
      48 * (B₃.card : ℝ) * (n : ℝ) * (R_disk : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hPerV : ∀ v ∈ B₃,
      (((Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
        v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
        RB2 < rInfVec (primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
        rInfVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ R_disk).card : ℝ) ≤
      48 * (n : ℝ) * (R_disk : ℝ) * (1 + Real.log (n : ℝ)) := by
    intro v _
    let Fv := (Finset.univ ×ˢ Finset.univ).filter fun pw : (Fin n × Fin n) × (Fin n × Fin n) =>
      v ≠ pw.1 ∧ v ≠ pw.2 ∧ pw.1 ≠ pw.2 ∧ Collinear (toZ v) (toZ pw.1) (toZ pw.2) ∧
      RB2 < rInfVec (primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))) ∧
      rInfVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ R_disk
    let dirsOf : ℕ → Finset (ℤ × ℤ) := fun q =>
      (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
        IsPrimitiveVec d ∧ rInfVec d = q
    let U := (Finset.Icc (RB2 + 1) R_disk).biUnion dirsOf
    have hMap : ∀ pw ∈ Fv, primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) ∈ U := by
      intro pw hpw
      rcases Finset.mem_filter.mp hpw with ⟨_, _, hvw, _, _, hB3, hRLe⟩
      set dw : ℤ × ℤ := ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))
      have hdwNe : dw ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dw] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dw] at this; omega)))
      have hPrim : IsPrimitiveVec (primVec dw) := isPrimitiveVec_primVec hdwNe
      have hRLeQ : rInfVec (primVec dw) ≤ R_disk := by
        have hg := gcdVec_pos_of_ne_zero hdwNe
        have hMul : rInfVec dw = gcdVec dw * rInfVec (primVec dw) := by
          conv_lhs => rw [← mul_primVec_eq dw]
          unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        nlinarith
      refine Finset.mem_biUnion.mpr ⟨rInfVec (primVec dw), Finset.mem_Icc.mpr ⟨by omega, hRLeQ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hPrim, rfl⟩⟩ <;>
        (unfold rInfVec; omega)
    have hFib : Fv.card = ∑ d ∈ U, (Fv.filter fun pw =>
        primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMap]
      refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
    have hDisj : ((Finset.Icc (RB2 + 1) R_disk : Finset ℕ) : Set ℕ).PairwiseDisjoint dirsOf := by
      intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hPerD : ∀ q ∈ Finset.Icc (RB2 + 1) R_disk, ∀ d ∈ dirsOf q,
        ((Fv.filter fun pw =>
            primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card : ℝ) ≤
          6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2) := by
      intro q hq d hd
      have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hqRD : q ≤ R_disk := (Finset.mem_Icc.mp hq).2
      have hqn : q ≤ n := le_trans hqRD hRD
      have hPrim : IsPrimitiveVec d := (Finset.mem_filter.mp hd).2.1
      have hRq : rInfVec d = q := (Finset.mem_filter.mp hd).2.2
      let lineD := Finset.univ.filter fun u : Fin n × Fin n =>
        det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0
      let nearW := lineD.filter fun w =>
        w ≠ v ∧ rInfVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) ≤ R_disk
      have hNearCard : nearW.card ≤ 2 * (R_disk / q) := by
        have hSub : nearW.card ≤ ((Finset.Icc (-((R_disk / q : ℕ) : ℤ)) ((R_disk / q : ℕ) : ℤ)).filter (· ≠ 0)).card := by
          refine Finset.card_le_card_of_injOn
            (fun w : Fin n × Fin n =>
              Int.gcdA d.1 d.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w.2.1 : ℤ) - (v.2.1 : ℤ)))
            ?_ ?_
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwL, hwNe, hwR⟩
            have hDet := (Finset.mem_filter.mp hwL).2
            have hb := Int.gcd_eq_gcd_ab d.1 d.2
            change (Int.gcd d.1 d.2) = 1 at hPrim; rw [hPrim] at hb; norm_num at hb; unfold det2 at hDet
            set t := Int.gcdA d.1 d.2 * ((w.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w.2.1 : ℤ) - (v.2.1 : ℤ))
            have hx : (w.1.1 : ℤ) - (v.1.1 : ℤ) = t * d.1 := by
              dsimp only [t]; linear_combination ((w.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet
            have hy : (w.2.1 : ℤ) - (v.2.1 : ℤ) = t * d.2 := by
              dsimp only [t]; linear_combination ((w.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet
            have htNe : t ≠ 0 := fun ht0 => hwNe (Prod.ext (Fin.ext (by rw [ht0, zero_mul] at hx; omega))
              (Fin.ext (by rw [ht0, zero_mul] at hy; omega)))
            have hRMul : rInfVec ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = t.natAbs * q := by
              rw [hx, hy, ← hRq]; unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
            have hDiv : t.natAbs ≤ R_disk / q := (Nat.le_div_iff_mul_le hq1).mpr (by rw [← hRMul]; exact hwR)
            change t ∈ (Finset.Icc (-((R_disk / q : ℕ) : ℤ)) ((R_disk / q : ℕ) : ℤ)).filter (· ≠ 0)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htNe⟩
          · intro w₁ hw₁ w₂ hw₂ hEq
            have hDet1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
            have hDet2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
            have hb := Int.gcd_eq_gcd_ab d.1 d.2
            change (Int.gcd d.1 d.2) = 1 at hPrim; rw [hPrim] at hb; norm_num at hb; unfold det2 at hDet1 hDet2
            have hx1 : (w₁.1.1 : ℤ) - (v.1.1 : ℤ) =
                (Int.gcdA d.1 d.2 * ((w₁.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w₁.2.1 : ℤ) - (v.2.1 : ℤ))) * d.1 := by
              linear_combination ((w₁.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet1
            have hy1 : (w₁.2.1 : ℤ) - (v.2.1 : ℤ) =
                (Int.gcdA d.1 d.2 * ((w₁.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w₁.2.1 : ℤ) - (v.2.1 : ℤ))) * d.2 := by
              linear_combination ((w₁.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet1
            have hx2 : (w₂.1.1 : ℤ) - (v.1.1 : ℤ) =
                (Int.gcdA d.1 d.2 * ((w₂.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w₂.2.1 : ℤ) - (v.2.1 : ℤ))) * d.1 := by
              linear_combination ((w₂.1.1 : ℤ) - (v.1.1 : ℤ)) * hb - Int.gcdB d.1 d.2 * hDet2
            have hy2 : (w₂.2.1 : ℤ) - (v.2.1 : ℤ) =
                (Int.gcdA d.1 d.2 * ((w₂.1.1 : ℤ) - (v.1.1 : ℤ)) + Int.gcdB d.1 d.2 * ((w₂.2.1 : ℤ) - (v.2.1 : ℤ))) * d.2 := by
              linear_combination ((w₂.2.1 : ℤ) - (v.2.1 : ℤ)) * hb + Int.gcdA d.1 d.2 * hDet2
            dsimp only at hEq; rw [hEq] at hx1 hy1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        have hCardIcc : ((Finset.Icc (-((R_disk / q : ℕ) : ℤ)) ((R_disk / q : ℕ) : ℤ)).filter (· ≠ 0)).card = 2 * (R_disk / q) := by
          set K : ℕ := R_disk / q
          have hEq : (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ≠ 0) =
              (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
          rw [hEq, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by linarith, hK0⟩), Int.card_Icc]
          have hSpan : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hSpan, Int.toNat_natCast]; omega
        omega
      have hSubProd : (Fv.filter fun pw =>
            primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) = d) ⊆ lineD ×ˢ nearW := by
        intro pw hpw
        rcases Finset.mem_filter.mp hpw with ⟨hF, hEqD⟩
        rcases Finset.mem_filter.mp hF with ⟨_, _, hvw, _, hCol, _, hRLe⟩
        set dw : ℤ × ℤ := ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ))
        have hdwNe : dw ≠ (0, 0) := fun h0 => hvw (Prod.ext
          (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dw] at this; omega))
          (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dw] at this; omega)))
        have hDet2 : det2 d dw = 0 := by rw [← mul_primVec_eq dw, hEqD, det2_smul_right, det2_self, mul_zero]
        have hDet1 : det2 d ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          have hC := (collinear_iff_det2_eq_zero _ _ _).mp (by unfold Collinear at hCol ⊢; linarith : Collinear (toZ v) (toZ pw.2) (toZ pw.1))
          change det2 dw ((pw.1.1.1 : ℤ) - (v.1.1 : ℤ), (pw.1.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 at hC
          rw [← mul_primVec_eq dw, hEqD, det2_smul_left] at hC
          exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdwNe).ne')
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDet2⟩, hvw.symm, hRLe⟩⟩
      have hLineR : (lineD.card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := by
        have h1 : (lineD.card : ℝ) ≤ ((2 * (n / q) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)
        push_cast at h1
        have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have hDiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hOne : (1 : ℝ) ≤ (n : ℝ) / (q : ℝ) := (one_le_div hqPos).mpr (by exact_mod_cast hqn)
        linarith [show 2 * ((n : ℝ) / (q : ℝ)) + (n : ℝ) / (q : ℝ) = 3 * (n : ℝ) / (q : ℝ) by ring]
      have hNearR : (nearW.card : ℝ) ≤ 2 * (R_disk : ℝ) / (q : ℝ) := by
        have h1 : (nearW.card : ℝ) ≤ 2 * ((R_disk / q : ℕ) : ℝ) := by exact_mod_cast hNearCard
        have hDiv : ((R_disk / q : ℕ) : ℝ) ≤ (R_disk : ℝ) / (q : ℝ) := Nat.cast_div_le
        linarith [show 2 * ((R_disk : ℝ) / (q : ℝ)) = 2 * (R_disk : ℝ) / (q : ℝ) by ring]
      have hCardLe : (Fv.filter fun pw =>
            primVec ((pw.2.1.1 : ℤ) - (v.1.1 : ℤ), (pw.2.2.1 : ℤ) - (v.2.1 : ℤ)) = d).card ≤
          lineD.card * nearW.card := by
        rw [← Finset.card_product]; exact Finset.card_le_card hSubProd
      calc _ ≤ (lineD.card : ℝ) * (nearW.card : ℝ) := by exact_mod_cast hCardLe
        _ ≤ (3 * (n : ℝ) / (q : ℝ)) * (2 * (R_disk : ℝ) / (q : ℝ)) :=
            mul_le_mul hLineR hNearR (Nat.cast_nonneg _) (by positivity)
        _ = 6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2) := by ring
    change (Fv.card : ℝ) ≤ _
    rw [hFib, Nat.cast_sum, Finset.sum_biUnion hDisj]
    calc ∑ q ∈ Finset.Icc (RB2 + 1) R_disk, ∑ d ∈ dirsOf q, _
        ≤ ∑ q ∈ Finset.Icc (RB2 + 1) R_disk, (8 * (q : ℝ)) * (6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
          have hDC : ((dirsOf q).card : ℝ) ≤ 8 * (q : ℝ) := by
            have hSub : dirsOf q ⊆ (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d => rInfVec d = q :=
              fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.2⟩
            exact_mod_cast le_trans (Finset.card_le_card hSub) (card_vecs_rInfVec_eq_le hq1)
          calc ∑ d ∈ dirsOf q, _
              ≤ ∑ _d ∈ dirsOf q, (6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2)) := Finset.sum_le_sum (hPerD q hq)
            _ = ((dirsOf q).card : ℝ) * (6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * (q : ℝ)) * (6 * (n : ℝ) * (R_disk : ℝ) / ((q : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hDC (by positivity)
      _ = 48 * (n : ℝ) * (R_disk : ℝ) * (∑ q ∈ Finset.Icc (RB2 + 1) R_disk, (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
          have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)
          field_simp [hqPos.ne']; ring
      _ ≤ 48 * (n : ℝ) * (R_disk : ℝ) * (1 + Real.log (n : ℝ)) := by
          have hSub : Finset.Icc (RB2 + 1) R_disk ⊆ Finset.Icc 1 n := fun q hq => by
            have := Finset.mem_Icc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact mul_le_mul_of_nonneg_left
            (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
              (harmonic_sum_bounds (by omega : 1 ≤ n)).2) (by positivity)
  calc ∑ v ∈ B₃, _
      ≤ ∑ _v ∈ B₃, (48 * (n : ℝ) * (R_disk : ℝ) * (1 + Real.log (n : ℝ))) := Finset.sum_le_sum hPerV
    _ = 48 * (B₃.card : ℝ) * (n : ℝ) * (R_disk : ℝ) * (1 + Real.log (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Helper: 1D character sum over ANY contiguous integer interval `Finset.Icc a b` has norm `≤ D₀`
    whenever `D₀ ∤ sDot`! -/
lemma norm_char_sum_Icc_le {D₀ : ℕ} (hD₀ : 0 < D₀) {sDot : ℤ} (hnd : ¬ ((D₀ : ℤ) ∣ sDot))
    (a b : ℤ) :
    ‖∑ k ∈ Finset.Icc a b, Complex.exp ((2 * Real.pi * ((sDot * k : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I)‖ ≤
      (D₀ : ℝ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  · set N := (b - a + 1).toNat
    have hRe : (∑ k ∈ Finset.Icc a b, Complex.exp ((2 * Real.pi * ((sDot * k : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I)) =
        Complex.exp ((2 * Real.pi * ((sDot * a : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) *
          ∑ j ∈ Finset.range N, Complex.exp ((2 * Real.pi * ((sDot * (j : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ hEq; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega
      · intro j hj; have := Finset.mem_range.mp hj
        exact ⟨a + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hka : a ≤ k := (Finset.mem_Icc.mp hk).1
        rw [← Complex.exp_add]; congr 1
        have hEq : a + ((k - a).toNat : ℤ) = k := by omega
        have hCast : ((sDot * a : ℤ) : ℝ) + ((sDot * ((k - a).toNat : ℤ) : ℤ) : ℝ) = ((sDot * k : ℤ) : ℝ) := by
          push_cast; rw [← mul_add]; congr 1; exact_mod_cast hEq
        rw [← add_mul, ← Complex.ofReal_add]
        congr 1; congr 1
        rw [← hCast]; ring
    rw [hRe, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    -- Split `range N` into `N / D₀` complete blocks of length `D₀` (each summing to `0`) plus `N % D₀ < D₀`!
    set q := N / D₀
    set r := N % D₀
    have hN : q * D₀ + r = N := by rw [mul_comm]; exact Nat.div_add_mod N D₀
    have hr : r < D₀ := Nat.mod_lt N hD₀
    have hBlocks : ∀ m : ℕ,
        (∑ j ∈ Finset.range (m * D₀),
          Complex.exp ((2 * Real.pi * ((sDot * (j : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I)) = 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        have hShift : ∀ x : ℕ,
            Complex.exp ((2 * Real.pi * ((sDot * ((m * D₀ + x : ℕ) : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) =
            Complex.exp ((2 * Real.pi * ((sDot * (x : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) := fun x => by
          have hArg : (((2 * Real.pi * ((sDot * ((m * D₀ + x : ℕ) : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
              (((2 * Real.pi * ((sDot * (x : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) +
              ((sDot * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            have hDne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
            push_cast; field_simp [hDne]; ring
          rw [hArg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        simp_rw [hShift]
        exact char_sum_range_eq_zero hD₀ hnd
    rw [← hN, Finset.sum_range_add, hBlocks q, zero_add]
    calc ‖∑ x ∈ Finset.range r, _‖
        ≤ ∑ x ∈ Finset.range r, ‖Complex.exp _‖ := norm_sum_le _ _
      _ = (r : ℝ) := by simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (D₀ : ℝ) := by exact_mod_cast hr.le

private lemma int_linear_between_of_endpoints {base step kMin k kMax lo hi : ℤ}
    (hLo : kMin ≤ k) (hHi : k ≤ kMax)
    (ha1 : lo ≤ base + kMin * step) (ha2 : base + kMin * step < hi)
    (hb1 : lo ≤ base + kMax * step) (hb2 : base + kMax * step < hi) :
    lo ≤ base + k * step ∧ base + k * step < hi := by
  rcases le_total 0 step with hs | hs
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 800000 in
/-- **Range-1 Non-Resonant Bound (`band3_range1_nonres_sum_le`)**:
    For ANY `n ≥ 2`, `0 < M_dir`, `1 ≤ RB2`, `1 ≤ m`, `0 < D₀`, `a : NonTrivCharIdx D₀`, `R_2 ≤ n`,
    and ANY `c₁, c₂`, `B₃ : MicroSubCell R0 m` (inside box of side `L₃ = n / m + 1`),
    summing over all `w ∈ C₂` of the norm of the complex character sum over all Band-3 triples
    `(p, w, v) ∈ C₁ × {w} × B₃` with primitive `e = primVec(v - w)` satisfying `RB2 < rInfVec e ≤ R_2`
    and `¬ (D₀ ∣ a · e)` is bounded by:
    ```
      ≤ 288 * D₀ * n² * (n / m + 1) * R_2 + 144 * D₀ * n² * (1 + ln n) + 24 * |B₃| * n * R_2!
    ``` -/
theorem band3_range1_nonres_sum_le {n R0 M_dir RB2 m D₀ R_2 : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hm1 : 1 ≤ m) (hD₀ : 0 < D₀) (hR2n : R_2 ≤ n)
    (a : NonTrivCharIdx D₀) (c₁ c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let C₁ := paperRefinedCellPts hn R0 M_dir c₁
    let C₂ := paperRefinedCellPts hn R0 M_dir c₂
    let B := microSubCellPts hn R0 M_dir hm1 B₃
    (∑ w ∈ C₂,
      ‖∑ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
          pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
          let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
          RB2 < rInfVec e ∧ rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * e.1 + (a.1.2 : ℤ) * e.2))),
        addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
          ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖) ≤
      288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * ((n / m + 1 : ℕ) : ℝ) * (R_2 : ℝ) +
      144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) +
      24 * (B.card : ℝ) * (n : ℝ) * (R_2 : ℝ) := by
  intro hn C₁ C₂ B
  obtain ⟨u₀, v₀, L₁, L₂, bands, _, _, hL1, hL2, hBIff⟩ := microSubCellPts_eq_linearBands hn hM hm1 B₃
  set L3 : ℕ := n / m + 1
  -- Canonical half-plane of non-resonant primitive directions with `RB2 < q ≤ R_2`!
  let dirsOf : ℕ → Finset (ℤ × ℤ) := fun q =>
    (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d =>
      IsPrimitiveVec d ∧ rInfVec d = q ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * d.1 + (a.1.2 : ℤ) * d.2))
  let U := (Finset.Icc (RB2 + 1) R_2).biUnion dirsOf
  -- For fixed `w` and `d ∈ U`, split the sum by `primVec(v - w) = d` (so `v = w + k₃ d` with `k₃ ≥ 1`!),
  -- then apply triangle inequality over `d ∈ U` and swap `∑ w ∈ C₂` inside `∑ d ∈ U`!
  have hSplitW : ∀ w ∈ C₂,
      ‖∑ pv ∈ (C₁ ×ˢ B).filter (fun pv =>
          pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
          let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
          RB2 < rInfVec e ∧ rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * e.1 + (a.1.2 : ℤ) * e.2))),
        addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
          ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤
      ∑ d ∈ U,
        ‖∑ pv ∈ ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d),
          addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
            ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ := by
    intro w _
    let Fw := (C₁ ×ˢ B).filter (fun pv =>
      pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
      let e := primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
      RB2 < rInfVec e ∧ rInfVec e ≤ R_2 ∧ ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * e.1 + (a.1.2 : ℤ) * e.2)))
    have hMap : ∀ pv ∈ Fw, primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) ∈ U := by
      intro pv hpv
      rcases Finset.mem_filter.mp hpv with ⟨_, _, hvw, _, _, hgt, hle, hnd⟩
      set dv : ℤ × ℤ := ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
      have hdvNe : dv ≠ (0, 0) := fun h0 => hvw (Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp only [dv] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp only [dv] at this; omega)))
      refine Finset.mem_biUnion.mpr ⟨rInfVec (primVec dv), Finset.mem_Icc.mpr ⟨by omega, hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩,
          isPrimitiveVec_primVec hdvNe, rfl, hnd⟩⟩ <;> (unfold rInfVec; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hMap]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd => ?_)
    have hFiltEq : Fw.filter (fun pv => primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d) =
        (C₁ ×ˢ B).filter (fun pv =>
          pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
          primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d) := by
      rcases Finset.mem_biUnion.mp hd with ⟨q, hq, hdq⟩
      rcases Finset.mem_filter.mp hdq with ⟨_, _, hRq, hnd⟩
      have hq1 := (Finset.mem_Icc.mp hq).1; have hq2 := (Finset.mem_Icc.mp hq).2
      ext pv; simp only [Fw, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, _⟩, hEq⟩; exact ⟨h1, h2, h3, h4, h5, hEq⟩
      · rintro ⟨h1, h2, h3, h4, h5, hEq⟩
        exact ⟨⟨h1, h2, h3, h4, h5, by rw [hEq, hRq]; omega, by rw [hEq, hRq]; exact hq2, by rwa [hEq]⟩, hEq⟩
    rw [hFiltEq]
  -- Now bound each `d ∈ dirsOf q` summed over `w ∈ C₂`!
  have hPerD : ∀ q ∈ Finset.Icc (RB2 + 1) R_2, ∀ d ∈ dirsOf q,
      (∑ w ∈ C₂,
        ‖∑ pv ∈ ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d),
          addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
            ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖) ≤
        (2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
        (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) := by
    intro q hq d hd
    have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hqn : q ≤ n := le_trans (Finset.mem_Icc.mp hq).2 hR2n
    have hPrim : IsPrimitiveVec d := (Finset.mem_filter.mp hd).2.1
    have hRq : rInfVec d = q := (Finset.mem_filter.mp hd).2.2.1
    have hnd : ¬ ((D₀ : ℤ) ∣ ((a.1.1 : ℤ) * d.1 + (a.1.2 : ℤ) * d.2)) := (Finset.mem_filter.mp hd).2.2.2
    -- Intercept `c(u) = d.2 * u.1 - d.1 * u.2` partitions `C₂` into lines in direction `d` that hit `B`!
    let cInt : (Fin n × Fin n) → ℤ := fun u => d.2 * (u.1.1 : ℤ) - d.1 * (u.2.1 : ℤ)
    let hitC : Finset ℤ := B.image cInt
    have hHitCCard : (hitC.card : ℝ) ≤ 2 * (q : ℝ) * (L3 : ℝ) + 1 := by
      set c₀ : ℤ := d.2 * (u₀ : ℤ) - d.1 * (v₀ : ℤ)
      set loC : ℤ := c₀ + min 0 (d.2 * (L3 : ℤ)) + min 0 ((-d.1) * (L3 : ℤ))
      set hiC : ℤ := c₀ + max 0 (d.2 * (L3 : ℤ)) + max 0 ((-d.1) * (L3 : ℤ))
      have hSub : hitC ⊆ Finset.Icc loC hiC := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨v, hvB, rfl⟩
        have hvI := (hBIff v).mp hvB
        have hx0 : (0 : ℤ) ≤ (v.1.1 : ℤ) - (u₀ : ℤ) := by omega
        have hxL : (v.1.1 : ℤ) - (u₀ : ℤ) ≤ (L3 : ℤ) := by omega
        have hy0 : (0 : ℤ) ≤ (v.2.1 : ℤ) - (v₀ : ℤ) := by omega
        have hyL : (v.2.1 : ℤ) - (v₀ : ℤ) ≤ (L3 : ℤ) := by omega
        have hEq : cInt v = c₀ + d.2 * ((v.1.1 : ℤ) - (u₀ : ℤ)) + (-d.1) * ((v.2.1 : ℤ) - (v₀ : ℤ)) := by
          dsimp only [cInt, c₀]; ring
        have hTerm : ∀ (coef t : ℤ), 0 ≤ t → t ≤ (L3 : ℤ) →
            min 0 (coef * (L3 : ℤ)) ≤ coef * t ∧ coef * t ≤ max 0 (coef * (L3 : ℤ)) := fun coef t ht0 htL => by
          rcases le_total 0 coef with hc0 | hc0
          · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; exact ⟨by nlinarith, by nlinarith⟩
          · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; exact ⟨by nlinarith, by nlinarith⟩
        have h1 := hTerm d.2 ((v.1.1 : ℤ) - (u₀ : ℤ)) hx0 hxL
        have h2 := hTerm (-d.1) ((v.2.1 : ℤ) - (v₀ : ℤ)) hy0 hyL
        exact Finset.mem_Icc.mpr ⟨by dsimp only [loC]; linarith, by dsimp only [hiC]; linarith⟩
      have hSpan : hiC - loC ≤ 2 * (q : ℤ) * (L3 : ℤ) := by
        have hDiff : ∀ coef : ℤ, max 0 (coef * (L3 : ℤ)) - min 0 (coef * (L3 : ℤ)) = (coef.natAbs : ℤ) * (L3 : ℤ) := fun coef => by
          rcases le_total 0 coef with hc0 | hc0
          · rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith), sub_zero,
                show (coef.natAbs : ℤ) = coef by omega]
          · rw [max_eq_left (by nlinarith), min_eq_right (by nlinarith), zero_sub,
                show (coef.natAbs : ℤ) = -coef by omega]; ring
        have hd1 : (d.1.natAbs : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show d.1.natAbs ≤ q by rw [← hRq]; exact le_max_left _ _)
        have hd2 : (d.2.natAbs : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show d.2.natAbs ≤ q by rw [← hRq]; exact le_max_right _ _)
        have h1 := hDiff d.2
        have h2 := hDiff (-d.1); rw [Int.natAbs_neg] at h2
        dsimp only [hiC, loC]; nlinarith [Int.natCast_nonneg L3]
      have hNat : hitC.card ≤ 2 * q * L3 + 1 := by
        have h1 := Finset.card_le_card hSub
        rw [Int.card_Icc] at h1
        have hLoHi : loC ≤ hiC := by
          dsimp only [loC, hiC]
          linarith [min_le_max (a := (0 : ℤ)) (b := d.2 * (L3 : ℤ)),
                    min_le_max (a := (0 : ℤ)) (b := (-d.1) * (L3 : ℤ))]
        have hSpan' : hiC + 1 - loC ≤ ((2 * q * L3 + 1 : ℕ) : ℤ) := by push_cast; linarith
        omega
      exact_mod_cast hNat
    -- Every `w ∈ C₂` with nonempty inner sum must have `cInt w ∈ hitC`!
    let C2hit := C₂.filter fun w => cInt w ∈ hitC
    have hSubC2 : (∑ w ∈ C₂,
        ‖∑ pv ∈ ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d),
          addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
            ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖) =
        ∑ w ∈ C2hit,
        ‖∑ pv ∈ ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d),
          addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
            ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w hwC2 hwNot => ?_
      have hEmp : ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro pv hpv ⟨_, _, _, _, hEqD⟩
        apply hwNot; refine Finset.mem_filter.mpr ⟨hwC2, ?_⟩
        have hvB : pv.2 ∈ B := (Finset.mem_product.mp hpv).2
        have hMul := mul_primVec_eq ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))
        rw [hEqD] at hMul
        have h1 := congrArg Prod.fst hMul; have h2 := congrArg Prod.snd hMul
        have hEqC : cInt w = cInt pv.2 := by dsimp only [cInt]; linear_combination d.2 * h1 - d.1 * h2
        rw [hEqC]; exact Finset.mem_image_of_mem _ hvB
      rw [hEmp, Finset.sum_empty, norm_zero]
    rw [hSubC2]
    have hLine3 : ((2 * (n / q) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := by
      have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hDiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hOne : (1 : ℝ) ≤ (n : ℝ) / (q : ℝ) := (one_le_div hqPos).mpr (by exact_mod_cast hqn)
      push_cast; linarith [show 2 * ((n : ℝ) / (q : ℝ)) + (n : ℝ) / (q : ℝ) = 3 * (n : ℝ) / (q : ℝ) by ring]
    -- For each `w ∈ C2hit`, factor `(C₁ ∩ line(w, d) \ {w}) × B_pos(w, d)` minus diagonal `p = v`!
    let Bpos : (Fin n × Fin n) → Finset (Fin n × Fin n) := fun w =>
      B.filter fun v => v ≠ w ∧ primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = d
    have hPerW : ∀ w ∈ C2hit,
        ‖∑ pv ∈ ((C₁ ×ˢ B).filter fun pv =>
            pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
            primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d),
          addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ))
            ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤
        (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) + ((Bpos w).card : ℝ) := by
      intro w _
      let Pline : Finset (Fin n × Fin n) :=
        C₁.filter fun p => p ≠ w ∧ det2 d ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0
      let Fw := (C₁ ×ˢ B).filter fun pv =>
        pv.2 ≠ pv.1 ∧ pv.2 ≠ w ∧ pv.1 ≠ w ∧ Collinear (toZ pv.2) (toZ pv.1) (toZ w) ∧
        primVec ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)) = d
      let Diag : Finset ((Fin n × Fin n) × (Fin n × Fin n)) := (Pline ×ˢ Bpos w).filter fun pv => pv.1 = pv.2
      have hPart : Fw = (Pline ×ˢ Bpos w).filter fun pv => pv.1 ≠ pv.2 := by
        ext ⟨p, v⟩
        simp only [Fw, Pline, Bpos, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hpC1, hvB⟩, hvp, hvw, hpw, hCol, hEqD⟩
          have hdvNe : ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) ≠ (0, 0) := fun h0 =>
            hvw (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega))
              (Fin.ext (by have := congrArg Prod.snd h0; omega)))
          have hDet : det2 d ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
            have hC := (collinear_iff_det2_eq_zero _ _ _).mp (by unfold Collinear at hCol ⊢; linarith : Collinear (toZ w) (toZ v) (toZ p))
            change det2 ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 at hC
            rw [← mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)), hEqD, det2_smul_left] at hC
            exact (mul_eq_zero.mp hC).resolve_left (by exact_mod_cast (gcdVec_pos_of_ne_zero hdvNe).ne')
          exact ⟨⟨⟨hpC1, hpw, hDet⟩, ⟨hvB, hvw, hEqD⟩⟩, hvp.symm⟩
        · rintro ⟨⟨⟨hpC1, hpw, hDet⟩, ⟨hvB, hvw, hEqD⟩⟩, hpv⟩
          refine ⟨⟨hpC1, hvB⟩, hpv.symm, hvw, hpw, ?_, hEqD⟩
          have hC : det2 ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) ((p.1.1 : ℤ) - (w.1.1 : ℤ), (p.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := by
            rw [← mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)), hEqD, det2_smul_left, hDet, mul_zero]
          have hCol' := (collinear_iff_det2_eq_zero (toZ w) (toZ v) (toZ p)).mpr hC
          unfold Collinear at hCol' ⊢; linarith
      have hSplitDiag : (∑ pv ∈ Fw, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) =
          ((Pline.card : ℂ) * ∑ v ∈ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) -
          (∑ pv ∈ Diag, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) := by
        have hTot : (∑ pv ∈ Pline ×ˢ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) =
            (∑ pv ∈ Fw, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) +
            (∑ pv ∈ Diag, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) := by
          rw [hPart, add_comm]
          exact (Finset.sum_filter_add_sum_filter_not (Pline ×ˢ Bpos w) (fun pv => pv.1 = pv.2) _).symm
        have hProd : (∑ pv ∈ Pline ×ˢ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))) =
            (Pline.card : ℂ) * ∑ v ∈ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) := by
          rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
        rw [hProd] at hTot; linear_combination -hTot
      -- Bound `‖∑ v ∈ Bpos w, addChar2D ...‖ ≤ D₀` via convexity (`Bpos w` maps bijectively to `Icc aK bK`)!
      have hCharPos : ‖∑ v ∈ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤ (D₀ : ℝ) := by
        let Kset : Finset ℤ := (Bpos w).image fun v => (gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ)
        have hSumK : (∑ v ∈ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) =
            ∑ k ∈ Kset, Complex.exp ((2 * Real.pi * ((((a.1.1 : ℤ) * d.1 + (a.1.2 : ℤ) * d.2) * k : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) * Complex.I) := by
          refine Finset.sum_bij (fun v _ => (gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ)) ?_ ?_ ?_ ?_
          · intro v hv; exact Finset.mem_image_of_mem _ hv
          · intro v₁ hv₁ v₂ hv₂ hEq
            have h1 := mul_primVec_eq ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ))
            have h2 := mul_primVec_eq ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ))
            rw [(Finset.mem_filter.mp hv₁).2.2] at h1; rw [(Finset.mem_filter.mp hv₂).2.2] at h2
            rw [hEq] at h1
            have h12 : ((v₁.1.1 : ℤ) - (w.1.1 : ℤ), (v₁.2.1 : ℤ) - (w.2.1 : ℤ)) =
                ((v₂.1.1 : ℤ) - (w.1.1 : ℤ), (v₂.2.1 : ℤ) - (w.2.1 : ℤ)) := h1.symm.trans h2
            exact Prod.ext (Fin.ext (by have := congrArg Prod.fst h12; omega))
              (Fin.ext (by have := congrArg Prod.snd h12; omega))
          · intro k hk; rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
          · intro v hv
            have hM := mul_primVec_eq ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))
            rw [(Finset.mem_filter.mp hv).2.2] at hM
            have h1 := congrArg Prod.fst hM; have h2 := congrArg Prod.snd hM
            unfold addChar2D; congr 1; congr 1; congr 1
            rw [← h1, ← h2]; push_cast; ring
        rw [hSumK]
        by_cases hKEmp : Kset = ∅
        · rw [hKEmp, Finset.sum_empty, norm_zero]; positivity
        · have hKNe : Kset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKEmp
          set kMin := Kset.min' hKNe
          set kMax := Kset.max' hKNe
          have hKeq : Kset = Finset.Icc kMin kMax := by
            ext k
            constructor
            · intro hk; exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
            · intro hk
              rcases Finset.mem_Icc.mp hk with ⟨hLo, hHi⟩
              rcases Finset.mem_image.mp (Finset.min'_mem Kset hKNe) with ⟨va, hva, hka⟩
              rcases Finset.mem_image.mp (Finset.max'_mem Kset hKNe) with ⟨vb, hvb, hkb⟩
              have hka' : (gcdVec ((va.1.1 : ℤ) - (w.1.1 : ℤ), (va.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ) = kMin := hka
              have hkb' : (gcdVec ((vb.1.1 : ℤ) - (w.1.1 : ℤ), (vb.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ) = kMax := hkb
              have hvaB := (Finset.mem_filter.mp hva).1; have hvbB := (Finset.mem_filter.mp hvb).1
              have hvaI := (hBIff va).mp hvaB; have hvbI := (hBIff vb).mp hvbB
              have hMa := mul_primVec_eq ((va.1.1 : ℤ) - (w.1.1 : ℤ), (va.2.1 : ℤ) - (w.2.1 : ℤ))
              have hMb := mul_primVec_eq ((vb.1.1 : ℤ) - (w.1.1 : ℤ), (vb.2.1 : ℤ) - (w.2.1 : ℤ))
              rw [(Finset.mem_filter.mp hva).2.2, hka'] at hMa
              rw [(Finset.mem_filter.mp hvb).2.2, hkb'] at hMb
              have hkaPos : 0 < kMin := by
                rw [← hka']; exact Int.natCast_pos.mpr (gcdVec_pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp hva).2.1
                  (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; omega)) (Fin.ext (by have := congrArg Prod.snd h0; omega)))))
              have hkPos : 0 < k := by omega
              have hMa1 := congrArg Prod.fst hMa; have hMa2 := congrArg Prod.snd hMa
              have hMb1 := congrArg Prod.fst hMb; have hMb2 := congrArg Prod.snd hMb
              have hLin : ∀ (c1 c2 : ℤ) (lo hi : ℤ),
                  lo ≤ c1 * (va.1.1 : ℤ) + c2 * (va.2.1 : ℤ) → c1 * (va.1.1 : ℤ) + c2 * (va.2.1 : ℤ) < hi →
                  lo ≤ c1 * (vb.1.1 : ℤ) + c2 * (vb.2.1 : ℤ) → c1 * (vb.1.1 : ℤ) + c2 * (vb.2.1 : ℤ) < hi →
                  lo ≤ c1 * ((w.1.1 : ℤ) + k * d.1) + c2 * ((w.2.1 : ℤ) + k * d.2) ∧
                  c1 * ((w.1.1 : ℤ) + k * d.1) + c2 * ((w.2.1 : ℤ) + k * d.2) < hi := fun c1 c2 lo hi l1 h1 l2 h2 => by
                have ea : c1 * (va.1.1 : ℤ) + c2 * (va.2.1 : ℤ) = c1 * (w.1.1 : ℤ) + c2 * (w.2.1 : ℤ) + kMin * (c1 * d.1 + c2 * d.2) := by
                  linear_combination -c1 * hMa1 - c2 * hMa2
                have eb : c1 * (vb.1.1 : ℤ) + c2 * (vb.2.1 : ℤ) = c1 * (w.1.1 : ℤ) + c2 * (w.2.1 : ℤ) + kMax * (c1 * d.1 + c2 * d.2) := by
                  linear_combination -c1 * hMb1 - c2 * hMb2
                have ek : c1 * ((w.1.1 : ℤ) + k * d.1) + c2 * ((w.2.1 : ℤ) + k * d.2) =
                    c1 * (w.1.1 : ℤ) + c2 * (w.2.1 : ℤ) + k * (c1 * d.1 + c2 * d.2) := by ring
                rw [ek]; rw [ea] at l1 h1; rw [eb] at l2 h2
                exact int_linear_between_of_endpoints hLo hHi l1 h1 l2 h2
              have hxB := hLin 1 0 (u₀ : ℤ) ((u₀ + L₁ : ℕ) : ℤ) (by omega) (by omega) (by omega) (by omega)
              have hyB := hLin 0 1 (v₀ : ℤ) ((v₀ + L₂ : ℕ) : ℤ) (by omega) (by omega) (by omega) (by omega)
              have hxn : 0 ≤ (w.1.1 : ℤ) + k * d.1 ∧ (w.1.1 : ℤ) + k * d.1 < (n : ℤ) := by
                have hvaN : (va.1.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr va.1.2
                have hvbN : (vb.1.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr vb.1.2
                have := hLin 1 0 0 (n : ℤ) (by omega) (by omega) (by omega) (by omega)
                omega
              have hyn : 0 ≤ (w.2.1 : ℤ) + k * d.2 ∧ (w.2.1 : ℤ) + k * d.2 < (n : ℤ) := by
                have hvaN : (va.2.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr va.2.2
                have hvbN : (vb.2.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr vb.2.2
                have := hLin 0 1 0 (n : ℤ) (by omega) (by omega) (by omega) (by omega)
                omega
              let v : Fin n × Fin n := (⟨((w.1.1 : ℤ) + k * d.1).toNat, (Int.toNat_lt hxn.1).mpr hxn.2⟩,
                ⟨((w.2.1 : ℤ) + k * d.2).toNat, (Int.toNat_lt hyn.1).mpr hyn.2⟩)
              have hv1 : (v.1.1 : ℤ) = (w.1.1 : ℤ) + k * d.1 := Int.toNat_of_nonneg hxn.1
              have hv2 : (v.2.1 : ℤ) = (w.2.1 : ℤ) + k * d.2 := Int.toNat_of_nonneg hyn.1
              have hvInB : v ∈ B := (hBIff v).mpr ⟨by omega, by omega, by omega, by omega, fun i => by
                have haI := hvaI.2.2.2.2 i; have hbI := hvbI.2.2.2.2 i
                unfold LinearBand.memZ at haI hbI ⊢; rw [hv1, hv2]
                exact hLin (bands i).α (bands i).β (bands i).lo (bands i).hi haI.1 haI.2 hbI.1 hbI.2⟩
              have hDiffEq : ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = (k * d.1, k * d.2) :=
                Prod.ext (by linarith) (by linarith)
              have hGcdV : gcdVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = k.natAbs := by
                rw [hDiffEq]; unfold gcdVec; unfold IsPrimitiveVec at hPrim
                simp only [Int.natAbs_mul, Nat.gcd_mul_left, hPrim, mul_one]
              have hPrimV : primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = d := by
                unfold primVec; rw [hGcdV, hDiffEq, show (k.natAbs : ℤ) = k by omega]
                exact Prod.ext (Int.mul_ediv_cancel_left _ hkPos.ne') (Int.mul_ediv_cancel_left _ hkPos.ne')
              have hvNeW : v ≠ w := fun hEq => by
                have h0 : rInfVec (k * d.1, k * d.2) = 0 := by rw [← hDiffEq, hEq]; unfold rInfVec; simp
                have hPos : 0 < rInfVec (k * d.1, k * d.2) := by
                  unfold rInfVec; simp only [Int.natAbs_mul, Nat.mul_max_mul_left]
                  have : rInfVec d = q := hRq; unfold rInfVec at this; rw [this]
                  exact Nat.mul_pos (by omega) hq1
                omega
              exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvInB, hvNeW, hPrimV⟩, by rw [hGcdV]; omega⟩
          rw [hKeq]
          exact norm_char_sum_Icc_le hD₀ hnd kMin kMax
      have hPlineLe : (Pline.card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := by
        have hSub : Pline ⊆ Finset.univ.filter fun u : Fin n × Fin n =>
            det2 d ((u.1.1 : ℤ) - (w.1.1 : ℤ), (u.2.1 : ℤ) - (w.2.1 : ℤ)) = 0 := fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
        have hNatP : Pline.card ≤ 2 * (n / q) + 1 :=
          le_trans (Finset.card_le_card hSub) (card_line_pts_through_pt_dir_le hq1 w hPrim hRq)
        exact le_trans (Nat.cast_le.mpr hNatP) hLine3
      have hDiagLe : ‖∑ pv ∈ Diag, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤
          ((Bpos w).card : ℝ) := by
        have hCardDiag : Diag.card ≤ (Bpos w).card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun pv hpv => (Finset.mem_product.mp (Finset.mem_filter.mp hpv).1).2) ?_
          intro x hx y hy h2
          exact Prod.ext (((Finset.mem_filter.mp hx).2.trans h2).trans (Finset.mem_filter.mp hy).2.symm) h2
        calc _ ≤ ∑ _pv ∈ Diag, (1 : ℝ) := le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => by rw [addChar2D_norm])
          _ = (Diag.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((Bpos w).card : ℝ) := by exact_mod_cast hCardDiag
      rw [hSplitDiag]
      have hTri := norm_sub_le
        ((Pline.card : ℂ) * ∑ v ∈ Bpos w, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)))
        (∑ pv ∈ Diag, addChar2D D₀ ((a.1.1 : ℤ), (a.1.2 : ℤ)) ((pv.2.1.1 : ℤ) - (w.1.1 : ℤ), (pv.2.2.1 : ℤ) - (w.2.1 : ℤ)))
      rw [norm_mul, Complex.norm_natCast] at hTri
      have hMulLe := mul_le_mul hPlineLe hCharPos (norm_nonneg _) (by positivity)
      linarith
    -- Bound `C2hit.card ≤ hitC.card * (3 * n / q)` AND `∑ w ∈ C2hit, (Bpos w).card ≤ B.card * (3 * n / q)`!
    have hC2hitCard : (C2hit.card : ℝ) ≤ (2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) := by
      have hFibC : C2hit.card = ∑ c ∈ hitC, (C2hit.filter fun w => cInt w = c).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := cInt) (fun w hw => (Finset.mem_filter.mp hw).2)]
        refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
      have hPerC : ∀ c ∈ hitC, ((C2hit.filter fun w => cInt w = c).card : ℝ) ≤ 3 * (n : ℝ) / (q : ℝ) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
        have hSub : C2hit.filter (fun w => cInt w = cInt v) ⊆ Finset.univ.filter fun u : Fin n × Fin n =>
            det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
          intro u hu; have hEq := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          unfold det2; dsimp only [cInt] at hEq; linarith
        have hNatC := le_trans (Finset.card_le_card hSub) (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)
        exact le_trans (Nat.cast_le.mpr hNatC) hLine3
      rw [hFibC, Nat.cast_sum]
      calc ∑ c ∈ hitC, _ ≤ ∑ _c ∈ hitC, (3 * (n : ℝ) / (q : ℝ)) := Finset.sum_le_sum hPerC
        _ = (hitC.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_right hHitCCard (by positivity)
    have hSumBpos : (∑ w ∈ C2hit, ((Bpos w).card : ℝ)) ≤ (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) := by
      have hSwap : (∑ w ∈ C2hit, (Bpos w).card) =
          ∑ v ∈ B, (C2hit.filter fun w => v ≠ w ∧ primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = d).card := by
        dsimp only [Bpos]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      rw [← Nat.cast_sum, hSwap, Nat.cast_sum]
      calc ∑ v ∈ B, _ ≤ ∑ _v ∈ B, (3 * (n : ℝ) / (q : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hSub : C2hit.filter (fun w => v ≠ w ∧ primVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = d) ⊆
                Finset.univ.filter fun u : Fin n × Fin n => det2 d ((u.1.1 : ℤ) - (v.1.1 : ℤ), (u.2.1 : ℤ) - (v.2.1 : ℤ)) = 0 := by
              intro u hu; have hEq := (Finset.mem_filter.mp hu).2.2
              have hM := mul_primVec_eq ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))
              rw [hEq] at hM; have h1 := congrArg Prod.fst hM; have h2 := congrArg Prod.snd hM
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              unfold det2; linear_combination -d.2 * h1 + d.1 * h2
            have hNatB := le_trans (Finset.card_le_card hSub) (card_line_pts_through_pt_dir_le hq1 v hPrim hRq)
            exact le_trans (Nat.cast_le.mpr hNatB) hLine3
        _ = (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ w ∈ C2hit, _
        ≤ ∑ w ∈ C2hit, ((3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) + ((Bpos w).card : ℝ)) := Finset.sum_le_sum hPerW
      _ = (C2hit.card : ℝ) * ((3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ)) + ∑ w ∈ C2hit, ((Bpos w).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ))) * ((3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ)) +
          (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hC2hitCard (by positivity)) hSumBpos
      _ = (2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
          (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ)) := by ring
  -- Combine `hSplitW` and `hPerD` over `q ∈ Icc (RB2 + 1) R_2`!
  have hDisj : ((Finset.Icc (RB2 + 1) R_2 : Finset ℕ) : Set ℕ).PairwiseDisjoint dirsOf := by
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
  calc ∑ w ∈ C₂, _
      ≤ ∑ w ∈ C₂, ∑ d ∈ U, _ := Finset.sum_le_sum hSplitW
    _ = ∑ d ∈ U, ∑ w ∈ C₂, _ := Finset.sum_comm
    _ = ∑ q ∈ Finset.Icc (RB2 + 1) R_2, ∑ d ∈ dirsOf q, ∑ w ∈ C₂, _ := Finset.sum_biUnion hDisj
    _ ≤ ∑ q ∈ Finset.Icc (RB2 + 1) R_2,
          (8 * (q : ℝ)) * ((2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
            (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
        have hDC : ((dirsOf q).card : ℝ) ≤ 8 * (q : ℝ) := by
          have hSub : dirsOf q ⊆ (Finset.Icc (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Icc (-(q : ℤ)) (q : ℤ)).filter fun d => rInfVec d = q :=
            fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.2.1⟩
          exact_mod_cast le_trans (Finset.card_le_card hSub) (card_vecs_rInfVec_eq_le hq1)
        calc ∑ d ∈ dirsOf q, _
            ≤ ∑ _d ∈ dirsOf q, ((2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
                (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ))) := Finset.sum_le_sum (hPerD q hq)
          _ = ((dirsOf q).card : ℝ) * ((2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
                (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (8 * (q : ℝ)) * ((2 * (q : ℝ) * (L3 : ℝ) + 1) * (3 * (n : ℝ) / (q : ℝ)) * (3 * (n : ℝ) / (q : ℝ)) * (D₀ : ℝ) +
                (B.card : ℝ) * (3 * (n : ℝ) / (q : ℝ))) := mul_le_mul_of_nonneg_right hDC (by positivity)
    _ = 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) +
        72 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (∑ q ∈ Finset.Icc (RB2 + 1) R_2, (1 : ℝ) / (q : ℝ)) +
        24 * (B.card : ℝ) * (n : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) := by
        rw [Finset.mul_sum,
            show 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) =
              ∑ _q ∈ Finset.Icc (RB2 + 1) R_2, (144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ)) by
                rw [Finset.sum_const, nsmul_eq_mul]; ring,
            show 24 * (B.card : ℝ) * (n : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) =
              ∑ _q ∈ Finset.Icc (RB2 + 1) R_2, (24 * (B.card : ℝ) * (n : ℝ)) by
                rw [Finset.sum_const, nsmul_eq_mul]; ring,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)
        field_simp [hqPos.ne']; ring
    _ ≤ 288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (R_2 : ℝ) +
        144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) +
        24 * (B.card : ℝ) * (n : ℝ) * (R_2 : ℝ) := by
        have hCardLe : (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) ≤ (R_2 : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (RB2 + 1) R_2).card ≤ R_2)
        have hHarmLe : (∑ q ∈ Finset.Icc (RB2 + 1) R_2, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
          have hSub : Finset.Icc (RB2 + 1) R_2 ⊆ Finset.Icc 1 n := fun q hq => by
            have := Finset.mem_Icc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
            (harmonic_sum_bounds (by omega : 1 ≤ n)).2
        have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have h1 : 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) ≤
            288 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (R_2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hCardLe (by positivity : (0 : ℝ) ≤ 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ))
          linarith [show (0 : ℝ) ≤ 144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (L3 : ℝ) * (R_2 : ℝ) by positivity]
        have h2 : 72 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (∑ q ∈ Finset.Icc (RB2 + 1) R_2, (1 : ℝ) / (q : ℝ)) ≤
            144 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hHarmLe (by positivity : (0 : ℝ) ≤ 72 * (D₀ : ℝ) * ((n : ℝ) ^ 2))
          linarith [show (0 : ℝ) ≤ 72 * (D₀ : ℝ) * ((n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) by positivity]
        have h3 : 24 * (B.card : ℝ) * (n : ℝ) * (((Finset.Icc (RB2 + 1) R_2).card : ℕ) : ℝ) ≤
            24 * (B.card : ℝ) * (n : ℝ) * (R_2 : ℝ) :=
          mul_le_mul_of_nonneg_left hCardLe (by positivity)
        linarith

/-! ### 4. Discrete `(M)`-Grid Translate Comparison & Full Möbius Box Bounds -/

/-- Points of `B ⊆ Fin n × Fin n` lying on the `M`-spaced integer subgrid `r + M * ℤ²`. -/
def gridSubPts {n : ℕ} (B : Finset (Fin n × Fin n)) (M : ℕ) (r : ℤ × ℤ) : Finset (Fin n × Fin n) :=
  B.filter fun p => (M : ℤ) ∣ ((p.1.1 : ℤ) - r.1) ∧ (M : ℤ) ∣ ((p.2.1 : ℤ) - r.2)

/-- Helper: integer multiples of `M` (`M ≥ 1`) inside a half-open interval `[a, a + L)` have cardinality `≤ L / M + 1`. -/
lemma card_grid_coord_le {n M : ℕ} (hM : 0 < M) (a L : ℕ) (r : ℤ) :
    ((Finset.univ : Finset (Fin n)).filter fun x =>
      a ≤ x.1 ∧ x.1 < a + L ∧ (M : ℤ) ∣ ((x.1 : ℤ) - r)).card ≤ L / M + 1 := by
  let F := (Finset.univ : Finset (Fin n)).filter fun x =>
    a ≤ x.1 ∧ x.1 < a + L ∧ (M : ℤ) ∣ ((x.1 : ℤ) - r)
  by_cases hEmp : F = ∅
  · change F.card ≤ _; rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
  · have hNe : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
    let Img := F.image (fun x : Fin n => x.1)
    have hNeI : Img.Nonempty := hNe.image _
    set xmin := Img.min' hNeI
    have hMinMem : xmin ∈ Img := Finset.min'_mem Img hNeI
    rcases Finset.mem_image.mp hMinMem with ⟨x₀, hx₀, hx₀Eq⟩
    have hCardEq : F.card = Img.card := (Finset.card_image_of_injective F (fun _ _ h => Fin.ext h)).symm
    rw [hCardEq]
    refine le_trans (Finset.card_le_card_of_injOn (fun x => (x - xmin) / M) (t := Finset.range (L / M + 1)) ?_ ?_) (by rw [Finset.card_range])
    · intro x hx
      have hxGe : xmin ≤ x := Finset.min'_le Img x hx
      rcases Finset.mem_image.mp hx with ⟨xf, hxf, rfl⟩
      rcases (Finset.mem_filter.mp hxf).2 with ⟨_, h1b, _⟩
      rcases (Finset.mem_filter.mp hx₀).2 with ⟨h0a, _, _⟩
      have hDiffLt : xf.1 - xmin ≤ L := by omega
      have hDiv : (xf.1 - xmin) / M ≤ L / M := Nat.div_le_div_right hDiffLt
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hDiv)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hGe1 : xmin ≤ x₁ := Finset.min'_le Img x₁ hx₁
      have hGe2 : xmin ≤ x₂ := Finset.min'_le Img x₂ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨xf₁, hxf₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨xf₂, hxf₂, rfl⟩
      have hd0 := (Finset.mem_filter.mp hx₀).2.2.2
      have hd1 := (Finset.mem_filter.mp hxf₁).2.2.2
      have hd2 := (Finset.mem_filter.mp hxf₂).2.2.2
      have hDvd1 : M ∣ (xf₁.1 - xmin) := by
        have hZ : (M : ℤ) ∣ (((xf₁.1 - xmin : ℕ) : ℤ)) := by
          rw [Nat.cast_sub hGe1, ← hx₀Eq]
          simpa only [sub_sub_sub_cancel_right] using dvd_sub hd1 hd0
        exact Int.ofNat_dvd.mp hZ
      have hDvd2 : M ∣ (xf₂.1 - xmin) := by
        have hZ : (M : ℤ) ∣ (((xf₂.1 - xmin : ℕ) : ℤ)) := by
          rw [Nat.cast_sub hGe2, ← hx₀Eq]
          simpa only [sub_sub_sub_cancel_right] using dvd_sub hd2 hd0
        exact Int.ofNat_dvd.mp hZ
      have hMul1 := Nat.mul_div_cancel' hDvd1
      have hMul2 := Nat.mul_div_cancel' hDvd2
      dsimp only at hEq
      rw [hEq] at hMul1
      omega

/-- **EXACT DISCRETE `(M)`-GRID TRANSLATE COMPARISON (`gridSubPts_diff_le`)**:
    For ANY box-with-linear-bands set `B = [u₀, u₀+L₁) × [v₀, v₀+L₂) ∩ ⋂_{i < H} bands i` inside
    `Fin n × Fin n`, ANY stride `M ≥ 1`, and ANY TWO grid offsets `r₁, r₂ : ℤ × ℤ` (NO closeness
    assumption needed!):
    ```
      |(gridSubPts B M r₁).card - (gridSubPts B M r₂).card| ≤ (2 + 10 * H) * (max L₁ L₂ / M + 1)!
    ``` -/
theorem gridSubPts_diff_le {n u₀ v₀ L₁ L₂ H M : ℕ} (hM : 0 < M)
    (bands : Fin H → LinearBand)
    (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (r₁ r₂ : ℤ × ℤ) :
    |((gridSubPts B M r₁).card : ℝ) - ((gridSubPts B M r₂).card : ℝ)| ≤
      ((2 + 10 * H : ℕ) : ℝ) * (((max L₁ L₂) / M + 1 : ℕ) : ℝ) := by
  set L := max L₁ L₂
  have hMZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  -- Symmetry: prove one-sided excess `card(r₁) - card(r₂) ≤ (2 + 10 * H) * (L / M + 1)` for ANY `(r₁, r₂)`!
  have hOneSide : ∀ s₁ s₂ : ℤ × ℤ,
      ((gridSubPts B M s₁).card : ℝ) - ((gridSubPts B M s₂).card : ℝ) ≤
        ((2 + 10 * H : ℕ) : ℝ) * ((L / M + 1 : ℕ) : ℝ) := by
    intro s₁ s₂
    set dx : ℤ := Int.emod (s₁.1 - s₂.1) (M : ℤ)
    set dy : ℤ := Int.emod (s₁.2 - s₂.2) (M : ℤ)
    have hdx0 : 0 ≤ dx := Int.emod_nonneg _ hMZ.ne'
    have hdxM : dx < (M : ℤ) := Int.emod_lt_of_pos _ hMZ
    have hdy0 : 0 ≤ dy := Int.emod_nonneg _ hMZ.ne'
    have hdyM : dy < (M : ℤ) := Int.emod_lt_of_pos _ hMZ
    have hDvdX : (M : ℤ) ∣ ((s₁.1 - s₂.1) - dx) := by
      have hdm : dx + (M : ℤ) * ((s₁.1 - s₂.1) / (M : ℤ)) = s₁.1 - s₂.1 := Int.emod_add_mul_ediv (s₁.1 - s₂.1) (M : ℤ)
      exact ⟨(s₁.1 - s₂.1) / (M : ℤ), by linarith⟩
    have hDvdY : (M : ℤ) ∣ ((s₁.2 - s₂.2) - dy) := by
      have hdm : dy + (M : ℤ) * ((s₁.2 - s₂.2) / (M : ℤ)) = s₁.2 - s₂.2 := Int.emod_add_mul_ediv (s₁.2 - s₂.2) (M : ℤ)
      exact ⟨(s₁.2 - s₂.2) / (M : ℤ), by linarith⟩
    let G1 := gridSubPts B M s₁
    let G2 := gridSubPts B M s₂
    let Good := G1.filter fun p =>
      ∃ q ∈ G2, (q.1.1 : ℤ) = (p.1.1 : ℤ) - dx ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) - dy
    have hGoodLe : Good.card ≤ G2.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if h : ∃ q ∈ G2, (q.1.1 : ℤ) = (p.1.1 : ℤ) - dx ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) - dy then h.choose else p)
        ?_ ?_
      · intro p hp; have hEx := (Finset.mem_filter.mp hp).2; dsimp only; rw [dif_pos hEx]; exact hEx.choose_spec.1
      · intro a ha b hb hEq
        have haE := (Finset.mem_filter.mp ha).2; have hbE := (Finset.mem_filter.mp hb).2
        dsimp only at hEq; rw [dif_pos haE, dif_pos hbE] at hEq
        have e1 := congrArg (fun p : Fin n × Fin n => (p.1.1 : ℤ)) hEq
        have e2 := congrArg (fun p : Fin n × Fin n => (p.2.1 : ℤ)) hEq
        have ax := haE.choose_spec.2.1; have ay := haE.choose_spec.2.2
        have bx := hbE.choose_spec.2.1; have by_ := hbE.choose_spec.2.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    -- Every `p ∈ G1 \ Good` falls into: `p.1 < u₀ + M`, OR `p.2 < v₀ + M`, OR one of `2 H` band walls!
    let Bx := G1.filter fun p => p.1.1 < u₀ + M
    let By := G1.filter fun p => p.2.1 < v₀ + M
    let Bwall : Fin H → ℤ → Finset (Fin n × Fin n) := fun i thr =>
      G1.filter fun p => |(bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) - thr| ≤
        2 * ((bands i).normInf : ℤ) * (M : ℤ)
    have hSubBad : G1 \ Good ⊆ Bx ∪ By ∪ (Finset.univ : Finset (Fin H)).biUnion fun i =>
        Bwall i (bands i).lo ∪ Bwall i (bands i).hi := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpG1, hpNotG⟩
      rcases Finset.mem_filter.mp hpG1 with ⟨hpB, hdX, hdY⟩
      rcases (hBIff p).mp hpB with ⟨hpx1, hpx2, hpy1, hpy2, hpBands⟩
      by_cases hbx : p.1.1 < u₀ + M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpG1, hbx⟩))
      · by_cases hby : p.2.1 < v₀ + M
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpG1, hby⟩))
        · let q : Fin n × Fin n := (⟨((p.1.1 : ℤ) - dx).toNat, by have := p.1.2; omega⟩,
            ⟨((p.2.1 : ℤ) - dy).toNat, by have := p.2.2; omega⟩)
          have hq1 : (q.1.1 : ℤ) = (p.1.1 : ℤ) - dx := Int.toNat_of_nonneg (by omega)
          have hq2 : (q.2.1 : ℤ) = (p.2.1 : ℤ) - dy := Int.toNat_of_nonneg (by omega)
          have hqDvdX : (M : ℤ) ∣ ((q.1.1 : ℤ) - s₂.1) := by
            rw [hq1]
            have hEq : (p.1.1 : ℤ) - dx - s₂.1 = ((p.1.1 : ℤ) - s₁.1) + ((s₁.1 - s₂.1) - dx) := by ring
            rw [hEq]; exact dvd_add hdX hDvdX
          have hqDvdY : (M : ℤ) ∣ ((q.2.1 : ℤ) - s₂.2) := by
            rw [hq2]
            have hEq : (p.2.1 : ℤ) - dy - s₂.2 = ((p.2.1 : ℤ) - s₁.2) + ((s₁.2 - s₂.2) - dy) := by ring
            rw [hEq]; exact dvd_add hdY hDvdY
          have hqNotB : q ∉ B := fun hqB => hpNotG (Finset.mem_filter.mpr ⟨hpG1, ⟨q, Finset.mem_filter.mpr ⟨hqB, hqDvdX, hqDvdY⟩, hq1, hq2⟩⟩)
          rw [hBIff q] at hqNotB
          have hFail : ∃ i, ¬ (bands i).memZ ((q.1.1 : ℤ), (q.2.1 : ℤ)) := by
            by_contra hAll; push Not at hAll; exact hqNotB ⟨by omega, by omega, by omega, by omega, hAll⟩
          rcases hFail with ⟨i, hiFail⟩
          have hiP : (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)) := hpBands i
          unfold LinearBand.memZ at hiP hiFail
          dsimp only at hiP hiFail
          rw [hq1, hq2] at hiFail
          have hDelta : |(bands i).α * dx + (bands i).β * dy| ≤ 2 * ((bands i).normInf : ℤ) * (M : ℤ) := by
            have h1 : |(bands i).α * dx| ≤ ((bands i).normInf : ℤ) * (M : ℤ) := by
              rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg hdx0]
              exact mul_le_mul (by exact_mod_cast le_max_left _ _) hdxM.le hdx0 (Int.natCast_nonneg _)
            have h2 : |(bands i).β * dy| ≤ ((bands i).normInf : ℤ) * (M : ℤ) := by
              rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg hdy0]
              exact mul_le_mul (by exact_mod_cast le_max_right _ _) hdyM.le hdy0 (Int.natCast_nonneg _)
            have hTri := abs_add_le ((bands i).α * dx) ((bands i).β * dy)
            linarith
          have hShift : (bands i).α * ((p.1.1 : ℤ) - dx) + (bands i).β * ((p.2.1 : ℤ) - dy) =
              ((bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ)) - ((bands i).α * dx + (bands i).β * dy) := by ring
          rw [hShift] at hiFail
          have hD1 := (abs_le.mp hDelta).1; have hD2 := (abs_le.mp hDelta).2
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
          by_cases hLo : (bands i).lo ≤ (bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) - ((bands i).α * dx + (bands i).β * dy)
          · apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hpG1, abs_le.mpr ⟨by omega, by omega⟩⟩
          · apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨hpG1, abs_le.mpr ⟨by omega, by omega⟩⟩
    -- Bound `Bx.card ≤ L / M + 1`, `By.card ≤ L / M + 1`, and `(Bwall i thr).card ≤ 5 * (L / M + 1)`!
    have hBxLe : Bx.card ≤ L / M + 1 := by
      have hSub : Bx ⊆ ((Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + M ∧ (M : ℤ) ∣ ((x.1 : ℤ) - s₁.1)) ×ˢ
          ((Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + L₂ ∧ (M : ℤ) ∣ ((y.1 : ℤ) - s₁.2)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpG1, hlt⟩
        rcases Finset.mem_filter.mp hpG1 with ⟨hpB, hdX, hdY⟩
        rcases (hBIff p).mp hpB with ⟨hx1, _, hy1, hy2, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hlt, hdX⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2, hdY⟩⟩
      -- Note `x ∈ [u₀, u₀ + M)` with `M ∣ (x - s₁.1)` has AT MOST 1 element!
      have hCard1 : ((Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + M ∧ (M : ℤ) ∣ ((x.1 : ℤ) - s₁.1)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
        have hDvd : (M : ℤ) ∣ ((x.1 : ℤ) - (y.1 : ℤ)) := by
          simpa only [sub_sub_sub_cancel_right] using dvd_sub h1.2.2 h2.2.2
        rcases hDvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkNe
          have hkAbs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hkNe
          have hBig : (M : ℤ) ≤ |(x.1 : ℤ) - (y.1 : ℤ)| := by
            rw [hk, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast]
            nlinarith [show (1 : ℤ) ≤ (k.natAbs : ℤ) by exact_mod_cast hkAbs]
          have hSmall : |(x.1 : ℤ) - (y.1 : ℤ)| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          linarith
        exact Fin.ext (by rw [hk0, mul_zero] at hk; omega)
      have hCardY : ((Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + L₂ ∧ (M : ℤ) ∣ ((y.1 : ℤ) - s₁.2)).card ≤ L / M + 1 :=
        le_trans (card_grid_coord_le hM v₀ L₂ s₁.2) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_right L₁ L₂)) 1)
      have hP : Bx.card ≤ 1 * (L / M + 1) :=
        le_trans (Finset.card_le_card hSub) (by rw [Finset.card_product]; exact Nat.mul_le_mul hCard1 hCardY)
      simpa only [one_mul] using hP
    have hByLe : By.card ≤ L / M + 1 := by
      have hSub : By ⊆ ((Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + L₁ ∧ (M : ℤ) ∣ ((x.1 : ℤ) - s₁.1)) ×ˢ
          ((Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + M ∧ (M : ℤ) ∣ ((y.1 : ℤ) - s₁.2)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpG1, hlt⟩
        rcases Finset.mem_filter.mp hpG1 with ⟨hpB, hdX, hdY⟩
        rcases (hBIff p).mp hpB with ⟨hx1, hx2, hy1, _, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, hdX⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hlt, hdY⟩⟩
      have hCard1 : ((Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + M ∧ (M : ℤ) ∣ ((y.1 : ℤ) - s₁.2)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
        have hDvd : (M : ℤ) ∣ ((x.1 : ℤ) - (y.1 : ℤ)) := by
          simpa only [sub_sub_sub_cancel_right] using dvd_sub h1.2.2 h2.2.2
        rcases hDvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkNe
          have hkAbs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hkNe
          have hBig : (M : ℤ) ≤ |(x.1 : ℤ) - (y.1 : ℤ)| := by
            rw [hk, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast]
            nlinarith [show (1 : ℤ) ≤ (k.natAbs : ℤ) by exact_mod_cast hkAbs]
          have hSmall : |(x.1 : ℤ) - (y.1 : ℤ)| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          linarith
        exact Fin.ext (by rw [hk0, mul_zero] at hk; omega)
      have hCardX : ((Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + L₁ ∧ (M : ℤ) ∣ ((x.1 : ℤ) - s₁.1)).card ≤ L / M + 1 :=
        le_trans (card_grid_coord_le hM u₀ L₁ s₁.1) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_left L₁ L₂)) 1)
      have hP : By.card ≤ (L / M + 1) * 1 :=
        le_trans (Finset.card_le_card hSub) (by rw [Finset.card_product]; exact Nat.mul_le_mul hCardX hCard1)
      simpa only [mul_one] using hP
    have hWallLe : ∀ i : Fin H, ∀ thr : ℤ, (Bwall i thr).card ≤ 5 * (L / M + 1) := by
      intro i thr
      set Mi := (bands i).normInf
      have hMiPos : 0 < Mi := (bands i).normInf_pos
      rcases le_total (bands i).β.natAbs (bands i).α.natAbs with hba | hab
      · have hMα : Mi = (bands i).α.natAbs := max_eq_left hba
        have hαNe : (bands i).α ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hMα; omega
        let Ys := (Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + L₂ ∧ (M : ℤ) ∣ ((y.1 : ℤ) - s₁.2)
        have hMapY : ∀ p ∈ Bwall i thr, p.2 ∈ Ys := fun p hp => by
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hpB, _, hdY⟩
          have hI := (hBIff p).mp hpB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.2.2.1, hI.2.2.2.1, hdY⟩
        have hFib : (Bwall i thr).card = ∑ y ∈ Ys, ((Bwall i thr).filter fun p => p.2 = y).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMapY]
          refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
        have hPerY : ∀ y ∈ Ys, ((Bwall i thr).filter fun p => p.2 = y).card ≤ 5 := by
          intro y _
          let F := (Bwall i thr).filter fun p => p.2 = y
          let G := F.image fun p => ((p.1.1 : ℤ) - s₁.1) / (M : ℤ)
          have hInj : F.card ≤ (G.filter fun g => |((bands i).α * (M : ℤ)) * g -
              (thr - (bands i).α * s₁.1 - (bands i).β * (y.1 : ℤ))| ≤ ((2 * Mi * M : ℕ) : ℤ)).card := by
            refine Finset.card_le_card_of_injOn (fun p => ((p.1.1 : ℤ) - s₁.1) / (M : ℤ)) ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpW, hpy⟩
              rcases Finset.mem_filter.mp hpW with ⟨hpG1, hAbs⟩
              have hdX := (Finset.mem_filter.mp hpG1).2.1
              have hMul : (M : ℤ) * (((p.1.1 : ℤ) - s₁.1) / (M : ℤ)) = (p.1.1 : ℤ) - s₁.1 := Int.mul_ediv_cancel' hdX
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, ?_⟩
              have hEq : ((bands i).α * (M : ℤ)) * (((p.1.1 : ℤ) - s₁.1) / (M : ℤ)) -
                  (thr - (bands i).α * s₁.1 - (bands i).β * (y.1 : ℤ)) =
                  (bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) - thr := by
                rw [hpy]; linear_combination (bands i).α * hMul
              rw [hEq]; push_cast; exact hAbs
            · intro a ha b hb hEq
              have hya := (Finset.mem_filter.mp ha).2; have hyb := (Finset.mem_filter.mp hb).2
              have hda := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2.1
              have hdb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.1
              have h1 := Int.mul_ediv_cancel' hda; have h2 := Int.mul_ediv_cancel' hdb
              dsimp only at hEq; rw [hEq] at h1
              exact Prod.ext (Fin.ext (by omega)) (hya.trans hyb.symm)
          have hBd := card_int_abs_mul_sub_le (c := thr - (bands i).α * s₁.1 - (bands i).β * (y.1 : ℤ)) (mul_ne_zero hαNe hMZ.ne') (2 * Mi * M) G
          have hDen : ((bands i).α * (M : ℤ)).natAbs = Mi * M := by rw [Int.natAbs_mul, Int.natAbs_natCast, hMα]
          have hDiv : (2 * (2 * Mi * M)) / ((bands i).α * (M : ℤ)).natAbs = 4 := by
            rw [hDen, show 2 * (2 * Mi * M) = (Mi * M) * 4 by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hMiPos hM)]
          rw [hDiv] at hBd; exact le_trans hInj hBd
        have hYsLe : Ys.card ≤ L / M + 1 :=
          le_trans (card_grid_coord_le hM v₀ L₂ s₁.2) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_right L₁ L₂)) 1)
        rw [hFib]
        calc ∑ y ∈ Ys, _ ≤ ∑ _y ∈ Ys, 5 := Finset.sum_le_sum hPerY
          _ = Ys.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 5 * (L / M + 1) := by omega
      · have hMβ : Mi = (bands i).β.natAbs := max_eq_right hab
        have hβNe : (bands i).β ≠ 0 := fun h0 => by rw [h0, Int.natAbs_zero] at hMβ; omega
        let Xs := (Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + L₁ ∧ (M : ℤ) ∣ ((x.1 : ℤ) - s₁.1)
        have hMapX : ∀ p ∈ Bwall i thr, p.1 ∈ Xs := fun p hp => by
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hpB, hdX, _⟩
          have hI := (hBIff p).mp hpB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.1, hI.2.1, hdX⟩
        have hFib : (Bwall i thr).card = ∑ x ∈ Xs, ((Bwall i thr).filter fun p => p.1 = x).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMapX]
          refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
        have hPerX : ∀ x ∈ Xs, ((Bwall i thr).filter fun p => p.1 = x).card ≤ 5 := by
          intro x _
          let F := (Bwall i thr).filter fun p => p.1 = x
          let G := F.image fun p => ((p.2.1 : ℤ) - s₁.2) / (M : ℤ)
          have hInj : F.card ≤ (G.filter fun g => |((bands i).β * (M : ℤ)) * g -
              (thr - (bands i).β * s₁.2 - (bands i).α * (x.1 : ℤ))| ≤ ((2 * Mi * M : ℕ) : ℤ)).card := by
            refine Finset.card_le_card_of_injOn (fun p => ((p.2.1 : ℤ) - s₁.2) / (M : ℤ)) ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpW, hpx⟩
              rcases Finset.mem_filter.mp hpW with ⟨hpG1, hAbs⟩
              have hdY := (Finset.mem_filter.mp hpG1).2.2
              have hMul : (M : ℤ) * (((p.2.1 : ℤ) - s₁.2) / (M : ℤ)) = (p.2.1 : ℤ) - s₁.2 := Int.mul_ediv_cancel' hdY
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, ?_⟩
              have hEq : ((bands i).β * (M : ℤ)) * (((p.2.1 : ℤ) - s₁.2) / (M : ℤ)) -
                  (thr - (bands i).β * s₁.2 - (bands i).α * (x.1 : ℤ)) =
                  (bands i).α * (p.1.1 : ℤ) + (bands i).β * (p.2.1 : ℤ) - thr := by
                rw [hpx]; linear_combination (bands i).β * hMul
              rw [hEq]; push_cast; exact hAbs
            · intro a ha b hb hEq
              have hxa := (Finset.mem_filter.mp ha).2; have hxb := (Finset.mem_filter.mp hb).2
              have hda := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2.2
              have hdb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.2
              have h1 := Int.mul_ediv_cancel' hda; have h2 := Int.mul_ediv_cancel' hdb
              dsimp only at hEq; rw [hEq] at h1
              exact Prod.ext (hxa.trans hxb.symm) (Fin.ext (by omega))
          have hBd := card_int_abs_mul_sub_le (c := thr - (bands i).β * s₁.2 - (bands i).α * (x.1 : ℤ)) (mul_ne_zero hβNe hMZ.ne') (2 * Mi * M) G
          have hDen : ((bands i).β * (M : ℤ)).natAbs = Mi * M := by rw [Int.natAbs_mul, Int.natAbs_natCast, hMβ]
          have hDiv : (2 * (2 * Mi * M)) / ((bands i).β * (M : ℤ)).natAbs = 4 := by
            rw [hDen, show 2 * (2 * Mi * M) = (Mi * M) * 4 by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hMiPos hM)]
          rw [hDiv] at hBd; exact le_trans hInj hBd
        have hXsLe : Xs.card ≤ L / M + 1 :=
          le_trans (card_grid_coord_le hM u₀ L₁ s₁.1) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_left L₁ L₂)) 1)
        rw [hFib]
        calc ∑ x ∈ Xs, _ ≤ ∑ _x ∈ Xs, 5 := Finset.sum_le_sum hPerX
          _ = Xs.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 5 * (L / M + 1) := by omega
    have hBadCard : (G1 \ Good).card ≤ (2 + 10 * H) * (L / M + 1) := by
      have hBi : ((Finset.univ : Finset (Fin H)).biUnion fun i => Bwall i (bands i).lo ∪ Bwall i (bands i).hi).card ≤
          10 * H * (L / M + 1) := by
        calc _ ≤ ∑ i : Fin H, (Bwall i (bands i).lo ∪ Bwall i (bands i).hi).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin H, (10 * (L / M + 1)) := Finset.sum_le_sum fun i _ => by
              have hu := Finset.card_union_le (Bwall i (bands i).lo) (Bwall i (bands i).hi)
              have h1 := hWallLe i (bands i).lo; have h2 := hWallLe i (bands i).hi; omega
          _ = 10 * H * (L / M + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have h1 := Finset.card_le_card hSubBad
      have u2 := Finset.card_union_le (Bx ∪ By) ((Finset.univ : Finset (Fin H)).biUnion fun i => Bwall i (bands i).lo ∪ Bwall i (bands i).hi)
      have u1 := Finset.card_union_le Bx By
      nlinarith
    have hNatDiff : G1.card ≤ G2.card + (2 + 10 * H) * (L / M + 1) := by
      have hSub : G1 ⊆ Good ∪ (G1 \ Good) := fun x hx => by
        by_cases h : x ∈ Good
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      have := le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
      omega
    have hR : (G1.card : ℝ) ≤ (G2.card : ℝ) + ((2 + 10 * H : ℕ) : ℝ) * ((L / M + 1 : ℕ) : ℝ) := by exact_mod_cast hNatDiff
    linarith
  exact abs_le.mpr ⟨by have := hOneSide r₂ r₁; linarith, hOneSide r₁ r₂⟩

/-- Corollary 1: Periodic sublattice difference on `B` at step `k₃ * d` modulo `D₀`:
    for ANY residue subset `Res ⊆ [0, D₀)²` and ANY `w, w' : Fin n × Fin n`:
    `|#(v ∈ gridSubPts B (k₃ d) w : (v-w)/(k₃ d) mod D₀ ∈ Res) - #(same at w')|
      ≤ (2 + 10 H) * (D₀ * L / (k₃ d) + D₀²)`! -/
lemma periodic_sublattice_diff_le {n u₀ v₀ L₁ L₂ H k₃ d D₀ : ℕ}
    (hk₃ : 0 < k₃) (hd : 0 < d) (hD₀ : 0 < D₀)
    (bands : Fin H → LinearBand) (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (Res : Finset (ℕ × ℕ)) (hRes : Res ⊆ Finset.range D₀ ×ˢ Finset.range D₀)
    (w w' : Fin n × Fin n) :
    let L := max L₁ L₂
    let cnt : (Fin n × Fin n) → ℝ := fun u =>
      ∑ r ∈ Res, ((gridSubPts B (D₀ * k₃ * d)
        ((u.1.1 : ℤ) + (k₃ * d : ℕ) * (r.1 : ℤ), (u.2.1 : ℤ) + (k₃ * d : ℕ) * (r.2 : ℤ))).card : ℝ)
    |cnt w - cnt w'| ≤ ((2 + 10 * H : ℕ) : ℝ) *
      ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
  intro L cnt
  have hMPos : 0 < D₀ * k₃ * d := Nat.mul_pos (Nat.mul_pos hD₀ hk₃) hd
  have hResCard : (Res.card : ℝ) ≤ (D₀ : ℝ) ^ 2 := by
    have hNat : Res.card ≤ D₀ * D₀ := by
      have := Finset.card_le_card hRes; rw [Finset.card_product, Finset.card_range] at this; exact this
    rw [sq]; exact_mod_cast hNat
  have hDivLe : ((L / (D₀ * k₃ * d) : ℕ) : ℝ) ≤ (L : ℝ) / ((D₀ : ℝ) * (k₃ : ℝ) * (d : ℝ)) := by
    have := Nat.cast_div_le (α := ℝ) (m := L) (n := D₀ * k₃ * d); push_cast at this; exact this
  have hD0Pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hkdPos : (0 : ℝ) < (k₃ : ℝ) * (d : ℝ) := mul_pos (Nat.cast_pos.mpr hk₃) (Nat.cast_pos.mpr hd)
  dsimp only [cnt]
  rw [← Finset.sum_sub_distrib]
  calc |∑ r ∈ Res, _|
      ≤ ∑ r ∈ Res, |_ - _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Res, (((2 + 10 * H : ℕ) : ℝ) * (((L / (D₀ * k₃ * d) + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun r _ => gridSubPts_diff_le hMPos bands B hBIff _ _
    _ = (Res.card : ℝ) * (((2 + 10 * H : ℕ) : ℝ) * (((L / (D₀ * k₃ * d) : ℕ) : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((D₀ : ℝ) ^ 2) * (((2 + 10 * H : ℕ) : ℝ) * ((L : ℝ) / ((D₀ : ℝ) * (k₃ : ℝ) * (d : ℝ)) + 1)) :=
        mul_le_mul hResCard (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) (by positivity)
    _ = ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
        field_simp [hD0Pos.ne', hkdPos.ne']

/-- Corollary 2: Nontrivial 2D character sum on `gridSubPts B (k₃ * d) w` via `complete_block_char_sum_zero`! -/
lemma char_sum_grid_bound_le {n u₀ v₀ L₁ L₂ H k₃ d D₀ : ℕ}
    (hk₃ : 0 < k₃) (hd : 0 < d) (hD₀ : 0 < D₀)
    (bands : Fin H → LinearBand) (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (a : ℤ × ℤ) (hNonTriv : ¬ ((D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.1) ∧ (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.2)))
    (w : Fin n × Fin n) :
    let L := max L₁ L₂
    ‖∑ v ∈ gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ)),
      addChar2D D₀ a ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))‖ ≤
      ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
  intro L
  have hkdPos : 0 < k₃ * d := Nat.mul_pos hk₃ hd
  have hMPos : 0 < D₀ * k₃ * d := Nat.mul_pos (Nat.mul_pos hD₀ hk₃) hd
  have hD0Z : (0 : ℤ) < (D₀ : ℤ) := Int.natCast_pos.mpr hD₀
  have hkdZ : (0 : ℤ) < ((k₃ * d : ℕ) : ℤ) := Int.natCast_pos.mpr hkdPos
  set b : ℤ × ℤ := ((((k₃ * d : ℕ) : ℤ) * a.1), (((k₃ * d : ℕ) : ℤ) * a.2))
  let Rbox := Finset.range D₀ ×ˢ Finset.range D₀
  -- Partition `gridSubPts B (k₃ * d) w` by residue `r = (((v-w)/(k₃d)) mod D₀) ∈ Rbox`!
  let resOf : (Fin n × Fin n) → ℕ × ℕ := fun v =>
    ((Int.emod (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat,
     (Int.emod (((v.2.1 : ℤ) - (w.2.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat)
  have hMapR : ∀ v ∈ gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ)), resOf v ∈ Rbox := fun v _ => by
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · have h1 := Int.emod_nonneg (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) hD0Z.ne'
      have h2 := Int.emod_lt_of_pos (((v.1.1 : ℤ) - (w.1.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) hD0Z
      exact (Int.toNat_lt h1).mpr h2
    · have h1 := Int.emod_nonneg (((v.2.1 : ℤ) - (w.2.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) hD0Z.ne'
      have h2 := Int.emod_lt_of_pos (((v.2.1 : ℤ) - (w.2.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) hD0Z
      exact (Int.toNat_lt h1).mpr h2
  have hFibEq : ∀ r ∈ Rbox,
      (gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter (fun v => resOf v = r) =
      gridSubPts B (D₀ * k₃ * d)
        ((w.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (w.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ)) := by
    intro r hr
    rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
    have hr1Lt : r.1 < D₀ := Finset.mem_range.mp hr1
    have hr2Lt : r.2 < D₀ := Finset.mem_range.mp hr2
    ext v
    simp only [gridSubPts, Finset.mem_filter]
    have hCoord : ∀ (x x0 : ℤ) (ri : ℕ), ri < D₀ →
        (((k₃ * d : ℕ) : ℤ) ∣ (x - x0) ∧ (Int.emod ((x - x0) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat = ri ↔
         ((D₀ * k₃ * d : ℕ) : ℤ) ∣ (x - (x0 + ((k₃ * d : ℕ) : ℤ) * (ri : ℤ)))) := fun x x0 ri hri => by
      constructor
      · rintro ⟨hdvd, hmod⟩
        have h1 := Int.mul_ediv_cancel' hdvd
        have h2 := Int.emod_add_mul_ediv ((x - x0) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)
        have hm0 := Int.emod_nonneg ((x - x0) / ((k₃ * d : ℕ) : ℤ)) hD0Z.ne'
        have hmEq : ((x - x0) / ((k₃ * d : ℕ) : ℤ)) % (D₀ : ℤ) = (ri : ℤ) := by
          have : ((((x - x0) / ((k₃ * d : ℕ) : ℤ)) % (D₀ : ℤ)).toNat : ℤ) = (ri : ℤ) := congrArg Nat.cast hmod
          rwa [Int.toNat_of_nonneg hm0] at this
        refine ⟨((x - x0) / ((k₃ * d : ℕ) : ℤ)) / (D₀ : ℤ), ?_⟩
        rw [hmEq] at h2
        push_cast at h1 h2 ⊢
        linear_combination -h1 - (k₃ : ℤ) * (d : ℤ) * h2
      · rintro ⟨q, hq⟩
        have hEq : x - x0 = ((k₃ * d : ℕ) : ℤ) * ((D₀ : ℤ) * q + (ri : ℤ)) := by push_cast at hq ⊢; linear_combination hq
        refine ⟨⟨(D₀ : ℤ) * q + (ri : ℤ), hEq⟩, ?_⟩
        rw [hEq, Int.mul_ediv_cancel_left _ hkdZ.ne']
        change (((D₀ : ℤ) * q + (ri : ℤ)) % (D₀ : ℤ)).toNat = ri
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg ri) (by exact_mod_cast hri)]
        exact Int.toNat_natCast ri
    constructor
    · rintro ⟨⟨hvB, hdx, hdy⟩, hEqR⟩
      exact ⟨hvB, (hCoord _ _ r.1 hr1Lt).mp ⟨hdx, congrArg Prod.fst hEqR⟩,
        (hCoord _ _ r.2 hr2Lt).mp ⟨hdy, congrArg Prod.snd hEqR⟩⟩
    · rintro ⟨hvB, hdx, hdy⟩
      have c1 := (hCoord _ _ r.1 hr1Lt).mpr hdx
      have c2 := (hCoord _ _ r.2 hr2Lt).mpr hdy
      exact ⟨⟨hvB, c1.1, c2.1⟩, Prod.ext c1.2 c2.2⟩
  have hCharConst : ∀ r ∈ Rbox, ∀ v ∈ gridSubPts B (D₀ * k₃ * d)
        ((w.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (w.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ)),
      addChar2D D₀ a ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) =
      addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ)) := by
    intro r _ v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    unfold addChar2D
    have hArg : (((2 * Real.pi * ((a.1 * ((v.1.1 : ℤ) - (w.1.1 : ℤ)) + a.2 * ((v.2.1 : ℤ) - (w.2.1 : ℤ)) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((b.1 * (r.1 : ℤ) + b.2 * (r.2 : ℤ) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) +
        (((a.1 * (k₃ * d : ℕ) * q1 + a.2 * (k₃ * d : ℕ) * q2 : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
      have hDne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
      have h1 : (v.1.1 : ℤ) - (w.1.1 : ℤ) = ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ) + (D₀ : ℤ) * ((k₃ * d : ℕ) : ℤ) * q1 := by
        push_cast at hq1 ⊢; linear_combination hq1
      have h2 : (v.2.1 : ℤ) - (w.2.1 : ℤ) = ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ) + (D₀ : ℤ) * ((k₃ * d : ℕ) : ℤ) * q2 := by
        push_cast at hq2 ⊢; linear_combination hq2
      rw [h1, h2]; dsimp only [b]; push_cast; field_simp [hDne]; ring
    rw [hArg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Sum over `Rbox` and subtract `0 = (∑ r ∈ Rbox, addChar2D D₀ b r) * baseCard`!
  have hZeroBlock : (∑ r ∈ Rbox, addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ))) = 0 := by
    dsimp only [Rbox]; rw [Finset.sum_product]
    simpa only [zero_add] using complete_block_char_sum_zero hD₀ b (0, 0) hNonTriv
  set baseCard : ℕ := (gridSubPts B (D₀ * k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).card
  have hRe : (∑ v ∈ gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ)),
        addChar2D D₀ a ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) =
      ∑ r ∈ Rbox, addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ)) *
        ((((gridSubPts B (D₀ * k₃ * d)
          ((w.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (w.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) -
          (baseCard : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hMapR]
    have h1 : (∑ r ∈ Rbox, ∑ v ∈ (gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).filter (fun v => resOf v = r),
          addChar2D D₀ a ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) =
        ∑ r ∈ Rbox, addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ)) *
          (((gridSubPts B (D₀ * k₃ * d)
            ((w.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (w.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hFibEq r hr, Finset.sum_congr rfl (hCharConst r hr), Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp
    rw [h1]
    have hSub0 : (∑ r ∈ Rbox, addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ)) * ((baseCard : ℝ) : ℂ)) = 0 := by
      rw [← Finset.sum_mul, hZeroBlock, zero_mul]
    rw [← sub_zero (∑ r ∈ Rbox, _), ← hSub0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  rw [hRe]
  have hD0Pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hkdPosR : (0 : ℝ) < (k₃ : ℝ) * (d : ℝ) := mul_pos (Nat.cast_pos.mpr hk₃) (Nat.cast_pos.mpr hd)
  have hDivLe : ((L / (D₀ * k₃ * d) : ℕ) : ℝ) ≤ (L : ℝ) / ((D₀ : ℝ) * (k₃ : ℝ) * (d : ℝ)) := by
    have := Nat.cast_div_le (α := ℝ) (m := L) (n := D₀ * k₃ * d); push_cast at this; exact this
  calc ‖∑ r ∈ Rbox, _‖
      ≤ ∑ r ∈ Rbox, ‖addChar2D D₀ b ((r.1 : ℤ), (r.2 : ℤ)) * _‖ := norm_sum_le _ _
    _ = ∑ r ∈ Rbox, |((gridSubPts B (D₀ * k₃ * d)
          ((w.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (w.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) -
          (baseCard : ℝ)| := by
        refine Finset.sum_congr rfl fun r _ => by
          rw [norm_mul, addChar2D_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _r ∈ Rbox, (((2 + 10 * H : ℕ) : ℝ) * (((L / (D₀ * k₃ * d) + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun r _ => gridSubPts_diff_le hMPos bands B hBIff _ _
    _ = ((D₀ : ℝ) ^ 2) * (((2 + 10 * H : ℕ) : ℝ) * (((L / (D₀ * k₃ * d) : ℕ) : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]; push_cast; ring
    _ ≤ ((D₀ : ℝ) ^ 2) * (((2 + 10 * H : ℕ) : ℝ) * ((L : ℝ) / ((D₀ : ℝ) * (k₃ : ℝ) * (d : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    _ = ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
        field_simp [hD0Pos.ne', hkdPosR.ne']

/-- Helper: Möbius large-divisor tail (`d > D_cut`) on `gridSubPts B (k₃ * d) w \ {w}`!
    Splits cleanly at `S = L / k₃`:
    - `D_cut < d ≤ S`: `≤ 4 * (L / k₃)² / D_cut`;
    - `d > S`: `f = (v - w)/(k₃ d)` has `1 ≤ rInfVec f ≤ n / L + 1` → `≤ 8 * (n/L + 1) * (L/k₃) + 8 * (n/L + 1)²`! -/
lemma mobius_large_div_tail_le {n u₀ v₀ L₁ L₂ H k₃ D_cut : ℕ}
    (hn : 0 < n) (hk₃ : 0 < k₃) (hDcut : 1 ≤ D_cut)
    (bands : Fin H → LinearBand) (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (hLPos : 1 ≤ max L₁ L₂) (w : Fin n × Fin n) :
    let L := max L₁ L₂
    (∑ d ∈ Finset.Icc (D_cut + 1) n, (((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card : ℝ)) ≤
      4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      8 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      8 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
  intro L
  set S : ℕ := L / k₃
  set M_f : ℕ := n / L + 1
  have hSplit : Finset.Icc (D_cut + 1) n =
      Finset.Icc (D_cut + 1) (min n S) ∪ Finset.Icc (max (D_cut + 1) (S + 1)) n := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hDisj : Disjoint (Finset.Icc (D_cut + 1) (min n S)) (Finset.Icc (max (D_cut + 1) (S + 1)) n) := by
    rw [Finset.disjoint_left]; intro d h1 h2; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  rw [hSplit, Finset.sum_union hDisj]
  -- Medium part: `D_cut < d ≤ min n S`: each `d` has `card ≤ (L/(k₃ d) + 1)² ≤ 4 (L/k₃)² / d²`!
  have hMed : (∑ d ∈ Finset.Icc (D_cut + 1) (min n S),
        (((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card : ℝ)) ≤
      4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) := by
    have hPerD : ∀ d ∈ Finset.Icc (D_cut + 1) (min n S),
        (((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card : ℝ) ≤
          4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) * (1 / ((d : ℝ) ^ 2)) := by
      intro d hd
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hdS : d ≤ S := le_trans (Finset.mem_Icc.mp hd).2 (min_le_right _ _)
      have hkdPos : 0 < k₃ * d := Nat.mul_pos hk₃ hd1
      have hSubProd : gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ)) ⊆
          ((Finset.univ : Finset (Fin n)).filter fun x => u₀ ≤ x.1 ∧ x.1 < u₀ + L₁ ∧ ((k₃ * d : ℕ) : ℤ) ∣ ((x.1 : ℤ) - (w.1.1 : ℤ))) ×ˢ
          ((Finset.univ : Finset (Fin n)).filter fun y => v₀ ≤ y.1 ∧ y.1 < v₀ + L₂ ∧ ((k₃ * d : ℕ) : ℤ) ∣ ((y.1 : ℤ) - (w.2.1 : ℤ))) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hdx, hdy⟩
        rcases (hBIff p).mp hpB with ⟨hx1, hx2, hy1, hy2, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, hdx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2, hdy⟩⟩
      have hCardLe : ((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card ≤ (L / (k₃ * d) + 1) * (L / (k₃ * d) + 1) := by
        have h1 := le_trans (Finset.card_le_card (Finset.erase_subset w _)) (Finset.card_le_card hSubProd)
        rw [Finset.card_product] at h1
        have hcx := le_trans (card_grid_coord_le (n := n) hkdPos u₀ L₁ (w.1.1 : ℤ)) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_left L₁ L₂)) 1)
        have hcy := le_trans (card_grid_coord_le (n := n) hkdPos v₀ L₂ (w.2.1 : ℤ)) (Nat.add_le_add_right (Nat.div_le_div_right (le_max_right L₁ L₂)) 1)
        exact le_trans h1 (Nat.mul_le_mul hcx hcy)
      have hdPosR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hkPosR : (0 : ℝ) < (k₃ : ℝ) := Nat.cast_pos.mpr hk₃
      have hdLeSR : (d : ℝ) ≤ (L : ℝ) / (k₃ : ℝ) := le_trans (by exact_mod_cast hdS) Nat.cast_div_le
      have hOneLe : (1 : ℝ) ≤ (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) := by
        rw [one_le_div (mul_pos hkPosR hdPosR), mul_comm]; exact (le_div_iff₀ hkPosR).mp hdLeSR
      have hDivLe : ((L / (k₃ * d) : ℕ) : ℝ) ≤ (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) := by
        have := Nat.cast_div_le (α := ℝ) (m := L) (n := k₃ * d); push_cast at this; exact this
      have hFac : ((L / (k₃ * d) + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) / ((k₃ : ℝ) * (d : ℝ))) := by push_cast; linarith
      calc _ ≤ ((L / (k₃ * d) + 1 : ℕ) : ℝ) * ((L / (k₃ * d) + 1 : ℕ) : ℝ) := by exact_mod_cast hCardLe
        _ ≤ (2 * ((L : ℝ) / ((k₃ : ℝ) * (d : ℝ)))) * (2 * ((L : ℝ) / ((k₃ : ℝ) * (d : ℝ)))) :=
            mul_le_mul hFac hFac (by positivity) (by positivity)
        _ = 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) * (1 / ((d : ℝ) ^ 2)) := by field_simp [hkPosR.ne', hdPosR.ne']; ring
    calc ∑ d ∈ Finset.Icc (D_cut + 1) (min n S), _
        ≤ ∑ d ∈ Finset.Icc (D_cut + 1) (min n S), (4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) * (1 / ((d : ℝ) ^ 2))) := Finset.sum_le_sum hPerD
      _ = 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) * ∑ d ∈ Finset.Icc (D_cut + 1) (min n S), (1 / ((d : ℝ) ^ 2)) := (Finset.mul_sum ..).symm
      _ ≤ 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) * (1 / (D_cut : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hDcut) (by positivity)
      _ = 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) := by ring
  -- Large part: `d > S = L / k₃`: count pairs `(d, v)` by `f := (v - w) / (k₃ * d)` (`1 ≤ rInfVec f ≤ n / L`)!
  have hLarge : (∑ d ∈ Finset.Icc (max (D_cut + 1) (S + 1)) n,
        (((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card : ℝ)) ≤
      8 * (M_f : ℝ) * ((L : ℝ) / (k₃ : ℝ)) + 8 * ((M_f : ℝ) ^ 2) := by
    let BigD := Finset.Icc (max (D_cut + 1) (S + 1)) n
    let Pairs : Finset (ℕ × (Fin n × Fin n)) :=
      BigD.biUnion fun d => ((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).image fun v => (d, v)
    have hDisjP : (BigD : Set ℕ).PairwiseDisjoint (fun d => ((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).image fun v => (d, v)) := by
      intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
    have hPairsCard : Pairs.card = ∑ d ∈ BigD, ((gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ))).erase w).card := by
      dsimp only [Pairs]; rw [Finset.card_biUnion hDisjP]
      refine Finset.sum_congr rfl fun d _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    let fOf : ℕ × (Fin n × Fin n) → ℤ × ℤ := fun dv =>
      (((dv.2.1.1 : ℤ) - (w.1.1 : ℤ)) / ((k₃ * dv.1 : ℕ) : ℤ),
       ((dv.2.2.1 : ℤ) - (w.2.1 : ℤ)) / ((k₃ * dv.1 : ℕ) : ℤ))
    let Fbox : ℕ → Finset (ℤ × ℤ) := fun r =>
      (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter fun f => rInfVec f = r
    let Fall := (Finset.Icc 1 M_f).biUnion Fbox
    have hMapF : ∀ dv ∈ Pairs, fOf dv ∈ Fall := by
      intro dv hdv
      rcases Finset.mem_biUnion.mp hdv with ⟨d, hd, hImg⟩
      rcases Finset.mem_image.mp hImg with ⟨v, hv, rfl⟩
      rcases Finset.mem_erase.mp hv with ⟨hvw, hvG⟩
      rcases (Finset.mem_filter.mp hvG).2 with ⟨hdx, hdy⟩
      have hdGtS : S < d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hkdGtL : L < k₃ * d := by
        have hdm := Nat.div_add_mod L k₃; have hrm := Nat.mod_lt L hk₃
        have h1 : S * k₃ + L % k₃ = L := by dsimp only [S]; rw [mul_comm]; exact hdm
        nlinarith
      have hMul1 := Int.mul_ediv_cancel' hdx
      have hMul2 := Int.mul_ediv_cancel' hdy
      have hfR : rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) = (k₃ * d) * rInfVec (fOf (d, v)) := by
        dsimp only [fOf]; unfold rInfVec
        conv_lhs => rw [← hMul1, ← hMul2]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      have hfPos : 1 ≤ rInfVec (fOf (d, v)) := by
        by_contra h0; push Not at h0
        have hEq0 : rInfVec (fOf (d, v)) = 0 := by omega
        rw [hEq0, mul_zero] at hfR
        unfold rInfVec at hfR
        exact hvw (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      have hfLe : rInfVec (fOf (d, v)) ≤ M_f := by
        have hLtN : (k₃ * d) * rInfVec (fOf (d, v)) < n := by
          rw [← hfR]; unfold rInfVec; have := v.1.2; have := v.2.2; have := w.1.2; have := w.2.2; omega
        have hLMul : L * rInfVec (fOf (d, v)) ≤ n := by nlinarith
        have hDiv : rInfVec (fOf (d, v)) ≤ n / L := (Nat.le_div_iff_mul_le hLPos).mpr (by rw [mul_comm]; exact hLMul)
        dsimp only [M_f]; omega
      refine Finset.mem_biUnion.mpr ⟨rInfVec (fOf (d, v)), Finset.mem_Icc.mpr ⟨hfPos, hfLe⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, rfl⟩⟩ <;>
        (unfold rInfVec; omega)
    have hPerF : ∀ r ∈ Finset.Icc 1 M_f, ∀ f ∈ Fbox r,
        ((Pairs.filter fun dv => fOf dv = f).card : ℝ) ≤ (L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1 := by
      intro r hr f hf
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hRf : rInfVec f = r := (Finset.mem_filter.mp hf).2
      let Ff := Pairs.filter fun dv => fOf dv = f
      have hNat : Ff.card ≤ L / (k₃ * r) + 1 := by
        by_cases hEmp : Ff = ∅
        · rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
        · have hNe : Ff.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
          let Ds := Ff.image Prod.fst
          have hCardEq : Ff.card = Ds.card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro a ha b hb hEq1
            rcases Finset.mem_filter.mp ha with ⟨haP, hfa⟩
            rcases Finset.mem_filter.mp hb with ⟨hbP, hfb⟩
            rcases Finset.mem_biUnion.mp haP with ⟨da, _, hIa⟩
            rcases Finset.mem_image.mp hIa with ⟨va, hva, rfl⟩
            rcases Finset.mem_biUnion.mp hbP with ⟨db, _, hIb⟩
            rcases Finset.mem_image.mp hIb with ⟨vb, hvb, rfl⟩
            dsimp only at hEq1; subst hEq1
            have hda := (Finset.mem_filter.mp (Finset.mem_erase.mp hva).2).2
            have hdb := (Finset.mem_filter.mp (Finset.mem_erase.mp hvb).2).2
            have h1a := Int.mul_ediv_cancel' hda.1; have h2a := Int.mul_ediv_cancel' hda.2
            have h1b := Int.mul_ediv_cancel' hdb.1; have h2b := Int.mul_ediv_cancel' hdb.2
            have hfEq : fOf (da, va) = fOf (da, vb) := hfa.trans hfb.symm
            have hxEq := congrArg Prod.fst hfEq; have hyEq := congrArg Prod.snd hfEq
            dsimp only [fOf] at hxEq hyEq
            rw [hxEq] at h1a; rw [hyEq] at h2a
            have hvx : (va.1.1 : ℤ) = (vb.1.1 : ℤ) := by linarith
            have hvy : (va.2.1 : ℤ) = (vb.2.1 : ℤ) := by linarith
            exact Prod.ext rfl (Prod.ext (Fin.ext (Int.ofNat.inj hvx)) (Fin.ext (Int.ofNat.inj hvy)))
          rw [hCardEq]
          set dmin := Ds.min' (hNe.image _)
          have hdMinMem := Finset.min'_mem Ds (hNe.image _)
          rcases Finset.mem_image.mp hdMinMem with ⟨dv₀, hdv₀, hd₀Eq⟩
          have hSub : Ds ⊆ Finset.Icc dmin (dmin + L / (k₃ * r)) := by
            intro d hd
            have hdGe : dmin ≤ d := Finset.min'_le Ds d hd
            rcases Finset.mem_image.mp hd with ⟨dv, hdv, rfl⟩
            rcases Finset.mem_filter.mp hdv with ⟨hdvP, hfv⟩
            rcases Finset.mem_filter.mp hdv₀ with ⟨hdv₀P, hfv₀⟩
            rcases Finset.mem_biUnion.mp hdvP with ⟨dd, _, hId⟩
            rcases Finset.mem_image.mp hId with ⟨v, hv, rfl⟩
            rcases Finset.mem_biUnion.mp hdv₀P with ⟨dd₀, _, hId₀⟩
            rcases Finset.mem_image.mp hId₀ with ⟨v₀p, hv₀p, rfl⟩
            dsimp only at hd₀Eq
            have hvB := (hBIff v).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1
            have hv₀B := (hBIff v₀p).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hv₀p).2).1
            have hdv1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
            have hdv₀1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₀p).2).2
            have h1 := Int.mul_ediv_cancel' hdv1.1; have h2 := Int.mul_ediv_cancel' hdv1.2
            have h3 := Int.mul_ediv_cancel' hdv₀1.1; have h4 := Int.mul_ediv_cancel' hdv₀1.2
            have hf1 := congrArg Prod.fst hfv; have hf2 := congrArg Prod.snd hfv
            have hf3 := congrArg Prod.fst hfv₀; have hf4 := congrArg Prod.snd hfv₀
            dsimp only [fOf] at hf1 hf2 hf3 hf4
            rw [hf1] at h1; rw [hf2] at h2; rw [hf3] at h3; rw [hf4] at h4
            have hDiffX : (v.1.1 : ℤ) - (v₀p.1.1 : ℤ) = ((k₃ * (dd - dd₀) : ℕ) : ℤ) * f.1 := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast at h1 h3; linarith
            have hDiffY : (v.2.1 : ℤ) - (v₀p.2.1 : ℤ) = ((k₃ * (dd - dd₀) : ℕ) : ℤ) * f.2 := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast at h2 h4; linarith
            have hRMul : rInfVec ((v.1.1 : ℤ) - (v₀p.1.1 : ℤ), (v.2.1 : ℤ) - (v₀p.2.1 : ℤ)) = (k₃ * (dd - dd₀)) * r := by
              rw [hDiffX, hDiffY, ← hRf]; unfold rInfVec; simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
            have hLeL : (dd - dd₀) * (k₃ * r) ≤ L := by
              have hRLe : rInfVec ((v.1.1 : ℤ) - (v₀p.1.1 : ℤ), (v.2.1 : ℤ) - (v₀p.2.1 : ℤ)) ≤ L := by
                unfold rInfVec; dsimp only [L]; omega
              rw [hRMul] at hRLe; nlinarith
            have hDiv := (Nat.le_div_iff_mul_le (Nat.mul_pos hk₃ hr1)).mpr hLeL
            exact Finset.mem_Icc.mpr ⟨hdGe, by omega⟩
          have hCardSub : (Finset.Icc dmin (dmin + L / (k₃ * r))).card = L / (k₃ * r) + 1 := by
            rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
          exact le_trans (Finset.card_le_card hSub) (le_of_eq hCardSub)
      have hDivLe : ((L / (k₃ * r) : ℕ) : ℝ) ≤ (L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) := by
        have := Nat.cast_div_le (α := ℝ) (m := L) (n := k₃ * r); push_cast at this; exact this
      have hR : (Ff.card : ℝ) ≤ ((L / (k₃ * r) : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
      linarith
    have hDisjF : ((Finset.Icc 1 M_f : Finset ℕ) : Set ℕ).PairwiseDisjoint Fbox := by
      intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Nat.cast_sum, ← hPairsCard, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMapF]
    have hCardSum : (∑ f ∈ Fall, (Pairs.filter fun dv => fOf dv = f).card) =
        ∑ r ∈ Finset.Icc 1 M_f, ∑ f ∈ Fbox r, (Pairs.filter fun dv => fOf dv = f).card := by
      simp_rw [Finset.card_eq_sum_ones]; exact Finset.sum_biUnion hDisjF
    rw [show (∑ x ∈ Fall, ∑ _y ∈ Pairs.filter (fun dv => fOf dv = x), (1 : ℕ)) =
        ∑ f ∈ Fall, (Pairs.filter fun dv => fOf dv = f).card by
          refine Finset.sum_congr rfl fun _ _ => by rw [Finset.card_eq_sum_ones],
        hCardSum, Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    calc ∑ r ∈ Finset.Icc 1 M_f, ∑ f ∈ Fbox r, _
        ≤ ∑ r ∈ Finset.Icc 1 M_f, (8 * (r : ℝ)) * ((L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hFC : ((Fbox r).card : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast card_vecs_rInfVec_eq_le hr1
          calc ∑ f ∈ Fbox r, _
              ≤ ∑ _f ∈ Fbox r, ((L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1) := Finset.sum_le_sum (hPerF r hr)
            _ = ((Fbox r).card : ℝ) * ((L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * (r : ℝ)) * ((L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1) := mul_le_mul_of_nonneg_right hFC (by positivity)
      _ ≤ ∑ _r ∈ Finset.Icc 1 M_f, (8 * ((L : ℝ) / (k₃ : ℝ)) + 8 * (M_f : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
          have hrLe : (r : ℝ) ≤ (M_f : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
          have hEq : (8 * (r : ℝ)) * ((L : ℝ) / ((k₃ : ℝ) * (r : ℝ)) + 1) =
              8 * ((L : ℝ) / (k₃ : ℝ)) + 8 * (r : ℝ) := by field_simp [hrPos.ne']
          rw [hEq]; linarith
      _ = 8 * (M_f : ℝ) * ((L : ℝ) / (k₃ : ℝ)) + 8 * ((M_f : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring
  linarith only [hMed, hLarge]

/-- **FULL MÖBIUS PERIODIC SUBLATTICE BOX DIFFERENCE (`mobius_periodic_box_diff_le`)**:
    For ANY box-with-linear-bands `B ⊆ [u₀, u₀+L₁) × [v₀, v₀+L₂)`, ANY `k₃ ≥ 1`, `D₀ ≥ 1`, `D_cut ≥ 1`,
    ANY `a : ℤ × ℤ` (resonant condition `D₀ ∣ a · e` when `resOnly = true`, or ALL primitive `e` when `resOnly = false`),
    and ANY `w, w' : Fin n × Fin n` with `w ∉ B` and `w' ∉ B`:
    ```
      |#{v ∈ B : v = w + k₃ e, IsPrimitiveVec e, [D₀ ∣ a · e]} - #{same at w'}|
        ≤ (2 + 10 H) * (D₀ * (L / k₃) * (1 + ln n) + D₀² * D_cut)
          + 8 * (L / k₃)² / D_cut + 16 * (n / L + 1) * (L / k₃) + 16 * (n / L + 1)²!
    ``` -/
theorem mobius_periodic_box_diff_le {n u₀ v₀ L₁ L₂ H k₃ D₀ D_cut : ℕ}
    (hn2 : 2 ≤ n) (hk₃ : 0 < k₃) (hD₀ : 0 < D₀) (hDcut : 1 ≤ D_cut) (hDcutLe : D_cut ≤ n)
    (bands : Fin H → LinearBand) (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (hLPos : 1 ≤ max L₁ L₂)
    (a : ℤ × ℤ) (resOnly : Bool) (w w' : Fin n × Fin n) (hwNot : w ∉ B) (hw'Not : w' ∉ B) :
    let L := max L₁ L₂
    let cntPrim : (Fin n × Fin n) → ℝ := fun u =>
      (((gridSubPts B k₃ ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
        let e : ℤ × ℤ := (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))
        IsPrimitiveVec e ∧ (resOnly = true → (D₀ : ℤ) ∣ (a.1 * e.1 + a.2 * e.2))).card : ℝ)
    |cntPrim w - cntPrim w'| ≤
      ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
      8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      16 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
  intro L cntPrim
  have hnPos : 0 < n := by omega
  have hMobEq : ∀ u : Fin n × Fin n, u ∉ B →
      cntPrim u =
        ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) *
          ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
              resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
            ((gridSubPts B (D₀ * k₃ * d)
              ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) := by
    intro u huNot
    -- First express `cntPrim u` via `∑_{d = 1}^{n} μ(d) * #{v ∈ gridSubPts B (k₃ d) u : resOnly → D₀ ∣ a · ((v-u)/k₃)}`!
    have hPerD : ∀ d ∈ Finset.Icc 1 n,
        (((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
            resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
              a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))).card : ℝ) =
        ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
            resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
          ((gridSubPts B (D₀ * k₃ * d)
            ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hkdPos : 0 < k₃ * d := Nat.mul_pos hk₃ hd1
      have hD0Z : (0 : ℤ) < (D₀ : ℤ) := Int.natCast_pos.mpr hD₀
      have hkdZ : (0 : ℤ) < ((k₃ * d : ℕ) : ℤ) := Int.natCast_pos.mpr hkdPos
      let Rbox := Finset.range D₀ ×ˢ Finset.range D₀
      let ResD := Rbox.filter fun r => resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))
      let resOf : (Fin n × Fin n) → ℕ × ℕ := fun v =>
        ((Int.emod (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat,
         (Int.emod (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat)
      let G := (gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
        resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
          a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))
      have hMap : ∀ v ∈ G, resOf v ∈ ResD := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvG, hResV⟩
        rcases (Finset.mem_filter.mp hvG).2 with ⟨hdx, hdy⟩
        have h1 := Int.mul_ediv_cancel' hdx; have h2 := Int.mul_ediv_cancel' hdy
        set fx := ((v.1.1 : ℤ) - (u.1.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)
        set fy := ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / ((k₃ * d : ℕ) : ℤ)
        have hrx0 := Int.emod_nonneg fx hD0Z.ne'; have hrxL := Int.emod_lt_of_pos fx hD0Z
        have hry0 := Int.emod_nonneg fy hD0Z.ne'; have hryL := Int.emod_lt_of_pos fy hD0Z
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Int.toNat_lt hrx0).mpr hrxL),
          Finset.mem_range.mpr ((Int.toNat_lt hry0).mpr hryL)⟩, fun hT => ?_⟩
        have hDivV := hResV hT
        have hex : ((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ) = (d : ℤ) * fx := by
          have hkZ : (k₃ : ℤ) ≠ 0 := by exact_mod_cast hk₃.ne'
          rw [← h1, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
        have hey : ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ) = (d : ℤ) * fy := by
          have hkZ : (k₃ : ℤ) ≠ 0 := by exact_mod_cast hk₃.ne'
          rw [← h2, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
        rw [hex, hey] at hDivV
        have hdxm := Int.emod_add_mul_ediv fx (D₀ : ℤ); have hdym := Int.emod_add_mul_ediv fy (D₀ : ℤ)
        have hEqMod : (d : ℤ) * (a.1 * ((Int.emod fx (D₀ : ℤ)).toNat : ℤ) + a.2 * ((Int.emod fy (D₀ : ℤ)).toNat : ℤ)) =
            (a.1 * ((d : ℤ) * fx) + a.2 * ((d : ℤ) * fy)) -
            (D₀ : ℤ) * ((d : ℤ) * (a.1 * (fx / (D₀ : ℤ)) + a.2 * (fy / (D₀ : ℤ)))) := by
          change (d : ℤ) * (a.1 * ((fx % (D₀ : ℤ)).toNat : ℤ) + a.2 * ((fy % (D₀ : ℤ)).toNat : ℤ)) = _
          rw [Int.toNat_of_nonneg hrx0, Int.toNat_of_nonneg hry0]
          linear_combination (d : ℤ) * a.1 * hdxm + (d : ℤ) * a.2 * hdym
        rw [hEqMod]; exact dvd_sub hDivV (dvd_mul_right _ _)
      have hFib : G.card = ∑ r ∈ ResD, (G.filter fun v => resOf v = r).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hMap]
        refine Finset.sum_congr rfl fun _ _ => (Finset.card_eq_sum_ones _).symm
      rw [hFib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      congr 1; congr 1
      rcases Finset.mem_filter.mp hr with ⟨hrBox, hrRes⟩
      rcases Finset.mem_product.mp hrBox with ⟨hr1, hr2⟩
      have hr1Lt : r.1 < D₀ := Finset.mem_range.mp hr1; have hr2Lt : r.2 < D₀ := Finset.mem_range.mp hr2
      ext v; simp only [G, gridSubPts, Finset.mem_filter]
      have hCoord : ∀ (x x0 : ℤ) (ri : ℕ), ri < D₀ →
          (((k₃ * d : ℕ) : ℤ) ∣ (x - x0) ∧ (Int.emod ((x - x0) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)).toNat = ri ↔
           ((D₀ * k₃ * d : ℕ) : ℤ) ∣ (x - (x0 + ((k₃ * d : ℕ) : ℤ) * (ri : ℤ)))) := fun x x0 ri hri => by
        constructor
        · rintro ⟨hdvd, hmod⟩
          have h1 := Int.mul_ediv_cancel' hdvd
          have h2 := Int.emod_add_mul_ediv ((x - x0) / ((k₃ * d : ℕ) : ℤ)) (D₀ : ℤ)
          have hm0 := Int.emod_nonneg ((x - x0) / ((k₃ * d : ℕ) : ℤ)) hD0Z.ne'
          have hmEq : ((x - x0) / ((k₃ * d : ℕ) : ℤ)) % (D₀ : ℤ) = (ri : ℤ) := by
            have : ((((x - x0) / ((k₃ * d : ℕ) : ℤ)) % (D₀ : ℤ)).toNat : ℤ) = (ri : ℤ) := congrArg Nat.cast hmod
            rwa [Int.toNat_of_nonneg hm0] at this
          refine ⟨((x - x0) / ((k₃ * d : ℕ) : ℤ)) / (D₀ : ℤ), ?_⟩
          rw [hmEq] at h2
          push_cast at h1 h2 ⊢
          linear_combination -h1 - (k₃ : ℤ) * (d : ℤ) * h2
        · rintro ⟨q, hq⟩
          have hEq : x - x0 = ((k₃ * d : ℕ) : ℤ) * ((D₀ : ℤ) * q + (ri : ℤ)) := by push_cast at hq ⊢; linear_combination hq
          refine ⟨⟨(D₀ : ℤ) * q + (ri : ℤ), hEq⟩, ?_⟩
          rw [hEq, Int.mul_ediv_cancel_left _ hkdZ.ne']
          change (((D₀ : ℤ) * q + (ri : ℤ)) % (D₀ : ℤ)).toNat = ri
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg ri) (by exact_mod_cast hri)]
          exact Int.toNat_natCast ri
      constructor
      · rintro ⟨⟨⟨hvB, hdx, hdy⟩, _⟩, hEqR⟩
        exact ⟨hvB, (hCoord _ _ r.1 hr1Lt).mp ⟨hdx, congrArg Prod.fst hEqR⟩,
          (hCoord _ _ r.2 hr2Lt).mp ⟨hdy, congrArg Prod.snd hEqR⟩⟩
      · rintro ⟨hvB, hdx, hdy⟩
        have c1 := (hCoord _ _ r.1 hr1Lt).mpr hdx; have c2 := (hCoord _ _ r.2 hr2Lt).mpr hdy
        refine ⟨⟨⟨hvB, c1.1, c2.1⟩, fun hT => ?_⟩, Prod.ext c1.2 c2.2⟩
        rcases hdx with ⟨q1, hq1⟩; rcases hdy with ⟨q2, hq2⟩
        have hkZ : (k₃ : ℤ) ≠ 0 := by exact_mod_cast hk₃.ne'
        have hxE : ((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ) = (d : ℤ) * ((D₀ : ℤ) * q1 + (r.1 : ℤ)) := by
          have hEq : (v.1.1 : ℤ) - (u.1.1 : ℤ) = (k₃ : ℤ) * ((d : ℤ) * ((D₀ : ℤ) * q1 + (r.1 : ℤ))) := by push_cast at hq1; linarith
          rw [hEq, Int.mul_ediv_cancel_left _ hkZ]
        have hyE : ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ) = (d : ℤ) * ((D₀ : ℤ) * q2 + (r.2 : ℤ)) := by
          have hEq : (v.2.1 : ℤ) - (u.2.1 : ℤ) = (k₃ : ℤ) * ((d : ℤ) * ((D₀ : ℤ) * q2 + (r.2 : ℤ))) := by push_cast at hq2; linarith
          rw [hEq, Int.mul_ediv_cancel_left _ hkZ]
        rw [hxE, hyE]
        have hAdd : a.1 * ((d : ℤ) * ((D₀ : ℤ) * q1 + (r.1 : ℤ))) + a.2 * ((d : ℤ) * ((D₀ : ℤ) * q2 + (r.2 : ℤ))) =
            (d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)) + (D₀ : ℤ) * ((d : ℤ) * (a.1 * q1 + a.2 * q2)) := by ring
        rw [hAdd]; exact dvd_add (hrRes hT) (dvd_mul_right _ _)
    rw [← Finset.sum_congr rfl fun d hd => congrArg ((μ d : ℝ) * ·) (hPerD d hd)]
    -- Now invert the Möbius sum back onto `v ∈ gridSubPts B k₃ u`!
    let Gu := (gridSubPts B k₃ ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
      resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
        a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))
    have hSwapMob : (∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) *
          (((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
              resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
                a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))).card : ℝ)) =
        ∑ v ∈ Gu, ∑ d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors, (μ d : ℝ) := by
      have hSubGu : ∀ d ∈ Finset.Icc 1 n,
          ((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
              resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
                a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))) =
          Gu.filter fun v => d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hkZ : (k₃ : ℤ) ≠ 0 := by exact_mod_cast hk₃.ne'
        ext v; simp only [Gu, gridSubPts, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hvB, hdx, hdy⟩, hRes⟩
          have hdxK : (k₃ : ℤ) ∣ ((v.1.1 : ℤ) - (u.1.1 : ℤ)) := dvd_trans (by exact_mod_cast Nat.dvd_mul_right k₃ d) hdx
          have hdyK : (k₃ : ℤ) ∣ ((v.2.1 : ℤ) - (u.2.1 : ℤ)) := dvd_trans (by exact_mod_cast Nat.dvd_mul_right k₃ d) hdy
          have hvuNe : v ≠ u := fun hEq => huNot (hEq ▸ hvB)
          have heNe : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) ≠ (0, 0) := by
            intro h0; apply hvuNe
            have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
            have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
            dsimp only at h0x h0y
            rw [h0x, mul_zero] at h1; rw [h0y, mul_zero] at h2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          have hGPos : gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) ≠ 0 :=
            (gcdVec_pos_of_ne_zero heNe).ne'
          refine ⟨⟨⟨hvB, hdxK, hdyK⟩, hRes⟩, ?_, hGPos⟩
          unfold gcdVec; refine Nat.dvd_gcd ?_ ?_
          · rcases hdx with ⟨q, hq⟩; refine Int.ofNat_dvd_left.mp ⟨q, ?_⟩
            rw [hq, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
          · rcases hdy with ⟨q, hq⟩; refine Int.ofNat_dvd_left.mp ⟨q, ?_⟩
            rw [hq, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
        · rintro ⟨⟨⟨hvB, hdxK, hdyK⟩, hRes⟩, hdG, _⟩
          unfold gcdVec at hdG
          have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
          have hd1Z : (d : ℤ) ∣ (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) := Int.ofNat_dvd_left.mpr (dvd_trans hdG (Nat.gcd_dvd_left _ _))
          have hd2Z : (d : ℤ) ∣ (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) := Int.ofNat_dvd_left.mpr (dvd_trans hdG (Nat.gcd_dvd_right _ _))
          rcases hd1Z with ⟨q1, hq1⟩; rcases hd2Z with ⟨q2, hq2⟩
          exact ⟨⟨hvB, ⟨q1, by rw [Nat.cast_mul]; linear_combination -h1 + (k₃ : ℤ) * hq1⟩,
            ⟨q2, by rw [Nat.cast_mul]; linear_combination -h2 + (k₃ : ℤ) * hq2⟩⟩, hRes⟩
      have hStep1 : (∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) *
            (((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter fun v =>
                resOnly = true → (D₀ : ℤ) ∣ (a.1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)) +
                  a.2 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)))).card : ℝ)) =
          ∑ d ∈ Finset.Icc 1 n, ∑ v ∈ Gu,
            if d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors then (μ d : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hSubGu d hd, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hStep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter]
      have hSubDiv : (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors ⊆
          Finset.Icc 1 n := by
        intro d hd
        rcases Nat.mem_divisors.mp hd with ⟨hdvd, hgNe⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hgNe)
        have hGLe : gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) ≤ n := by
          have hvB := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have hdxK := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
          have hdyK := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
          have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
          have hRx : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ n := by
            have := v.1.2; have := u.1.2
            have hM : k₃ * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs = ((v.1.1 : ℤ) - (u.1.1 : ℤ)).natAbs := by
              have := congrArg Int.natAbs h1; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
            have hAbsN : ((v.1.1 : ℤ) - (u.1.1 : ℤ)).natAbs ≤ n := by omega
            have hK1 : 1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ k₃ * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs :=
              Nat.mul_le_mul_right _ hk₃
            omega
          have hRy : (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ n := by
            have := v.2.2; have := u.2.2
            have hM : k₃ * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs = ((v.2.1 : ℤ) - (u.2.1 : ℤ)).natAbs := by
              have := congrArg Int.natAbs h2; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
            have hAbsN : ((v.2.1 : ℤ) - (u.2.1 : ℤ)).natAbs ≤ n := by omega
            have hK1 : 1 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ k₃ * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs :=
              Nat.mul_le_mul_right _ hk₃
            omega
          unfold gcdVec
          by_cases hx0 : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs = 0
          · rw [hx0, Nat.gcd_zero_left]; exact hRy
          · exact le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hx0)) hRx
        exact Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hgNe) hdvd) hGLe⟩
      have hFiltEq : (Finset.Icc 1 n).filter (fun d => d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors) =
          (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors := by
        ext d; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSubDiv h, h⟩⟩
      rw [hFiltEq]
    rw [hSwapMob]
    have hSumOne : ∀ v ∈ Gu,
        (∑ d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors, (μ d : ℝ)) =
        if IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) then (1 : ℝ) else 0 := by
      intro v _
      rw [sum_moebius_divisors_eq]
      unfold IsPrimitiveVec gcdVec; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hSumOne, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSetEq : Gu.filter (fun v => IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))) =
        (gridSubPts B k₃ ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter (fun v =>
          let e := (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))
          IsPrimitiveVec e ∧ (resOnly = true → (D₀ : ℤ) ∣ (a.1 * e.1 + a.2 * e.2))) := by
      ext v; simp only [Gu, Finset.mem_filter]; tauto
    exact congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)) hSetEq.symm
  let Tu : (Fin n × Fin n) → ℕ → ℝ := fun u d =>
    (μ d : ℝ) * ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
      resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
      ((gridSubPts B (D₀ * k₃ * d)
        ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ)
  rw [hMobEq w hwNot, hMobEq w' hw'Not, ← Finset.sum_sub_distrib]
  have hSplitD : Finset.Icc 1 n = Finset.Icc 1 D_cut ∪ Finset.Icc (D_cut + 1) n := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hDisjD : Disjoint (Finset.Icc 1 D_cut) (Finset.Icc (D_cut + 1) n) := by
    rw [Finset.disjoint_left]; intro d h1 h2; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  rw [hSplitD, Finset.sum_union hDisjD]
  refine le_trans (abs_add_le _ _) ?_
  -- Small `d ∈ Icc 1 D_cut` via `periodic_sublattice_diff_le`!
  have hSmall : |∑ d ∈ Finset.Icc 1 D_cut, (Tu w d - Tu w' d)| ≤
      ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ d ∈ Finset.Icc 1 D_cut, |Tu w d - Tu w' d|
        ≤ ∑ d ∈ Finset.Icc 1 D_cut,
            ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          dsimp only [Tu]
          rw [← mul_sub, abs_mul]
          have hMob1 : |(μ d : ℝ)| ≤ 1 := abs_moebius_real_le_one d
          have hDiff := periodic_sublattice_diff_le hk₃ hd1 hD₀ bands B hBIff
            ((Finset.range D₀ ×ˢ Finset.range D₀).filter fun r =>
              resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ))))
            (Finset.filter_subset _ _) w w'
          exact le_trans (mul_le_mul_of_nonneg_right hMob1 (abs_nonneg _)) (by rw [one_mul]; exact hDiff)
      _ = ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) +
            ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              Nat.add_sub_cancel, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun d _ => by ring
          · ring
      _ ≤ ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
          have hHarm : (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
            have hSub : Finset.Icc 1 D_cut ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hDcutLe
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
              (harmonic_sum_bounds (by omega : 1 ≤ n)).2
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hHarm (by positivity)) le_rfl) (by positivity)
  -- Large `d ∈ Icc (D_cut + 1) n` via `mobius_large_div_tail_le` (twice: once for `w`, once for `w'`)!
  have hLargeSum : ∀ u : Fin n × Fin n, u ∉ B →
      (∑ d ∈ Finset.Icc (D_cut + 1) n,
        |(μ d : ℝ) * ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
            resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
          ((gridSubPts B (D₀ * k₃ * d)
            ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ)|) ≤
      4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      8 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      8 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
    intro u huNot
    have hLe : ∀ d ∈ Finset.Icc (D_cut + 1) n,
        |(μ d : ℝ) * ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
            resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
          ((gridSubPts B (D₀ * k₃ * d)
            ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ)| ≤
        (((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).erase u).card : ℝ) := by
      intro d hd
      rw [abs_mul]
      have hMob1 := abs_moebius_real_le_one d
      have hNN : 0 ≤ ∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
          resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
          ((gridSubPts B (D₀ * k₃ * d)
            ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      rw [abs_of_nonneg hNN]
      refine le_trans (mul_le_mul_of_nonneg_right hMob1 hNN) ?_
      rw [one_mul]
      have hSumLeAll : (∑ r ∈ (Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
            resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))),
          (gridSubPts B (D₀ * k₃ * d)
            ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))).card) ≤
          ((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).erase u).card := by
        have hEraseEq : (gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).erase u =
            gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)) :=
          Finset.erase_eq_of_notMem fun h => huNot (Finset.mem_filter.mp h).1
        rw [hEraseEq]
        have hDisjR : (((Finset.range D₀ ×ˢ Finset.range D₀).filter (fun r =>
            resOnly = true → (D₀ : ℤ) ∣ ((d : ℤ) * (a.1 * (r.1 : ℤ) + a.2 * (r.2 : ℤ)))) : Finset _) :
            Set (ℕ × ℕ)).PairwiseDisjoint (fun r => gridSubPts B (D₀ * k₃ * d)
              ((u.1.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.1 : ℤ), (u.2.1 : ℤ) + ((k₃ * d : ℕ) : ℤ) * (r.2 : ℤ))) := by
          intro r₁ hr₁ r₂ hr₂ hne
          rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
          have hr1B := Finset.mem_product.mp (Finset.mem_filter.mp hr₁).1
          have hr2B := Finset.mem_product.mp (Finset.mem_filter.mp hr₂).1
          have hkdPos : 0 < k₃ * d := Nat.mul_pos hk₃ (by have := (Finset.mem_Icc.mp hd).1; omega)
          have hX : r₁.1 = r₂.1 := by
            rcases h1.1 with ⟨q1, hq1⟩; rcases h2.1 with ⟨q2, hq2⟩
            have hDvd : ((D₀ * k₃ * d : ℕ) : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * ((r₂.1 : ℤ) - (r₁.1 : ℤ))) :=
              ⟨q1 - q2, by push_cast at hq1 hq2 ⊢; linear_combination hq1 - hq2⟩
            have hDvd2 : (D₀ : ℤ) ∣ ((r₂.1 : ℤ) - (r₁.1 : ℤ)) := by
              rcases hDvd with ⟨q, hq⟩; refine ⟨q, ?_⟩
              have hkdZ : ((k₃ * d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hkdPos.ne'
              exact mul_left_cancel₀ hkdZ (by push_cast at hq ⊢; linear_combination hq)
            rcases hDvd2 with ⟨q, hq⟩
            have hL1 := Finset.mem_range.mp hr1B.1; have hL2 := Finset.mem_range.mp hr2B.1
            have hq0 : q = 0 := by
              by_contra hqNe; have := Int.natAbs_pos.mpr hqNe
              have hBig : (D₀ : ℤ) ≤ |(r₂.1 : ℤ) - (r₁.1 : ℤ)| := by
                rw [hq, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast]
                nlinarith [show (1 : ℤ) ≤ (q.natAbs : ℤ) by exact_mod_cast this]
              have hSmall : |(r₂.1 : ℤ) - (r₁.1 : ℤ)| < (D₀ : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
              omega
            rw [hq0, mul_zero] at hq; omega
          have hY : r₁.2 = r₂.2 := by
            rcases h1.2 with ⟨q1, hq1⟩; rcases h2.2 with ⟨q2, hq2⟩
            have hDvd : ((D₀ * k₃ * d : ℕ) : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * ((r₂.2 : ℤ) - (r₁.2 : ℤ))) :=
              ⟨q1 - q2, by push_cast at hq1 hq2 ⊢; linear_combination hq1 - hq2⟩
            have hDvd2 : (D₀ : ℤ) ∣ ((r₂.2 : ℤ) - (r₁.2 : ℤ)) := by
              rcases hDvd with ⟨q, hq⟩; refine ⟨q, ?_⟩
              have hkdZ : ((k₃ * d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hkdPos.ne'
              exact mul_left_cancel₀ hkdZ (by push_cast at hq ⊢; linear_combination hq)
            rcases hDvd2 with ⟨q, hq⟩
            have hL1 := Finset.mem_range.mp hr1B.2; have hL2 := Finset.mem_range.mp hr2B.2
            have hq0 : q = 0 := by
              by_contra hqNe; have := Int.natAbs_pos.mpr hqNe
              have hBig : (D₀ : ℤ) ≤ |(r₂.2 : ℤ) - (r₁.2 : ℤ)| := by
                rw [hq, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast]
                nlinarith [show (1 : ℤ) ≤ (q.natAbs : ℤ) by exact_mod_cast this]
              have hSmall : |(r₂.2 : ℤ) - (r₁.2 : ℤ)| < (D₀ : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
              omega
            rw [hq0, mul_zero] at hq; omega
          exact hne (Prod.ext hX hY)
        rw [← Finset.card_biUnion hDisjR]
        refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvR⟩
        rcases Finset.mem_filter.mp hvR with ⟨hvB, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        exact Finset.mem_filter.mpr ⟨hvB,
          ⟨(D₀ : ℤ) * q1 + (r.1 : ℤ), by push_cast at hq1 ⊢; linear_combination hq1⟩,
          ⟨(D₀ : ℤ) * q2 + (r.2 : ℤ), by push_cast at hq2 ⊢; linear_combination hq2⟩⟩
      exact_mod_cast hSumLeAll
    exact le_trans (Finset.sum_le_sum hLe) (mobius_large_div_tail_le hnPos hk₃ hDcut bands B hBIff hLPos u)
  have hTail : |∑ d ∈ Finset.Icc (D_cut + 1) n, (Tu w d - Tu w' d)| ≤
      8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      16 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hTri : ∀ d ∈ Finset.Icc (D_cut + 1) n,
        |Tu w d - Tu w' d| ≤ |Tu w d| + |Tu w' d| := fun _ _ => abs_sub _ _
    refine le_trans (Finset.sum_le_sum hTri) ?_
    rw [Finset.sum_add_distrib]
    dsimp only [Tu]
    have h2x : 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) + 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) =
        8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) := by ring
    linarith [hLargeSum w hwNot, hLargeSum w' hw'Not, h2x]
  change |∑ d ∈ Finset.Icc 1 D_cut, (Tu w d - Tu w' d)| +
    |∑ d ∈ Finset.Icc (D_cut + 1) n, (Tu w d - Tu w' d)| ≤ _
  linarith only [hSmall, hTail]

/-- **FULL MÖBIUS CHARACTER BOX BOUND (`mobius_char_box_bound_le`)**:
    For ANY box-with-linear-bands `B`, `k₃ ≥ 1`, `D₀ ≥ 1`, `D_cut ≥ 1`, `a : ℤ × ℤ`, and `w, w' ∉ B`,
    defines the primitive character sum `M_χ(u) := ∑_{v ∈ B, v = u + k₃ e, prim e} addChar2D D₀ a (v - u)`.
    Then BOTH:
    1. `|(M_χ w).re - (M_χ w').re|` (oscillation of `Re T_χ` across `w, w'`), AND
    2. `|(M_χ w).im|` (VALUE of `Im T_χ` at a single `w`!)
    are bounded by:
    ```
      2 * (2 + 10 H) * (D₀ * (L / k₃) * (1 + ln n) + D₀² * D_cut)
        + 8 * (L / k₃)² / D_cut + 16 * (n / L + 1) * (L / k₃) + 16 * (n / L + 1)²!
    ``` -/
theorem mobius_char_box_bound_le {n u₀ v₀ L₁ L₂ H k₃ D₀ D_cut : ℕ}
    (hn2 : 2 ≤ n) (hk₃ : 0 < k₃) (hD₀ : 0 < D₀) (hDcut : 1 ≤ D_cut) (hDcutLe : D_cut ≤ n)
    (bands : Fin H → LinearBand) (B : Finset (Fin n × Fin n))
    (hBIff : ∀ p : Fin n × Fin n, p ∈ B ↔
      u₀ ≤ p.1.1 ∧ p.1.1 < u₀ + L₁ ∧ v₀ ≤ p.2.1 ∧ p.2.1 < v₀ + L₂ ∧
      ∀ i, (bands i).memZ ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    (hLPos : 1 ≤ max L₁ L₂)
    (a : ℤ × ℤ) (w w' : Fin n × Fin n) (hwNot : w ∉ B) (hw'Not : w' ∉ B) :
    let L := max L₁ L₂
    let Mχ : (Fin n × Fin n) → ℂ := fun u =>
      ∑ v ∈ (gridSubPts B k₃ ((u.1.1 : ℤ), (u.2.1 : ℤ))).filter (fun v =>
          IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))),
        addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))
    let B_err : ℝ :=
      2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) +
      8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      16 * (((n / L + 1 : ℕ) : ℝ) ^ 2)
    |(Mχ w).re - (Mχ w').re| ≤ B_err ∧ |(Mχ w).im| ≤ B_err := by
  intro L Mχ B_err
  have hnPos : 0 < n := by omega
  have hMobC : ∀ u : Fin n × Fin n, u ∉ B →
      Mχ u = ∑ d ∈ Finset.Icc 1 n, ((μ d : ℝ) : ℂ) *
        ∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) := by
    intro u huNot
    let Gu := gridSubPts B k₃ ((u.1.1 : ℤ), (u.2.1 : ℤ))
    have hSubGu : ∀ d ∈ Finset.Icc 1 n,
        gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)) =
        Gu.filter fun v => d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors := by
      intro d hd
      have hkZ : (k₃ : ℤ) ≠ 0 := by exact_mod_cast hk₃.ne'
      ext v; simp only [Gu, gridSubPts, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hvB, hdx, hdy⟩
        have hdxK : (k₃ : ℤ) ∣ ((v.1.1 : ℤ) - (u.1.1 : ℤ)) := dvd_trans (by exact_mod_cast Nat.dvd_mul_right k₃ d) hdx
        have hdyK : (k₃ : ℤ) ∣ ((v.2.1 : ℤ) - (u.2.1 : ℤ)) := dvd_trans (by exact_mod_cast Nat.dvd_mul_right k₃ d) hdy
        have hvuNe : v ≠ u := fun hEq => huNot (hEq ▸ hvB)
        have heNe : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) ≠ (0, 0) := by
          intro h0; apply hvuNe
          have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
          have h0x := congrArg Prod.fst h0; have h0y := congrArg Prod.snd h0
          dsimp only at h0x h0y
          rw [h0x, mul_zero] at h1; rw [h0y, mul_zero] at h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        refine ⟨⟨hvB, hdxK, hdyK⟩, ?_, (gcdVec_pos_of_ne_zero heNe).ne'⟩
        unfold gcdVec; refine Nat.dvd_gcd ?_ ?_
        · rcases hdx with ⟨q, hq⟩; refine Int.ofNat_dvd_left.mp ⟨q, ?_⟩
          rw [hq, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
        · rcases hdy with ⟨q, hq⟩; refine Int.ofNat_dvd_left.mp ⟨q, ?_⟩
          rw [hq, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hkZ]
      · rintro ⟨⟨hvB, hdxK, hdyK⟩, hdG, _⟩
        unfold gcdVec at hdG
        have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
        rcases Int.ofNat_dvd_left.mpr (dvd_trans hdG (Nat.gcd_dvd_left _ _)) with ⟨q1, hq1⟩
        rcases Int.ofNat_dvd_left.mpr (dvd_trans hdG (Nat.gcd_dvd_right _ _)) with ⟨q2, hq2⟩
        exact ⟨hvB, ⟨q1, by rw [Nat.cast_mul]; linear_combination -h1 + (k₃ : ℤ) * hq1⟩,
          ⟨q2, by rw [Nat.cast_mul]; linear_combination -h2 + (k₃ : ℤ) * hq2⟩⟩
    symm
    have hSwap : (∑ d ∈ Finset.Icc 1 n, ((μ d : ℝ) : ℂ) * ∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) =
        ∑ v ∈ Gu, (∑ d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors, ((μ d : ℝ) : ℂ)) *
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) := by
      have h1 : (∑ d ∈ Finset.Icc 1 n, ((μ d : ℝ) : ℂ) * ∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
            addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) =
          ∑ d ∈ Finset.Icc 1 n, ∑ v ∈ Gu,
            if d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors then
              ((μ d : ℝ) : ℂ) * addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hSubGu d hd, Finset.mul_sum, Finset.sum_filter]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      have hSubDiv : (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors ⊆
          Finset.Icc 1 n := by
        intro d hd; rcases Nat.mem_divisors.mp hd with ⟨hdvd, hgNe⟩
        have hdxK := (Finset.mem_filter.mp hv).2.1; have hdyK := (Finset.mem_filter.mp hv).2.2
        have h1 := Int.mul_ediv_cancel' hdxK; have h2 := Int.mul_ediv_cancel' hdyK
        have hRx : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ n := by
          have := v.1.2; have := u.1.2
          have hM : k₃ * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs = ((v.1.1 : ℤ) - (u.1.1 : ℤ)).natAbs := by
            have := congrArg Int.natAbs h1; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
          have hAbsN : ((v.1.1 : ℤ) - (u.1.1 : ℤ)).natAbs ≤ n := by omega
          have hK1 : 1 * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ k₃ * (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs :=
            Nat.mul_le_mul_right _ hk₃
          omega
        have hRy : (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ n := by
          have := v.2.2; have := u.2.2
          have hM : k₃ * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs = ((v.2.1 : ℤ) - (u.2.1 : ℤ)).natAbs := by
            have := congrArg Int.natAbs h2; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
          have hAbsN : ((v.2.1 : ℤ) - (u.2.1 : ℤ)).natAbs ≤ n := by omega
          have hK1 : 1 * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs ≤ k₃ * (((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)).natAbs :=
            Nat.mul_le_mul_right _ hk₃
          omega
        have hGLe : gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) ≤ n := by
          unfold gcdVec
          by_cases hx0 : (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ)).natAbs = 0
          · rw [hx0, Nat.gcd_zero_left]; exact hRy
          · exact le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hx0)) hRx
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hgNe),
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hgNe) hdvd) hGLe⟩
      have hFiltEq : (Finset.Icc 1 n).filter (fun d => d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors) =
          (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors := by
        ext d; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSubDiv h, h⟩⟩
      rw [hFiltEq]
    rw [hSwap]
    have hEval : ∀ v ∈ Gu,
        (∑ d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors, ((μ d : ℝ) : ℂ)) *
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) =
        if IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) then
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) else 0 := by
      intro v _
      have hC : (∑ d ∈ (gcdVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ))).divisors, ((μ d : ℝ) : ℂ)) =
          if IsPrimitiveVec (((v.1.1 : ℤ) - (u.1.1 : ℤ)) / (k₃ : ℤ), ((v.2.1 : ℤ) - (u.2.1 : ℤ)) / (k₃ : ℤ)) then 1 else 0 := by
        rw [← Complex.ofReal_sum, sum_moebius_divisors_eq]
        unfold IsPrimitiveVec gcdVec; split_ifs <;> simp
      rw [hC]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hEval, ← Finset.sum_filter]
  -- Helper: when `D₀ ∣ (k₃ d a.1) ∧ D₀ ∣ (k₃ d a.2)`, `addChar2D D₀ a (v - u) = 1` on `gridSubPts B (k₃ d) u`!
  have hTrivChar : ∀ (d : ℕ) (u : Fin n × Fin n),
      ((D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.1) ∧ (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.2)) →
      (∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
        addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) =
      ((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).card : ℂ) := by
    intro d u ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
    have hOne : ∀ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
        addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ)) = 1 := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
      unfold addChar2D
      have hArg : (((2 * Real.pi * ((a.1 * ((v.1.1 : ℤ) - (u.1.1 : ℤ)) + a.2 * ((v.2.1 : ℤ) - (u.2.1 : ℤ)) : ℤ) : ℝ) / (D₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((m1 * q1 + m2 * q2 : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
        have hDne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
        have hNum : a.1 * ((v.1.1 : ℤ) - (u.1.1 : ℤ)) + a.2 * ((v.2.1 : ℤ) - (u.2.1 : ℤ)) =
            (D₀ : ℤ) * (m1 * q1 + m2 * q2) := by
          rw [hq1, hq2]; linear_combination q1 * hm1 + q2 * hm2
        rw [hNum]; push_cast; field_simp [hDne]
      rw [hArg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hOne, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Split `Icc 1 n = Icc 1 D_cut ∪ Icc (D_cut + 1) n`!
  have hSplitD : Finset.Icc 1 n = Finset.Icc 1 D_cut ∪ Finset.Icc (D_cut + 1) n := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hDisjD : Disjoint (Finset.Icc 1 D_cut) (Finset.Icc (D_cut + 1) n) := by
    rw [Finset.disjoint_left]; intro d h1 h2; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hLargeU : ∀ u : Fin n × Fin n, u ∉ B →
      (∑ d ∈ Finset.Icc (D_cut + 1) n,
        ‖((μ d : ℝ) : ℂ) * ∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
          addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))‖) ≤
      4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
      8 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
      8 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
    intro u huNot
    refine le_trans (Finset.sum_le_sum fun d _ => ?_) (mobius_large_div_tail_le hnPos hk₃ hDcut bands B hBIff hLPos u)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hEraseEq : (gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).erase u =
        gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)) :=
      Finset.erase_eq_of_notMem fun h => huNot (Finset.mem_filter.mp h).1
    rw [hEraseEq]
    have hS : ‖∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
        addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))‖ ≤
        ((gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ))).card : ℝ) := by
      calc _ ≤ ∑ _v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)), (1 : ℝ) :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => by rw [addChar2D_norm])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (mul_le_mul (abs_moebius_real_le_one d) hS (norm_nonneg _) zero_le_one) (by rw [one_mul])
  have hHarmDcut : (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    have hSub : Finset.Icc 1 D_cut ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hDcutLe
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity)
      (harmonic_sum_bounds (by omega : 1 ≤ n)).2
  -- Prove BOTH (1) `|(Mχ w).re - (Mχ w').re| ≤ B_err` and (2) `|(Mχ w).im| ≤ B_err`!
  let Su : (Fin n × Fin n) → ℕ → ℂ := fun u d =>
    ((μ d : ℝ) : ℂ) * ∑ v ∈ gridSubPts B (k₃ * d) ((u.1.1 : ℤ), (u.2.1 : ℤ)),
      addChar2D D₀ a ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))
  constructor
  · rw [hMobC w hwNot, hMobC w' hw'Not, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib,
        hSplitD, Finset.sum_union hDisjD]
    refine le_trans (abs_add_le _ _) ?_
    have hS1 : |∑ d ∈ Finset.Icc 1 D_cut, ((Su w d).re - (Su w' d).re)| ≤
        2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ d ∈ Finset.Icc 1 D_cut, |(Su w d).re - (Su w' d).re|
          ≤ ∑ d ∈ Finset.Icc 1 D_cut,
              2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            dsimp only [Su]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [← mul_sub, abs_mul]
            refine le_trans (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d) (abs_nonneg _)) ?_
            rw [one_mul]
            by_cases hTr : (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.1) ∧ (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.2)
            · rw [hTrivChar d w hTr, hTrivChar d w' hTr, Complex.natCast_re, Complex.natCast_re]
              have hG := gridSubPts_diff_le (Nat.mul_pos hk₃ hd1) bands B hBIff ((w.1.1 : ℤ), (w.2.1 : ℤ)) ((w'.1.1 : ℤ), (w'.2.1 : ℤ))
              have hDiv : ((L / (k₃ * d) : ℕ) : ℝ) ≤ (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) := by
                have := Nat.cast_div_le (α := ℝ) (m := L) (n := k₃ * d); push_cast at this; exact this
              have hD1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
              have hD2 : (1 : ℝ) ≤ (D₀ : ℝ) ^ 2 := by nlinarith
              have hBase : ((L / (k₃ * d) + 1 : ℕ) : ℝ) ≤ (D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2) := by
                push_cast
                have hM1 : (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) ≤ (D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) := by
                  rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hD1
                linarith
              have h2 := mul_le_mul_of_nonneg_left hBase (by positivity : (0 : ℝ) ≤ ((2 + 10 * H : ℕ) : ℝ))
              linarith [show (0 : ℝ) ≤ ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) by positivity]
            · have h1 := le_trans (Complex.abs_re_le_norm _) (char_sum_grid_bound_le hk₃ hd1 hD₀ bands B hBIff a hTr w)
              have h2 := le_trans (Complex.abs_re_le_norm _) (char_sum_grid_bound_le hk₃ hd1 hD₀ bands B hBIff a hTr w')
              have hTri := abs_sub
                ((∑ v ∈ gridSubPts B (k₃ * d) ((w.1.1 : ℤ), (w.2.1 : ℤ)), addChar2D D₀ a ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))).re)
                ((∑ v ∈ gridSubPts B (k₃ * d) ((w'.1.1 : ℤ), (w'.2.1 : ℤ)), addChar2D D₀ a ((v.1.1 : ℤ) - (w'.1.1 : ℤ), (v.2.1 : ℤ) - (w'.2.1 : ℤ))).re)
              linarith
        _ = 2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) +
              ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                show ((D_cut + 1 - 1 : ℕ) : ℝ) = (D_cut : ℝ) by exact_mod_cast (by omega : D_cut + 1 - 1 = D_cut), Finset.mul_sum]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun _ _ => by ring
            · ring
        _ ≤ 2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hHarmDcut (by positivity)) le_rfl) (by positivity)
    have hS2 : |∑ d ∈ Finset.Icc (D_cut + 1) n, ((Su w d).re - (Su w' d).re)| ≤
        8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
        16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
        16 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hStep : ∀ d ∈ Finset.Icc (D_cut + 1) n,
          |(Su w d).re - (Su w' d).re| ≤ ‖Su w d‖ + ‖Su w' d‖ := fun _ _ =>
        le_trans (abs_sub _ _) (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
      refine le_trans (Finset.sum_le_sum hStep) ?_
      rw [Finset.sum_add_distrib]; dsimp only [Su]
      have h2x : 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) + 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) =
          8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) := by ring
      linarith [hLargeU w hwNot, hLargeU w' hw'Not, h2x]
    change |∑ d ∈ Finset.Icc 1 D_cut, ((Su w d).re - (Su w' d).re)| +
      |∑ d ∈ Finset.Icc (D_cut + 1) n, ((Su w d).re - (Su w' d).re)| ≤ _
    linarith only [hS1, hS2]
  · rw [hMobC w hwNot, Complex.im_sum, hSplitD, Finset.sum_union hDisjD]
    refine le_trans (abs_add_le _ _) ?_
    have hS1 : |∑ d ∈ Finset.Icc 1 D_cut, (Su w d).im| ≤
        2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ d ∈ Finset.Icc 1 D_cut, |(Su w d).im|
          ≤ ∑ d ∈ Finset.Icc 1 D_cut,
              2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            dsimp only [Su]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [abs_mul]
            refine le_trans (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d) (abs_nonneg _)) ?_
            rw [one_mul]
            by_cases hTr : (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.1) ∧ (D₀ : ℤ) ∣ (((k₃ * d : ℕ) : ℤ) * a.2)
            · rw [hTrivChar d w hTr, Complex.natCast_im, abs_zero]; positivity
            · have h1 := le_trans (Complex.abs_im_le_norm _) (char_sum_grid_bound_le hk₃ hd1 hD₀ bands B hBIff a hTr w)
              linarith [show (0 : ℝ) ≤ ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * (L : ℝ) / ((k₃ : ℝ) * (d : ℝ)) + ((D₀ : ℝ) ^ 2)) by positivity]
        _ = 2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) +
              ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                show ((D_cut + 1 - 1 : ℕ) : ℝ) = (D_cut : ℝ) by exact_mod_cast (by omega : D_cut + 1 - 1 = D_cut), Finset.mul_sum]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun _ _ => by ring
            · ring
        _ ≤ 2 * ((2 + 10 * H : ℕ) : ℝ) * ((D₀ : ℝ) * ((L : ℝ) / (k₃ : ℝ)) * (1 + Real.log (n : ℝ)) + ((D₀ : ℝ) ^ 2) * (D_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hHarmDcut (by positivity)) le_rfl) (by positivity)
    have hS2 : |∑ d ∈ Finset.Icc (D_cut + 1) n, (Su w d).im| ≤
        8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
        16 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) +
        16 * (((n / L + 1 : ℕ) : ℝ) ^ 2) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun _ _ => Complex.abs_im_le_norm _) ?_
      have hL := hLargeU w hwNot
      dsimp only [Su]
      have h2x : 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) + 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) =
          8 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) := by ring
      linarith [h2x, show (0 : ℝ) ≤ 4 * (((L : ℝ) / (k₃ : ℝ)) ^ 2) / (D_cut : ℝ) +
        8 * ((n / L + 1 : ℕ) : ℝ) * ((L : ℝ) / (k₃ : ℝ)) + 8 * (((n / L + 1 : ℕ) : ℝ) ^ 2) by positivity]
    change |∑ d ∈ Finset.Icc 1 D_cut, (Su w d).im| + |∑ d ∈ Finset.Icc (D_cut + 1) n, (Su w d).im| ≤ _
    linarith only [hS1, hS2]

end NoThreeInLine.Closure
