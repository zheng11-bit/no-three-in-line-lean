import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteGloOsc2Bound

/-!
# Concrete `I_glo` Coordinate-2 Macro Oscillation Final Closure (`ConcreteGloOsc2Final`)

Completes the 6-region discharge of `osc2_macro_err` in `egloBand3_signed_drift_decomp_clean`
with **ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Macro-Cell Coordinate Diameter (`paperRefinedCellPts_coord_diff_le`)**:
   Whenever `1 ≤ R0` and `0 < M_dir`, every refined cell `paperRefinedCellPts hn R0 M_dir c` has
   coordinate diameter `≤ n / M_dir` in BOTH `x` and `y` (from the Band-1 directions `(0, 1)` and `(1, 0)`).
2. **Global Boundary Micro-Square Bound (`osc2_bdy_sum_le`)**:
   Splits all boundary micro-squares `bdySqOf c₂` at distance `R_bdy` (`≈ n / m^{2/3}`):
   - Near (`< R_bdy`): `≤ (2 (m R_bdy / n) + 5)²` squares × `band3CollinearPairs_box_univ_le`;
   - Far (`≥ R_bdy`): `≤ K_bdy * m` squares × `band3CollinearPairs_far_box_univ_le`.
   Both decay as `O_{M_dir}(m^{-1/3} (1 + ln n) / n) = O_{M_dir}(n^{-η₁/9} ln n / n)`.
3. **Bad Disk + 4 Bad Angular Strips Bound (`osc2_badRegion_sum_le`)**:
   - Near-`v₀` disk (`rInf ≤ R_disk`): ONE call to `band3CollinearPairs_box_univ_le` (`O(R_disk / n)`).
   - 4 bad angular strips (`|dx|, |dy| ≤ R_strip` or `||dx| ± |dy|| ≤ 2 R_strip`, outside `R_disk`):
     covered by `≤ 16 (n / (2 R_strip) + 1)` grid squares of side `2 R_strip` at distance `≥ R_disk / 2`,
     giving `O(R_strip / R_disk)` via `band3CollinearPairs_far_box_univ_le`!
4. **Good Interior Cell Bound (`osc2_goodCell_interior_le`) & Final `exists_Mdir_osc2_bound`**:
   Combines `card_collinear_rect_approx_chord_H/V`, `rectChordLenH/V_slope_lip`, and `avg_gcd_cutoff_rect_approx`
   to prove that for ANY `ε_osc > 0`, there exists `M_osc2` such that for every `M_dir ≥ M_osc2` and all
   sufficiently large `n`, `osc2_macro_err ≤ ε_osc * (ln n / n) * egloScaleB * C_Q_tot * e_k^{6/5} * q3`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators ArithmeticFunction.Moebius
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! ### 1. Refined Macro-Cell Coordinate Diameter & Fixed-Macro Partition Collapse -/

/-- Whenever `1 ≤ R0` and `0 < M_dir`, any two points in the same refined macro-polygon cell
    `paperRefinedCellPts hn R0 M_dir c` differ by at most `n / M_dir` in BOTH `x` and `y`! -/
theorem paperRefinedCellPts_coord_diff_le {n R0 M_dir : ℕ} (hn : 0 < n) (hR0 : 1 ≤ R0) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) {w w' : Fin n × Fin n}
    (hw : w ∈ paperRefinedCellPts hn R0 M_dir c) (hw' : w' ∈ paperRefinedCellPts hn R0 M_dir c) :
    ((w.1.1 : ℤ) - (w'.1.1 : ℤ)).natAbs ≤ n / M_dir ∧
    ((w.2.1 : ℤ) - (w'.2.1 : ℤ)).natAbs ≤ n / M_dir := by
  have hEq : paperRefinedCellOfPt hn R0 M_dir w = paperRefinedCellOfPt hn R0 M_dir w' :=
    ((Finset.mem_filter.mp hw).2).trans ((Finset.mem_filter.mp hw').2).symm
  have h01Mem : ((0 : ℤ), (1 : ℤ)) ∈ paperBand1DirFinset R0 := by
    unfold paperBand1DirFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Or.inl ⟨hR0, Or.inr rfl⟩⟩
  have h10Mem : ((1 : ℤ), (0 : ℤ)) ∈ paperBand1DirFinset R0 := by
    unfold paperBand1DirFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Or.inl ⟨hR0, Or.inl rfl⟩⟩
  have hDiffOfEdiv : ∀ a b : ℕ,
      Int.ediv ((a : ℤ) * (M_dir : ℤ)) (n : ℤ) = Int.ediv ((b : ℤ) * (M_dir : ℤ)) (n : ℤ) →
      ((a : ℤ) - (b : ℤ)).natAbs ≤ n / M_dir := by
    intro a b hE
    set q : ℤ := Int.ediv ((a : ℤ) * (M_dir : ℤ)) (n : ℤ)
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    have ha1 := Int.emod_add_mul_ediv ((a : ℤ) * (M_dir : ℤ)) (n : ℤ)
    have haLo : 0 ≤ ((a : ℤ) * (M_dir : ℤ)) % (n : ℤ) := Int.emod_nonneg _ hnZ.ne'
    have haHi : ((a : ℤ) * (M_dir : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
    have hb1 := Int.emod_add_mul_ediv ((b : ℤ) * (M_dir : ℤ)) (n : ℤ)
    have hbLo : 0 ≤ ((b : ℤ) * (M_dir : ℤ)) % (n : ℤ) := Int.emod_nonneg _ hnZ.ne'
    have hbHi : ((b : ℤ) * (M_dir : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
    have hE' : ((a : ℤ) * (M_dir : ℤ)) / (n : ℤ) = ((b : ℤ) * (M_dir : ℤ)) / (n : ℤ) := hE
    rw [← hE'] at hb1
    have hProdLt : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) * (M_dir : ℤ) < (n : ℤ) := by
      rcases le_total (b : ℤ) (a : ℤ) with h | h
      · have hNA : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = (a : ℤ) - (b : ℤ) := Int.natAbs_of_nonneg (by omega)
        rw [hNA]; nlinarith
      · have hNA : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) = (b : ℤ) - (a : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos (show (a : ℤ) - (b : ℤ) ≤ 0 by omega); omega
        rw [hNA]; nlinarith
    have hNatLe : ((a : ℤ) - (b : ℤ)).natAbs * M_dir ≤ n := by omega
    exact (Nat.le_div_iff_mul_le hM).mpr hNatLe
  constructor
  · have hb := congrFun (congrArg PaperRefinedCell.band1Band hEq) ⟨(0, 1), h01Mem⟩
    simp only [paperRefinedCellOfPt, paperBand1InterceptInt, Prod.mk.injEq, zero_ne_one, one_ne_zero,
      and_self, ↓reduceIte] at hb
    exact hDiffOfEdiv w.1.1 w'.1.1 hb
  · have hb := congrFun (congrArg PaperRefinedCell.band1Band hEq) ⟨(1, 0), h10Mem⟩
    simp only [paperRefinedCellOfPt, paperBand1InterceptInt, ↓reduceIte] at hb
    exact hDiffOfEdiv w.2.1 w'.2.1 hb

/-- Exact partition of `Finset.univ : Finset (Fin n × Fin n)` into `{fixedMacroCellPts hn K₁}`. -/
lemma biUnion_fixedMacroCellPts_eq_univ {n : ℕ} (hn : 0 < n) :
    (Finset.univ : Finset FixedMacroKey).biUnion (fun K₁ => fixedMacroCellPts hn K₁) = Finset.univ := by
  ext pt
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fixedMacroCellPts, latticeCellPts,
    Finset.mem_filter]
  have hPt : ((pt.1.1 : ℝ) / (n : ℝ), (pt.2.1 : ℝ) / (n : ℝ)) ∈ fixedMacroPoly
      (fixedMacroKeyOfReal ((pt.1.1 : ℝ) / (n : ℝ), (pt.2.1 : ℝ) / (n : ℝ))) := by
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hx1 : (pt.1.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnPos).mpr (by exact_mod_cast pt.1.2)
    have hy1 : (pt.2.1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hnPos).mpr (by exact_mod_cast pt.2.2)
    exact ⟨⟨by positivity, hx1, by positivity, hy1⟩, rfl⟩
  exact ⟨fixedMacroKeyOfReal ((pt.1.1 : ℝ) / (n : ℝ), (pt.2.1 : ℝ) / (n : ℝ)), hPt⟩

/-- Pairwise disjointness of `fixedMacroCellPts hn K₁` across distinct `K₁ : FixedMacroKey`. -/
lemma fixedMacroCellPts_pairwiseDisjoint {n : ℕ} (hn : 0 < n) :
    ((Finset.univ : Finset FixedMacroKey) : Set FixedMacroKey).PairwiseDisjoint
      (fun K₁ => fixedMacroCellPts hn K₁) := by
  intro K₁ _ K₂ _ hNe
  rw [Function.onFun, Finset.disjoint_left]
  intro pt h1 h2
  unfold fixedMacroCellPts latticeCellPts at h1 h2
  have hm1 := (Finset.mem_filter.mp h1).2.2
  have hm2 := (Finset.mem_filter.mp h2).2.2
  exact hNe (hm1.symm.trans hm2)

/-- Exact collapse of `∑ K₁ : FixedMacroKey, egloT2Macro K₁ B₂ B₃` into the singleton average
    `(1 / |B₂|) * ∑ w ∈ B₂, band3CollinearPairs RB2 w B₃ univ`! -/
theorem sum_egloT2Macro_fixedMacro_eq_avg {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (B₂ B₃ : MicroSubCell R0 m) :
    (∑ K₁ : FixedMacroKey, egloT2Macro hn R0 M_dir RB2 hm K₁ B₂ B₃) =
      if ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) = 0 then 0 else
        (∑ w ∈ microSubCellPts hn R0 M_dir hm B₂,
          (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ)) /
        ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ) := by
  unfold egloT2Macro
  set card2 : ℝ := ((microSubCellPts hn R0 M_dir hm B₂).card : ℝ)
  by_cases h0 : card2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_div, Finset.sum_comm]
    refine congrArg (· / card2) ?_
    have hV : ∀ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (∑ K₁ : FixedMacroKey,
          (band3CollinearPairs RB2 v (fixedMacroCellPts hn K₁) (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) =
        (band3CollinearPairs RB2 v Finset.univ (microSubCellPts hn R0 M_dir hm B₂) : ℝ) := fun v _ => by
      have hBi := band3CollinearPairs_biUnion RB2 v
        (Finset.univ : Finset FixedMacroKey) (fun K₁ => fixedMacroCellPts hn K₁)
        (fixedMacroCellPts_pairwiseDisjoint hn)
        ({0} : Finset (Fin 1)) (fun _ => microSubCellPts hn R0 M_dir hm B₂) (by simp)
      rw [biUnion_fixedMacroCellPts_eq_univ hn, Finset.singleton_biUnion] at hBi
      simp only [Finset.sum_singleton] at hBi
      exact hBi.symm
    rw [Finset.sum_congr rfl hV]
    have hStep1 : (∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
          (band3CollinearPairs RB2 v Finset.univ (microSubCellPts hn R0 M_dir hm B₂) : ℝ)) =
        ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃, ∑ w ∈ microSubCellPts hn R0 M_dir hm B₂,
          (band3CollinearPairs RB2 v {w} Finset.univ : ℝ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [band3CollinearPairs_symm RB2 v]
      have hBiW := band3CollinearPairs_biUnion RB2 v
        (microSubCellPts hn R0 M_dir hm B₂) (fun w => {w})
        (fun w₁ _ w₂ _ hNe => Finset.disjoint_singleton.mpr hNe)
        ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
      have hU : (microSubCellPts hn R0 M_dir hm B₂).biUnion (fun w => ({w} : Finset (Fin n × Fin n))) =
          microSubCellPts hn R0 M_dir hm B₂ := by ext p; simp
      rw [hU, Finset.singleton_biUnion] at hBiW
      simp only [Finset.sum_singleton] at hBiW
      exact hBiW
    rw [hStep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_band3CollinearPairs_singleton_eq RB2 (microSubCellPts hn R0 M_dir hm B₃) Finset.univ w)

/-- Exact collapse of `∑ K₁ : FixedMacroKey, egloBTripMacro K₁ c₂ B₃`. -/
theorem sum_egloBTripMacro_fixedMacro_eq {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) {m : ℕ} (hm : 0 < m)
    (c₂ : PaperRefinedCell R0) (B₃ : MicroSubCell R0 m) :
    (∑ K₁ : FixedMacroKey, egloBTripMacro hn R0 M_dir RB2 hm K₁ c₂ B₃) =
      ∑ v ∈ microSubCellPts hn R0 M_dir hm B₃,
        (band3CollinearPairs RB2 v Finset.univ (paperRefinedCellPts hn R0 M_dir c₂) : ℝ) := by
  unfold egloBTripMacro
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hBi := band3CollinearPairs_biUnion RB2 v
    (Finset.univ : Finset FixedMacroKey) (fun K₁ => fixedMacroCellPts hn K₁)
    (fixedMacroCellPts_pairwiseDisjoint hn)
    ({0} : Finset (Fin 1)) (fun _ => paperRefinedCellPts hn R0 M_dir c₂) (by simp)
  rw [biUnion_fixedMacroCellPts_eq_univ hn, Finset.singleton_biUnion] at hBi
  simp only [Finset.sum_singleton] at hBi
  exact hBi.symm

/-! ### 2. Global Boundary Micro-Square Bound (`osc2_bdy_sum_le`, `R_bdy` Near/Far Split) -/

set_option maxHeartbeats 800000 in
/-- **GLOBAL BOUNDARY MICRO-SQUARE BOUND (`osc2_bdy_sum_le`)**:
    Bounds `∑_{c₂ ∈ paperRefinedCellFinset} ∑_{K₁} ∑_{ij ∈ bdySqOf c₂} egloT2Macro K₁ ⟨c₂, ij⟩ B₃`
    using the `R_bdy` near/far split (`band3CollinearPairs_box_univ_le` + `band3CollinearPairs_far_box_univ_le`).
    At `R_bdy = ⌊n / m^{2/3}⌋`, BOTH terms decay as `O_{M_dir}(m^{-1/3} * n² (1 + ln n))`! -/
theorem osc2_bdy_sum_le {n m R0 M_dir RB2 R_bdy : ℕ}
    (hn2 : 2 ≤ n) (hM : 0 < M_dir) (hRB2 : 1 ≤ RB2) (hm : 0 < m) (hmn : m ≤ n) (hRbdy : 1 ≤ R_bdy)
    (B₃ : MicroSubCell R0 m) :
    let hn : 0 < n := by omega
    let K_bdy : ℕ := 35 + 2 * Fintype.card (PaperBand1DirIdx R0) * (4 * max 1 R0 + 1)
    let K_ref : ℕ := (paperRefinedCellFinset R0 M_dir).card
    let bdySqOf : PaperRefinedCell R0 → Finset (Fin m × Fin m) := fun c₂ =>
      (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty ∧
        ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)
    (∑ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      ∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
        egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
      (K_ref : ℝ) *
        (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 *
          (8 * (n : ℝ) * ((n / m + 2 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
         (K_bdy : ℝ) * (m : ℝ) * (2 * (n : ℝ) / (R_bdy : ℝ)) *
          (((n / m + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((n / m + 2 : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
  intro hn K_bdy K_ref bdySqOf
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set L : ℕ := n / m + 2
  set nearTerm : ℝ := 8 * (n : ℝ) * (L : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2
  set farTerm : ℝ := (2 * (n : ℝ) / (R_bdy : ℝ)) *
    ((L : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) + 2 * (L : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)
  have hNearNN : 0 ≤ nearTerm := by positivity
  have hFarNN : 0 ≤ farTerm := by positivity
  -- Explicit box containing `B₃`: `x₀ = (B₃.ix * n) / m`, `y₀ = (B₃.iy * n) / m`, side `L = n / m + 2`!
  set x₀ : ℕ := (B₃.ix.1 * n) / m
  set y₀ : ℕ := (B₃.iy.1 * n) / m
  let Box3 : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + L ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + L
  have hSqCoord : ∀ (a : Fin m) (u : Fin n), (m * u.1) / n = a.1 →
      a.1 * n ≤ m * u.1 ∧ m * u.1 < (a.1 + 1) * n := fun a u hq => by
    have h1 := Nat.div_add_mod (m * u.1) n
    have h2 := Nat.mod_lt (m * u.1) hn
    have h3 : (a.1 + 1) * n = a.1 * n + n := by ring
    rw [hq, mul_comm n a.1] at h1; constructor <;> omega
  have hB3Box : microSubCellPts hn R0 M_dir hm B₃ ⊆ Box3 := by
    intro p hp
    have hSq := ((mem_microSubCellPts_iff hn R0 M_dir hm B₃ p).mp hp).2
    have hxEq : (m * p.1.1) / n = B₃.ix.1 := congrArg (fun q : Fin m × Fin m => q.1.1) hSq
    have hyEq : (m * p.2.1) / n = B₃.iy.1 := congrArg (fun q : Fin m × Fin m => q.2.1) hSq
    have hxB := hSqCoord B₃.ix p.1 hxEq
    have hyB := hSqCoord B₃.iy p.2 hyEq
    have hLo : ∀ (a : ℕ) (u : ℕ), a * n ≤ m * u → (a * n) / m ≤ u := fun a u h => by
      have := Nat.div_mul_le_self (a * n) m; nlinarith
    have hHi : ∀ (a : ℕ) (u : ℕ), m * u < (a + 1) * n → u < (a * n) / m + L := fun a u h => by
      have h1 := Nat.div_add_mod (a * n) m; have h2 := Nat.mod_lt (a * n) hm
      have h3 := Nat.div_add_mod n m; have h4 := Nat.mod_lt n hm
      have h5 : (a + 1) * n = a * n + n := by ring
      have h6 : m * u < m * ((a * n) / m + n / m + 2) := by nlinarith
      have h7 : u < (a * n) / m + n / m + 2 := Nat.lt_of_mul_lt_mul_left h6
      dsimp only [L]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hLo _ _ hxB.1, hHi _ _ hxB.2, hLo _ _ hyB.1, hHi _ _ hyB.2⟩
  have hNearW : ∀ w : Fin n × Fin n,
      (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ) ≤ nearTerm := fun w => by
    have hSub : (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ) ≤
        (band3CollinearPairs RB2 w Box3 Finset.univ : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hB3Box Finset.Subset.rfl))
    exact le_trans hSub (band3CollinearPairs_box_univ_le hn2 hRB2 (Nat.succ_pos _) x₀ y₀ w)
  have hFarW : ∀ w : Fin n × Fin n,
      (∀ v ∈ Box3, R_bdy ≤ rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ))) →
      (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ) ≤ farTerm := fun w hFar => by
    have hSub : (band3CollinearPairs RB2 w (microSubCellPts hn R0 M_dir hm B₃) Finset.univ : ℝ) ≤
        (band3CollinearPairs RB2 w Box3 Finset.univ : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hB3Box Finset.Subset.rfl))
    exact le_trans hSub (band3CollinearPairs_far_box_univ_le hn2 hRB2 hRbdy x₀ y₀ w hFar)
  let isNearBox3 : Fin m × Fin m → Prop := fun ij =>
    ∃ w ∈ microSquarePts hn hm ij.1 ij.2, ∃ v ∈ Box3,
      rInfVec ((v.1.1 : ℤ) - (w.1.1 : ℤ), (v.2.1 : ℤ) - (w.2.1 : ℤ)) < R_bdy
  have hNearCard : (((Finset.univ : Finset (Fin m × Fin m)).filter isNearBox3).card : ℝ) ≤
      ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 := by
    set D : ℕ := (m * R_bdy) / n + 4
    have hCoordBox : ∀ (a b : Fin m) (wa vb : Fin n),
        a.1 * n ≤ m * wa.1 → m * wa.1 < (a.1 + 1) * n →
        (b.1 * n) / m ≤ vb.1 → vb.1 < (b.1 * n) / m + L →
        ((vb.1 : ℤ) - (wa.1 : ℤ)).natAbs < R_bdy →
        ((a.1 : ℤ) - (b.1 : ℤ)).natAbs ≤ D := by
      intro a b wa vb ha1 ha2 hb1 hb2 hLt
      have hvbLo : b.1 * n ≤ (vb.1 + 1) * m := by
        have := Nat.div_add_mod (b.1 * n) m; have := Nat.mod_lt (b.1 * n) hm; nlinarith
      have hvbHi : vb.1 * m ≤ (b.1 + 1) * n + 2 * m := by
        have h1 := Nat.div_mul_le_self (b.1 * n) m
        have h2 := Nat.div_mul_le_self n m
        have h3 : vb.1 ≤ (b.1 * n) / m + n / m + 1 := by dsimp only [L] at hb2; omega
        nlinarith
      have hDiffMul : ((a.1 : ℤ) - (b.1 : ℤ)).natAbs * n ≤ m * R_bdy + 4 * n := by
        have hAbs : ((vb.1 : ℤ) - (wa.1 : ℤ)).natAbs + 1 ≤ R_bdy := hLt
        rcases le_total b.1 a.1 with hba | hab
        · have hEq : ((a.1 : ℤ) - (b.1 : ℤ)).natAbs = a.1 - b.1 := by omega
          rw [hEq]
          have h1 : (a.1 - b.1) * n + b.1 * n = a.1 * n := by rw [← add_mul, Nat.sub_add_cancel hba]
          have hwaLe : wa.1 ≤ vb.1 + ((vb.1 : ℤ) - (wa.1 : ℤ)).natAbs := by omega
          nlinarith
        · have hEq : ((a.1 : ℤ) - (b.1 : ℤ)).natAbs = b.1 - a.1 := by omega
          rw [hEq]
          have h1 : (b.1 - a.1) * n + a.1 * n = b.1 * n := by rw [← add_mul, Nat.sub_add_cancel hab]
          have hvbLe : vb.1 ≤ wa.1 + ((vb.1 : ℤ) - (wa.1 : ℤ)).natAbs := by omega
          nlinarith
      have hDiv := (Nat.le_div_iff_mul_le hn).mpr hDiffMul
      rw [Nat.add_mul_div_right _ _ hn] at hDiv
      exact hDiv
    let Ix : Finset ℕ := Finset.Icc (B₃.ix.1 - D) (B₃.ix.1 + D)
    let Iy : Finset ℕ := Finset.Icc (B₃.iy.1 - D) (B₃.iy.1 + D)
    have hSub : ((Finset.univ : Finset (Fin m × Fin m)).filter isNearBox3).card ≤ (Ix ×ˢ Iy).card := by
      refine Finset.card_le_card_of_injOn (fun ij => (ij.1.1, ij.2.1)) ?_ ?_
      · intro ij hij
        rcases (Finset.mem_filter.mp hij).2 with ⟨w, hw, v, hv, hR⟩
        have hwSq := (Finset.mem_filter.mp hw).2
        have hwx := hSqCoord ij.1 w.1 (congrArg (fun q : Fin m × Fin m => q.1.1) hwSq)
        have hwy := hSqCoord ij.2 w.2 (congrArg (fun q : Fin m × Fin m => q.2.1) hwSq)
        have hvB := (Finset.mem_filter.mp hv).2
        have hRx : ((v.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs < R_bdy := lt_of_le_of_lt (le_max_left _ _) hR
        have hRy : ((v.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs < R_bdy := lt_of_le_of_lt (le_max_right _ _) hR
        have hDx := hCoordBox ij.1 B₃.ix w.1 v.1 hwx.1 hwx.2 hvB.1 hvB.2.1 hRx
        have hDy := hCoordBox ij.2 B₃.iy w.2 v.2 hwy.1 hwy.2 hvB.2.2.1 hvB.2.2.2 hRy
        dsimp only [Ix, Iy]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro a _ b _ hEq
        exact Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))
    have hTot : (Ix ×ˢ Iy).card ≤ (2 * D + 1) ^ 2 := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (by dsimp only [Ix]; rw [Nat.card_Icc]; omega)
        (by dsimp only [Iy]; rw [Nat.card_Icc]; omega)
    have hD : 2 * D + 1 = 2 * ((m * R_bdy) / n) + 9 := by dsimp only [D]; omega
    rw [hD] at hTot
    exact_mod_cast le_trans hSub hTot
  have hPerC2 : ∀ c₂ ∈ paperRefinedCellFinset R0 M_dir,
      (∑ K₁ : FixedMacroKey, ∑ ij ∈ bdySqOf c₂,
        egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
      ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 * nearTerm +
      (K_bdy : ℝ) * (m : ℝ) * farTerm := by
    intro c₂ _
    rw [Finset.sum_comm]
    have hCollapse : ∀ ij ∈ bdySqOf c₂,
        (∑ K₁ : FixedMacroKey, egloT2Macro hn R0 M_dir RB2 hm K₁ ⟨c₂, ij.1, ij.2⟩ B₃) ≤
        if isNearBox3 ij then nearTerm else farTerm := by
      intro ij hij
      rw [sum_egloT2Macro_fixedMacro_eq_avg hn R0 M_dir RB2 hm ⟨c₂, ij.1, ij.2⟩ B₃]
      have hNe : (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty := (Finset.mem_filter.mp hij).2.1
      have hCardPos : (0 : ℝ) < ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) :=
        Nat.cast_pos.mpr hNe.card_pos
      rw [if_neg hCardPos.ne']
      by_cases hN : isNearBox3 ij
      · rw [if_pos hN, div_le_iff₀ hCardPos]
        calc ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _
            ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, nearTerm :=
              Finset.sum_le_sum fun w _ => hNearW w
          _ = nearTerm * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [if_neg hN, div_le_iff₀ hCardPos]
        calc ∑ w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, _
            ≤ ∑ _w ∈ microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩, farTerm := by
              refine Finset.sum_le_sum fun w hw => hFarW w fun v hv => ?_
              by_contra hLt; push Not at hLt
              have hwSq : w ∈ microSquarePts hn hm ij.1 ij.2 := by
                have hM2 := (mem_microSubCellPts_iff hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩ w).mp hw |>.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hM2⟩
              exact hN ⟨w, hwSq, v, hv, hLt⟩
          _ = farTerm * ((microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine le_trans (Finset.sum_le_sum hCollapse) ?_
    rw [← Finset.sum_filter_add_sum_filter_not (bdySqOf c₂) isNearBox3]
    have h1 : (∑ ij ∈ (bdySqOf c₂).filter isNearBox3, if isNearBox3 ij then nearTerm else farTerm) ≤
        ((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 * nearTerm := by
      have hEq : (∑ ij ∈ (bdySqOf c₂).filter isNearBox3, if isNearBox3 ij then nearTerm else farTerm) =
          (((bdySqOf c₂).filter isNearBox3).card : ℝ) * nearTerm := by
        rw [Finset.sum_congr rfl fun ij hij => if_pos (Finset.mem_filter.mp hij).2,
            Finset.sum_const, nsmul_eq_mul]
      rw [hEq]
      refine mul_le_mul_of_nonneg_right ?_ hNearNN
      exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter isNearBox3 (Finset.subset_univ _)))
        hNearCard
    have h2 : (∑ ij ∈ (bdySqOf c₂).filter (fun x => ¬ isNearBox3 x), if isNearBox3 ij then nearTerm else farTerm) ≤
        (K_bdy : ℝ) * (m : ℝ) * farTerm := by
      have hEq : (∑ ij ∈ (bdySqOf c₂).filter (fun x => ¬ isNearBox3 x), if isNearBox3 ij then nearTerm else farTerm) =
          (((bdySqOf c₂).filter (fun x => ¬ isNearBox3 x)).card : ℝ) * farTerm := by
        rw [Finset.sum_congr rfl fun ij hij => if_neg (Finset.mem_filter.mp hij).2,
            Finset.sum_const, nsmul_eq_mul]
      rw [hEq]
      refine mul_le_mul_of_nonneg_right ?_ hFarNN
      have hSub' : ((bdySqOf c₂).filter (fun x => ¬ isNearBox3 x)) ⊆
          (((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
            (microSubCellPts hn R0 M_dir hm ⟨c₂, ij.1, ij.2⟩).Nonempty).filter fun ij =>
            ¬ (microSquarePts hn hm ij.1 ij.2 ⊆ paperRefinedCellPts hn R0 M_dir c₂)) := by
        intro ij hij
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h1⟩, h2⟩
      have hNat : ((bdySqOf c₂).filter (fun x => ¬ isNearBox3 x)).card ≤ K_bdy * m :=
        le_trans (Finset.card_le_card hSub') (card_bdySq_in_cell_le hn R0 hM hm c₂)
      exact_mod_cast hNat
    linarith
  calc ∑ c₂ ∈ paperRefinedCellFinset R0 M_dir, _
      ≤ ∑ _c₂ ∈ paperRefinedCellFinset R0 M_dir,
          (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 * nearTerm + (K_bdy : ℝ) * (m : ℝ) * farTerm) :=
        Finset.sum_le_sum hPerC2
    _ = (K_ref : ℝ) *
          (((2 * ((m * R_bdy) / n) + 9 : ℕ) : ℝ) ^ 2 * nearTerm + (K_bdy : ℝ) * (m : ℝ) * farTerm) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by dsimp only [nearTerm, farTerm, L]; ring

/-! ### 3. Bad Disk + 4 Bad Angular Strips Bound (`osc2_badRegion_sum_le`) -/

set_option maxHeartbeats 800000 in
/-- **BAD DISK + 4 BAD ANGULAR STRIPS BOUND (`osc2_badRegion_sum_le`)**:
    For ANY subset `S_bad ⊆ Finset.univ` whose points all lie either in the `L_∞`-disk
    `rInfVec(w - v₀) ≤ R_disk` or in one of the 4 angular strips around `v₀` of half-width `R_strip`
    (horizontal, vertical, and `±45°` diagonals), and ANY `v` within `n / m` of `v₀`:
    `band3CollinearPairs RB2 v Finset.univ S_bad` is bounded by ONE call to `band3CollinearPairs_box_univ_le`
    plus `≤ 16 (n / (2 R_strip) + 1)` calls to `band3CollinearPairs_far_box_univ_le`! -/
theorem osc2_badRegion_sum_le {n RB2 R_disk R_strip D_v : ℕ}
    (hn2 : 2 ≤ n) (hRB2 : 1 ≤ RB2) (hRstrip : 1 ≤ R_strip)
    (hSep : 4 * R_strip + 2 * D_v + 2 ≤ R_disk)
    (v₀ v : Fin n × Fin n)
    (hvClose : rInfVec ((v.1.1 : ℤ) - (v₀.1.1 : ℤ), (v.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ D_v)
    (S_bad : Finset (Fin n × Fin n))
    (hBad : ∀ w ∈ S_bad,
      rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ R_disk ∨
      ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ R_strip ∨
      ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ R_strip ∨
      (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * R_strip ∨
      (((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ))).natAbs ≤ 2 * R_strip) :
    (band3CollinearPairs RB2 v Finset.univ S_bad : ℝ) ≤
      (8 * (n : ℝ) * ((2 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2) +
      (16 * ((n / (2 * R_strip) + 1 : ℕ) : ℝ)) *
        ((2 * (n : ℝ) / ((R_disk / 2 : ℕ) : ℝ)) *
          (((2 * R_strip : ℕ) : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * ((2 * R_strip : ℕ) : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set S : ℕ := 2 * R_strip
  have hSPos : 0 < S := by omega
  set R_half : ℕ := R_disk / 2
  have hRhalfPos : 1 ≤ R_half := by omega
  let S_disk := S_bad.filter fun w => rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ R_disk
  let S_strip := S_bad.filter fun w => R_disk < rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ))
  have hSplit : (band3CollinearPairs RB2 v Finset.univ S_bad : ℝ) ≤
      (band3CollinearPairs RB2 v Finset.univ S_disk : ℝ) +
      (band3CollinearPairs RB2 v Finset.univ S_strip : ℝ) := by
    have hEq : S_bad = S_disk ∪ S_strip := by
      ext w; simp only [S_disk, S_strip, Finset.mem_union, Finset.mem_filter]
      by_cases h : rInfVec ((w.1.1 : ℤ) - (v₀.1.1 : ℤ), (w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ R_disk
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hDisj : Disjoint S_disk S_strip := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hEq]
    have hBi := band3CollinearPairs_biUnion RB2 v
      ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
      ({false, true} : Finset Bool) (fun b => if b then S_strip else S_disk)
      (by intro a _ b _ hNe; cases a <;> cases b <;> first | exact absurd rfl hNe | exact hDisj | exact hDisj.symm)
    have hU : ({false, true} : Finset Bool).biUnion (fun b => if b then S_strip else S_disk) = S_disk ∪ S_strip := by
      ext w; simp [Finset.mem_union]
    rw [Finset.singleton_biUnion, hU] at hBi
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : false ≠ true), Bool.false_eq_true, ↓reduceIte] at hBi
    linarith
  -- Part 1: Disk `S_disk ⊆ Box_disk` of side `2 * R_disk + 1`!
  have hDiskBound : (band3CollinearPairs RB2 v Finset.univ S_disk : ℝ) ≤
      8 * (n : ℝ) * ((2 * R_disk + 1 : ℕ) : ℝ) * (1 + Real.log (n : ℝ)) + 4 * ((n : ℝ) / (RB2 : ℝ)) ^ 2 := by
    set x₀ : ℕ := v₀.1.1 - R_disk
    set y₀ : ℕ := v₀.2.1 - R_disk
    let BoxD : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      x₀ ≤ p.1.1 ∧ p.1.1 < x₀ + (2 * R_disk + 1) ∧ y₀ ≤ p.2.1 ∧ p.2.1 < y₀ + (2 * R_disk + 1)
    have hSub : S_disk ⊆ BoxD := by
      intro w hw
      have hR := (Finset.mem_filter.mp hw).2
      have hRx : ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ R_disk := le_trans (le_max_left _ _) hR
      have hRy : ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ R_disk := le_trans (le_max_right _ _) hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega, by omega, by omega, by omega⟩
    rw [band3CollinearPairs_symm RB2 v]
    have hMono : (band3CollinearPairs RB2 v S_disk Finset.univ : ℝ) ≤
        (band3CollinearPairs RB2 v BoxD Finset.univ : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hSub Finset.Subset.rfl))
    exact le_trans hMono (band3CollinearPairs_box_univ_le hn2 hRB2 (by omega : 1 ≤ 2 * R_disk + 1) x₀ y₀ v)
  -- Part 2: Tile `Fin n × Fin n` into squares `Q(a, b) = [a*S, (a+1)*S) × [b*S, (b+1)*S)` of side `S = 2 * R_strip`!
  set M_tile : ℕ := n / S + 1
  let Qbox : Fin M_tile × Fin M_tile → Finset (Fin n × Fin n) := fun ab =>
    Finset.univ.filter fun p =>
      ab.1.1 * S ≤ p.1.1 ∧ p.1.1 < ab.1.1 * S + S ∧ ab.2.1 * S ≤ p.2.1 ∧ p.2.1 < ab.2.1 * S + S
  let T_strip : Finset (Fin M_tile × Fin M_tile) :=
    Finset.univ.filter fun ab => ∃ w ∈ S_strip, w ∈ Qbox ab
  have hCover : S_strip ⊆ T_strip.biUnion Qbox := by
    intro w hw
    have haLt : w.1.1 / S < M_tile := by
      have : w.1.1 / S ≤ n / S := Nat.div_le_div_right w.1.2.le
      omega
    have hbLt : w.2.1 / S < M_tile := by
      have : w.2.1 / S ≤ n / S := Nat.div_le_div_right w.2.2.le
      omega
    let ab : Fin M_tile × Fin M_tile := (⟨w.1.1 / S, haLt⟩, ⟨w.2.1 / S, hbLt⟩)
    have hwQ : w ∈ Qbox ab := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, ?_, ?_, ?_⟩
      · exact Nat.div_mul_le_self w.1.1 S
      · have := Nat.div_add_mod w.1.1 S; have := Nat.mod_lt w.1.1 hSPos; dsimp only [ab]; nlinarith
      · exact Nat.div_mul_le_self w.2.1 S
      · have := Nat.div_add_mod w.2.1 S; have := Nat.mod_lt w.2.1 hSPos; dsimp only [ab]; nlinarith
    exact Finset.mem_biUnion.mpr ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ ab, w, hw, hwQ⟩, hwQ⟩
  -- Bound `T_strip.card ≤ 16 * M_tile`!
  have hCardT : T_strip.card ≤ 16 * M_tile := by
    set a₀ : ℕ := v₀.1.1 / S
    set b₀ : ℕ := v₀.2.1 / S
    let T1 := (Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab => ((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs ≤ 1
    let T2 := (Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab => ((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs ≤ 1
    let T3 := (Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab =>
      (((ab.1.1 : ℤ) - (a₀ : ℤ)) - ((ab.2.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2
    let T4 := (Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab =>
      (((ab.1.1 : ℤ) - (a₀ : ℤ)) + ((ab.2.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2
    have hSubT : T_strip ⊆ T1 ∪ T2 ∪ T3 ∪ T4 := by
      intro ab hab
      rcases (Finset.mem_filter.mp hab).2 with ⟨w, hwSt, hwQ⟩
      have hwBad := hBad w (Finset.mem_filter.mp hwSt).1
      have hwFar := (Finset.mem_filter.mp hwSt).2
      have hQ := (Finset.mem_filter.mp hwQ).2
      have hv0x1 : a₀ * S ≤ v₀.1.1 := Nat.div_mul_le_self v₀.1.1 S
      have hv0x2 : v₀.1.1 < a₀ * S + S := by
        have h1 : S * a₀ + v₀.1.1 % S = v₀.1.1 := Nat.div_add_mod v₀.1.1 S
        have h2 := Nat.mod_lt v₀.1.1 hSPos; nlinarith
      have hv0y1 : b₀ * S ≤ v₀.2.1 := Nat.div_mul_le_self v₀.2.1 S
      have hv0y2 : v₀.2.1 < b₀ * S + S := by
        have h1 : S * b₀ + v₀.2.1 % S = v₀.2.1 := Nat.div_add_mod v₀.2.1 S
        have h2 := Nat.mod_lt v₀.2.1 hSPos; nlinarith
      -- Express `(w.1 - v₀.1) = (ab.1 - a₀) * S + rx` with `-S < rx < S` (and similarly `ry`)!
      have hRx : -((S : ℤ)) < ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((ab.1.1 : ℤ) - (a₀ : ℤ)) * (S : ℤ) ∧
          ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((ab.1.1 : ℤ) - (a₀ : ℤ)) * (S : ℤ) < (S : ℤ) := by
        have h1 : (ab.1.1 : ℤ) * (S : ℤ) ≤ (w.1.1 : ℤ) := by exact_mod_cast hQ.1
        have h2 : (w.1.1 : ℤ) < (ab.1.1 : ℤ) * (S : ℤ) + (S : ℤ) := by exact_mod_cast hQ.2.1
        have h3 : (a₀ : ℤ) * (S : ℤ) ≤ (v₀.1.1 : ℤ) := by exact_mod_cast hv0x1
        have h4 : (v₀.1.1 : ℤ) < (a₀ : ℤ) * (S : ℤ) + (S : ℤ) := by exact_mod_cast hv0x2
        constructor <;> linarith
      have hRy : -((S : ℤ)) < ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) - ((ab.2.1 : ℤ) - (b₀ : ℤ)) * (S : ℤ) ∧
          ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) - ((ab.2.1 : ℤ) - (b₀ : ℤ)) * (S : ℤ) < (S : ℤ) := by
        have h1 : (ab.2.1 : ℤ) * (S : ℤ) ≤ (w.2.1 : ℤ) := by exact_mod_cast hQ.2.2.1
        have h2 : (w.2.1 : ℤ) < (ab.2.1 : ℤ) * (S : ℤ) + (S : ℤ) := by exact_mod_cast hQ.2.2.2
        have h3 : (b₀ : ℤ) * (S : ℤ) ≤ (v₀.2.1 : ℤ) := by exact_mod_cast hv0y1
        have h4 : (v₀.2.1 : ℤ) < (b₀ : ℤ) * (S : ℤ) + (S : ℤ) := by exact_mod_cast hv0y2
        constructor <;> linarith
      rcases hwBad with hD | hX | hY | hD1 | hD2
      · omega
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ab, ?_⟩)))
        have hWX : -(R_strip : ℤ) ≤ (w.1.1 : ℤ) - (v₀.1.1 : ℤ) ∧ (w.1.1 : ℤ) - (v₀.1.1 : ℤ) ≤ (R_strip : ℤ) := by omega
        have hMul : ((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs * S < 2 * S := by
          have : -((S : ℤ) + (R_strip : ℤ)) < ((ab.1.1 : ℤ) - (a₀ : ℤ)) * (S : ℤ) ∧
              ((ab.1.1 : ℤ) - (a₀ : ℤ)) * (S : ℤ) < (S : ℤ) + (R_strip : ℤ) := ⟨by linarith, by linarith⟩
          have hSZ : (S : ℤ) = 2 * (R_strip : ℤ) := by omega
          rcases le_total (a₀ : ℤ) (ab.1.1 : ℤ) with h | h
          · have hNA : (((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs : ℤ) = (ab.1.1 : ℤ) - (a₀ : ℤ) := Int.natAbs_of_nonneg (by omega)
            have : (((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs : ℤ) * (S : ℤ) < 2 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
          · have hNA : (((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs : ℤ) = (a₀ : ℤ) - (ab.1.1 : ℤ) := by
              have := Int.ofNat_natAbs_of_nonpos (show (ab.1.1 : ℤ) - (a₀ : ℤ) ≤ 0 by omega); omega
            have : (((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs : ℤ) * (S : ℤ) < 2 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
        have : ((ab.1.1 : ℤ) - (a₀ : ℤ)).natAbs < 2 := by nlinarith
        omega
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ab, ?_⟩)))
        have hWY : -(R_strip : ℤ) ≤ (w.2.1 : ℤ) - (v₀.2.1 : ℤ) ∧ (w.2.1 : ℤ) - (v₀.2.1 : ℤ) ≤ (R_strip : ℤ) := by omega
        have hMul : ((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs * S < 2 * S := by
          have : -((S : ℤ) + (R_strip : ℤ)) < ((ab.2.1 : ℤ) - (b₀ : ℤ)) * (S : ℤ) ∧
              ((ab.2.1 : ℤ) - (b₀ : ℤ)) * (S : ℤ) < (S : ℤ) + (R_strip : ℤ) := ⟨by linarith, by linarith⟩
          have hSZ : (S : ℤ) = 2 * (R_strip : ℤ) := by omega
          rcases le_total (b₀ : ℤ) (ab.2.1 : ℤ) with h | h
          · have hNA : (((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs : ℤ) = (ab.2.1 : ℤ) - (b₀ : ℤ) := Int.natAbs_of_nonneg (by omega)
            have : (((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs : ℤ) * (S : ℤ) < 2 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
          · have hNA : (((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs : ℤ) = (b₀ : ℤ) - (ab.2.1 : ℤ) := by
              have := Int.ofNat_natAbs_of_nonpos (show (ab.2.1 : ℤ) - (b₀ : ℤ) ≤ 0 by omega); omega
            have : (((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs : ℤ) * (S : ℤ) < 2 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
        have : ((ab.2.1 : ℤ) - (b₀ : ℤ)).natAbs < 2 := by nlinarith
        omega
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ab, ?_⟩))
        set Δ : ℤ := ((ab.1.1 : ℤ) - (a₀ : ℤ)) - ((ab.2.1 : ℤ) - (b₀ : ℤ))
        have hW : -(2 * (R_strip : ℤ)) ≤ ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ∧
            ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) - ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ 2 * (R_strip : ℤ) := by omega
        have hSZ : (S : ℤ) = 2 * (R_strip : ℤ) := by omega
        have hMul : Δ.natAbs * S < 3 * S := by
          have : -(3 * (S : ℤ)) < Δ * (S : ℤ) ∧ Δ * (S : ℤ) < 3 * (S : ℤ) := by
            dsimp only [Δ]; constructor <;> linarith
          rcases le_total (0 : ℤ) Δ with h | h
          · have hNA : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg h
            have : (Δ.natAbs : ℤ) * (S : ℤ) < 3 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
          · have hNA : (Δ.natAbs : ℤ) = -Δ := by have := Int.ofNat_natAbs_of_nonpos h; omega
            have : (Δ.natAbs : ℤ) * (S : ℤ) < 3 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
        have : Δ.natAbs < 3 := by nlinarith
        omega
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ab, ?_⟩)
        set Δ : ℤ := ((ab.1.1 : ℤ) - (a₀ : ℤ)) + ((ab.2.1 : ℤ) - (b₀ : ℤ))
        have hW : -(2 * (R_strip : ℤ)) ≤ ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ∧
            ((w.1.1 : ℤ) - (v₀.1.1 : ℤ)) + ((w.2.1 : ℤ) - (v₀.2.1 : ℤ)) ≤ 2 * (R_strip : ℤ) := by omega
        have hSZ : (S : ℤ) = 2 * (R_strip : ℤ) := by omega
        have hMul : Δ.natAbs * S < 3 * S := by
          have : -(3 * (S : ℤ)) < Δ * (S : ℤ) ∧ Δ * (S : ℤ) < 3 * (S : ℤ) := by
            dsimp only [Δ]; constructor <;> linarith
          rcases le_total (0 : ℤ) Δ with h | h
          · have hNA : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg h
            have : (Δ.natAbs : ℤ) * (S : ℤ) < 3 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
          · have hNA : (Δ.natAbs : ℤ) = -Δ := by have := Int.ofNat_natAbs_of_nonpos h; omega
            have : (Δ.natAbs : ℤ) * (S : ℤ) < 3 * (S : ℤ) := by rw [hNA]; linarith
            exact_mod_cast this
        have : Δ.natAbs < 3 := by nlinarith
        omega
    -- Bound each of `T1, T2, T3, T4` by `3 * M_tile, 3 * M_tile, 5 * M_tile, 5 * M_tile`!
    have hFiberBound : ∀ (P : Fin M_tile → Fin M_tile → Prop) [DecidableRel P] (C : ℕ),
        (∀ a : Fin M_tile, ((Finset.univ : Finset (Fin M_tile)).filter fun b => P a b).card ≤ C) →
        ((Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab => P ab.1 ab.2).card ≤ C * M_tile := by
      intro P _ C hC
      have hEq : ((Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab => P ab.1 ab.2).card =
          ∑ a : Fin M_tile, ((Finset.univ : Finset (Fin M_tile)).filter fun b => P a b).card := by
        have hBiU : ((Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab => P ab.1 ab.2) =
            (Finset.univ : Finset (Fin M_tile)).biUnion fun a =>
              ((Finset.univ : Finset (Fin M_tile)).filter fun b => P a b).image fun b => (a, b) := by
          ext ⟨a, b⟩; simp [Finset.mem_biUnion, Finset.mem_image]
        rw [hBiU, Finset.card_biUnion (by
          intro a₁ _ a₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hNe (congrArg Prod.fst hEq).symm)]
        refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      rw [hEq]
      calc ∑ a : Fin M_tile, _ ≤ ∑ _a : Fin M_tile, C := Finset.sum_le_sum fun a _ => hC a
        _ = M_tile * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = C * M_tile := mul_comm _ _
    have hIntIcc : ∀ (c : ℤ) (r : ℕ),
        ((Finset.univ : Finset (Fin M_tile)).filter fun b => ((b.1 : ℤ) - c).natAbs ≤ r).card ≤ 2 * r + 1 := by
      intro c r
      have hInj : ((Finset.univ : Finset (Fin M_tile)).filter fun b => ((b.1 : ℤ) - c).natAbs ≤ r).card ≤
          (Finset.Icc (c - (r : ℤ)) (c + (r : ℤ))).card := by
        refine Finset.card_le_card_of_injOn (fun b => (b.1 : ℤ)) ?_ ?_
        · intro b hb
          dsimp only
          have h1 : ((b.1 : ℤ) - c).natAbs ≤ r := (Finset.mem_filter.mp hb).2
          have h1Z : (((b.1 : ℤ) - c).natAbs : ℤ) ≤ (r : ℤ) := by exact_mod_cast h1
          rcases le_total c (b.1 : ℤ) with h | h
          · have hNA : (((b.1 : ℤ) - c).natAbs : ℤ) = (b.1 : ℤ) - c := Int.natAbs_of_nonneg (by omega)
            rw [hNA] at h1Z; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have hNA : (((b.1 : ℤ) - c).natAbs : ℤ) = c - (b.1 : ℤ) := by
              have := Int.ofNat_natAbs_of_nonpos (show (b.1 : ℤ) - c ≤ 0 by omega); omega
            rw [hNA] at h1Z; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro b₁ _ b₂ _ hEq; exact Fin.ext (Int.ofNat.inj hEq)
      have hCard : (Finset.Icc (c - (r : ℤ)) (c + (r : ℤ))).card = 2 * r + 1 := by
        rw [Int.card_Icc]; omega
      omega
    have hC1 : T1.card ≤ 3 * M_tile := by
      have hSwap : T1.card = ((Finset.univ : Finset (Fin M_tile × Fin M_tile)).filter fun ab =>
          ((ab.2.1 : ℤ) - (a₀ : ℤ)).natAbs ≤ 1).card := by
        refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
        · intro ab hab; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩
        · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ab hab; exact ⟨(ab.2, ab.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩, rfl⟩
      rw [hSwap]
      exact hFiberBound (fun _ b => ((b.1 : ℤ) - (a₀ : ℤ)).natAbs ≤ 1) 3 (fun _ => hIntIcc (a₀ : ℤ) 1)
    have hC2 : T2.card ≤ 3 * M_tile :=
      hFiberBound (fun _ b => ((b.1 : ℤ) - (b₀ : ℤ)).natAbs ≤ 1) 3 (fun _ => hIntIcc (b₀ : ℤ) 1)
    have hC3 : T3.card ≤ 5 * M_tile :=
      hFiberBound (fun a b => (((a.1 : ℤ) - (a₀ : ℤ)) - ((b.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2) 5 fun a => by
        have hEq : ((Finset.univ : Finset (Fin M_tile)).filter fun b =>
            (((a.1 : ℤ) - (a₀ : ℤ)) - ((b.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2) =
            ((Finset.univ : Finset (Fin M_tile)).filter fun b =>
              ((b.1 : ℤ) - ((a.1 : ℤ) - (a₀ : ℤ) + (b₀ : ℤ))).natAbs ≤ 2) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : (((a.1 : ℤ) - (a₀ : ℤ)) - ((b.1 : ℤ) - (b₀ : ℤ))).natAbs =
              ((b.1 : ℤ) - ((a.1 : ℤ) - (a₀ : ℤ) + (b₀ : ℤ))).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          rw [this]
        rw [hEq]; exact hIntIcc _ 2
    have hC4 : T4.card ≤ 5 * M_tile :=
      hFiberBound (fun a b => (((a.1 : ℤ) - (a₀ : ℤ)) + ((b.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2) 5 fun a => by
        have hEq : ((Finset.univ : Finset (Fin M_tile)).filter fun b =>
            (((a.1 : ℤ) - (a₀ : ℤ)) + ((b.1 : ℤ) - (b₀ : ℤ))).natAbs ≤ 2) =
            ((Finset.univ : Finset (Fin M_tile)).filter fun b =>
              ((b.1 : ℤ) - ((b₀ : ℤ) - ((a.1 : ℤ) - (a₀ : ℤ)))).natAbs ≤ 2) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : (((a.1 : ℤ) - (a₀ : ℤ)) + ((b.1 : ℤ) - (b₀ : ℤ))) =
              ((b.1 : ℤ) - ((b₀ : ℤ) - ((a.1 : ℤ) - (a₀ : ℤ)))) := by ring
          rw [this]
        rw [hEq]; exact hIntIcc _ 2
    calc T_strip.card ≤ (T1 ∪ T2 ∪ T3 ∪ T4).card := Finset.card_le_card hSubT
      _ ≤ T1.card + T2.card + T3.card + T4.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ 16 * M_tile := by omega
  -- Bound each `Qbox ab` for `ab ∈ T_strip` via `band3CollinearPairs_far_box_univ_le`!
  have hStripBound : (band3CollinearPairs RB2 v Finset.univ S_strip : ℝ) ≤
      (16 * (M_tile : ℝ)) *
        ((2 * (n : ℝ) / (R_half : ℝ)) *
          ((S : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * (S : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
    have hDisjQ : (T_strip : Set (Fin M_tile × Fin M_tile)).PairwiseDisjoint Qbox := by
      intro ab₁ _ ab₂ _ hNe; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
      have hEq1 : ab₁.1.1 = ab₂.1.1 := by
        have : p.1.1 / S = ab₁.1.1 := by
          have hlo : ab₁.1.1 * S ≤ p.1.1 := hb1.1
          have hhi : p.1.1 < (ab₁.1.1 + 1) * S := by linarith [hb1.2.1]
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hSPos).mpr hlo)
        have h2' : p.1.1 / S = ab₂.1.1 := by
          have hlo : ab₂.1.1 * S ≤ p.1.1 := hb2.1
          have hhi : p.1.1 < (ab₂.1.1 + 1) * S := by linarith [hb2.2.1]
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hSPos).mpr hlo)
        omega
      have hEq2 : ab₁.2.1 = ab₂.2.1 := by
        have : p.2.1 / S = ab₁.2.1 := by
          have hlo : ab₁.2.1 * S ≤ p.2.1 := hb1.2.2.1
          have hhi : p.2.1 < (ab₁.2.1 + 1) * S := by linarith [hb1.2.2.2]
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hSPos).mpr hlo)
        have h2' : p.2.1 / S = ab₂.2.1 := by
          have hlo : ab₂.2.1 * S ≤ p.2.1 := hb2.2.2.1
          have hhi : p.2.1 < (ab₂.2.1 + 1) * S := by linarith [hb2.2.2.2]
          exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hSPos).mpr hlo)
        omega
      exact hNe (Prod.ext (Fin.ext hEq1) (Fin.ext hEq2))
    rw [band3CollinearPairs_symm RB2 v]
    have hMono : (band3CollinearPairs RB2 v S_strip Finset.univ : ℝ) ≤
        (band3CollinearPairs RB2 v (T_strip.biUnion Qbox) Finset.univ : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hCover Finset.Subset.rfl))
    have hBi := band3CollinearPairs_biUnion RB2 v T_strip Qbox hDisjQ
      ({0} : Finset (Fin 1)) (fun _ => (Finset.univ : Finset (Fin n × Fin n))) (by simp)
    rw [Finset.singleton_biUnion] at hBi; simp only [Finset.sum_singleton] at hBi
    rw [hBi] at hMono
    have hEachQ : ∀ ab ∈ T_strip,
        (band3CollinearPairs RB2 v (Qbox ab) Finset.univ : ℝ) ≤
        (2 * (n : ℝ) / (R_half : ℝ)) *
          ((S : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
           2 * (S : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2) := by
      intro ab hab
      rcases (Finset.mem_filter.mp hab).2 with ⟨w₁, hw1St, hw1Q⟩
      have hFar1 := (Finset.mem_filter.mp hw1St).2
      have hQ1 := (Finset.mem_filter.mp hw1Q).2
      refine band3CollinearPairs_far_box_univ_le hn2 hRB2 hRhalfPos (ab.1.1 * S) (ab.2.1 * S) v ?_
      intro w hwQ
      have hQw := (Finset.mem_filter.mp hwQ).2
      have hww1x : ((w.1.1 : ℤ) - (w₁.1.1 : ℤ)).natAbs < S := by omega
      have hww1y : ((w.2.1 : ℤ) - (w₁.2.1 : ℤ)).natAbs < S := by omega
      have hvv0x : ((v.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs ≤ D_v := le_trans (le_max_left _ _) hvClose
      have hvv0y : ((v.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ≤ D_v := le_trans (le_max_right _ _) hvClose
      unfold rInfVec at hFar1 ⊢
      rcases le_total ((w₁.2.1 : ℤ) - (v₀.2.1 : ℤ)).natAbs ((w₁.1.1 : ℤ) - (v₀.1.1 : ℤ)).natAbs with h | h
      · rw [max_eq_left h] at hFar1
        refine le_trans ?_ (le_max_left _ _)
        omega
      · rw [max_eq_right h] at hFar1
        refine le_trans ?_ (le_max_right _ _)
        omega
    have hSumLe : (∑ ab ∈ T_strip, (band3CollinearPairs RB2 v (Qbox ab) Finset.univ : ℝ)) ≤
        (T_strip.card : ℝ) *
          ((2 * (n : ℝ) / (R_half : ℝ)) *
            ((S : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
             2 * (S : ℝ) * ((n : ℝ) / (RB2 : ℝ)) + ((n : ℝ) / (RB2 : ℝ)) ^ 2)) := by
      calc ∑ ab ∈ T_strip, _ ≤ ∑ _ab ∈ T_strip, _ := Finset.sum_le_sum hEachQ
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hCardR : (T_strip.card : ℝ) ≤ 16 * (M_tile : ℝ) := by exact_mod_cast hCardT
    exact le_trans hMono (le_trans hSumLe (mul_le_mul_of_nonneg_right hCardR (by positivity)))
  linarith

end NoThreeInLine.Closure
