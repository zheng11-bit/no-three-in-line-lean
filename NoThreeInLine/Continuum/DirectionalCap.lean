import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Defs
import NoThreeInLine.Cert.Basic
import NoThreeInLine.Cert.Soundness
import NoThreeInLine.Cert.AnalyticSoundness
import NoThreeInLine.Continuum.Schedule
import NoThreeInLine.Continuum.RadonBridge
import NoThreeInLine.Continuum.GridDensityInt

/-!
# Exact Continuum Directional-Capacity Bridge (All Primitive Directions) & Total Mass

Proves Proposition 2.4 (directional_capacity_all_primitive_M400) across EVERY primitive
direction d : ℤ × ℤ (
_∞ = 1 H/V & diagonals ±1, 
_∞ = 2 slopes ±1/2 & ±2, and

_∞ ≥ 3 / 
_∞ ≥ 18 via RadonBridge.all_heights_M400_real) plus exact gridDensity_total_mass.
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral NoThreeInLineCert

/-! ### 5. Exact Directional-Capacity Bridge for ALL Primitive Directions (`r_∞ = 1, 2, ≥ 3`) & Total Mass -/

def gridCellZ (M : ℕ) (grid : Array ℕ) (u : ℕ) (v : ℤ) : ℕ :=
  if 0 ≤ v ∧ v < (M : ℤ) then grid[u * M + v.toNat]! else 0

def gridRowSum (M : ℕ) (grid : Array ℕ) (u : ℕ) : ℕ :=
  ∑ v ∈ Finset.range M, grid[u * M + v]!

def gridColSum (M : ℕ) (grid : Array ℕ) (v : ℕ) : ℕ :=
  ∑ u ∈ Finset.range M, grid[u * M + v]!

def gridDiagPosSum (M : ℕ) (grid : Array ℕ) (k : ℤ) : ℕ :=
  ∑ u ∈ Finset.range M, gridCellZ M grid u (k + (u : ℤ))

def gridDiagNegSum (M : ℕ) (grid : Array ℕ) (k : ℤ) : ℕ :=
  ∑ u ∈ Finset.range M, gridCellZ M grid u (k - (u : ℤ))

def gridHalfPosSum (M : ℕ) (grid : Array ℕ) (k : ℤ) : ℕ :=
  ∑ u ∈ Finset.range M, gridCellZ M grid u ((k + (u : ℤ)) / 2)

def gridHalfNegSum (M : ℕ) (grid : Array ℕ) (k : ℤ) : ℕ :=
  ∑ u ∈ Finset.range M, gridCellZ M grid u ((k - (u : ℤ)) / 2)

lemma extendZero_gridDensity_at_int_floor {M : ℕ} (hM : 0 < M) (B : ℕ) (grid : Array ℕ)
    {u : ℕ} (hu : u < M) {x' y' : ℝ} {vZ : ℤ}
    (hx1 : (u : ℝ) / (M : ℝ) ≤ x') (hx2 : x' < ((u + 1 : ℕ) : ℝ) / (M : ℝ))
    (hy1 : (vZ : ℝ) ≤ y' * (M : ℝ)) (hy2 : y' * (M : ℝ) < (vZ : ℝ) + 1) :
    extendZero (gridDensity M B grid) (x', y') = ((gridCellZ M grid u vZ : ℕ) : ℝ) / (B : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hx0 : 0 ≤ x' := le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hx1
  have hxLt1 : x' < 1 := lt_of_lt_of_le hx2 ((div_le_one hMpos).mpr (by exact_mod_cast hu))
  have huEq : Nat.floor (x' * (M : ℝ)) = u := by
    rw [Nat.floor_eq_iff (mul_nonneg hx0 hMpos.le)]
    exact ⟨(div_le_iff₀ hMpos).mp hx1, by have := (lt_div_iff₀ hMpos).mp hx2; push_cast at this; exact this⟩
  unfold extendZero gridDensity gridCellZ
  by_cases hv : 0 ≤ vZ ∧ vZ < (M : ℤ)
  · have hy0 : 0 ≤ y' := by
      have : (0 : ℝ) ≤ y' * (M : ℝ) := le_trans (by exact_mod_cast hv.1) hy1
      nlinarith
    have hyLt1 : y' < 1 := by
      have : (vZ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : vZ + 1 ≤ (M : ℤ))
      nlinarith
    have hvEq : Nat.floor (y' * (M : ℝ)) = vZ.toNat := by
      rw [Nat.floor_eq_iff (mul_nonneg hy0 hMpos.le)]
      have hCast : ((vZ.toNat : ℕ) : ℝ) = (vZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv.1
      rw [hCast]; exact ⟨hy1, hy2⟩
    rw [if_pos ⟨hx0, hxLt1.le, hy0, hyLt1.le⟩, if_pos ⟨hx0, hxLt1, hy0, hyLt1⟩, if_pos hv, huEq, hvEq]
  · rw [if_neg hv, Nat.cast_zero, zero_div]
    have hOut : ¬ (0 ≤ y' ∧ y' < 1) := by
      rintro ⟨hy0, hy1'⟩
      apply hv
      have h1 : (0 : ℝ) ≤ y' * (M : ℝ) := mul_nonneg hy0 hMpos.le
      have h2 : y' * (M : ℝ) < (M : ℝ) := by nlinarith
      constructor
      · have : (-1 : ℝ) < (vZ : ℝ) := by linarith
        have : (-1 : ℤ) < vZ := by exact_mod_cast this
        omega
      · have : (vZ : ℝ) < (M : ℝ) := by linarith
        exact_mod_cast this
    have hNotIn : ¬ (0 ≤ x' ∧ x' < 1 ∧ 0 ≤ y' ∧ y' < 1) := fun h => hOut ⟨h.2.2.1, h.2.2.2⟩
    rw [if_neg hNotIn]; split_ifs <;> rfl

/-- Exact horizontal chord integral `pH ... 0`: bounded by `maxCol / (M * B)`. -/
theorem pH_gridDensity_zero_le {M B maxCol : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ)
    (hCol : ∀ v < M, gridColSum M grid v ≤ maxCol) (x y : ℝ) :
    pH (gridDensity M B grid) x y 0 ≤ (maxCol : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set vZ : ℤ := Int.floor (y * (M : ℝ))
  have hv1 : (vZ : ℝ) ≤ y * (M : ℝ) := Int.floor_le _
  have hv2 : y * (M : ℝ) < (vZ : ℝ) + 1 := Int.lt_floor_add_one _
  have hSplit : pH (gridDensity M B grid) x y 0 =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + 0 * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + 0 * (x' - x)))
      (a := fun k : ℕ => (k : ℝ) / (M : ℝ)) (n := M)
      (fun k _ => intervalIntegrable_gridDensity_lineH hM B grid x y 0 _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hColEq : pH (gridDensity M B grid) x y 0 =
      ((∑ u ∈ Finset.range M, gridCellZ M grid u vZ : ℕ) : ℝ) / ((M * B : ℕ) : ℝ) := by
    rw [hSplit, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u hu
    have huLe : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
    rw [integral_eq_const_of_Ioo huLe (c := ((gridCellZ M grid u vZ : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      simp only [zero_mul, add_zero]
      exact extendZero_gridDensity_at_int_floor hM B grid (Finset.mem_range.mp hu) hx'.1.le hx'.2 hv1 hv2]
    push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  rw [hColEq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hv : 0 ≤ vZ ∧ vZ < (M : ℤ)
  · have hvLt : vZ.toNat < M := by omega
    have hSumEq : ∑ u ∈ Finset.range M, gridCellZ M grid u vZ = gridColSum M grid vZ.toNat := by
      unfold gridColSum gridCellZ; simp [hv]
    rw [hSumEq]
    exact_mod_cast hCol vZ.toNat hvLt
  · have hZero : ∑ u ∈ Finset.range M, gridCellZ M grid u vZ = 0 := by
      apply Finset.sum_eq_zero; intro u _; unfold gridCellZ; rw [if_neg hv]
    rw [hZero]; simp

/-- Exact piecewise-linear convex combination identity for slope `+1` diagonal chords. -/
theorem pH_gridDensity_diagPos_le {M B maxDiag : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ)
    (hDiag : ∀ k : ℤ, gridDiagPosSum M grid k ≤ maxDiag) (x y : ℝ) :
    pH (gridDensity M B grid) x y 1 ≤ (maxDiag : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set ξ := y - x
  set k : ℤ := Int.floor ((M : ℝ) * ξ)
  set t : ℝ := (M : ℝ) * ξ - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one ((M : ℝ) * ξ); dsimp only [t]; linarith
  have hSplit : pH (gridDensity M B grid) x y 1 =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + 1 * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + 1 * (x' - x)))
      (a := fun j : ℕ => (j : ℝ) / (M : ℝ)) (n := M)
      (fun j _ => intervalIntegrable_gridDensity_lineH hM B grid x y 1 _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hExact : pH (gridDensity M B grid) x y 1 =
      ((1 - t) * (gridDiagPosSum M grid k : ℝ) + t * (gridDiagPosSum M grid (k + 1) : ℝ)) /
        ((M * B : ℕ) : ℝ) := by
    rw [hSplit]
    unfold gridDiagPosSum
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u hu
    have huLt : u < M := Finset.mem_range.mp hu
    set mid : ℝ := ((u : ℝ) + (1 - t)) / (M : ℝ)
    have h1 : (u : ℝ) / (M : ℝ) ≤ mid := div_le_div_of_nonneg_right (by linarith) hMpos.le
    have h2 : mid ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_gridDensity_lineH hM B grid x y 1 ((u : ℝ) / (M : ℝ)) mid)
      (intervalIntegrable_gridDensity_lineH hM B grid x y 1 mid (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
    rw [← hAdj]
    have hL := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + 1 * (x' - x)))
      h1 (c := ((gridCellZ M grid u (k + u) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + (1 - t) := (lt_div_iff₀ hMpos).mp hx'.2
      have hY : (y + 1 * (x' - x)) * (M : ℝ) = x' * (M : ℝ) + (k : ℝ) + t := by
        dsimp only [t, ξ]; ring
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := k + u) hx'.1.le (lt_of_lt_of_le hx'.2 h2)
        (by push_cast; linarith) (by push_cast; linarith)
    have hR := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + 1 * (x' - x)))
      h2 (c := ((gridCellZ M grid u (k + 1 + u) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) + (1 - t) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + 1 := by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this
      have hY : (y + 1 * (x' - x)) * (M : ℝ) = x' * (M : ℝ) + (k : ℝ) + t := by
        dsimp only [t, ξ]; ring
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := k + 1 + u) (le_trans h1 hx'.1.le) hx'.2
        (by push_cast; linarith) (by push_cast; linarith)
    rw [hL, hR]
    dsimp only [mid]; push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  rw [hExact]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (gridDiagPosSum M grid k : ℝ) ≤ (maxDiag : ℝ) := by exact_mod_cast hDiag k
  have h2 : (gridDiagPosSum M grid (k + 1) : ℝ) ≤ (maxDiag : ℝ) := by exact_mod_cast hDiag (k + 1)
  nlinarith

/-- Exact piecewise-linear convex combination identity for slope `-1` anti-diagonal chords. -/
theorem pH_gridDensity_diagNeg_le {M B maxDiag : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ)
    (hDiag : ∀ k : ℤ, gridDiagNegSum M grid k ≤ maxDiag) (x y : ℝ) :
    pH (gridDensity M B grid) x y (-1) ≤ (maxDiag : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set ξ := y + x
  set k : ℤ := Int.floor ((M : ℝ) * ξ)
  set t : ℝ := (M : ℝ) * ξ - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one ((M : ℝ) * ξ); dsimp only [t]; linarith
  have hSplit : pH (gridDensity M B grid) x y (-1) =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + (-1) * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-1) * (x' - x)))
      (a := fun j : ℕ => (j : ℝ) / (M : ℝ)) (n := M)
      (fun j _ => intervalIntegrable_gridDensity_lineH hM B grid x y (-1) _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hExact : pH (gridDensity M B grid) x y (-1) =
      (t * (gridDiagNegSum M grid k : ℝ) + (1 - t) * (gridDiagNegSum M grid (k - 1) : ℝ)) /
        ((M * B : ℕ) : ℝ) := by
    rw [hSplit]
    unfold gridDiagNegSum
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u hu
    have huLt : u < M := Finset.mem_range.mp hu
    set mid : ℝ := ((u : ℝ) + t) / (M : ℝ)
    have h1 : (u : ℝ) / (M : ℝ) ≤ mid := div_le_div_of_nonneg_right (by linarith) hMpos.le
    have h2 : mid ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_gridDensity_lineH hM B grid x y (-1) ((u : ℝ) / (M : ℝ)) mid)
      (intervalIntegrable_gridDensity_lineH hM B grid x y (-1) mid (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
    rw [← hAdj]
    have hL := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-1) * (x' - x)))
      h1 (c := ((gridCellZ M grid u (k - u) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + t := (lt_div_iff₀ hMpos).mp hx'.2
      have hY : (y + (-1) * (x' - x)) * (M : ℝ) = (k : ℝ) + t - x' * (M : ℝ) := by
        dsimp only [t, ξ]; ring
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := k - u) hx'.1.le (lt_of_lt_of_le hx'.2 h2)
        (by push_cast; linarith) (by push_cast; linarith)
    have hR := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-1) * (x' - x)))
      h2 (c := ((gridCellZ M grid u (k - 1 - u) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) + t < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + 1 := by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this
      have hY : (y + (-1) * (x' - x)) * (M : ℝ) = (k : ℝ) + t - x' * (M : ℝ) := by
        dsimp only [t, ξ]; ring
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := k - 1 - u) (le_trans h1 hx'.1.le) hx'.2
        (by push_cast; linarith) (by push_cast; linarith)
    rw [hL, hR]
    dsimp only [mid]; push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  rw [hExact]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (gridDiagNegSum M grid k : ℝ) ≤ (maxDiag : ℝ) := by exact_mod_cast hDiag k
  have h2 : (gridDiagNegSum M grid (k - 1) : ℝ) ≤ (maxDiag : ℝ) := by exact_mod_cast hDiag (k - 1)
  nlinarith

/-- Exact piecewise-linear convex combination identity for slope `+1/2` chords (uniform across even/odd parities!). -/
theorem pH_gridDensity_halfPos_le {M B maxHalf : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ)
    (hHalf : ∀ k : ℤ, gridHalfPosSum M grid k ≤ maxHalf) (x y : ℝ) :
    pH (gridDensity M B grid) x y (1 / 2) ≤ (maxHalf : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set ξ := y - x / 2
  set k : ℤ := Int.floor (2 * (M : ℝ) * ξ)
  set t : ℝ := 2 * (M : ℝ) * ξ - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one (2 * (M : ℝ) * ξ); dsimp only [t]; linarith
  have hSplit : pH (gridDensity M B grid) x y (1 / 2) =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + (1 / 2) * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + (1 / 2) * (x' - x)))
      (a := fun j : ℕ => (j : ℝ) / (M : ℝ)) (n := M)
      (fun j _ => intervalIntegrable_gridDensity_lineH hM B grid x y (1 / 2) _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hFdivBounds : ∀ z : ℤ, 2 * (((z / 2 : ℤ) : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * (((z / 2 : ℤ) : ℝ)) + 1 := by
    intro z
    exact ⟨by exact_mod_cast (by omega : 2 * (z / 2) ≤ z),
           by exact_mod_cast (by omega : z ≤ 2 * (z / 2) + 1)⟩
  have hExact : pH (gridDensity M B grid) x y (1 / 2) =
      ((1 - t) * (gridHalfPosSum M grid k : ℝ) + t * (gridHalfPosSum M grid (k + 1) : ℝ)) /
        ((M * B : ℕ) : ℝ) := by
    rw [hSplit]
    unfold gridHalfPosSum
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u hu
    have huLt : u < M := Finset.mem_range.mp hu
    set mid : ℝ := ((u : ℝ) + (1 - t)) / (M : ℝ)
    have h1 : (u : ℝ) / (M : ℝ) ≤ mid := div_le_div_of_nonneg_right (by linarith) hMpos.le
    have h2 : mid ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_gridDensity_lineH hM B grid x y (1 / 2) ((u : ℝ) / (M : ℝ)) mid)
      (intervalIntegrable_gridDensity_lineH hM B grid x y (1 / 2) mid (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
    rw [← hAdj]
    have hL := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (1 / 2) * (x' - x)))
      h1 (c := ((gridCellZ M grid u ((k + u) / 2) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + (1 - t) := (lt_div_iff₀ hMpos).mp hx'.2
      have hY2 : 2 * ((y + (1 / 2) * (x' - x)) * (M : ℝ)) = x' * (M : ℝ) + (k : ℝ) + t := by
        dsimp only [t, ξ]; ring
      have ⟨hb1, hb2⟩ := hFdivBounds (k + u)
      push_cast at hb1 hb2
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := (k + u) / 2) hx'.1.le (lt_of_lt_of_le hx'.2 h2)
        (by linarith) (by linarith)
    have hR := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (1 / 2) * (x' - x)))
      h2 (c := ((gridCellZ M grid u ((k + 1 + u) / 2) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) + (1 - t) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + 1 := by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this
      have hY2 : 2 * ((y + (1 / 2) * (x' - x)) * (M : ℝ)) = x' * (M : ℝ) + (k : ℝ) + t := by
        dsimp only [t, ξ]; ring
      have ⟨hb1, hb2⟩ := hFdivBounds (k + 1 + u)
      push_cast at hb1 hb2
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := (k + 1 + u) / 2) (le_trans h1 hx'.1.le) hx'.2
        (by linarith) (by linarith)
    rw [hL, hR]
    dsimp only [mid]; push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  rw [hExact]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (gridHalfPosSum M grid k : ℝ) ≤ (maxHalf : ℝ) := by exact_mod_cast hHalf k
  have h2 : (gridHalfPosSum M grid (k + 1) : ℝ) ≤ (maxHalf : ℝ) := by exact_mod_cast hHalf (k + 1)
  nlinarith

/-- Exact piecewise-linear convex combination identity for slope `-1/2` chords. -/
theorem pH_gridDensity_halfNeg_le {M B maxHalf : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ)
    (hHalf : ∀ k : ℤ, gridHalfNegSum M grid k ≤ maxHalf) (x y : ℝ) :
    pH (gridDensity M B grid) x y (-(1 / 2)) ≤ (maxHalf : ℝ) / ((M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set ξ := y + x / 2
  set k : ℤ := Int.floor (2 * (M : ℝ) * ξ)
  set t : ℝ := 2 * (M : ℝ) * ξ - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one (2 * (M : ℝ) * ξ); dsimp only [t]; linarith
  have hSplit : pH (gridDensity M B grid) x y (-(1 / 2)) =
      ∑ u ∈ Finset.range M,
        ∫ x' in ((u : ℝ) / (M : ℝ))..(((u + 1 : ℕ) : ℝ) / (M : ℝ)),
          extendZero (gridDensity M B grid) (x', y + (-(1 / 2)) * (x' - x)) := by
    unfold pH
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-(1 / 2)) * (x' - x)))
      (a := fun j : ℕ => (j : ℝ) / (M : ℝ)) (n := M)
      (fun j _ => intervalIntegrable_gridDensity_lineH hM B grid x y (-(1 / 2)) _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj; exact hAdj.symm
  have hFdivBounds : ∀ z : ℤ, 2 * (((z / 2 : ℤ) : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * (((z / 2 : ℤ) : ℝ)) + 1 := by
    intro z
    exact ⟨by exact_mod_cast (by omega : 2 * (z / 2) ≤ z),
           by exact_mod_cast (by omega : z ≤ 2 * (z / 2) + 1)⟩
  have hExact : pH (gridDensity M B grid) x y (-(1 / 2)) =
      (t * (gridHalfNegSum M grid k : ℝ) + (1 - t) * (gridHalfNegSum M grid (k - 1) : ℝ)) /
        ((M * B : ℕ) : ℝ) := by
    rw [hSplit]
    unfold gridHalfNegSum
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u hu
    have huLt : u < M := Finset.mem_range.mp hu
    set mid : ℝ := ((u : ℝ) + t) / (M : ℝ)
    have h1 : (u : ℝ) / (M : ℝ) ≤ mid := div_le_div_of_nonneg_right (by linarith) hMpos.le
    have h2 : mid ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_gridDensity_lineH hM B grid x y (-(1 / 2)) ((u : ℝ) / (M : ℝ)) mid)
      (intervalIntegrable_gridDensity_lineH hM B grid x y (-(1 / 2)) mid (((u + 1 : ℕ) : ℝ) / (M : ℝ)))
    rw [← hAdj]
    have hL := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-(1 / 2)) * (x' - x)))
      h1 (c := ((gridCellZ M grid u ((k - u) / 2) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + t := (lt_div_iff₀ hMpos).mp hx'.2
      have hY2 : 2 * ((y + (-(1 / 2)) * (x' - x)) * (M : ℝ)) = (k : ℝ) + t - x' * (M : ℝ) := by
        dsimp only [t, ξ]; ring
      have ⟨hb1, hb2⟩ := hFdivBounds (k - u)
      push_cast at hb1 hb2
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := (k - u) / 2) hx'.1.le (lt_of_lt_of_le hx'.2 h2)
        (by linarith) (by linarith)
    have hR := integral_eq_const_of_Ioo (f := fun x' => extendZero (gridDensity M B grid) (x', y + (-(1 / 2)) * (x' - x)))
      h2 (c := ((gridCellZ M grid u ((k - 1 - u) / 2) : ℕ) : ℝ) / (B : ℝ)) fun x' hx' => by
      have hMul1 : (u : ℝ) + t < x' * (M : ℝ) := (div_lt_iff₀ hMpos).mp hx'.1
      have hMul2 : x' * (M : ℝ) < (u : ℝ) + 1 := by have := (lt_div_iff₀ hMpos).mp hx'.2; push_cast at this; exact this
      have hY2 : 2 * ((y + (-(1 / 2)) * (x' - x)) * (M : ℝ)) = (k : ℝ) + t - x' * (M : ℝ) := by
        dsimp only [t, ξ]; ring
      have ⟨hb1, hb2⟩ := hFdivBounds (k - 1 - u)
      push_cast at hb1 hb2
      exact extendZero_gridDensity_at_int_floor hM B grid huLt (vZ := (k - 1 - u) / 2) (le_trans h1 hx'.1.le) hx'.2
        (by linarith) (by linarith)
    rw [hL, hR]
    dsimp only [mid]; push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  rw [hExact]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (gridHalfNegSum M grid k : ℝ) ≤ (maxHalf : ℝ) := by exact_mod_cast hHalf k
  have h2 : (gridHalfNegSum M grid (k - 1) : ℝ) ≤ (maxHalf : ℝ) := by exact_mod_cast hHalf (k - 1)
  nlinarith

/-- **Proposition 2.4 (Complete All-Primitive-Direction Capacity Theorem for `M = 400`)**:
    Given an `M = 400, B = 10000` grid and its transpose satisfying the certified integer maxima
    (`maxRC ≤ 7984011`, `maxDiag ≤ 5548019`, `maxHalfH ≤ 7797896`, `maxHalfV ≤ 6436942`, `maxCell ≤ 42731`),
    the `c = 1999 / 2000` scaled continuum density `rhoTilde` satisfies:
    (i)  for **EVERY** primitive integer direction `d : ℤ × ℤ` (`IsPrimitiveVec d`) and **EVERY** `(x, y) ∈ ℝ²`,
         `lambdaLine rhoTilde d x y < 2 - certEpsDir`;
    (ii) for **EVERY** direction `d` with `rInfVec d ≥ 18`, `lambdaLine rhoTilde d x y < 1 / 4`! -/
theorem directional_capacity_all_primitive_M400
    (grid gridT : Array ℕ) (hT : IsTranspose 400 grid gridT)
    (hMaxCell : ∀ i < 400 * 400, grid[i]! ≤ 42731)
    (hRow : ∀ u < 400, gridRowSum 400 grid u ≤ 7984011)
    (hCol : ∀ v < 400, gridColSum 400 grid v ≤ 7984011)
    (hDiagP : ∀ k : ℤ, gridDiagPosSum 400 grid k ≤ 5548019)
    (hDiagN : ∀ k : ℤ, gridDiagNegSum 400 grid k ≤ 5548019)
    (hHalfHP : ∀ k : ℤ, gridHalfPosSum 400 grid k ≤ 7797896)
    (hHalfHN : ∀ k : ℤ, gridHalfNegSum 400 grid k ≤ 7797896)
    (hHalfVP : ∀ k : ℤ, gridHalfPosSum 400 gridT k ≤ 7797896)
    (hHalfVN : ∀ k : ℤ, gridHalfNegSum 400 gridT k ≤ 7797896)
    (d : ℤ × ℤ) (hPrim : IsPrimitiveVec d) (x y : ℝ) :
    let rhoTilde : ℝ × ℝ → ℝ := fun p => ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * gridDensity 400 10000 grid p
    lambdaLine rhoTilde d x y < 2 - certEpsDir ∧
    (18 ≤ rInfVec d → lambdaLine rhoTilde d x y < 1 / 4) := by
  intro rhoTilde
  have hBound : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 →
      gridDensity 400 10000 grid p ≤ (42731 : ℝ) / 10000 :=
    fun p _ => gridDensity_le_max (by norm_num) 10000 42731 grid hMaxCell p
  have hHigh := all_heights_M400_real hBound d x y
    (intervalIntegrable_gridDensity_lineH (by norm_num) 10000 grid x y _ 0 1)
    (intervalIntegrable_gridDensity_lineV (by norm_num) 10000 grid x y _ 0 1)
  refine ⟨?_, hHigh.2⟩
  by_cases hr3 : 3 ≤ rInfVec d
  · exact hHigh.1 hr3
  · -- Remaining finite set of primitive heights: rInfVec d = 1 or 2!
    have hrPos : 0 < rInfVec d := by
      by_contra h0; push Not at h0
      have h1 : d.1.natAbs = 0 := by unfold rInfVec at h0; omega
      have h2 : d.2.natAbs = 0 := by unfold rInfVec at h0; omega
      unfold IsPrimitiveVec at hPrim; rw [h1, h2] at hPrim; norm_num at hPrim
    have hColT : ∀ u < 400, gridColSum 400 gridT u ≤ 7984011 := by
      intro u hu
      have hEq : gridColSum 400 gridT u = gridRowSum 400 grid u := by
        unfold gridColSum gridRowSum
        apply Finset.sum_congr rfl; intro v hv
        exact hT v (Finset.mem_range.mp hv) u hu
      rw [hEq]; exact hRow u hu
    dsimp only [rhoTilde]
    rw [lambdaLine_smul]
    unfold lambdaLine pChord
    have hr12 : rInfVec d = 1 ∨ rInfVec d = 2 := by omega
    rcases hr12 with hr1 | hr2
    · -- rInfVec d = 1: 8 primitive vectors (±1, 0), (0, ±1), (±1, ±1)
      rw [hr1]
      have hBounds : d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1 := by unfold rInfVec at hr1; omega
      have hCases : d.2 = 0 ∨ d.1 = 0 ∨ (d.2 = d.1 ∧ d.1 ≠ 0) ∨ (d.2 = -d.1 ∧ d.1 ≠ 0) := by
        unfold rInfVec at hr1; omega
      rcases hCases with hd2 | hd1 | ⟨heq, hne⟩ | ⟨heq, hne⟩
      · have hle : d.2.natAbs ≤ d.1.natAbs := by rw [hd2]; exact Nat.zero_le _
        rw [if_pos hle, hd2, Int.cast_zero, zero_div, Nat.cast_one, div_one]
        have hLe := pH_gridDensity_zero_le (B := 10000) (by norm_num) (by norm_num) grid hCol x y
        calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * pH (gridDensity 400 10000 grid) x y 0
            ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((7984011 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLe (by unfold certScaleNum certScaleDen; positivity)
          _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
      · have hgt : ¬ (d.2.natAbs ≤ d.1.natAbs) := by unfold rInfVec at hr1; rw [hd1] at hr1 ⊢; omega
        rw [if_neg hgt, hd1, Int.cast_zero, zero_div, Nat.cast_one, div_one,
            pV_gridDensity_eq_pH_transpose (by norm_num) 10000 grid gridT hT]
        have hLe := pH_gridDensity_zero_le (B := 10000) (by norm_num) (by norm_num) gridT hColT y x
        calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * pH (gridDensity 400 10000 gridT) y x 0
            ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((7984011 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLe (by unfold certScaleNum certScaleDen; positivity)
          _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
      · have hle : d.2.natAbs ≤ d.1.natAbs := by rw [heq]
        have hDiv : (d.2 : ℝ) / (d.1 : ℝ) = 1 := by rw [heq]; exact div_self (Int.cast_ne_zero.mpr hne)
        rw [if_pos hle, hDiv, Nat.cast_one, div_one]
        have hLe := pH_gridDensity_diagPos_le (B := 10000) (by norm_num) (by norm_num) grid hDiagP x y
        calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * pH (gridDensity 400 10000 grid) x y 1
            ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((5548019 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLe (by unfold certScaleNum certScaleDen; positivity)
          _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
      · have hle : d.2.natAbs ≤ d.1.natAbs := by rw [heq, Int.natAbs_neg]
        have hDiv : (d.2 : ℝ) / (d.1 : ℝ) = -1 := by
          rw [heq, Int.cast_neg, neg_div, div_self (Int.cast_ne_zero.mpr hne)]
        rw [if_pos hle, hDiv, Nat.cast_one, div_one]
        have hLe := pH_gridDensity_diagNeg_le (B := 10000) (by norm_num) (by norm_num) grid hDiagN x y
        calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * pH (gridDensity 400 10000 grid) x y (-1)
            ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * ((5548019 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLe (by unfold certScaleNum certScaleDen; positivity)
          _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
    · -- rInfVec d = 2: 8 primitive vectors (±2, ±1), (±1, ±2)
      rw [hr2]
      have hPairs : (d.1.natAbs = 2 ∧ d.2.natAbs = 1) ∨ (d.1.natAbs = 1 ∧ d.2.natAbs = 2) := by
        unfold rInfVec at hr2; unfold IsPrimitiveVec at hPrim
        have h1 : d.1.natAbs = 0 ∨ d.1.natAbs = 1 ∨ d.1.natAbs = 2 := by omega
        have h2 : d.2.natAbs = 0 ∨ d.2.natAbs = 1 ∨ d.2.natAbs = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (try simp only [h1, h2] at hr2 hPrim) <;>
          (try norm_num at hr2) <;>
          (try norm_num at hPrim) <;>
          tauto
      rcases hPairs with ⟨ha2, hb1⟩ | ⟨ha1, hb2⟩
      · have hle : d.2.natAbs ≤ d.1.natAbs := by omega
        rw [if_pos hle]
        have hSign : d.1 = 2 * d.2 ∨ d.1 = -(2 * d.2) := by omega
        have hd2Ne : (d.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.2 ≠ 0)
        rcases hSign with hP | hN
        · have hDiv : (d.2 : ℝ) / (d.1 : ℝ) = 1 / 2 := by rw [hP]; push_cast; field_simp [hd2Ne]
          rw [hDiv]
          have hLe := pH_gridDensity_halfPos_le (B := 10000) (by norm_num) (by norm_num) grid hHalfHP x y
          calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (pH (gridDensity 400 10000 grid) x y (1 / 2) / ((2 : ℕ) : ℝ))
              ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (((7797896 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
                exact div_le_div_of_nonneg_right hLe (by norm_num)
            _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
        · have hDiv : (d.2 : ℝ) / (d.1 : ℝ) = -(1 / 2) := by rw [hN]; push_cast; field_simp [hd2Ne]
          rw [hDiv]
          have hLe := pH_gridDensity_halfNeg_le (B := 10000) (by norm_num) (by norm_num) grid hHalfHN x y
          calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (pH (gridDensity 400 10000 grid) x y (-(1 / 2)) / ((2 : ℕ) : ℝ))
              ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (((7797896 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
                exact div_le_div_of_nonneg_right hLe (by norm_num)
            _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
      · have hgt : ¬ (d.2.natAbs ≤ d.1.natAbs) := by omega
        rw [if_neg hgt, pV_gridDensity_eq_pH_transpose (by norm_num) 10000 grid gridT hT]
        have hSign : d.2 = 2 * d.1 ∨ d.2 = -(2 * d.1) := by omega
        have hd1Ne : (d.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.1 ≠ 0)
        rcases hSign with hP | hN
        · have hDiv : (d.1 : ℝ) / (d.2 : ℝ) = 1 / 2 := by rw [hP]; push_cast; field_simp [hd1Ne]
          rw [hDiv]
          have hLe := pH_gridDensity_halfPos_le (B := 10000) (by norm_num) (by norm_num) gridT hHalfVP y x
          calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (pH (gridDensity 400 10000 gridT) y x (1 / 2) / ((2 : ℕ) : ℝ))
              ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (((7797896 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
                exact div_le_div_of_nonneg_right hLe (by norm_num)
            _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num
        · have hDiv : (d.1 : ℝ) / (d.2 : ℝ) = -(1 / 2) := by rw [hN]; push_cast; field_simp [hd1Ne]
          rw [hDiv]
          have hLe := pH_gridDensity_halfNeg_le (B := 10000) (by norm_num) (by norm_num) gridT hHalfVN y x
          calc ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (pH (gridDensity 400 10000 gridT) y x (-(1 / 2)) / ((2 : ℕ) : ℝ))
              ≤ ((certScaleNum : ℝ) / (certScaleDen : ℝ)) * (((7797896 : ℝ) / ((400 * 10000 : ℕ) : ℝ)) / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by unfold certScaleNum certScaleDen; positivity)
                exact div_le_div_of_nonneg_right hLe (by norm_num)
            _ < 2 - certEpsDir := by unfold certScaleNum certScaleDen certEpsDir; norm_num

/-- Exact total mass integral of `gridDensity M B grid` over `[0, 1]²`. -/
theorem gridDensity_total_mass {M B : ℕ} (hM : 0 < M) (hB : 0 < B) (grid : Array ℕ) :
    ∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, gridDensity M B grid (x, y)) =
      ((∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, grid[u * M + v]! : ℕ) : ℝ) /
        ((M * M * B : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  -- Inner integral for x ∈ (u/M, (u+1)/M) equals (∑ v, grid[u*M+v]!) / (M * B)
  have hInner : ∀ u < M, ∀ x ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u + 1 : ℕ) : ℝ) / (M : ℝ)),
      ∫ y in (0 : ℝ)..1, gridDensity M B grid (x, y) =
        ((∑ v ∈ Finset.range M, grid[u * M + v]! : ℕ) : ℝ) / ((M * B : ℕ) : ℝ) := by
    intro u hu x hx
    have hEqExt : ∫ y in (0 : ℝ)..1, gridDensity M B grid (x, y) =
        ∫ y in (0 : ℝ)..1, extendZero (gridDensity M B grid) (x, y) := by
      apply intervalIntegral.integral_congr; intro y hy
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
      have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hx.1.le
      have hx1 : x ≤ 1 := le_trans hx.2.le ((div_le_one hMpos).mpr (by exact_mod_cast hu))
      have hIn : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := ⟨hx0, hx1, hy.1, hy.2⟩
      dsimp only; unfold extendZero; dsimp only; rw [if_pos hIn]
    rw [hEqExt]
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun y => extendZero (gridDensity M B grid) (x, y))
      (a := fun k : ℕ => (k : ℝ) / (M : ℝ)) (n := M)
      (fun k _ => by
        have hF : (fun y => extendZero (gridDensity M B grid) (x, y)) =
            fun y => extendZero (gridDensity M B grid) (x + 0 * (y - 0), y) := by ext y; simp
        rw [hF]; exact intervalIntegrable_gridDensity_lineV hM B grid x 0 0 _ _)
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    rw [h0, h1] at hAdj
    rw [← hAdj, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v hv
    have hvLt : v < M := Finset.mem_range.mp hv
    have hvLe : (v : ℝ) / (M : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
    rw [integral_eq_const_of_Ioo hvLe (c := ((grid[u * M + v]! : ℕ) : ℝ) / (B : ℝ)) fun y hy => by
      have hy1 : ((v : ℤ) : ℝ) ≤ y * (M : ℝ) := by push_cast; exact (div_le_iff₀ hMpos).mp hy.1.le
      have hy2 : y * (M : ℝ) < ((v : ℤ) : ℝ) + 1 := by
        have := (lt_div_iff₀ hMpos).mp hy.2; push_cast at this ⊢; exact this
      have hCell := extendZero_gridDensity_at_int_floor hM B grid hu hx.1.le hx.2 hy1 hy2
      unfold gridCellZ at hCell
      have hvZ : (0 : ℤ) ≤ (v : ℤ) ∧ (v : ℤ) < (M : ℤ) := ⟨Int.natCast_nonneg v, by exact_mod_cast hvLt⟩
      rw [if_pos hvZ, Int.toNat_natCast] at hCell
      exact hCell]
    push_cast; field_simp [hMpos.ne', hBpos.ne']; ring
  -- Outer integral splits over M columns [u/M, (u+1)/M]
  have hOuterAdj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => ∫ y in (0 : ℝ)..1, gridDensity M B grid (x, y))
    (a := fun k : ℕ => (k : ℝ) / (M : ℝ)) (n := M)
    (fun u hu => by
      have huLe : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
      exact intervalIntegrable_of_eq_const_on_Ioo huLe (hInner u hu))
  have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
  have h1 : ((M : ℕ) : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
  rw [h0, h1] at hOuterAdj
  rw [← hOuterAdj, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro u hu
  have huLt : u < M := Finset.mem_range.mp hu
  have huLe : (u : ℝ) / (M : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (M : ℝ) := by
    apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
  rw [integral_eq_const_of_Ioo huLe (hInner u huLt)]
  push_cast; field_simp [hMpos.ne', hBpos.ne']; ring

end NoThreeInLine.Continuum
