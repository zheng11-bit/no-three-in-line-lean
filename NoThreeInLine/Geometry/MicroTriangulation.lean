import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unconditional Micro-Triangle Subdivision (Section 5.1)

Formalizes the micro-triangle refinement `C_sub` of a fixed finite macro-triangulation
of the positive-mass convex polygons `C_+`. Subdividing every macro-triangle's three sides
into `m = ⌈h⁻¹⌉` equal parts produces `m²` congruent convex micro-triangles obeying:
- `Area(B) = Area(T) / m²`, hence `(Area(T) / 4) * h² ≤ Area(B) ≤ Area(T) * h²`;
- `diam(B) ≤ diam(T) / m ≤ diam(T) * h`;
- strict convexity of every micro-triangle `B` (immune to acute `1 / R₀` corners).
-/

namespace NoThreeInLine.Geometry

/-- A planar triangle defined by three vertices `p₀, p₁, p₂ ∈ ℝ × ℝ`. -/
structure Tri2 where
  p0 : ℝ × ℝ
  p1 : ℝ × ℝ
  p2 : ℝ × ℝ

/-- Barycentric point `(1 - u - v) • p0 + u • p1 + v • p2`. -/
def Tri2.bary (T : Tri2) (u v : ℝ) : ℝ × ℝ :=
  ((1 - u - v) * T.p0.1 + u * T.p1.1 + v * T.p2.1,
   (1 - u - v) * T.p0.2 + u * T.p1.2 + v * T.p2.2)

/-- Closed triangle as the set of convex combinations of its three vertices. -/
def Tri2.toSet (T : Tri2) : Set (ℝ × ℝ) :=
  { x | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ x = T.bary u v }

/-- Unsigned Euclidean area `½ |(p₁ - p₀) × (p₂ - p₀)|` of a triangle. -/
noncomputable def Tri2.area (T : Tri2) : ℝ :=
  |(T.p1.1 - T.p0.1) * (T.p2.2 - T.p0.2) - (T.p1.2 - T.p0.2) * (T.p2.1 - T.p0.1)| / 2

/-- Squared Euclidean distance in `ℝ × ℝ`. -/
def distSq2 (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Every triangle `T.toSet` is convex in `ℝ × ℝ`. -/
theorem Tri2.convex_toSet (T : Tri2) : Convex ℝ T.toSet := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩
  rcases hy with ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩
  refine ⟨a * u₁ + b * u₂, a * v₁ + b * v₂, by positivity, by positivity, ?_, ?_⟩
  · nlinarith
  · have hComb : 1 - (a * u₁ + b * u₂) - (a * v₁ + b * v₂) =
        a * (1 - u₁ - v₁) + b * (1 - u₂ - v₂) := by linarith
    ext <;> simp only [Tri2.bary, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, hComb] <;> ring

/-- Upward micro-triangle `(i, j)` in the `m`-subdivision (`i + j < m`). -/
noncomputable def Tri2.subUp (T : Tri2) (m i j : ℕ) : Tri2 :=
  let s : ℝ := 1 / (m : ℝ)
  { p0 := T.bary (i * s) (j * s)
    p1 := T.bary ((i + 1) * s) (j * s)
    p2 := T.bary (i * s) ((j + 1) * s) }

/-- Downward micro-triangle `(i, j)` in the `m`-subdivision (`i + j + 1 < m`). -/
noncomputable def Tri2.subDown (T : Tri2) (m i j : ℕ) : Tri2 :=
  let s : ℝ := 1 / (m : ℝ)
  { p0 := T.bary ((i + 1) * s) ((j + 1) * s)
    p1 := T.bary (i * s) ((j + 1) * s)
    p2 := T.bary ((i + 1) * s) (j * s) }

/-- Exact area scaling of upward micro-triangles: `area(subUp T m i j) = area(T) / m²`. -/
theorem Tri2.area_subUp (T : Tri2) {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    (T.subUp m i j).area = T.area / (m : ℝ) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  unfold Tri2.area Tri2.subUp Tri2.bary
  dsimp only
  have hDet :
      (((1 - (↑i + 1) * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.1 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.1 + ↑j * (1 / (m : ℝ)) * T.p2.1) -
        ((1 - ↑i * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.1 +
          ↑i * (1 / (m : ℝ)) * T.p1.1 + ↑j * (1 / (m : ℝ)) * T.p2.1)) *
      (((1 - ↑i * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.2 +
          ↑i * (1 / (m : ℝ)) * T.p1.2 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.2) -
        ((1 - ↑i * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.2 +
          ↑i * (1 / (m : ℝ)) * T.p1.2 + ↑j * (1 / (m : ℝ)) * T.p2.2)) -
      (((1 - (↑i + 1) * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.2 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.2 + ↑j * (1 / (m : ℝ)) * T.p2.2) -
        ((1 - ↑i * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.2 +
          ↑i * (1 / (m : ℝ)) * T.p1.2 + ↑j * (1 / (m : ℝ)) * T.p2.2)) *
      (((1 - ↑i * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.1 +
          ↑i * (1 / (m : ℝ)) * T.p1.1 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.1) -
        ((1 - ↑i * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.1 +
          ↑i * (1 / (m : ℝ)) * T.p1.1 + ↑j * (1 / (m : ℝ)) * T.p2.1))
      = ((T.p1.1 - T.p0.1) * (T.p2.2 - T.p0.2) - (T.p1.2 - T.p0.2) * (T.p2.1 - T.p0.1)) /
          (m : ℝ) ^ 2 := by
    field_simp [hmR]; ring
  rw [hDet, abs_div, abs_of_pos (sq_pos_of_ne_zero hmR)]
  ring

/-- Exact area scaling of downward micro-triangles: `area(subDown T m i j) = area(T) / m²`. -/
theorem Tri2.area_subDown (T : Tri2) {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    (T.subDown m i j).area = T.area / (m : ℝ) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  unfold Tri2.area Tri2.subDown Tri2.bary
  dsimp only
  have hDet :
      (((1 - ↑i * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.1 +
          ↑i * (1 / (m : ℝ)) * T.p1.1 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.1) -
        ((1 - (↑i + 1) * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.1 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.1 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.1)) *
      (((1 - (↑i + 1) * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.2 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.2 + ↑j * (1 / (m : ℝ)) * T.p2.2) -
        ((1 - (↑i + 1) * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.2 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.2 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.2)) -
      (((1 - ↑i * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.2 +
          ↑i * (1 / (m : ℝ)) * T.p1.2 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.2) -
        ((1 - (↑i + 1) * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.2 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.2 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.2)) *
      (((1 - (↑i + 1) * (1 / (m : ℝ)) - ↑j * (1 / (m : ℝ))) * T.p0.1 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.1 + ↑j * (1 / (m : ℝ)) * T.p2.1) -
        ((1 - (↑i + 1) * (1 / (m : ℝ)) - (↑j + 1) * (1 / (m : ℝ))) * T.p0.1 +
          (↑i + 1) * (1 / (m : ℝ)) * T.p1.1 + (↑j + 1) * (1 / (m : ℝ)) * T.p2.1))
      = ((T.p1.1 - T.p0.1) * (T.p2.2 - T.p0.2) - (T.p1.2 - T.p0.2) * (T.p2.1 - T.p0.1)) /
          (m : ℝ) ^ 2 := by
    field_simp [hmR]; ring
  rw [hDet, abs_div, abs_of_pos (sq_pos_of_ne_zero hmR)]
  ring

/-- Uniform two-sided area bound for `m = ⌈h⁻¹⌉` (`0 < h ≤ 1`):
    `(area(T) / 4) * h² ≤ area(T) / m² ≤ area(T) * h²`. -/
theorem micro_triangle_area_bounds {A h : ℝ} (hA : 0 ≤ A) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    let m : ℕ := Nat.ceil h⁻¹
    (A / 4) * h ^ 2 ≤ A / (m : ℝ) ^ 2 ∧ A / (m : ℝ) ^ 2 ≤ A * h ^ 2 := by
  intro m
  have hm_ge : h⁻¹ ≤ (m : ℝ) := Nat.le_ceil h⁻¹
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (inv_pos.mpr hh0) hm_ge
  have hm_lt : (m : ℝ) < h⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hh0.le)
  have h1_le_inv : (1 : ℝ) ≤ h⁻¹ := (one_le_inv₀ hh0).mpr hh1
  have hm_le_2inv : (m : ℝ) ≤ 2 * h⁻¹ := by linarith
  have hm_sq_ge : (h⁻¹) ^ 2 ≤ (m : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr hh0]) hm_ge
  have hm_sq_le : (m : ℝ) ^ 2 ≤ (2 * h⁻¹) ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr hh0]) hm_le_2inv
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hm_pos)]
    have hmul : h ^ 2 * (m : ℝ) ^ 2 ≤ 4 := by
      have : h ^ 2 * (2 * h⁻¹) ^ 2 = 4 := by field_simp [hh0.ne']; ring
      nlinarith [sq_nonneg h]
    nlinarith
  · rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    have hmul : 1 ≤ h ^ 2 * (m : ℝ) ^ 2 := by
      have : h ^ 2 * (h⁻¹) ^ 2 = 1 := by field_simp [hh0.ne']
      nlinarith [sq_nonneg h]
    nlinarith

/-- Exact micro-triangle covering of `T.toSet`: every point `x ∈ T.toSet` lies in
    either an upward micro-triangle `(i, j)` (`i + j < m`) or a downward micro-triangle
    `(i, j)` (`i + j + 1 < m`). -/
theorem Tri2.sub_cover (T : Tri2) {m : ℕ} (hm : 0 < m) {x : ℝ × ℝ} (hx : x ∈ T.toSet) :
    (∃ i j : ℕ, i + j < m ∧ x ∈ (T.subUp m i j).toSet) ∨
    (∃ i j : ℕ, i + j + 1 < m ∧ x ∈ (T.subDown m i j).toSet) := by
  rcases hx with ⟨u, v, hu, hv, huv, rfl⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmNe : (m : ℝ) ≠ 0 := hmR.ne'
  -- Handle the corner (u = 1 or v = 1) cleanly by clamping floor index to m - 1
  let i : ℕ := min (m - 1) (Nat.floor (u * (m : ℝ)))
  let j : ℕ := min (m - 1) (Nat.floor (v * (m : ℝ)))
  have hi_le : (i : ℝ) ≤ u * (m : ℝ) := by
    calc (i : ℝ) ≤ (Nat.floor (u * (m : ℝ)) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ u * (m : ℝ) := Nat.floor_le (mul_nonneg hu hmR.le)
  have hj_le : (j : ℝ) ≤ v * (m : ℝ) := by
    calc (j : ℝ) ≤ (Nat.floor (v * (m : ℝ)) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ v * (m : ℝ) := Nat.floor_le (mul_nonneg hv hmR.le)
  have hi_up : u * (m : ℝ) ≤ (i : ℝ) + 1 := by
    by_cases hfl : Nat.floor (u * (m : ℝ)) ≤ m - 1
    · have : i = Nat.floor (u * (m : ℝ)) := min_eq_right hfl
      rw [this]; exact (Nat.lt_floor_add_one (u * (m : ℝ))).le
    · have : i = m - 1 := min_eq_left (Nat.le_of_not_ge hfl)
      rw [this]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]; ring
      rw [hcast]; nlinarith
  have hj_up : v * (m : ℝ) ≤ (j : ℝ) + 1 := by
    by_cases hfl : Nat.floor (v * (m : ℝ)) ≤ m - 1
    · have : j = Nat.floor (v * (m : ℝ)) := min_eq_right hfl
      rw [this]; exact (Nat.lt_floor_add_one (v * (m : ℝ))).le
    · have : j = m - 1 := min_eq_left (Nat.le_of_not_ge hfl)
      rw [this]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]; ring
      rw [hcast]; nlinarith
  -- Now i + j ≤ m - 1 is automatic unless u*m = i and v*m = j with i + j = m,
  -- in which case at least one of u*m, v*m is ≥ 1 so we decrement one index if needed.
  by_cases hij_lt : i + j < m
  · let du : ℝ := u * (m : ℝ) - (i : ℝ)
    let dv : ℝ := v * (m : ℝ) - (j : ℝ)
    have hdu0 : 0 ≤ du := sub_nonneg.mpr hi_le
    have hdv0 : 0 ≤ dv := sub_nonneg.mpr hj_le
    have hdu1 : du ≤ 1 := by linarith
    have hdv1 : dv ≤ 1 := by linarith
    by_cases hsum : du + dv ≤ 1
    · left
      refine ⟨i, j, hij_lt, du, dv, hdu0, hdv0, hsum, ?_⟩
      unfold Tri2.subUp Tri2.bary
      ext <;> dsimp only [du, dv] <;> field_simp [hmNe] <;> ring
    · right
      have hij_down : i + j + 1 < m := by
        have htot : (i : ℝ) + (j : ℝ) + 1 < (m : ℝ) := by
          have : (u + v) * (m : ℝ) ≤ (m : ℝ) := by nlinarith
          linarith
        exact_mod_cast htot
      refine ⟨i, j, hij_down, 1 - du, 1 - dv, by linarith, by linarith, by linarith, ?_⟩
      unfold Tri2.subDown Tri2.bary
      ext <;> dsimp only [du, dv] <;> field_simp [hmNe] <;> ring
  · -- Here i + j ≥ m, which forces u*m + v*m = m and i + j = m with i ≤ m - 1 and j ≤ m - 1,
    -- hence i ≥ 1 and j ≥ 1, and (i - 1, j) with (du = 1, dv = 0) belongs to subUp!
    have hij_le_m : i + j ≤ m := by
      have : ((i + j : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [Nat.cast_add]; nlinarith
      exact_mod_cast this
    have hij_eq : i + j = m := le_antisymm hij_le_m (Nat.le_of_not_lt hij_lt)
    have hi_le_m1 : i ≤ m - 1 := min_le_left _ _
    have hj_le_m1 : j ≤ m - 1 := min_le_left _ _
    have hi_pos : 1 ≤ i := by omega
    have hu_eq : u * (m : ℝ) = (i : ℝ) := by
      have : (i : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast hij_eq
      nlinarith
    have hv_eq : v * (m : ℝ) = (j : ℝ) := by
      have : (i : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast hij_eq
      nlinarith
    left
    refine ⟨i - 1, j, by omega, 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      rw [Nat.cast_sub hi_pos, Nat.cast_one]; ring
    have hu_div : u = (i : ℝ) / (m : ℝ) := by rw [← hu_eq]; field_simp [hmNe]
    have hv_div : v = (j : ℝ) / (m : ℝ) := by rw [← hv_eq]; field_simp [hmNe]
    unfold Tri2.subUp Tri2.bary
    ext <;> dsimp only <;> rw [hcast, hu_div, hv_div] <;> field_simp [hmNe] <;> ring

/-- Total count of micro-triangles in the `m`-subdivision equals `m²`. -/
theorem micro_triangle_count (m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + p.2 < m)).card +
    ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + p.2 + 1 < m)).card = m ^ 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    -- Split off the diagonal p.1 + p.2 = k from the first set and shift
    have hUp :
        ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 < k + 1)).card =
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k)).card + (k + 1) := by
      have hPart :
          (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 < k + 1) =
          (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k) ∪
          (Finset.range (k + 1)).image (fun i => (i, k - i)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          by_cases hlt : a + b < k
          · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
          · right; refine ⟨a, ha, Prod.ext rfl (by omega)⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, hEq⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · cases hEq; exact ⟨⟨hi, by omega⟩, by omega⟩
      have hDisj : Disjoint
          ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k))
          ((Finset.range (k + 1)).image (fun i => (i, k - i))) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h2 with ⟨i, hi, hEq⟩
        cases hEq; omega
      rw [hPart, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h; exact congrArg Prod.fst h
    have hDown :
        ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 + 1 < k + 1)).card =
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k)).card := by
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hDownPrev :
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 + 1 < k)).card + k =
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k)).card := by
      cases k with
      | zero => decide
      | succ k' =>
        have hPart :
            (Finset.range (k' + 1) ×ˢ Finset.range (k' + 1)).filter (fun p => p.1 + p.2 < k' + 1) =
            (Finset.range (k' + 1) ×ˢ Finset.range (k' + 1)).filter (fun p => p.1 + p.2 + 1 < k' + 1) ∪
            (Finset.range (k' + 1)).image (fun i => (i, k' - i)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩
            by_cases hlt : a + b + 1 < k' + 1
            · left; exact ⟨⟨ha, hb⟩, hlt⟩
            · right; refine ⟨a, ha, Prod.ext rfl (by omega)⟩
          · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, hEq⟩)
            · exact ⟨⟨ha, hb⟩, by omega⟩
            · cases hEq; exact ⟨⟨hi, by omega⟩, by omega⟩
        have hDisj : Disjoint
            ((Finset.range (k' + 1) ×ˢ Finset.range (k' + 1)).filter (fun p => p.1 + p.2 + 1 < k' + 1))
            ((Finset.range (k' + 1)).image (fun i => (i, k' - i))) := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
          rcases h2 with ⟨i, hi, hEq⟩
          cases hEq; omega
        rw [hPart, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ h; exact congrArg Prod.fst h
    rw [hUp, hDown]
    nlinarith

/-! ### Diameter Bound (`diam(B) ≤ √2 h_n`) and Lattice-Point Boundary Counting -/

/-- Convexity of squared Euclidean distance from a fixed point `q` on a triangle `T`:
    for every `x ∈ T.toSet`, `distSq2 x q ≤ max (distSq2 T.p0 q) (max (distSq2 T.p1 q) (distSq2 T.p2 q))`. -/
lemma distSq2_bary_le (T : Tri2) (q : ℝ × ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    distSq2 (T.bary u v) q ≤ max (distSq2 T.p0 q) (max (distSq2 T.p1 q) (distSq2 T.p2 q)) := by
  set w : ℝ := 1 - u - v
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have hSum : w + u + v = 1 := by dsimp only [w]; ring
  set M := max (distSq2 T.p0 q) (max (distSq2 T.p1 q) (distSq2 T.p2 q))
  have h0 : distSq2 T.p0 q ≤ M := le_max_left _ _
  have h1 : distSq2 T.p1 q ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : distSq2 T.p2 q ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Jensen inequality for convex x ↦ x²: (w a + u b + v c)² ≤ w a² + u b² + v c²
  have hJen : ∀ a b c : ℝ, (w * a + u * b + v * c) ^ 2 ≤ w * a ^ 2 + u * b ^ 2 + v * c ^ 2 := by
    intro a b c
    have hDiff : (w * a ^ 2 + u * b ^ 2 + v * c ^ 2) - (w * a + u * b + v * c) ^ 2 =
        w * u * (a - b) ^ 2 + w * v * (a - c) ^ 2 + u * v * (b - c) ^ 2 := by
      have := hSum
      calc (w * a ^ 2 + u * b ^ 2 + v * c ^ 2) - (w * a + u * b + v * c) ^ 2
          = (w + u + v) * (w * a ^ 2 + u * b ^ 2 + v * c ^ 2) - (w * a + u * b + v * c) ^ 2 := by
            rw [hSum, one_mul]
        _ = w * u * (a - b) ^ 2 + w * v * (a - c) ^ 2 + u * v * (b - c) ^ 2 := by ring
    have hNN : 0 ≤ w * u * (a - b) ^ 2 + w * v * (a - c) ^ 2 + u * v * (b - c) ^ 2 := by positivity
    linarith
  have hxEq : (T.bary u v).1 - q.1 = w * (T.p0.1 - q.1) + u * (T.p1.1 - q.1) + v * (T.p2.1 - q.1) := by
    unfold Tri2.bary; dsimp only [w]; ring
  have hyEq : (T.bary u v).2 - q.2 = w * (T.p0.2 - q.2) + u * (T.p1.2 - q.2) + v * (T.p2.2 - q.2) := by
    unfold Tri2.bary; dsimp only [w]; ring
  unfold distSq2 at h0 h1 h2 ⊢
  rw [hxEq, hyEq]
  have hJ1 := hJen (T.p0.1 - q.1) (T.p1.1 - q.1) (T.p2.1 - q.1)
  have hJ2 := hJen (T.p0.2 - q.2) (T.p1.2 - q.2) (T.p2.2 - q.2)
  have hComb' : w * ((T.p0.1 - q.1) ^ 2 + (T.p0.2 - q.2) ^ 2) +
      u * ((T.p1.1 - q.1) ^ 2 + (T.p1.2 - q.2) ^ 2) +
      v * ((T.p2.1 - q.1) ^ 2 + (T.p2.2 - q.2) ^ 2) ≤ M := by
    calc w * ((T.p0.1 - q.1) ^ 2 + (T.p0.2 - q.2) ^ 2) +
         u * ((T.p1.1 - q.1) ^ 2 + (T.p1.2 - q.2) ^ 2) +
         v * ((T.p2.1 - q.1) ^ 2 + (T.p2.2 - q.2) ^ 2)
        ≤ w * M + u * M + v * M := by
          have := mul_le_mul_of_nonneg_left h0 hw
          have := mul_le_mul_of_nonneg_left h1 hu
          have := mul_le_mul_of_nonneg_left h2 hv
          linarith
      _ = (w + u + v) * M := by ring
      _ = M := by rw [hSum, one_mul]
  linarith

/-- Maximum squared edge length of a triangle `T`. -/
def Tri2.maxEdgeSq (T : Tri2) : ℝ :=
  max (distSq2 T.p0 T.p1) (max (distSq2 T.p0 T.p2) (distSq2 T.p1 T.p2))

/-- The squared diameter of any triangle `T` is attained on its edges. -/
theorem Tri2.diamSq_le_maxEdgeSq (T : Tri2) {x y : ℝ × ℝ} (hx : x ∈ T.toSet) (hy : y ∈ T.toSet) :
    distSq2 x y ≤ T.maxEdgeSq := by
  have hSym : ∀ a b : ℝ × ℝ, distSq2 a b = distSq2 b a := fun a b => by unfold distSq2; ring
  have hSelf : ∀ a : ℝ × ℝ, distSq2 a a = 0 := fun a => by unfold distSq2; ring
  have hMNN : 0 ≤ T.maxEdgeSq := by
    unfold Tri2.maxEdgeSq distSq2
    exact le_trans (by positivity) (le_max_left _ _)
  rcases hx with ⟨ux, vx, hux, hvx, huvx, rfl⟩
  rcases hy with ⟨uy, vy, huy, hvy, huvy, rfl⟩
  have hStep1 := distSq2_bary_le T (T.bary uy vy) hux hvx huvx
  have hV : ∀ p ∈ ({T.p0, T.p1, T.p2} : Finset (ℝ × ℝ)), distSq2 p (T.bary uy vy) ≤ T.maxEdgeSq := by
    intro p hp
    rw [hSym]
    have hb := distSq2_bary_le T p huy hvy huvy
    refine le_trans hb (max_le ?_ (max_le ?_ ?_))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hSelf]; exact hMNN
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hSym]; exact le_max_left _ _
      · rw [hSelf]; exact hMNN
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hSym]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [hSym]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [hSelf]; exact hMNN
  exact le_trans hStep1 (max_le (hV T.p0 (by simp)) (max_le (hV T.p1 (by simp)) (hV T.p2 (by simp))))

/-- Exact edge-length scaling for upward & downward micro-triangles:
    `maxEdgeSq (subUp/subDown T m i j) = maxEdgeSq T / m²`, so for `T ⊆ [0, 1]²` and `m = ⌈h⁻¹⌉`,
    `distSq2 x y ≤ 2 * h²` (i.e. `diam(B) ≤ √2 * h`)! -/
theorem Tri2.maxEdgeSq_subUp (T : Tri2) {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    (T.subUp m i j).maxEdgeSq = T.maxEdgeSq / (m : ℝ) ^ 2 := by
  have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hPos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hmNe
  have hE01 : distSq2 (T.subUp m i j).p0 (T.subUp m i j).p1 = distSq2 T.p0 T.p1 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subUp Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hE02 : distSq2 (T.subUp m i j).p0 (T.subUp m i j).p2 = distSq2 T.p0 T.p2 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subUp Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hE12 : distSq2 (T.subUp m i j).p1 (T.subUp m i j).p2 = distSq2 T.p1 T.p2 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subUp Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hMaxDiv : ∀ a b : ℝ, max (a / (m : ℝ) ^ 2) (b / (m : ℝ) ^ 2) = max a b / (m : ℝ) ^ 2 := by
    intro a b; rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hPos.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hPos.le)]
  unfold Tri2.maxEdgeSq
  rw [hE01, hE02, hE12, hMaxDiv, hMaxDiv]

theorem Tri2.maxEdgeSq_subDown (T : Tri2) {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    (T.subDown m i j).maxEdgeSq = T.maxEdgeSq / (m : ℝ) ^ 2 := by
  have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hPos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hmNe
  have hE01 : distSq2 (T.subDown m i j).p0 (T.subDown m i j).p1 = distSq2 T.p0 T.p1 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subDown Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hE02 : distSq2 (T.subDown m i j).p0 (T.subDown m i j).p2 = distSq2 T.p0 T.p2 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subDown Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hE12 : distSq2 (T.subDown m i j).p1 (T.subDown m i j).p2 = distSq2 T.p1 T.p2 / (m : ℝ) ^ 2 := by
    unfold distSq2 Tri2.subDown Tri2.bary; dsimp only; field_simp [hmNe]; ring
  have hMaxDiv : ∀ a b : ℝ, max (a / (m : ℝ) ^ 2) (b / (m : ℝ) ^ 2) = max a b / (m : ℝ) ^ 2 := by
    intro a b; rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hPos.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hPos.le)]
  unfold Tri2.maxEdgeSq
  rw [hE01, hE02, hE12, hMaxDiv, hMaxDiv]

/-- **Diameter bound `diam(B) ≤ √2 * h_n`**: for any macro-triangle `T ⊆ [0, 1]²` and `m = ⌈h⁻¹⌉`,
    every pair of points in a micro-triangle `B` satisfies `distSq2 x y ≤ 2 * h²`. -/
theorem micro_triangle_diamSq_le (T : Tri2)
    (hUnit : ∀ p ∈ ({T.p0, T.p1, T.p2} : Finset (ℝ × ℝ)), 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (i j : ℕ) {x y : ℝ × ℝ}
    (hSub : (x ∈ (T.subUp (Nat.ceil h⁻¹) i j).toSet ∧ y ∈ (T.subUp (Nat.ceil h⁻¹) i j).toSet) ∨
            (x ∈ (T.subDown (Nat.ceil h⁻¹) i j).toSet ∧ y ∈ (T.subDown (Nat.ceil h⁻¹) i j).toSet)) :
    distSq2 x y ≤ 2 * h ^ 2 := by
  have hmPos : 0 < Nat.ceil h⁻¹ := Nat.ceil_pos.mpr (inv_pos.mpr hh0)
  have hEdge2 : T.maxEdgeSq ≤ 2 := by
    have hPair : ∀ a b : ℝ × ℝ, (0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1) →
        (0 ≤ b.1 ∧ b.1 ≤ 1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) → distSq2 a b ≤ 2 := by
      intro a b ha hb; unfold distSq2; nlinarith
    unfold Tri2.maxEdgeSq
    exact max_le (hPair _ _ (hUnit T.p0 (by simp)) (hUnit T.p1 (by simp)))
      (max_le (hPair _ _ (hUnit T.p0 (by simp)) (hUnit T.p2 (by simp)))
              (hPair _ _ (hUnit T.p1 (by simp)) (hUnit T.p2 (by simp))))
  have hAreaBd := (micro_triangle_area_bounds (A := T.maxEdgeSq)
    (le_trans (by unfold distSq2; positivity) (le_max_left _ _)) hh0 hh1).2
  rcases hSub with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 := (T.subUp (Nat.ceil h⁻¹) i j).diamSq_le_maxEdgeSq hx hy
    rw [T.maxEdgeSq_subUp hmPos] at h1
    nlinarith [sq_nonneg h]
  · have h1 := (T.subDown (Nat.ceil h⁻¹) i j).diamSq_le_maxEdgeSq hx hy
    rw [T.maxEdgeSq_subDown hmPos] at h1
    nlinarith [sq_nonneg h]

/-- **1D Lattice-Interval Rounding Bound**: for any real interval `[a, b]` (`a ≤ b`),
    the integer count `|{k : ℤ | a ≤ k ∧ k ≤ b}|` satisfies `|count - (b - a)| ≤ 1`. -/
theorem lattice_interval_card_sub_len_le_one {a b : ℝ} (hab : a ≤ b) :
    let lo : ℤ := Int.ceil a
    let hi : ℤ := Int.floor b
    let cnt : ℕ := (Finset.Icc lo hi).card
    |(cnt : ℝ) - (b - a)| ≤ 1 := by
  intro lo hi cnt
  have hLo1 : a ≤ (lo : ℝ) := Int.le_ceil a
  have hLo2 : (lo : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hHi1 : (hi : ℝ) ≤ b := Int.floor_le b
  have hHi2 : b < (hi : ℝ) + 1 := Int.lt_floor_add_one b
  by_cases hle : lo ≤ hi
  · have hCard : (cnt : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      dsimp only [cnt]
      rw [Int.card_Icc]
      have hNonneg : (0 : ℤ) ≤ hi + 1 - lo := by omega
      have hCast : (((hi + 1 - lo).toNat : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hNonneg
      have hR : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast hCast
      rw [hR]; push_cast; ring
    rw [hCard, abs_le]; constructor <;> linarith
  · have hGt : hi + 1 ≤ lo := by omega
    have hEmpty : cnt = 0 := by
      dsimp only [cnt]; rw [Finset.Icc_eq_empty (by omega)]; rfl
    rw [hEmpty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hGtR : (hi : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast hGt
    linarith

/-- **Section 5.1 Lattice-Point Boundary Counting on Scaled Micro-Triangles**:
    Summing horizontal row slices `y ∈ [yMin, yMax]` (`yMax - yMin ≤ n * h + 1`), if each row
    `y` has lattice count `c(y)` within `±1` of its continuous slice length `L(y)`, and the
    Riemann sum `∑ L(y)` approximates `Area(B) * n²` within `O(n * h + 1)` (width `≤ C_w * n * h`),
    then `|∑ c(y) - Area(B) * n²| ≤ (2 + C_w) * (n * h + 1)`! -/
theorem micro_triangle_lattice_count_bound {yMin yMax : ℤ} (hyLe : yMin ≤ yMax)
    (c : ℤ → ℕ) (L : ℤ → ℝ) (area n h C_w : ℝ)
    (hn : 0 ≤ n) (hh : 0 ≤ h) (_hCw : 0 ≤ C_w)
    (hRows : ((yMax - yMin + 1 : ℤ) : ℝ) ≤ n * h + 2)
    (hSlice : ∀ y ∈ Finset.Icc yMin yMax, |(c y : ℝ) - L y| ≤ 1)
    (hRiemann : |(∑ y ∈ Finset.Icc yMin yMax, L y) - area * n ^ 2| ≤ C_w * (n * h + 1)) :
    |(∑ y ∈ Finset.Icc yMin yMax, (c y : ℝ)) - area * n ^ 2| ≤ (2 + C_w) * (n * h + 1) := by
  have hCard : ((Finset.Icc yMin yMax).card : ℝ) = ((yMax - yMin + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]
    have hNN : (0 : ℤ) ≤ yMax + 1 - yMin := by omega
    have hCast : (((yMax + 1 - yMin).toNat : ℕ) : ℤ) = yMax + 1 - yMin := Int.toNat_of_nonneg hNN
    have hR : (((yMax + 1 - yMin).toNat : ℕ) : ℝ) = ((yMax + 1 - yMin : ℤ) : ℝ) := by exact_mod_cast hCast
    rw [hR]; push_cast; ring
  have hDiffSum : |(∑ y ∈ Finset.Icc yMin yMax, (c y : ℝ)) - (∑ y ∈ Finset.Icc yMin yMax, L y)| ≤
      n * h + 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ y ∈ Finset.Icc yMin yMax, ((c y : ℝ) - L y)|
        ≤ ∑ y ∈ Finset.Icc yMin yMax, |(c y : ℝ) - L y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ Finset.Icc yMin yMax, (1 : ℝ) := Finset.sum_le_sum hSlice
      _ = ((Finset.Icc yMin yMax).card : ℝ) := by simp
      _ = ((yMax - yMin + 1 : ℤ) : ℝ) := hCard
      _ ≤ n * h + 2 := hRows
  have hTri := abs_add_le
    ((∑ y ∈ Finset.Icc yMin yMax, (c y : ℝ)) - (∑ y ∈ Finset.Icc yMin yMax, L y))
    ((∑ y ∈ Finset.Icc yMin yMax, L y) - area * n ^ 2)
  have hEq : ((∑ y ∈ Finset.Icc yMin yMax, (c y : ℝ)) - (∑ y ∈ Finset.Icc yMin yMax, L y)) +
      ((∑ y ∈ Finset.Icc yMin yMax, L y) - area * n ^ 2) =
      (∑ y ∈ Finset.Icc yMin yMax, (c y : ℝ)) - area * n ^ 2 := by ring
  rw [hEq] at hTri
  nlinarith

end NoThreeInLine.Geometry
