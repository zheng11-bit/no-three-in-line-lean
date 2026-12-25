import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import NoThreeInLine.Defs
import NoThreeInLine.Geometry.LatticeHeight
import NoThreeInLine.Geometry.AffineBreakdown

/-!
# Line-to-Point Determinant Cone, 4-Cycle, 3-Star, and Pinned-Middle Path Bounds

Formalizes **Lemma 3.1** (`lem_cone`) and **Lemma 3.2** (`lem_four_cycle`) from Section 3.2
of the manuscript:
- Divisor divisibility `gcdVec (z - u) ∣ |det(u - v₀, e)|` and congruence uniqueness mod `d`;
- Universal spacing lemma on congruence classes along a lattice line inside a Euclidean ball;
- **Lemma 3.1 (ii)**: `|{z ∈ L ∩ [0, n)² : r(u, z) ≤ R}| ≤ 2 * τ(|P₀|)` whenever `r(L) > R`;
- **Lemma 3.1 (i)**: `∑_{z ∈ L ∩ [0, n)², r(u, z) > R} 1 / r(u, z) ≤ τ(|P₀|) * (1/R + (4 ln n + 6) / r(L))`;
- **Lemma 3.2 (i)–(iii)**: 4-cycle bound `S(v, u) ≤ 125 * K² * τ_max(4 n²)`, 3-star bound `≤ S(v, u) / R`,
  and pinned-middle path `Q₃(v, u, x; R)` bound (excluding `z_i = x`).
-/

namespace NoThreeInLine.Geometry

open scoped BigOperators
open Classical

/-- Primitive Euclidean height `r(u, z) = ‖primVec(z - u)‖₂` of the line through `u` and `z`. -/
noncomputable def rPair (u z : ℤ × ℤ) : ℝ :=
  rEuclid (primVec (z.1 - u.1, z.2 - u.2))

lemma rPair_nonneg (u z : ℤ × ℤ) : 0 ≤ rPair u z :=
  Real.sqrt_nonneg _

lemma inv_rPair_nonneg (u z : ℤ × ℤ) : 0 ≤ (1 : ℝ) / rPair u z :=
  div_nonneg zero_le_one (rPair_nonneg u z)

lemma natAbs_sq_cast_real (x : ℤ) : ((x.natAbs : ℕ) : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
  have h : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := Int.natAbs_sq x
  have hR : (((x.natAbs ^ 2 : ℕ) : ℤ) : ℝ) = ((x ^ 2 : ℤ) : ℝ) := congrArg Int.cast h
  simp only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at hR
  exact hR

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hUnion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        (∑ a ∈ t i, f a) + (∑ a ∈ s.biUnion t, f a) := by
      have hId := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hInter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

lemma rEuclid_pos_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < rEuclid v := by
  unfold rEuclid normSq
  apply Real.sqrt_pos.mpr
  have h : 0 < v.1.natAbs ^ 2 + v.2.natAbs ^ 2 := by
    by_contra h0
    have h1 : v.1.natAbs = 0 := by nlinarith
    have h2 : v.2.natAbs = 0 := by nlinarith
    apply hv; ext
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  exact_mod_cast h

lemma rEuclid_mul_nat (g : ℕ) (v : ℤ × ℤ) :
    rEuclid ((g : ℤ) * v.1, (g : ℤ) * v.2) = (g : ℝ) * rEuclid v := by
  unfold rEuclid normSq
  have h1 : ((g : ℤ) * v.1).natAbs ^ 2 + ((g : ℤ) * v.2).natAbs ^ 2 =
      g ^ 2 * (v.1.natAbs ^ 2 + v.2.natAbs ^ 2) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]; ring
  rw [h1, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma rEuclid_smul_int (k : ℤ) (v : ℤ × ℤ) :
    rEuclid (k * v.1, k * v.2) = (k.natAbs : ℝ) * rEuclid v := by
  unfold rEuclid normSq
  have h1 : (k * v.1).natAbs ^ 2 + (k * v.2).natAbs ^ 2 =
      k.natAbs ^ 2 * (v.1.natAbs ^ 2 + v.2.natAbs ^ 2) := by
    simp only [Int.natAbs_mul]; ring
  rw [h1, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma rEuclid_eq_gcdVec_mul_rPair (u z : ℤ × ℤ) :
    rEuclid (z.1 - u.1, z.2 - u.2) = (gcdVec (z.1 - u.1, z.2 - u.2) : ℝ) * rPair u z := by
  unfold rPair
  rw [← rEuclid_mul_nat]
  congr 1
  exact (mul_primVec_eq (z.1 - u.1, z.2 - u.2)).symm

lemma rEuclid_triangle (a b : ℤ × ℤ) :
    rEuclid (a.1 + b.1, a.2 + b.2) ≤ rEuclid a + rEuclid b := by
  unfold rEuclid normSq
  have ha : (0 : ℝ) ≤ Real.sqrt ((a.1.natAbs ^ 2 + a.2.natAbs ^ 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hb : (0 : ℝ) ≤ Real.sqrt ((b.1.natAbs ^ 2 + b.2.natAbs ^ 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (add_nonneg ha hb)]
  apply Real.sqrt_le_sqrt
  have hSqA : (Real.sqrt ((a.1.natAbs ^ 2 + a.2.natAbs ^ 2 : ℕ) : ℝ)) ^ 2 =
      (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      natAbs_sq_cast_real, natAbs_sq_cast_real]
  have hSqB : (Real.sqrt ((b.1.natAbs ^ 2 + b.2.natAbs ^ 2 : ℕ) : ℝ)) ^ 2 =
      (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      natAbs_sq_cast_real, natAbs_sq_cast_real]
  have hLHS : (((a.1 + b.1).natAbs ^ 2 + (a.2 + b.2).natAbs ^ 2 : ℕ) : ℝ) =
      ((a.1 : ℝ) + b.1) ^ 2 + ((a.2 : ℝ) + b.2) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, natAbs_sq_cast_real, natAbs_sq_cast_real]
    push_cast; ring
  have hCS : ((a.1 : ℝ) * b.1 + (a.2 : ℝ) * b.2) ≤
      Real.sqrt ((a.1.natAbs ^ 2 + a.2.natAbs ^ 2 : ℕ) : ℝ) *
      Real.sqrt ((b.1.natAbs ^ 2 + b.2.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have hProd :
        (((a.1.natAbs ^ 2 + a.2.natAbs ^ 2 : ℕ) : ℝ) * ((b.1.natAbs ^ 2 + b.2.natAbs ^ 2 : ℕ) : ℝ)) =
        ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
      simp only [Nat.cast_add, Nat.cast_pow, natAbs_sq_cast_real]
    rw [hProd]
    nlinarith [sq_nonneg ((a.1 : ℝ) * b.2 - (a.2 : ℝ) * b.1)]
  rw [hLHS]
  nlinarith [hSqA, hSqB, hCS]

lemma rEuclid_sub_le (a b c : ℤ × ℤ) :
    rEuclid (a.1 - c.1, a.2 - c.2) ≤
      rEuclid (a.1 - b.1, a.2 - b.2) + rEuclid (b.1 - c.1, b.2 - c.2) := by
  have hEq : (a.1 - c.1, a.2 - c.2) =
      ((a.1 - b.1) + (b.1 - c.1), (a.2 - b.2) + (b.2 - c.2)) := by
    ext <;> ring
  rw [hEq]
  exact rEuclid_triangle (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2)

lemma rEuclid_neg (a : ℤ × ℤ) : rEuclid (-a.1, -a.2) = rEuclid a := by
  unfold rEuclid normSq; simp

/-! ### Core Lattice-Determinant Divisibility & Congruence Uniqueness -/

/-- For any `z = v₀ + k • e`, `gcdVec (z - u)` divides `|det2 (u - v₀) e|`. -/
lemma gcdVec_dvd_det_of_on_line (u v₀ e : ℤ × ℤ) (k : ℤ) :
    let z : ℤ × ℤ := (v₀.1 + k * e.1, v₀.2 + k * e.2)
    gcdVec (z.1 - u.1, z.2 - u.2) ∣ (det2 (u.1 - v₀.1, u.2 - v₀.2) e).natAbs := by
  intro z
  have hDet : det2 (z.1 - u.1, z.2 - u.2) e = -det2 (u.1 - v₀.1, u.2 - v₀.2) e := by
    dsimp only [z, det2]; ring
  have hd1 : (gcdVec (z.1 - u.1, z.2 - u.2) : ℤ) ∣ z.1 - u.1 := gcdVec_dvd_fst _
  have hd2 : (gcdVec (z.1 - u.1, z.2 - u.2) : ℤ) ∣ z.2 - u.2 := gcdVec_dvd_snd _
  have hdDet : (gcdVec (z.1 - u.1, z.2 - u.2) : ℤ) ∣ det2 (z.1 - u.1, z.2 - u.2) e := by
    unfold det2
    exact dvd_sub (dvd_mul_of_dvd_left hd1 e.2) (dvd_mul_of_dvd_left hd2 e.1)
  rw [hDet, dvd_neg] at hdDet
  exact Int.natAbs_dvd_natAbs.mpr hdDet

/-- If `e` is primitive and `d` divides both `(v₀ + k₁ • e - u)` and `(v₀ + k₂ • e - u)`,
    then `d ∣ (k₁ - k₂)`. -/
lemma congr_mod_of_primitive_line {e : ℤ × ℤ} (hPrim : IsPrimitiveVec e)
    (u v₀ : ℤ × ℤ) (d : ℕ) (k₁ k₂ : ℤ)
    (h1x : (d : ℤ) ∣ v₀.1 + k₁ * e.1 - u.1) (h1y : (d : ℤ) ∣ v₀.2 + k₁ * e.2 - u.2)
    (h2x : (d : ℤ) ∣ v₀.1 + k₂ * e.1 - u.1) (h2y : (d : ℤ) ∣ v₀.2 + k₂ * e.2 - u.2) :
    (d : ℤ) ∣ k₁ - k₂ := by
  have hx : (d : ℤ) ∣ (k₁ - k₂) * e.1 := by
    have : (k₁ - k₂) * e.1 = (v₀.1 + k₁ * e.1 - u.1) - (v₀.1 + k₂ * e.1 - u.1) := by ring
    rw [this]; exact dvd_sub h1x h2x
  have hy : (d : ℤ) ∣ (k₁ - k₂) * e.2 := by
    have : (k₁ - k₂) * e.2 = (v₀.2 + k₁ * e.2 - u.2) - (v₀.2 + k₂ * e.2 - u.2) := by ring
    rw [this]; exact dvd_sub h1y h2y
  have hnx : d ∣ (k₁ - k₂).natAbs * e.1.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hx
    simpa [Int.natAbs_mul] using this
  have hny : d ∣ (k₁ - k₂).natAbs * e.2.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hy
    simpa [Int.natAbs_mul] using this
  have hg : d ∣ Nat.gcd ((k₁ - k₂).natAbs * e.1.natAbs) ((k₁ - k₂).natAbs * e.2.natAbs) :=
    Nat.dvd_gcd hnx hny
  rw [Nat.gcd_mul_left, hPrim, mul_one] at hg
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hg)

/-- Universal diameter-spacing bound for a finite subset `S ⊆ ℤ` all congruent modulo `d ≥ 1`:
    `(S.card - 1) * d ≤ S.max' - S.min'` (when `S` is nonempty). -/
lemma card_sub_one_mul_le_span_of_congr {S : Finset ℤ} (hNe : S.Nonempty) (d : ℕ)
    (hCong : ∀ a ∈ S, ∀ b ∈ S, (d : ℤ) ∣ b - a) :
    ((S.card - 1 : ℕ) : ℤ) * (d : ℤ) ≤ S.max' hNe - S.min' hNe := by
  induction hCard : S.card generalizing S with
  | zero => exact absurd hCard (Finset.card_ne_zero.mpr hNe)
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul]
      linarith [Finset.min'_le S (S.max' hNe) (Finset.max'_mem S hNe)]
    | succ m' =>
      set mx := S.max' hNe
      set S' := S.erase mx
      have hCard' : S'.card = m' + 1 := by
        rw [Finset.card_erase_of_mem (Finset.max'_mem S hNe), hCard]; omega
      have hNe' : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hCong' : ∀ a ∈ S', ∀ b ∈ S', (d : ℤ) ∣ b - a :=
        fun a ha b hb => hCong a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hIH := ih hNe' hCong' hCard'
      set mx' := S'.max' hNe'
      have hmx'_mem : mx' ∈ S := Finset.mem_of_mem_erase (Finset.max'_mem S' hNe')
      have hmx'_lt : mx' < mx := lt_of_le_of_ne (Finset.le_max' S mx' hmx'_mem)
        (Finset.ne_of_mem_erase (Finset.max'_mem S' hNe'))
      have hdvd : (d : ℤ) ∣ mx - mx' := hCong mx' hmx'_mem mx (Finset.max'_mem S hNe)
      have hStep : (d : ℤ) ≤ mx - mx' := Int.le_of_dvd (by linarith) hdvd
      have hMinLe : S.min' hNe ≤ S'.min' hNe' :=
        Finset.min'_le S _ (Finset.mem_of_mem_erase (Finset.min'_mem S' hNe'))
      have hCast : (((m' + 1 + 1) - 1 : ℕ) : ℤ) = (((m' + 1) - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hCast]
      linarith

/-- **Lemma 3.1 (ii) (Low-Height Cone Intersection Count)**:
    Let `L = {v₀ + k • e}` have primitive direction `e` with `rEuclid e > R` (`R ≥ 0`)
    and `u ∉ L` (`P₀ = det2 (u - v₀) e ≠ 0`). Then for any finite set `K ⊆ ℤ` of parameter
    values on `L` satisfying `rPair u (v₀ + k • e) ≤ R`, we have
    `K.card ≤ 2 * (det2 (u - v₀) e).natAbs.divisors.card`. -/
theorem lem_cone_low_intersect (u v₀ e : ℤ × ℤ) (R : ℝ)
    (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 (u.1 - v₀.1, u.2 - v₀.2) e ≠ 0)
    (hR : R < rEuclid e)
    (K : Finset ℤ)
    (hK : ∀ k ∈ K, rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤ R) :
    K.card ≤ 2 * (det2 (u.1 - v₀.1, u.2 - v₀.2) e).natAbs.divisors.card := by
  set P₀ := det2 (u.1 - v₀.1, u.2 - v₀.2) e
  let gOf : ℤ → ℕ := fun k => gcdVec (v₀.1 + k * e.1 - u.1, v₀.2 + k * e.2 - u.2)
  have hPart : K = P₀.natAbs.divisors.biUnion (fun d => K.filter (fun k => gOf k = d)) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hk
      refine ⟨gOf k, ⟨gcdVec_dvd_det_of_on_line u v₀ e k, Int.natAbs_ne_zero.mpr hP₀⟩, hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩; exact hk
  rw [hPart]
  calc (P₀.natAbs.divisors.biUnion (fun d => K.filter (fun k => gOf k = d))).card
      ≤ ∑ d ∈ P₀.natAbs.divisors, (K.filter (fun k => gOf k = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ P₀.natAbs.divisors, 2 := by
        apply Finset.sum_le_sum
        intro d hd
        set Kd := K.filter (fun k => gOf k = d)
        by_cases hNe : Kd.Nonempty
        · have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
          have hCong : ∀ a ∈ Kd, ∀ b ∈ Kd, (d : ℤ) ∣ b - a := by
            intro a ha b hb
            have hga : gcdVec (v₀.1 + a * e.1 - u.1, v₀.2 + a * e.2 - u.2) = d :=
              (Finset.mem_filter.mp ha).2
            have hgb : gcdVec (v₀.1 + b * e.1 - u.1, v₀.2 + b * e.2 - u.2) = d :=
              (Finset.mem_filter.mp hb).2
            exact congr_mod_of_primitive_line hPrim u v₀ d b a
              (hgb ▸ gcdVec_dvd_fst _) (hgb ▸ gcdVec_dvd_snd _)
              (hga ▸ gcdVec_dvd_fst _) (hga ▸ gcdVec_dvd_snd _)
          have hSpan := card_sub_one_mul_le_span_of_congr hNe d hCong
          set kMin := Kd.min' hNe
          set kMax := Kd.max' hNe
          have hkMin : kMin ∈ Kd := Finset.min'_mem Kd hNe
          have hkMax : kMax ∈ Kd := Finset.max'_mem Kd hNe
          let zMin : ℤ × ℤ := (v₀.1 + kMin * e.1, v₀.2 + kMin * e.2)
          let zMax : ℤ × ℤ := (v₀.1 + kMax * e.1, v₀.2 + kMax * e.2)
          have hgdMin : gcdVec (zMin.1 - u.1, zMin.2 - u.2) = d := (Finset.mem_filter.mp hkMin).2
          have hgdMax : gcdVec (zMax.1 - u.1, zMax.2 - u.2) = d := (Finset.mem_filter.mp hkMax).2
          have hDistMin : rEuclid (zMin.1 - u.1, zMin.2 - u.2) ≤ (d : ℝ) * R := by
            rw [rEuclid_eq_gcdVec_mul_rPair, hgdMin]
            exact mul_le_mul_of_nonneg_left (hK kMin (Finset.mem_filter.mp hkMin).1) (by positivity)
          have hDistMax : rEuclid (zMax.1 - u.1, zMax.2 - u.2) ≤ (d : ℝ) * R := by
            rw [rEuclid_eq_gcdVec_mul_rPair, hgdMax]
            exact mul_le_mul_of_nonneg_left (hK kMax (Finset.mem_filter.mp hkMax).1) (by positivity)
          have hDiffEq : (zMax.1 - zMin.1, zMax.2 - zMin.2) =
              ((kMax - kMin) * e.1, (kMax - kMin) * e.2) := by
            dsimp only [zMin, zMax]; ext <;> ring
          have hTri : rEuclid (zMax.1 - zMin.1, zMax.2 - zMin.2) ≤ 2 * (d : ℝ) * R := by
            have h1 := rEuclid_sub_le zMax u zMin
            have h2 : rEuclid (u.1 - zMin.1, u.2 - zMin.2) = rEuclid (zMin.1 - u.1, zMin.2 - u.2) := by
              have : (u.1 - zMin.1, u.2 - zMin.2) = (-(zMin.1 - u.1), -(zMin.2 - u.2)) := by ext <;> ring
              rw [this]; exact rEuclid_neg (zMin.1 - u.1, zMin.2 - u.2)
            linarith
          rw [hDiffEq, rEuclid_smul_int] at hTri
          have hMinLeMax : kMin ≤ kMax := Finset.min'_le Kd kMax hkMax
          have hAbsSpan : ((kMax - kMin).natAbs : ℝ) = ((kMax - kMin : ℤ) : ℝ) := by
            have hZ : ((kMax - kMin).natAbs : ℤ) = kMax - kMin := Int.natAbs_of_nonneg (by omega)
            rw [← Int.cast_natCast, hZ]
          rw [hAbsSpan] at hTri
          have hSpanR : ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) ≤ ((kMax - kMin : ℤ) : ℝ) := by
            exact_mod_cast hSpan
          have hePos : 0 < rEuclid e := by
            have hne : e ≠ (0, 0) := by
              intro h0; subst h0; simp [IsPrimitiveVec] at hPrim
            exact rEuclid_pos_of_ne_zero hne
          have hFinal : ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid e ≤ 2 * (d : ℝ) * R := by
            calc ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid e
                ≤ ((kMax - kMin : ℤ) : ℝ) * rEuclid e :=
                    mul_le_mul_of_nonneg_right hSpanR hePos.le
              _ ≤ 2 * (d : ℝ) * R := hTri
          by_contra hGt
          have hCardGe : (2 : ℝ) ≤ ((Kd.card - 1 : ℕ) : ℝ) := by
            have : 2 ≤ Kd.card - 1 := by omega
            exact_mod_cast this
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
          have hdePos : 0 < (d : ℝ) * rEuclid e := mul_pos hdR hePos
          have hStrict : 2 * (d : ℝ) * R < ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid e := by
            calc 2 * (d : ℝ) * R
                < 2 * (d : ℝ) * rEuclid e := by nlinarith
              _ = 2 * ((d : ℝ) * rEuclid e) := by ring
              _ ≤ ((Kd.card - 1 : ℕ) : ℝ) * ((d : ℝ) * rEuclid e) :=
                  mul_le_mul_of_nonneg_right hCardGe hdePos.le
              _ = ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid e := by ring
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNe]; simp
    _ = 2 * P₀.natAbs.divisors.card := by simp [mul_comm]

/-- Elementary harmonic sum upper bound: `∑_{m=1}^M (1 / m) ≤ 1 + ln M` for all `M ≥ 1`. -/
lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hSplit : Finset.Icc 1 (k' + 1 + 1) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hSplit, Finset.sum_insert (by simp)]
      have hIH := ih hk1
      have hStep : (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) ≤
          Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hp2.ne' hp1.ne']
        have hx : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) := div_pos hp2 hp1
        have hLog := Real.one_sub_inv_le_log_of_pos hx
        have hEq : 1 - (((k' + 2 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((k' + 2 : ℕ) : ℝ) := by
          field_simp [hp1.ne', hp2.ne']
          push_cast; ring
        linarith
      linarith

/-- **Lemma 3.1 (i) (Line-to-Point Determinant Cone Sum)**:
    For any `u ∈ [0, n)²`, line `L = {v₀ + k • e}` with primitive `e` and `u ∉ L`,
    `R > 0`, and `n ≥ 1`,
    ```
      ∑_{k ∈ K} 1 / r(u, v₀ + k • e) ≤ τ(|P₀|) * (1 / R + (4 ln n + 6) / r(L))
    ```
    where every `k ∈ K` satisfies `v₀ + k • e ∈ [0, n)²` and `r(u, v₀ + k • e) > R`. -/
theorem lem_cone_sum (n : ℕ) (hn : 1 ≤ n) (u v₀ e : ℤ × ℤ) (R : ℝ)
    (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 (u.1 - v₀.1, u.2 - v₀.2) e ≠ 0)
    (hR : 0 < R)
    (K : Finset ℤ)
    (hBox : ∀ k ∈ K,
      0 ≤ v₀.1 + k * e.1 ∧ v₀.1 + k * e.1 < (n : ℤ) ∧
      0 ≤ v₀.2 + k * e.2 ∧ v₀.2 + k * e.2 < (n : ℤ))
    (hCut : ∀ k ∈ K, R < rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2)) :
    ∑ k ∈ K, (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤
      (det2 (u.1 - v₀.1, u.2 - v₀.2) e).natAbs.divisors.card *
        (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
  set P₀ := det2 (u.1 - v₀.1, u.2 - v₀.2) e
  let gOf : ℤ → ℕ := fun k => gcdVec (v₀.1 + k * e.1 - u.1, v₀.2 + k * e.2 - u.2)
  have hePos : 0 < rEuclid e := by
    apply rEuclid_pos_of_ne_zero
    intro h0; subst h0; simp [IsPrimitiveVec] at hPrim
  have hPart : K = P₀.natAbs.divisors.biUnion (fun d => K.filter (fun k => gOf k = d)) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hk
      refine ⟨gOf k, ⟨gcdVec_dvd_det_of_on_line u v₀ e k, Int.natAbs_ne_zero.mpr hP₀⟩, hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩; exact hk
  have hDisj : (P₀.natAbs.divisors : Set ℕ).PairwiseDisjoint
      (fun d => K.filter (fun k => gOf k = d)) := by
    intro d₁ _ d₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  rw [hPart, Finset.sum_biUnion hDisj]
  calc ∑ d ∈ P₀.natAbs.divisors,
        ∑ k ∈ K.filter (fun k => gOf k = d), (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2)
      ≤ ∑ _d ∈ P₀.natAbs.divisors, (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
        apply Finset.sum_le_sum
        intro d hd
        set Kd := K.filter (fun k => gOf k = d)
        by_cases hNe : Kd.Nonempty
        · have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
          obtain ⟨kStar, hkStar, hMin⟩ :=
            Finset.exists_min_image Kd (fun k => normSq (v₀.1 + k * e.1 - u.1, v₀.2 + k * e.2 - u.2)) hNe
          have hkStarK : kStar ∈ K := (Finset.mem_filter.mp hkStar).1
          have hEraseSum :
              ∑ k ∈ Kd, (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) =
              1 / rPair u (v₀.1 + kStar * e.1, v₀.2 + kStar * e.2) +
              ∑ k ∈ Kd.erase kStar, (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) :=
            (Finset.add_sum_erase Kd _ hkStar).symm
          rw [hEraseSum]
          have hStarBd : 1 / rPair u (v₀.1 + kStar * e.1, v₀.2 + kStar * e.2) ≤ 1 / R :=
            one_div_le_one_div_of_le hR (hCut kStar hkStarK).le
          let mOf : ℤ → ℤ := fun k => (k - kStar) / (d : ℤ)
          have hDvd : ∀ k ∈ Kd, (d : ℤ) ∣ k - kStar := by
            intro k hk
            have hgk : gcdVec (v₀.1 + k * e.1 - u.1, v₀.2 + k * e.2 - u.2) = d :=
              (Finset.mem_filter.mp hk).2
            have hgs : gcdVec (v₀.1 + kStar * e.1 - u.1, v₀.2 + kStar * e.2 - u.2) = d :=
              (Finset.mem_filter.mp hkStar).2
            exact congr_mod_of_primitive_line hPrim u v₀ d k kStar
              (hgk ▸ gcdVec_dvd_fst _) (hgk ▸ gcdVec_dvd_snd _)
              (hgs ▸ gcdVec_dvd_fst _) (hgs ▸ gcdVec_dvd_snd _)
          have hmMul : ∀ k ∈ Kd, mOf k * (d : ℤ) = k - kStar := fun k hk =>
            Int.ediv_mul_cancel (hDvd k hk)
          have hTermBd : ∀ k ∈ Kd.erase kStar,
              (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤
                2 / (((mOf k).natAbs : ℝ) * rEuclid e) := by
            intro k hk
            have hkKd : k ∈ Kd := Finset.mem_of_mem_erase hk
            have hkNe : k ≠ kStar := Finset.ne_of_mem_erase hk
            have hmNe : mOf k ≠ 0 := by
              intro h0
              have := hmMul k hkKd; rw [h0, zero_mul] at this
              exact hkNe (sub_eq_zero.mp this.symm)
            have hmPos : (0 : ℝ) < ((mOf k).natAbs : ℝ) :=
              Nat.cast_pos.mpr (Int.natAbs_pos.mpr hmNe)
            let z : ℤ × ℤ := (v₀.1 + k * e.1, v₀.2 + k * e.2)
            let zStar : ℤ × ℤ := (v₀.1 + kStar * e.1, v₀.2 + kStar * e.2)
            have hMinR : rEuclid (zStar.1 - u.1, zStar.2 - u.2) ≤
                rEuclid (z.1 - u.1, z.2 - u.2) := by
              unfold rEuclid
              exact Real.sqrt_le_sqrt (by exact_mod_cast hMin k hkKd)
            have hTri : rEuclid (z.1 - zStar.1, z.2 - zStar.2) ≤
                2 * rEuclid (z.1 - u.1, z.2 - u.2) := by
              have h1 := rEuclid_sub_le z u zStar
              have h2 : rEuclid (u.1 - zStar.1, u.2 - zStar.2) =
                  rEuclid (zStar.1 - u.1, zStar.2 - u.2) := by
                have : (u.1 - zStar.1, u.2 - zStar.2) = (-(zStar.1 - u.1), -(zStar.2 - u.2)) := by
                  ext <;> ring
                rw [this]; exact rEuclid_neg (zStar.1 - u.1, zStar.2 - u.2)
              linarith
            have hDiff : (z.1 - zStar.1, z.2 - zStar.2) =
                ((k - kStar) * e.1, (k - kStar) * e.2) := by
              dsimp only [z, zStar]; ext <;> ring
            have hgd : gcdVec (z.1 - u.1, z.2 - u.2) = d := (Finset.mem_filter.mp hkKd).2
            rw [hDiff, rEuclid_smul_int, ← hmMul k hkKd, Int.natAbs_mul, Int.natAbs_natCast,
                Nat.cast_mul, rEuclid_eq_gcdVec_mul_rPair, hgd] at hTri
            have hrGe : ((mOf k).natAbs : ℝ) * rEuclid e / 2 ≤ rPair u z := by
              nlinarith
            have hLHSpos : (0 : ℝ) < ((mOf k).natAbs : ℝ) * rEuclid e / 2 := by positivity
            calc (1 : ℝ) / rPair u z
                ≤ 1 / (((mOf k).natAbs : ℝ) * rEuclid e / 2) :=
                    one_div_le_one_div_of_le hLHSpos hrGe
              _ = 2 / (((mOf k).natAbs : ℝ) * rEuclid e) := by ring
          have hmBoundN : ∀ k ∈ Kd.erase kStar,
              1 ≤ (mOf k).natAbs ∧ (mOf k).natAbs ≤ n := by
            intro k hk
            have hkKd : k ∈ Kd := Finset.mem_of_mem_erase hk
            have hkNe : k ≠ kStar := Finset.ne_of_mem_erase hk
            have hmNe : mOf k ≠ 0 := by
              intro h0
              have := hmMul k hkKd; rw [h0, zero_mul] at this
              exact hkNe (sub_eq_zero.mp this.symm)
            refine ⟨Int.natAbs_pos.mpr hmNe, ?_⟩
            have hb1 := hBox k (Finset.mem_filter.mp hkKd).1
            have hb2 := hBox kStar hkStarK
            have hDiff1 : ((k - kStar) * e.1).natAbs ≤ n := by
              have : (k - kStar) * e.1 = (v₀.1 + k * e.1) - (v₀.1 + kStar * e.1) := by ring
              rw [this]; omega
            have hDiff2 : ((k - kStar) * e.2).natAbs ≤ n := by
              have : (k - kStar) * e.2 = (v₀.2 + k * e.2) - (v₀.2 + kStar * e.2) := by ring
              rw [this]; omega
            have hInf : (k - kStar).natAbs * rInfVec e ≤ n := by
              unfold rInfVec
              rw [← Nat.mul_max_mul_left, ← Int.natAbs_mul, ← Int.natAbs_mul]
              exact max_le hDiff1 hDiff2
            have hrInfPos : 1 ≤ rInfVec e := by
              unfold IsPrimitiveVec at hPrim; unfold rInfVec
              by_contra h0
              have ha : e.1.natAbs = 0 := by omega
              have hb : e.2.natAbs = 0 := by omega
              rw [ha, hb] at hPrim; simp at hPrim
            have hStepLe : (mOf k).natAbs * d = (k - kStar).natAbs := by
              have hEq := congrArg Int.natAbs (hmMul k hkKd)
              simpa [Int.natAbs_mul] using hEq
            have hLe1 : (mOf k).natAbs ≤ (k - kStar).natAbs := by
              rw [← hStepLe]; exact Nat.le_mul_of_pos_right _ hdPos
            have hLe2 : (k - kStar).natAbs ≤ n := by
              calc (k - kStar).natAbs ≤ (k - kStar).natAbs * rInfVec e :=
                    Nat.le_mul_of_pos_right _ hrInfPos
                _ ≤ n := hInf
            exact le_trans hLe1 hLe2
          let PosSet := (Kd.erase kStar).filter (fun k => 0 < mOf k)
          let NegSet := (Kd.erase kStar).filter (fun k => ¬ 0 < mOf k)
          have hSumSplit :
              ∑ k ∈ Kd.erase kStar, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e) =
              (∑ k ∈ PosSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)) +
              (∑ k ∈ NegSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have hPosSumN :
              ∑ k ∈ PosSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e) ≤
              (2 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
            have hInj : Set.InjOn (fun k => (mOf k).natAbs) PosSet := by
              intro k₁ hk₁ k₂ hk₂ hEq
              dsimp only at hEq
              have hp1 : 0 < mOf k₁ := (Finset.mem_filter.mp hk₁).2
              have hp2 : 0 < mOf k₂ := (Finset.mem_filter.mp hk₂).2
              have hmEq : mOf k₁ = mOf k₂ := by omega
              have h1 := hmMul k₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk₁).1)
              have h2 := hmMul k₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk₂).1)
              rw [hmEq] at h1; linarith
            have hImg : PosSet.image (fun k => (mOf k).natAbs) ⊆ Finset.Icc 1 n := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              exact Finset.mem_Icc.mpr (hmBoundN k (Finset.mem_filter.mp hk).1)
            calc ∑ k ∈ PosSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)
                = ∑ m ∈ PosSet.image (fun k => (mOf k).natAbs), (2 : ℝ) / ((m : ℝ) * rEuclid e) :=
                    (Finset.sum_image (f := fun m : ℕ => (2 : ℝ) / ((m : ℝ) * rEuclid e))
                      (by intro a ha b hb h; exact hInj ha hb h)).symm
              _ ≤ ∑ m ∈ Finset.Icc 1 n, (2 : ℝ) / ((m : ℝ) * rEuclid e) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
              _ = (2 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun m _ => ?_; ring
          have hNegSumN :
              ∑ k ∈ NegSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e) ≤
              (2 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
            have hInj : Set.InjOn (fun k => (mOf k).natAbs) NegSet := by
              intro k₁ hk₁ k₂ hk₂ hEq
              dsimp only at hEq
              have hn1 : ¬ 0 < mOf k₁ := (Finset.mem_filter.mp hk₁).2
              have hn2 : ¬ 0 < mOf k₂ := (Finset.mem_filter.mp hk₂).2
              have hmEq : mOf k₁ = mOf k₂ := by omega
              have h1 := hmMul k₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk₁).1)
              have h2 := hmMul k₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk₂).1)
              rw [hmEq] at h1; linarith
            have hImg : NegSet.image (fun k => (mOf k).natAbs) ⊆ Finset.Icc 1 n := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              exact Finset.mem_Icc.mpr (hmBoundN k (Finset.mem_filter.mp hk).1)
            calc ∑ k ∈ NegSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)
                = ∑ m ∈ NegSet.image (fun k => (mOf k).natAbs), (2 : ℝ) / ((m : ℝ) * rEuclid e) :=
                    (Finset.sum_image (f := fun m : ℕ => (2 : ℝ) / ((m : ℝ) * rEuclid e))
                      (by intro a ha b hb h; exact hInj ha hb h)).symm
              _ ≤ ∑ m ∈ Finset.Icc 1 n, (2 : ℝ) / ((m : ℝ) * rEuclid e) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
              _ = (2 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun m _ => ?_; ring
          have hHarm := harmonic_sum_le_one_add_log n hn
          have hEraseBd :
              ∑ k ∈ Kd.erase kStar, (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤
              (4 * Real.log (n : ℝ) + 6) / rEuclid e := by
            calc ∑ k ∈ Kd.erase kStar, (1 : ℝ) / rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2)
                ≤ ∑ k ∈ Kd.erase kStar, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e) :=
                    Finset.sum_le_sum hTermBd
              _ = (∑ k ∈ PosSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)) +
                  (∑ k ∈ NegSet, (2 : ℝ) / (((mOf k).natAbs : ℝ) * rEuclid e)) := hSumSplit
              _ ≤ (4 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
                    have hTwo : (2 / rEuclid e) * (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) +
                        (2 / rEuclid e) * (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) =
                        (4 / rEuclid e) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by ring
                    linarith
              _ ≤ (4 / rEuclid e) * (1 + Real.log (n : ℝ)) :=
                    mul_le_mul_of_nonneg_left hHarm (by positivity)
              _ ≤ (4 * Real.log (n : ℝ) + 6) / rEuclid e := by
                    have : (4 / rEuclid e) * (1 + Real.log (n : ℝ)) =
                        (4 * Real.log (n : ℝ) + 4) / rEuclid e := by ring
                    rw [this]
                    exact div_le_div_of_nonneg_right (by linarith) hePos.le
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.sum_empty]
          have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          positivity
    _ = P₀.natAbs.divisors.card * (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Lemma 3.2: Dyadic 4-Cycle, 3-Star, and Pinned-Middle Path `Q₃` Bounds -/

/-- Maximum divisor count `τ_max(N) = max_{1 ≤ m ≤ N} τ(m)`. -/
def tauMax (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup (fun m => m.divisors.card)

lemma divisors_card_le_tauMax {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    m.divisors.card ≤ tauMax N :=
  Finset.le_sup (f := fun k => k.divisors.card) (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

/-- Grid box `[0, n)²` in `ℤ × ℤ`. -/
def gridBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

/-- Dyadic box `B(R₁, R₂)` of points `z ∈ [0, n)² \ L(v, u)` with `R₁ ≤ r(v, z) < 2 R₁`
    and `R₂ ≤ r(u, z) < 2 R₂`. -/
noncomputable def dyadicBox (n : ℕ) (v u : ℤ × ℤ) (R₁ R₂ : ℝ) : Finset (ℤ × ℤ) :=
  (gridBox n).filter (fun z =>
    ¬ Collinear v u z ∧
    R₁ ≤ rPair v z ∧ rPair v z < 2 * R₁ ∧
    R₂ ≤ rPair u z ∧ rPair u z < 2 * R₂)

/-- Core dyadic box cardinality bound for `1 ≤ R₁ ≤ R₂`:
    `|B(R₁, R₂)| ≤ 125 * τ_max(4 n²) * R₁ * R₂`. -/
theorem card_dyadicBox_le (n : ℕ) (v u : ℤ × ℤ) (hv : v ∈ gridBox n) (hu : u ∈ gridBox n)
    (R₁ R₂ : ℕ) (hR₁ : 1 ≤ R₁) (hLe : R₁ ≤ R₂) (_hR₁_le : R₁ ≤ 2 * n) :
    ((dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ)).card : ℝ) ≤
      125 * (tauMax (4 * n ^ 2) : ℝ) * (R₁ : ℝ) * (R₂ : ℝ) := by
  set B := dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ)
  let XiBox : Finset (ℤ × ℤ) := (intBox (2 * R₁)).filter (fun ξ =>
    ξ ∈ intBox n ∧ IsPrimitiveVec ξ ∧ (R₁ : ℝ) ≤ rEuclid ξ ∧ rEuclid ξ < 2 * (R₁ : ℝ) ∧
    det2 (u.1 - v.1, u.2 - v.2) ξ ≠ 0)
  have hPart : B = XiBox.biUnion (fun ξ => B.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, XiBox]
    constructor
    · intro hz
      have hzF := Finset.mem_filter.mp hz
      rcases hzF with ⟨hzG, hNotCol, h1l, h1u, h2l, h2u⟩
      have hne : (z.1 - v.1, z.2 - v.2) ≠ (0, 0) := by
        intro h0
        apply hNotCol
        rw [collinear_iff_det2_eq_zero]
        have hx : z.1 - v.1 = 0 := congrArg Prod.fst h0
        have hy : z.2 - v.2 = 0 := congrArg Prod.snd h0
        unfold det2; rw [hx, hy]; ring
      set ξ := primVec (z.1 - v.1, z.2 - v.2)
      refine ⟨ξ, ⟨?_, ?_, isPrimitiveVec_primVec hne, h1l, h1u, ?_⟩, hz, rfl⟩
      · have hInf : (rInfVec ξ : ℝ) < 2 * (R₁ : ℝ) := lt_of_le_of_lt (rInfVec_le_rEuclid ξ) h1u
        have hInfN : rInfVec ξ ≤ 2 * R₁ := by
          have : (rInfVec ξ : ℝ) < ((2 * R₁ : ℕ) : ℝ) := by push_cast; exact hInf
          have : rInfVec ξ < 2 * R₁ := by exact_mod_cast this
          omega
        simp only [intBox, Finset.mem_product, Finset.mem_Icc]
        unfold rInfVec at hInfN
        have h1 : ξ.1.natAbs ≤ 2 * R₁ := by omega
        have h2 : ξ.2.natAbs ≤ 2 * R₁ := by omega
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · have hInfZ : rInfVec (z.1 - v.1, z.2 - v.2) ≤ n := by
          simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hv hzG
          unfold rInfVec; omega
        have hInfP : rInfVec ξ ≤ rInfVec (z.1 - v.1, z.2 - v.2) := by
          have hEq := mul_primVec_eq (z.1 - v.1, z.2 - v.2)
          have h1 : (z.1 - v.1).natAbs = gcdVec (z.1 - v.1, z.2 - v.2) * ξ.1.natAbs := by
            have := congrArg (fun q : ℤ × ℤ => q.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
          have h2 : (z.2 - v.2).natAbs = gcdVec (z.1 - v.1, z.2 - v.2) * ξ.2.natAbs := by
            have := congrArg (fun q : ℤ × ℤ => q.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
          unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]
          exact Nat.le_mul_of_pos_left _ (gcdVec_pos_of_ne_zero hne)
        simp only [intBox, Finset.mem_product, Finset.mem_Icc]
        unfold rInfVec at hInfP hInfZ
        have h1 : ξ.1.natAbs ≤ n := by omega
        have h2 : ξ.2.natAbs ≤ n := by omega
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro hDet0
        apply hNotCol
        rw [collinear_iff_det2_eq_zero]
        have hEq := mul_primVec_eq (z.1 - v.1, z.2 - v.2)
        have hDetZ : det2 (u.1 - v.1, u.2 - v.2) (z.1 - v.1, z.2 - v.2) =
            (gcdVec (z.1 - v.1, z.2 - v.2) : ℤ) * det2 (u.1 - v.1, u.2 - v.2) ξ := by
          conv_lhs => rw [← hEq]
          exact det2_smul_right _ _ _
        rw [hDetZ, hDet0, mul_zero]
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hPerXi : ∀ ξ ∈ XiBox,
      ((B.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)).card : ℝ) ≤
      5 * (tauMax (4 * n ^ 2) : ℝ) * ((R₂ : ℝ) / (R₁ : ℝ)) := by
    intro ξ hξ
    have hξF := Finset.mem_filter.mp hξ
    rcases hξF with ⟨_hξBox, hξBoxN, hξPrim, hξLo, hξHi, hξDet⟩
    set Bξ := B.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)
    let kOf : ℤ × ℤ → ℤ := fun z => (gcdVec (z.1 - v.1, z.2 - v.2) : ℤ)
    have hOnLine : ∀ z ∈ Bξ, (v.1 + kOf z * ξ.1, v.2 + kOf z * ξ.2) = z := by
      intro z hz
      have hpr : primVec (z.1 - v.1, z.2 - v.2) = ξ := (Finset.mem_filter.mp hz).2
      have hEq := mul_primVec_eq (z.1 - v.1, z.2 - v.2)
      rw [hpr] at hEq
      have hx := congrArg Prod.fst hEq
      have hy := congrArg Prod.snd hEq
      dsimp only [kOf]; ext <;> linarith
    have hkInj : Set.InjOn kOf Bξ := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [← hOnLine z₁ hz₁, ← hOnLine z₂ hz₂, hEq]
    set Kξ := Bξ.image kOf
    have hCardEq : Bξ.card = Kξ.card := (Finset.card_image_of_injOn hkInj).symm
    rw [hCardEq]
    set Pξ := det2 (u.1 - v.1, u.2 - v.2) ξ
    have hPξ_pos : 1 ≤ Pξ.natAbs := Int.natAbs_pos.mpr hξDet
    have hPξ_le : Pξ.natAbs ≤ 4 * n ^ 2 := by
      have hvu1 : (u.1 - v.1).natAbs ≤ n := by
        simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hv hu; omega
      have hvu2 : (u.2 - v.2).natAbs ≤ n := by
        simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hv hu; omega
      have hξ1 : ξ.1.natAbs ≤ n := by
        simp only [intBox, Finset.mem_product, Finset.mem_Icc] at hξBoxN; omega
      have hξ2 : ξ.2.natAbs ≤ n := by
        simp only [intBox, Finset.mem_product, Finset.mem_Icc] at hξBoxN; omega
      have hDetBd : Pξ.natAbs ≤ (u.1 - v.1).natAbs * ξ.2.natAbs + (u.2 - v.2).natAbs * ξ.1.natAbs := by
        dsimp only [Pξ, det2]
        have := Int.natAbs_sub_le ((u.1 - v.1) * ξ.2) ((u.2 - v.2) * ξ.1)
        simpa [Int.natAbs_mul] using this
      have hm1 : (u.1 - v.1).natAbs * ξ.2.natAbs ≤ n * n := Nat.mul_le_mul hvu1 hξ2
      have hm2 : (u.2 - v.2).natAbs * ξ.1.natAbs ≤ n * n := Nat.mul_le_mul hvu2 hξ1
      have hsq : n * n + n * n ≤ 4 * n ^ 2 := by nlinarith
      omega
    let g₂ : ℤ → ℕ := fun k => gcdVec (v.1 + k * ξ.1 - u.1, v.2 + k * ξ.2 - u.2)
    have hKPart : Kξ = Pξ.natAbs.divisors.biUnion (fun d => Kξ.filter (fun k => g₂ k = d)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro hk
        refine ⟨g₂ k, ⟨gcdVec_dvd_det_of_on_line u v ξ k, Int.natAbs_ne_zero.mpr hξDet⟩, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hKCard : (Kξ.card : ℝ) ≤ ∑ d ∈ Pξ.natAbs.divisors,
        ((Kξ.filter (fun k => g₂ k = d)).card : ℝ) := by
      have hNat : Kξ.card ≤ ∑ d ∈ Pξ.natAbs.divisors, (Kξ.filter (fun k => g₂ k = d)).card := by
        conv_lhs => rw [hKPart]
        exact Finset.card_biUnion_le
      exact_mod_cast hNat
    have hPerD : ∀ d ∈ Pξ.natAbs.divisors,
        ((Kξ.filter (fun k => g₂ k = d)).card : ℝ) ≤ 5 * ((R₂ : ℝ) / (R₁ : ℝ)) := by
      intro d hd
      set Kd := Kξ.filter (fun k => g₂ k = d)
      by_cases hNe : Kd.Nonempty
      · have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
        have hCong : ∀ a ∈ Kd, ∀ b ∈ Kd, (d : ℤ) ∣ b - a := by
          intro a ha b hb
          have hga : gcdVec (v.1 + a * ξ.1 - u.1, v.2 + a * ξ.2 - u.2) = d :=
            (Finset.mem_filter.mp ha).2
          have hgb : gcdVec (v.1 + b * ξ.1 - u.1, v.2 + b * ξ.2 - u.2) = d :=
            (Finset.mem_filter.mp hb).2
          exact congr_mod_of_primitive_line hξPrim u v d b a
            (hgb ▸ gcdVec_dvd_fst _) (hgb ▸ gcdVec_dvd_snd _)
            (hga ▸ gcdVec_dvd_fst _) (hga ▸ gcdVec_dvd_snd _)
        have hSpan := card_sub_one_mul_le_span_of_congr hNe d hCong
        set kMin := Kd.min' hNe
        set kMax := Kd.max' hNe
        have hkMin : kMin ∈ Kd := Finset.min'_mem Kd hNe
        have hkMax : kMax ∈ Kd := Finset.max'_mem Kd hNe
        have hrMax : ∀ k ∈ Kd, rPair u (v.1 + k * ξ.1, v.2 + k * ξ.2) < 2 * (R₂ : ℝ) := by
          intro k hk
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨z, hz, rfl⟩
          rw [hOnLine z hz]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.2.2.2
        let zMin : ℤ × ℤ := (v.1 + kMin * ξ.1, v.2 + kMin * ξ.2)
        let zMax : ℤ × ℤ := (v.1 + kMax * ξ.1, v.2 + kMax * ξ.2)
        have hgdMin : gcdVec (zMin.1 - u.1, zMin.2 - u.2) = d := (Finset.mem_filter.mp hkMin).2
        have hgdMax : gcdVec (zMax.1 - u.1, zMax.2 - u.2) = d := (Finset.mem_filter.mp hkMax).2
        have hD1 : rEuclid (zMin.1 - u.1, zMin.2 - u.2) ≤ 2 * (d : ℝ) * (R₂ : ℝ) := by
          rw [rEuclid_eq_gcdVec_mul_rPair, hgdMin]
          have := (hrMax kMin hkMin).le; nlinarith
        have hD2 : rEuclid (zMax.1 - u.1, zMax.2 - u.2) ≤ 2 * (d : ℝ) * (R₂ : ℝ) := by
          rw [rEuclid_eq_gcdVec_mul_rPair, hgdMax]
          have := (hrMax kMax hkMax).le; nlinarith
        have hTri : rEuclid (zMax.1 - zMin.1, zMax.2 - zMin.2) ≤ 4 * (d : ℝ) * (R₂ : ℝ) := by
          have h1 := rEuclid_sub_le zMax u zMin
          have h2 : rEuclid (u.1 - zMin.1, u.2 - zMin.2) = rEuclid (zMin.1 - u.1, zMin.2 - u.2) := by
            have : (u.1 - zMin.1, u.2 - zMin.2) = (-(zMin.1 - u.1), -(zMin.2 - u.2)) := by ext <;> ring
            rw [this]; exact rEuclid_neg (zMin.1 - u.1, zMin.2 - u.2)
          linarith
        have hDiff : (zMax.1 - zMin.1, zMax.2 - zMin.2) =
            ((kMax - kMin) * ξ.1, (kMax - kMin) * ξ.2) := by
          dsimp only [zMin, zMax]; ext <;> ring
        rw [hDiff, rEuclid_smul_int] at hTri
        have hMinLeMax : kMin ≤ kMax := Finset.min'_le Kd kMax hkMax
        have hAbsSpan : ((kMax - kMin).natAbs : ℝ) = ((kMax - kMin : ℤ) : ℝ) := by
          have hZ : ((kMax - kMin).natAbs : ℤ) = kMax - kMin := Int.natAbs_of_nonneg (by omega)
          rw [← Int.cast_natCast, hZ]
        rw [hAbsSpan] at hTri
        have hSpanR : ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) ≤ ((kMax - kMin : ℤ) : ℝ) := by
          exact_mod_cast hSpan
        have hR1Pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hFinal : ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * (R₁ : ℝ) ≤ 4 * (d : ℝ) * (R₂ : ℝ) := by
          calc ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * (R₁ : ℝ)
              ≤ ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid ξ :=
                  mul_le_mul_of_nonneg_left hξLo (by positivity)
            _ ≤ ((kMax - kMin : ℤ) : ℝ) * rEuclid ξ :=
                  mul_le_mul_of_nonneg_right hSpanR (by linarith)
            _ ≤ 4 * (d : ℝ) * (R₂ : ℝ) := hTri
        have hSub1 : ((Kd.card - 1 : ℕ) : ℝ) ≤ 4 * ((R₂ : ℝ) / (R₁ : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hR1Pos]
          nlinarith
        have hCardPos : 1 ≤ Kd.card := Finset.card_pos.mpr hNe
        have hCastCard : ((Kd.card : ℕ) : ℝ) = ((Kd.card - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hCardPos, Nat.cast_one]; ring
        have hOneLe : (1 : ℝ) ≤ (R₂ : ℝ) / (R₁ : ℝ) := by
          rw [le_div_iff₀ hR1Pos, one_mul]; exact_mod_cast hLe
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNe]; simp; positivity
    calc (Kξ.card : ℝ)
        ≤ ∑ d ∈ Pξ.natAbs.divisors, ((Kξ.filter (fun k => g₂ k = d)).card : ℝ) := hKCard
      _ ≤ ∑ _d ∈ Pξ.natAbs.divisors, (5 * ((R₂ : ℝ) / (R₁ : ℝ))) :=
            Finset.sum_le_sum hPerD
      _ = (Pξ.natAbs.divisors.card : ℝ) * (5 * ((R₂ : ℝ) / (R₁ : ℝ))) := by simp
      _ ≤ (tauMax (4 * n ^ 2) : ℝ) * (5 * ((R₂ : ℝ) / (R₁ : ℝ))) := by
            have hdiv : (Pξ.natAbs.divisors.card : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
              exact_mod_cast divisors_card_le_tauMax hPξ_pos hPξ_le
            have hnn : (0 : ℝ) ≤ 5 * ((R₂ : ℝ) / (R₁ : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right hdiv hnn
      _ = 5 * (tauMax (4 * n ^ 2) : ℝ) * ((R₂ : ℝ) / (R₁ : ℝ)) := by ring
  have hXiCard : (XiBox.card : ℝ) ≤ 25 * (R₁ : ℝ) ^ 2 := by
    have hSub : XiBox ⊆ intBox (2 * R₁) := Finset.filter_subset _ _
    have hBoxCard : (intBox (2 * R₁)).card = (4 * R₁ + 1) ^ 2 := by
      simp only [intBox, Finset.card_product, Int.card_Icc]
      have : (((2 * R₁ : ℕ) : ℤ) + 1 - -((2 * R₁ : ℕ) : ℤ)).toNat = 4 * R₁ + 1 := by omega
      rw [this]; ring
    have hNat : XiBox.card ≤ 25 * R₁ ^ 2 := by
      calc XiBox.card ≤ (intBox (2 * R₁)).card := Finset.card_le_card hSub
        _ = (4 * R₁ + 1) ^ 2 := hBoxCard
        _ ≤ 25 * R₁ ^ 2 := by nlinarith
    exact_mod_cast hNat
  have hR1Ne : (R₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (B.card : ℝ)
      ≤ ∑ ξ ∈ XiBox, ((B.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)).card : ℝ) := by
        have hNat : B.card ≤ ∑ ξ ∈ XiBox, (B.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)).card := by
          conv_lhs => rw [hPart]
          exact Finset.card_biUnion_le
        exact_mod_cast hNat
    _ ≤ ∑ _ξ ∈ XiBox, (5 * (tauMax (4 * n ^ 2) : ℝ) * ((R₂ : ℝ) / (R₁ : ℝ))) :=
        Finset.sum_le_sum hPerXi
    _ = (XiBox.card : ℝ) * (5 * (tauMax (4 * n ^ 2) : ℝ) * ((R₂ : ℝ) / (R₁ : ℝ))) := by simp
    _ ≤ (25 * (R₁ : ℝ) ^ 2) * (5 * (tauMax (4 * n ^ 2) : ℝ) * ((R₂ : ℝ) / (R₁ : ℝ))) :=
        mul_le_mul_of_nonneg_right hXiCard (by positivity)
    _ = 125 * (tauMax (4 * n ^ 2) : ℝ) * (R₁ : ℝ) * (R₂ : ℝ) := by
        field_simp [hR1Ne]; ring

/-- Symmetry of `dyadicBox` under swapping `v ↔ u` and `R₁ ↔ R₂`. -/
lemma dyadicBox_symm (n : ℕ) (v u : ℤ × ℤ) (R₁ R₂ : ℝ) :
    dyadicBox n v u R₁ R₂ = dyadicBox n u v R₂ R₁ := by
  ext z
  simp only [dyadicBox, Finset.mem_filter, collinear_symm_12]
  tauto

/-- **Lemma 3.2 (i) (4-Cycle Bound)**:
    Uniformly for all `n ≥ 1`, all `v, u ∈ [0, n)²`, and any `K` with `2 * n ≤ 2 ^ K`,
    ```
      S(v, u) := ∑_{z ∈ [0, n)² \ L(v, u)} 1 / (r(v, z) * r(u, z)) ≤ 125 * K² * τ_max(4 n²).
    ``` -/
theorem lem_four_cycle (n K : ℕ) (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K)
    (v u : ℤ × ℤ) (hv : v ∈ gridBox n) (hu : u ∈ gridBox n) :
    ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z),
      (1 : ℝ) / (rPair v z * rPair u z) ≤
    125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by
  set Dom := (gridBox n).filter (fun z => ¬ Collinear v u z)
  have hrBounds : ∀ p ∈ gridBox n, ∀ z ∈ gridBox n, p ≠ z →
      (1 : ℝ) ≤ rPair p z ∧ rPair p z ≤ Real.sqrt 2 * (n : ℝ) ∧ rPair p z < (2 ^ K : ℕ) := by
    intro p hp z hz hpz
    have hne : (z.1 - p.1, z.2 - p.2) ≠ (0, 0) := by
      intro h0; apply hpz
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      exact Prod.ext (by linarith) (by linarith)
    have hInfZ : rInfVec (z.1 - p.1, z.2 - p.2) < n := by
      simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hp hz
      unfold rInfVec; omega
    have hInfPrim : rInfVec (primVec (z.1 - p.1, z.2 - p.2)) ≤ rInfVec (z.1 - p.1, z.2 - p.2) := by
      have hEq := mul_primVec_eq (z.1 - p.1, z.2 - p.2)
      have h1 : (z.1 - p.1).natAbs = gcdVec (z.1 - p.1, z.2 - p.2) * (primVec (z.1 - p.1, z.2 - p.2)).1.natAbs := by
        have := congrArg (fun q : ℤ × ℤ => q.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
      have h2 : (z.2 - p.2).natAbs = gcdVec (z.1 - p.1, z.2 - p.2) * (primVec (z.1 - p.1, z.2 - p.2)).2.natAbs := by
        have := congrArg (fun q : ℤ × ℤ => q.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
      have hg : 1 ≤ gcdVec (z.1 - p.1, z.2 - p.2) := gcdVec_pos_of_ne_zero hne
      unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]
      exact Nat.le_mul_of_pos_left _ hg
    have hEuc : rPair p z ≤ Real.sqrt 2 * (n : ℝ) := by
      calc rPair p z
          ≤ Real.sqrt 2 * (rInfVec (primVec (z.1 - p.1, z.2 - p.2)) : ℝ) :=
              rEuclid_le_sqrt_two_mul_rInfVec _
        _ ≤ Real.sqrt 2 * (n : ℝ) := by
              have : (rInfVec (primVec (z.1 - p.1, z.2 - p.2)) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (le_trans hInfPrim hInfZ.le)
              exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg 2)
    refine ⟨?_, hEuc, ?_⟩
    · have hPrim := isPrimitiveVec_primVec hne
      have hInf : 1 ≤ rInfVec (primVec (z.1 - p.1, z.2 - p.2)) := by
        unfold IsPrimitiveVec at hPrim; unfold rInfVec
        by_contra h0
        have ha : (primVec (z.1 - p.1, z.2 - p.2)).1.natAbs = 0 := by omega
        have hb : (primVec (z.1 - p.1, z.2 - p.2)).2.natAbs = 0 := by omega
        rw [ha, hb] at hPrim; simp at hPrim
      calc (1 : ℝ) ≤ (rInfVec (primVec (z.1 - p.1, z.2 - p.2)) : ℝ) := by exact_mod_cast hInf
        _ ≤ rPair p z := rInfVec_le_rEuclid _
    · have hSqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h2n : (2 : ℝ) * (n : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hK
      nlinarith [show (0 : ℝ) < (n : ℝ) by positivity]
  let Idx := Finset.range K ×ˢ Finset.range K
  have hCover : Dom ⊆ Idx.biUnion (fun ij => dyadicBox n v u ((2 ^ ij.1 : ℕ) : ℝ) ((2 ^ ij.2 : ℕ) : ℝ)) := by
    intro z hz
    have hzF := Finset.mem_filter.mp hz
    have hvz : v ≠ z := by
      intro hEq; subst hEq; apply hzF.2; unfold Collinear; ring
    have huz : u ≠ z := by
      intro hEq; subst hEq; apply hzF.2; unfold Collinear; ring
    have ⟨h1l, _, h1u⟩ := hrBounds v hv z hzF.1 hvz
    have ⟨h2l, _, h2u⟩ := hrBounds u hu z hzF.1 huz
    let i := Nat.log 2 (Nat.floor (rPair v z))
    let j := Nat.log 2 (Nat.floor (rPair u z))
    have hfl1_pos : 1 ≤ Nat.floor (rPair v z) := Nat.le_floor h1l
    have hfl2_pos : 1 ≤ Nat.floor (rPair u z) := Nat.le_floor h2l
    have hi_lo : ((2 ^ i : ℕ) : ℝ) ≤ rPair v z := by
      calc ((2 ^ i : ℕ) : ℝ) ≤ (Nat.floor (rPair v z) : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        _ ≤ rPair v z := Nat.floor_le (by linarith)
    have hi_hi : rPair v z < 2 * ((2 ^ i : ℕ) : ℝ) := by
      have hlt : Nat.floor (rPair v z) < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1 : rPair v z < (Nat.floor (rPair v z) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (rPair v z) : ℝ) + 1 ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have h3 : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hj_lo : ((2 ^ j : ℕ) : ℝ) ≤ rPair u z := by
      calc ((2 ^ j : ℕ) : ℝ) ≤ (Nat.floor (rPair u z) : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        _ ≤ rPair u z := Nat.floor_le (by linarith)
    have hj_hi : rPair u z < 2 * ((2 ^ j : ℕ) : ℝ) := by
      have hlt : Nat.floor (rPair u z) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1 : rPair u z < (Nat.floor (rPair u z) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (rPair u z) : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have h3 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hi_lt : i < K := by
      by_contra hGe
      have hPow : ((2 ^ K : ℕ) : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith
    have hj_lt : j < K := by
      by_contra hGe
      have hPow : ((2 ^ K : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith
    refine Finset.mem_biUnion.mpr ⟨(i, j),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hzF.1, hzF.2, hi_lo, hi_hi, hj_lo, hj_hi⟩
  have hPerBox : ∀ ij ∈ Idx,
      ∑ z ∈ dyadicBox n v u ((2 ^ ij.1 : ℕ) : ℝ) ((2 ^ ij.2 : ℕ) : ℝ),
        (1 : ℝ) / (rPair v z * rPair u z) ≤ 125 * (tauMax (4 * n ^ 2) : ℝ) := by
    intro ij _
    set R₁ := 2 ^ ij.1
    set R₂ := 2 ^ ij.2
    have hR₁pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
    have hR₂pos : (0 : ℝ) < (R₂ : ℝ) := by positivity
    have hCardBd : ((dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ)).card : ℝ) ≤
        125 * (tauMax (4 * n ^ 2) : ℝ) * (R₁ : ℝ) * (R₂ : ℝ) := by
      by_cases hEmpty : (dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ)).Nonempty
      · obtain ⟨z0, hz0⟩ := hEmpty
        have hz0F := Finset.mem_filter.mp hz0
        have hvz0 : v ≠ z0 := by
          intro hEq; subst hEq; apply hz0F.2.1; unfold Collinear; ring
        have huz0 : u ≠ z0 := by
          intro hEq; subst hEq; apply hz0F.2.1; unfold Collinear; ring
        have hSqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hR1_le_2n : R₁ ≤ 2 * n := by
          have hEuc := (hrBounds v hv z0 hz0F.1 hvz0).2.1
          have hLt : (R₁ : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
            push_cast; nlinarith [hz0F.2.2.1, show (0 : ℝ) < (n : ℝ) by positivity]
          exact_mod_cast hLt
        have hR2_le_2n : R₂ ≤ 2 * n := by
          have hEuc := (hrBounds u hu z0 hz0F.1 huz0).2.1
          have hLt : (R₂ : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
            push_cast; nlinarith [hz0F.2.2.2.2.1, show (0 : ℝ) < (n : ℝ) by positivity]
          exact_mod_cast hLt
        rcases le_total R₁ R₂ with hle | hle
        · exact card_dyadicBox_le n v u hv hu R₁ R₂ Nat.one_le_two_pow hle hR1_le_2n
        · rw [dyadicBox_symm]
          have := card_dyadicBox_le n u v hu hv R₂ R₁ Nat.one_le_two_pow hle hR2_le_2n
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]; simp; positivity
    calc ∑ z ∈ dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ), (1 : ℝ) / (rPair v z * rPair u z)
        ≤ ∑ _z ∈ dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ), (1 : ℝ) / ((R₁ : ℝ) * (R₂ : ℝ)) := by
          apply Finset.sum_le_sum
          intro z hz
          have hzF := (Finset.mem_filter.mp hz).2
          exact one_div_le_one_div_of_le (mul_pos hR₁pos hR₂pos)
            (mul_le_mul hzF.2.1 hzF.2.2.2.1 hR₂pos.le (le_trans hR₁pos.le hzF.2.1))
      _ = ((dyadicBox n v u (R₁ : ℝ) (R₂ : ℝ)).card : ℝ) / ((R₁ : ℝ) * (R₂ : ℝ)) := by
          simp [div_eq_mul_inv]
      _ ≤ (125 * (tauMax (4 * n ^ 2) : ℝ) * (R₁ : ℝ) * (R₂ : ℝ)) / ((R₁ : ℝ) * (R₂ : ℝ)) :=
          div_le_div_of_nonneg_right hCardBd (by positivity)
      _ = 125 * (tauMax (4 * n ^ 2) : ℝ) := by
          field_simp [hR₁pos.ne', hR₂pos.ne']
  calc ∑ z ∈ Dom, (1 : ℝ) / (rPair v z * rPair u z)
      ≤ ∑ z ∈ Idx.biUnion (fun ij => dyadicBox n v u ((2 ^ ij.1 : ℕ) : ℝ) ((2 ^ ij.2 : ℕ) : ℝ)),
          (1 : ℝ) / (rPair v z * rPair u z) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover (fun z _ _ =>
          div_nonneg zero_le_one (mul_nonneg (rPair_nonneg v z) (rPair_nonneg u z)))
    _ ≤ ∑ ij ∈ Idx, ∑ z ∈ dyadicBox n v u ((2 ^ ij.1 : ℕ) : ℝ) ((2 ^ ij.2 : ℕ) : ℝ),
          (1 : ℝ) / (rPair v z * rPair u z) :=
        sum_biUnion_le_sum Idx _ _ (fun z =>
          div_nonneg zero_le_one (mul_nonneg (rPair_nonneg v z) (rPair_nonneg u z)))
    _ ≤ ∑ _ij ∈ Idx, (125 * (tauMax (4 * n ^ 2) : ℝ)) := Finset.sum_le_sum hPerBox
    _ = 125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ) := by
        simp [Idx, Finset.card_product]; ring

/-- **Lemma 3.2 (ii) (3-Star Bound)**:
    Adding a third pin `x` with `r(x, z) > R` (`R > 0`) immediately saves a factor of `1 / R`
    relative to the 4-cycle bound `S(v, u)`! -/
theorem lem_three_star (n K : ℕ) (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K)
    (v u x : ℤ × ℤ) (hv : v ∈ gridBox n) (hu : u ∈ gridBox n)
    (R : ℝ) (hR : 0 < R) :
    ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z ∧ z ≠ x ∧ R < rPair x z),
      (1 : ℝ) / (rPair v z * rPair u z * rPair x z) ≤
    (125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) / R := by
  calc ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z ∧ z ≠ x ∧ R < rPair x z),
        (1 : ℝ) / (rPair v z * rPair u z * rPair x z)
      ≤ ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z ∧ z ≠ x ∧ R < rPair x z),
          ((1 : ℝ) / (rPair v z * rPair u z)) / R := by
        apply Finset.sum_le_sum
        intro z hz
        have hzF := Finset.mem_filter.mp hz
        have hrx : R < rPair x z := hzF.2.2.2
        have hpos : 0 ≤ (1 : ℝ) / (rPair v z * rPair u z) :=
          div_nonneg zero_le_one (mul_nonneg (rPair_nonneg v z) (rPair_nonneg u z))
        rw [div_div]
        have h1 : (1 : ℝ) / (rPair v z * rPair u z * rPair x z) =
            (1 / (rPair v z * rPair u z)) * (1 / rPair x z) := by ring
        have h2 : (1 : ℝ) / (rPair v z * rPair u z * R) =
            (1 / (rPair v z * rPair u z)) * (1 / R) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hR hrx.le) hpos
    _ ≤ ∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z),
          ((1 : ℝ) / (rPair v z * rPair u z)) / R := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro z hz; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
        · intro z _ _
          exact div_nonneg (div_nonneg zero_le_one (mul_nonneg (rPair_nonneg v z) (rPair_nonneg u z))) hR.le
    _ = (∑ z ∈ (gridBox n).filter (fun z => ¬ Collinear v u z), (1 : ℝ) / (rPair v z * rPair u z)) / R :=
        (Finset.sum_div _ _ _).symm
    _ ≤ (125 * (K : ℝ) ^ 2 * (tauMax (4 * n ^ 2) : ℝ)) / R :=
        div_le_div_of_nonneg_right (lem_four_cycle n K hn hK v u hv hu) hR.le

/-- Elementary single-point cone sum `∑_{z ∈ [0, n)² \ {v}} 1 / r(v, z) ≤ 25 * n * (1 + ln n)`. -/
theorem sum_inv_rPair_le (n : ℕ) (hn : 1 ≤ n) (v : ℤ × ℤ) (hv : v ∈ gridBox n) :
    ∑ z ∈ (gridBox n).filter (fun z => z ≠ v), (1 : ℝ) / rPair v z ≤
      25 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  set S := (gridBox n).filter (fun z => z ≠ v)
  let XiAll := (intBox n).filter (fun ξ => ξ ≠ (0, 0))
  have hPart : S = XiAll.biUnion (fun ξ => S.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, XiAll]
    constructor
    · intro hz
      have hzF := Finset.mem_filter.mp hz
      have hne : (z.1 - v.1, z.2 - v.2) ≠ (0, 0) := by
        intro h0; apply hzF.2
        have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
        exact Prod.ext (by linarith) (by linarith)
      set ξ := primVec (z.1 - v.1, z.2 - v.2)
      refine ⟨ξ, ⟨?_, ?_⟩, hz, rfl⟩
      · have hInfZ : rInfVec (z.1 - v.1, z.2 - v.2) ≤ n := by
          simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hv hzF
          unfold rInfVec; omega
        have hInfP : rInfVec ξ ≤ rInfVec (z.1 - v.1, z.2 - v.2) := by
          have hEq := mul_primVec_eq (z.1 - v.1, z.2 - v.2)
          have h1 : (z.1 - v.1).natAbs = gcdVec (z.1 - v.1, z.2 - v.2) * ξ.1.natAbs := by
            have := congrArg (fun q : ℤ × ℤ => q.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
          have h2 : (z.2 - v.2).natAbs = gcdVec (z.1 - v.1, z.2 - v.2) * ξ.2.natAbs := by
            have := congrArg (fun q : ℤ × ℤ => q.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
          unfold rInfVec; rw [h1, h2, Nat.mul_max_mul_left]
          exact Nat.le_mul_of_pos_left _ (gcdVec_pos_of_ne_zero hne)
        simp only [intBox, Finset.mem_product, Finset.mem_Icc]
        unfold rInfVec at hInfP hInfZ
        have h1 : ξ.1.natAbs ≤ n := by omega
        have h2 : ξ.2.natAbs ≤ n := by omega
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro h0
        have hPrim : IsPrimitiveVec ξ := isPrimitiveVec_primVec hne
        rw [h0] at hPrim; simp [IsPrimitiveVec] at hPrim
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hPerXi : ∀ ξ ∈ XiAll,
      ∑ z ∈ S.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ), (1 : ℝ) / rPair v z ≤
      (n : ℝ) / ((rInfVec ξ : ℝ) ^ 2) := by
    intro ξ hξ
    set Sξ := S.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)
    have hξne : ξ ≠ (0, 0) := (Finset.mem_filter.mp hξ).2
    have hrPos : 0 < rInfVec ξ := by
      unfold rInfVec
      by_contra h0
      have h1 : ξ.1.natAbs = 0 := by omega
      have h2 : ξ.2.natAbs = 0 := by omega
      apply hξne; ext
      · exact Int.natAbs_eq_zero.mp h1
      · exact Int.natAbs_eq_zero.mp h2
    have hCard : Sξ.card ≤ n / rInfVec ξ := by
      let gOf : ℤ × ℤ → ℕ := fun z => gcdVec (z.1 - v.1, z.2 - v.2)
      have hInj : Set.InjOn gOf Sξ := by
        intro z₁ hz₁ z₂ hz₂ hEq
        have hp1 : primVec (z₁.1 - v.1, z₁.2 - v.2) = ξ := (Finset.mem_filter.mp hz₁).2
        have hp2 : primVec (z₂.1 - v.1, z₂.2 - v.2) = ξ := (Finset.mem_filter.mp hz₂).2
        have hm1 := mul_primVec_eq (z₁.1 - v.1, z₁.2 - v.2)
        have hm2 := mul_primVec_eq (z₂.1 - v.1, z₂.2 - v.2)
        dsimp only [gOf] at hEq
        rw [hp1] at hm1; rw [hp2, ← hEq] at hm2
        have hSub : (z₁.1 - v.1, z₁.2 - v.2) = (z₂.1 - v.1, z₂.2 - v.2) := hm1.symm.trans hm2
        have h1 := congrArg Prod.fst hSub; have h2 := congrArg Prod.snd hSub
        exact Prod.ext (by linarith) (by linarith)
      have hImg : Sξ.image gOf ⊆ Finset.Icc 1 (n / rInfVec ξ) := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨z, hz, rfl⟩
        have hzF := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
        have hp : primVec (z.1 - v.1, z.2 - v.2) = ξ := (Finset.mem_filter.mp hz).2
        have hne : (z.1 - v.1, z.2 - v.2) ≠ (0, 0) := by
          intro h0; apply hzF.2
          have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
          exact Prod.ext (by linarith) (by linarith)
        have hEq := mul_primVec_eq (z.1 - v.1, z.2 - v.2)
        rw [hp] at hEq
        have h1 : (z.1 - v.1).natAbs = gOf z * ξ.1.natAbs := by
          have := congrArg (fun q : ℤ × ℤ => q.1.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have h2 : (z.2 - v.2).natAbs = gOf z * ξ.2.natAbs := by
          have := congrArg (fun q : ℤ × ℤ => q.2.natAbs) hEq.symm; simpa [Int.natAbs_mul] using this
        have hInfZ : rInfVec (z.1 - v.1, z.2 - v.2) ≤ n := by
          simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hv hzF
          unfold rInfVec; omega
        have hProd : gOf z * rInfVec ξ ≤ n := by
          unfold rInfVec at hInfZ ⊢; rw [h1, h2, Nat.mul_max_mul_left] at hInfZ; exact hInfZ
        exact Finset.mem_Icc.mpr ⟨gcdVec_pos_of_ne_zero hne,
          (Nat.le_div_iff_mul_le hrPos).mpr hProd⟩
      calc Sξ.card = (Sξ.image gOf).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.Icc 1 (n / rInfVec ξ)).card := Finset.card_le_card hImg
        _ = n / rInfVec ξ := by simp
    have hCardR : (Sξ.card : ℝ) ≤ (n : ℝ) / (rInfVec ξ : ℝ) := by
      have h1 : (Sξ.card : ℝ) * (rInfVec ξ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (Nat.mul_le_mul_right _ hCard) (Nat.div_mul_le_self n (rInfVec ξ)))
      exact (le_div_iff₀ (Nat.cast_pos.mpr hrPos)).mpr h1
    calc ∑ z ∈ Sξ, (1 : ℝ) / rPair v z
        ≤ ∑ _z ∈ Sξ, (1 : ℝ) / (rInfVec ξ : ℝ) := by
          apply Finset.sum_le_sum
          intro z hz
          have hp : primVec (z.1 - v.1, z.2 - v.2) = ξ := (Finset.mem_filter.mp hz).2
          unfold rPair; rw [hp]
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hrPos) (rInfVec_le_rEuclid ξ)
      _ = (Sξ.card : ℝ) / (rInfVec ξ : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ((n : ℝ) / (rInfVec ξ : ℝ)) / (rInfVec ξ : ℝ) :=
          div_le_div_of_nonneg_right hCardR (by positivity)
      _ = (n : ℝ) / ((rInfVec ξ : ℝ) ^ 2) := by ring
  have hXiPart : XiAll = (Finset.Icc 1 n).biUnion (fun k => XiAll.filter (fun ξ => rInfVec ξ = k)) := by
    ext ξ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, XiAll]
    constructor
    · rintro ⟨hBox, hne⟩
      have h1 : 1 ≤ rInfVec ξ := by
        unfold rInfVec; by_contra h0
        apply hne; ext <;> [exact Int.natAbs_eq_zero.mp (by omega); exact Int.natAbs_eq_zero.mp (by omega)]
      have h2 : rInfVec ξ ≤ n := by
        simp only [intBox, Finset.mem_product, Finset.mem_Icc] at hBox
        unfold rInfVec; omega
      exact ⟨rInfVec ξ, ⟨h1, h2⟩, ⟨hBox, hne⟩, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  have hDisjS : (XiAll : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun ξ => S.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ)) := by
    intro ξ₁ _ ξ₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hDisjX : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint
      (fun k => XiAll.filter (fun ξ => rInfVec ξ = k)) := by
    intro k₁ _ k₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc ∑ z ∈ S, (1 : ℝ) / rPair v z
      = ∑ ξ ∈ XiAll, ∑ z ∈ S.filter (fun z => primVec (z.1 - v.1, z.2 - v.2) = ξ),
          (1 : ℝ) / rPair v z := by
        conv_lhs => rw [hPart]
        exact Finset.sum_biUnion hDisjS
    _ ≤ ∑ ξ ∈ XiAll, (n : ℝ) / ((rInfVec ξ : ℝ) ^ 2) := Finset.sum_le_sum hPerXi
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ ξ ∈ XiAll.filter (fun ξ => rInfVec ξ = k),
          (n : ℝ) / ((rInfVec ξ : ℝ) ^ 2) := by
        conv_lhs => rw [hXiPart]
        exact Finset.sum_biUnion hDisjX
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (12 * (n : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hSub : XiAll.filter (fun ξ => rInfVec ξ = k) ⊆
            (intBox k).filter (fun ξ => rInfVec ξ = k) := by
          intro ξ hξ
          have hF := Finset.mem_filter.mp hξ
          simp only [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc]
          have hrk : rInfVec ξ = k := hF.2
          unfold rInfVec at hrk
          have h1 : ξ.1.natAbs ≤ k := by omega
          have h2 : ξ.2.natAbs ≤ k := by omega
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hF.2⟩
        have hCnt : ((XiAll.filter (fun ξ => rInfVec ξ = k)).card : ℝ) ≤ 12 * (k : ℝ) := by
          have := le_trans (Finset.card_le_card hSub) (card_rInfVec_eq_le k hk1)
          exact_mod_cast this
        calc ∑ ξ ∈ XiAll.filter (fun ξ => rInfVec ξ = k), (n : ℝ) / ((rInfVec ξ : ℝ) ^ 2)
            = ∑ _ξ ∈ XiAll.filter (fun ξ => rInfVec ξ = k), (n : ℝ) / ((k : ℝ) ^ 2) :=
                Finset.sum_congr rfl fun ξ hξ => by rw [(Finset.mem_filter.mp hξ).2]
          _ = ((XiAll.filter (fun ξ => rInfVec ξ = k)).card : ℝ) * ((n : ℝ) / ((k : ℝ) ^ 2)) := by simp
          _ ≤ (12 * (k : ℝ)) * ((n : ℝ) / ((k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hCnt (by positivity)
          _ = (12 * (n : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by field_simp [hkPos.ne']
    _ = (12 * (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (12 * (n : ℝ)) * (1 + Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log n hn) (by positivity)
    _ ≤ 25 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        nlinarith

/-- **Lemma 3.2 (iii) (Pinned-Middle Path `Q₃` Bound, excluding `z₁ = x` and `z₂ = x`)**:
    For any finite family `Lines` of pairwise non-parallel primitive direction vectors `e` defining
    distinct lines `L_e = {x + k • e}` through `x` avoiding `v` and `u` with `rEuclid e > R > 0`,
    ```
      Q₃(v, u, x; R) ≤ 25 * n * (1 + ln n) * τ_max(4 n²) * (4 ln n + 7) / R.
    ``` -/
theorem lem_pinned_middle_Q3 (n : ℕ) (hn : 1 ≤ n)
    (v u x : ℤ × ℤ) (hv : v ∈ gridBox n) (hu : u ∈ gridBox n) (hx : x ∈ gridBox n)
    (R : ℝ) (hR : 0 < R)
    (Lines : Finset (ℤ × ℤ))
    (hLinesPrim : ∀ e ∈ Lines, IsPrimitiveVec e ∧ R < rEuclid e)
    (hLinesAvoid : ∀ e ∈ Lines,
      det2 (v.1 - x.1, v.2 - x.2) e ≠ 0 ∧ det2 (u.1 - x.1, u.2 - x.2) e ≠ 0)
    (hLinesDistinct : ∀ e₁ ∈ Lines, ∀ e₂ ∈ Lines, e₁ ≠ e₂ → det2 e₁ e₂ ≠ 0)
    (hLinesBound : ∀ e ∈ Lines, e.1.natAbs ≤ n ∧ e.2.natAbs ≤ n) :
    let linePts : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun e =>
      (gridBox n).filter (fun z => z ≠ x ∧ det2 (z.1 - x.1, z.2 - x.2) e = 0)
    ∑ e ∈ Lines,
      (∑ z₁ ∈ (linePts e).filter (fun z => R < rPair v z), (1 : ℝ) / rPair v z₁) *
      (∑ z₂ ∈ (linePts e).filter (fun z => R < rPair u z), (1 : ℝ) / rPair u z₂) ≤
    (25 * (n : ℝ) * (1 + Real.log (n : ℝ))) *
      ((tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R) := by
  intro linePts
  have hInner2 : ∀ e ∈ Lines,
      ∑ z₂ ∈ (linePts e).filter (fun z => R < rPair u z), (1 : ℝ) / rPair u z₂ ≤
      (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R := by
    intro e he
    have ⟨hPrim, hrGt⟩ := hLinesPrim e he
    have hDetU := (hLinesAvoid e he).2
    set S₂ := (linePts e).filter (fun z => R < rPair u z)
    have hParam : ∀ z ∈ S₂, ∃! k : ℤ, (x.1 + k * e.1, x.2 + k * e.2) = z := by
      intro z hz
      have hDet0 : det2 (z.1 - x.1, z.2 - x.2) e = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
      have heNe : e ≠ (0, 0) := by intro h0; subst h0; simp [IsPrimitiveVec] at hPrim
      have hExists : ∃ k : ℤ, (x.1 + k * e.1, x.2 + k * e.2) = z := by
        unfold det2 at hDet0
        have hCop : Nat.Coprime e.1.natAbs e.2.natAbs := hPrim
        by_cases he1 : e.1 ≠ 0
        · have hdvd1 : e.1.natAbs ∣ (z.1 - x.1).natAbs * e.2.natAbs := by
            have : (z.1 - x.1).natAbs * e.2.natAbs = (z.2 - x.2).natAbs * e.1.natAbs := by
              have hEq : (z.1 - x.1) * e.2 = (z.2 - x.2) * e.1 := sub_eq_zero.mp hDet0
              have := congrArg Int.natAbs hEq
              simpa [Int.natAbs_mul] using this
            rw [this]; exact dvd_mul_left _ _
          have hdvd : e.1 ∣ z.1 - x.1 := Int.natAbs_dvd_natAbs.mp (hCop.dvd_of_dvd_mul_right hdvd1)
          rcases hdvd with ⟨k, hk⟩
          refine ⟨k, Prod.ext (by linarith) ?_⟩
          have hmul : e.1 * (k * e.2) = e.1 * (z.2 - x.2) := by
            have : (z.1 - x.1) * e.2 = (z.2 - x.2) * e.1 := sub_eq_zero.mp hDet0
            rw [hk] at this; linarith
          have h2 : k * e.2 = z.2 - x.2 := mul_left_cancel₀ he1 hmul
          linarith
        · have he1z : e.1 = 0 := not_ne_iff.mp he1
          have he2 : e.2 ≠ 0 := by intro h2; exact heNe (Prod.ext he1z h2)
          have hzx1 : z.1 - x.1 = 0 := by
            have : (z.1 - x.1) * e.2 = 0 := by rw [he1z] at hDet0; linarith
            exact (mul_eq_zero.mp this).resolve_right he2
          have he2abs : e.2.natAbs = 1 := by
            unfold IsPrimitiveVec at hPrim
            rw [he1z] at hPrim; simpa using hPrim
          have hdvd : e.2 ∣ z.2 - x.2 := Int.natAbs_dvd_natAbs.mp (by rw [he2abs]; exact one_dvd _)
          rcases hdvd with ⟨k, hk⟩
          refine ⟨k, Prod.ext (by rw [he1z]; linarith) (by linarith)⟩
      rcases hExists with ⟨k, hk⟩
      refine ⟨k, hk, fun k' hk' => ?_⟩
      have hx1 : k' * e.1 = k * e.1 := by
        have := (congrArg Prod.fst hk').trans (congrArg Prod.fst hk).symm; linarith
      have hx2 : k' * e.2 = k * e.2 := by
        have := (congrArg Prod.snd hk').trans (congrArg Prod.snd hk).symm; linarith
      by_cases he1 : e.1 ≠ 0
      · exact mul_right_cancel₀ he1 hx1
      · have he2 : e.2 ≠ 0 := by intro h2; exact heNe (Prod.ext (not_ne_iff.mp he1) h2)
        exact mul_right_cancel₀ he2 hx2
    let kOf : ℤ × ℤ → ℤ := fun z =>
      if e.1 ≠ 0 then (z.1 - x.1) / e.1 else (z.2 - x.2) / e.2
    have hKeq : ∀ z ∈ S₂, (x.1 + kOf z * e.1, x.2 + kOf z * e.2) = z := by
      intro z hz
      obtain ⟨k, hk, _⟩ := hParam z hz
      have hkeq : kOf z = k := by
        have hx1 : z.1 - x.1 = k * e.1 := by have := congrArg Prod.fst hk; linarith
        have hx2 : z.2 - x.2 = k * e.2 := by have := congrArg Prod.snd hk; linarith
        dsimp only [kOf]
        split_ifs with he1
        · rw [hx1, Int.mul_ediv_cancel _ he1]
        · have heNe : e ≠ (0, 0) := by intro h0; subst h0; simp [IsPrimitiveVec] at hPrim
          have he2 : e.2 ≠ 0 := by intro h2; exact heNe (Prod.ext (not_ne_iff.mp he1) h2)
          rw [hx2, Int.mul_ediv_cancel _ he2]
      rw [hkeq]; exact hk
    have hkInj : Set.InjOn kOf S₂ := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [← hKeq z₁ hz₁, ← hKeq z₂ hz₂, hEq]
    set K₂ := S₂.image kOf
    have hSumEq :
        ∑ z₂ ∈ S₂, (1 : ℝ) / rPair u z₂ =
        ∑ k ∈ K₂, (1 : ℝ) / rPair u (x.1 + k * e.1, x.2 + k * e.2) := by
      rw [Finset.sum_image (by intro a ha b hb h; exact hkInj ha hb h)]
      refine Finset.sum_congr rfl fun z hz => by rw [hKeq z hz]
    rw [hSumEq]
    have hCone := lem_cone_sum n hn u x e R hPrim hDetU hR K₂
      (by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
        have hzEq := hKeq z hz
        have hz1 : x.1 + kOf z * e.1 = z.1 := congrArg Prod.fst hzEq
        have hz2 : x.2 + kOf z * e.2 = z.2 := congrArg Prod.snd hzEq
        rw [hz1, hz2]
        have hzG := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hzG
        exact ⟨hzG.1.1, hzG.1.2, hzG.2.1, hzG.2.2⟩)
      (by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
        rw [hKeq z hz]
        exact (Finset.mem_filter.mp hz).2)
    have hDetBd : (det2 (u.1 - x.1, u.2 - x.2) e).natAbs ≤ 4 * n ^ 2 := by
      have hux1 : (u.1 - x.1).natAbs ≤ n := by
        simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hu hx; omega
      have hux2 : (u.2 - x.2).natAbs ≤ n := by
        simp only [gridBox, Finset.mem_product, Finset.mem_Ico] at hu hx; omega
      have ⟨he1, he2⟩ := hLinesBound e he
      have hAbs : (det2 (u.1 - x.1, u.2 - x.2) e).natAbs ≤
          (u.1 - x.1).natAbs * e.2.natAbs + (u.2 - x.2).natAbs * e.1.natAbs := by
        unfold det2
        have := Int.natAbs_sub_le ((u.1 - x.1) * e.2) ((u.2 - x.2) * e.1)
        simpa [Int.natAbs_mul] using this
      have hm1 : (u.1 - x.1).natAbs * e.2.natAbs ≤ n * n := Nat.mul_le_mul hux1 he2
      have hm2 : (u.2 - x.2).natAbs * e.1.natAbs ≤ n * n := Nat.mul_le_mul hux2 he1
      have hsq : n * n + n * n ≤ 4 * n ^ 2 := by nlinarith
      omega
    have hTau : ((det2 (u.1 - x.1, u.2 - x.2) e).natAbs.divisors.card : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) := by
      exact_mod_cast divisors_card_le_tauMax (Int.natAbs_pos.mpr hDetU) hDetBd
    have hLog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hFrac : 1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e ≤ (4 * Real.log (n : ℝ) + 7) / R := by
      have h2 : (4 * Real.log (n : ℝ) + 6) / rEuclid e ≤ (4 * Real.log (n : ℝ) + 6) / R :=
        div_le_div_of_nonneg_left (by linarith) hR hrGt.le
      linarith [show 1 / R + (4 * Real.log (n : ℝ) + 6) / R = (4 * Real.log (n : ℝ) + 7) / R by ring]
    have hFracPos : 0 ≤ 1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e := by
      have heP : 0 < rEuclid e := lt_trans hR hrGt
      positivity
    calc ∑ k ∈ K₂, (1 : ℝ) / rPair u (x.1 + k * e.1, x.2 + k * e.2)
        ≤ ((det2 (u.1 - x.1, u.2 - x.2) e).natAbs.divisors.card : ℝ) *
            (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := hCone
      _ ≤ (tauMax (4 * n ^ 2) : ℝ) * ((4 * Real.log (n : ℝ) + 7) / R) :=
          mul_le_mul hTau hFrac hFracPos (Nat.cast_nonneg _)
      _ = (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R := by ring
  have hDisjLines : (Lines : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun e => (linePts e).filter (fun z => R < rPair v z)) := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
    have hDet12 : det2 e₁ e₂ = 0 := by
      have hd1 : (z.1 - x.1) * e₁.2 = (z.2 - x.2) * e₁.1 := sub_eq_zero.mp h1.2
      have hd2 : (z.1 - x.1) * e₂.2 = (z.2 - x.2) * e₂.1 := sub_eq_zero.mp h2.2
      by_cases hzx1 : z.1 - x.1 ≠ 0
      · have hMul : (z.1 - x.1) * det2 e₁ e₂ = 0 := by
          unfold det2
          calc (z.1 - x.1) * (e₁.1 * e₂.2 - e₁.2 * e₂.1)
              = e₁.1 * ((z.1 - x.1) * e₂.2) - e₂.1 * ((z.1 - x.1) * e₁.2) := by ring
            _ = e₁.1 * ((z.2 - x.2) * e₂.1) - e₂.1 * ((z.2 - x.2) * e₁.1) := by rw [hd1, hd2]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hMul).resolve_left hzx1
      · have hzx2 : z.2 - x.2 ≠ 0 := by
          intro h0; apply h1.1
          exact Prod.ext (sub_eq_zero.mp (not_ne_iff.mp hzx1)) (sub_eq_zero.mp h0)
        have hMul : (z.2 - x.2) * det2 e₁ e₂ = 0 := by
          unfold det2
          calc (z.2 - x.2) * (e₁.1 * e₂.2 - e₁.2 * e₂.1)
              = e₂.2 * ((z.2 - x.2) * e₁.1) - e₁.2 * ((z.2 - x.2) * e₂.1) := by ring
            _ = e₂.2 * ((z.1 - x.1) * e₁.2) - e₁.2 * ((z.1 - x.1) * e₂.2) := by rw [← hd1, ← hd2]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hMul).resolve_left hzx2
    exact hLinesDistinct e₁ he₁ e₂ he₂ hne hDet12
  have hSubAll : Lines.biUnion (fun e => (linePts e).filter (fun z => R < rPair v z)) ⊆
      (gridBox n).filter (fun z => z ≠ v) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨e, he, hze⟩
    have hzL := Finset.mem_filter.mp (Finset.mem_filter.mp hze).1
    refine Finset.mem_filter.mpr ⟨hzL.1, ?_⟩
    intro hzv; subst hzv
    exact (hLinesAvoid e he).1 hzL.2.2
  have hSum1 :
      ∑ e ∈ Lines, ∑ z₁ ∈ (linePts e).filter (fun z => R < rPair v z), (1 : ℝ) / rPair v z₁ ≤
      25 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    rw [← Finset.sum_biUnion hDisjLines]
    calc ∑ z₁ ∈ Lines.biUnion (fun e => (linePts e).filter (fun z => R < rPair v z)),
          (1 : ℝ) / rPair v z₁
        ≤ ∑ z₁ ∈ (gridBox n).filter (fun z => z ≠ v), (1 : ℝ) / rPair v z₁ :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubAll (fun z _ _ => inv_rPair_nonneg v z)
      _ ≤ 25 * (n : ℝ) * (1 + Real.log (n : ℝ)) := sum_inv_rPair_le n hn v hv
  have hFactorPos : (0 : ℝ) ≤ (tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R := by
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  calc ∑ e ∈ Lines,
        (∑ z₁ ∈ (linePts e).filter (fun z => R < rPair v z), (1 : ℝ) / rPair v z₁) *
        (∑ z₂ ∈ (linePts e).filter (fun z => R < rPair u z), (1 : ℝ) / rPair u z₂)
      ≤ ∑ e ∈ Lines,
          (∑ z₁ ∈ (linePts e).filter (fun z => R < rPair v z), (1 : ℝ) / rPair v z₁) *
          ((tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R) := by
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hInner2 e he)
          (Finset.sum_nonneg fun z _ => inv_rPair_nonneg v z)
    _ = (∑ e ∈ Lines, ∑ z₁ ∈ (linePts e).filter (fun z => R < rPair v z), (1 : ℝ) / rPair v z₁) *
          ((tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (25 * (n : ℝ) * (1 + Real.log (n : ℝ))) *
          ((tauMax (4 * n ^ 2) : ℝ) * (4 * Real.log (n : ℝ) + 7) / R) :=
        mul_le_mul_of_nonneg_right hSum1 hFactorPos

/-! ### General Low-Height Spacing Bound (`R ≥ r(L)` Allowed) & Necessity of `R < r(L)` -/

/-- **General Line-to-Point Low-Height Intersection Bound (Lemma 3.1(ii), Unrestricted `R ≥ 0`)**:
    Without assuming `R < rEuclid e`, for any `R ≥ 0`, primitive direction `e`, and `u ∉ L`
    (`P₀ = det2 (u - v₀) e ≠ 0`), any finite set `K ⊆ ℤ` with `rPair u (v₀ + k • e) ≤ R` satisfies
    `(K.card : ℝ) ≤ τ(|P₀|) * (2 * R / rEuclid e + 1)`.
    When `R < rEuclid e`, each divisor class has integer cardinality `< 3`, recovering `≤ 2 * τ(|P₀|)`
    (`lem_cone_low_intersect`); when `R ≥ rEuclid e` (e.g. a Band-2 line `L` with `R = n^{0.20 ε₀}`),
    this gives the general `(2 R / r(L) + 1) τ(|P₀|)` bound. -/
theorem lem_cone_low_intersect_general (u v₀ e : ℤ × ℤ) (R : ℝ)
    (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 (u.1 - v₀.1, u.2 - v₀.2) e ≠ 0)
    (hR0 : 0 ≤ R)
    (K : Finset ℤ)
    (hK : ∀ k ∈ K, rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤ R) :
    (K.card : ℝ) ≤
      ((det2 (u.1 - v₀.1, u.2 - v₀.2) e).natAbs.divisors.card : ℝ) *
        (2 * R / rEuclid e + 1) := by
  set P₀ := det2 (u.1 - v₀.1, u.2 - v₀.2) e
  let gOf : ℤ → ℕ := fun k => gcdVec (v₀.1 + k * e.1 - u.1, v₀.2 + k * e.2 - u.2)
  have hePos : 0 < rEuclid e := by
    apply rEuclid_pos_of_ne_zero
    intro h0; subst h0; simp [IsPrimitiveVec] at hPrim
  have hPart : K = P₀.natAbs.divisors.biUnion (fun d => K.filter (fun k => gOf k = d)) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hk
      refine ⟨gOf k, ⟨gcdVec_dvd_det_of_on_line u v₀ e k, Int.natAbs_ne_zero.mpr hP₀⟩, hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩; exact hk
  have hCardLe : (K.card : ℝ) ≤
      ∑ d ∈ P₀.natAbs.divisors, ((K.filter (fun k => gOf k = d)).card : ℝ) := by
    have hNat : K.card ≤ ∑ d ∈ P₀.natAbs.divisors, (K.filter (fun k => gOf k = d)).card := by
      conv_lhs => rw [hPart]
      exact Finset.card_biUnion_le
    exact_mod_cast hNat
  calc (K.card : ℝ)
      ≤ ∑ d ∈ P₀.natAbs.divisors, ((K.filter (fun k => gOf k = d)).card : ℝ) := hCardLe
    _ ≤ ∑ _d ∈ P₀.natAbs.divisors, (2 * R / rEuclid e + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        set Kd := K.filter (fun k => gOf k = d)
        by_cases hNe : Kd.Nonempty
        · have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdPos
          have hCong : ∀ a ∈ Kd, ∀ b ∈ Kd, (d : ℤ) ∣ b - a := by
            intro a ha b hb
            have hga : gcdVec (v₀.1 + a * e.1 - u.1, v₀.2 + a * e.2 - u.2) = d :=
              (Finset.mem_filter.mp ha).2
            have hgb : gcdVec (v₀.1 + b * e.1 - u.1, v₀.2 + b * e.2 - u.2) = d :=
              (Finset.mem_filter.mp hb).2
            exact congr_mod_of_primitive_line hPrim u v₀ d b a
              (hgb ▸ gcdVec_dvd_fst _) (hgb ▸ gcdVec_dvd_snd _)
              (hga ▸ gcdVec_dvd_fst _) (hga ▸ gcdVec_dvd_snd _)
          have hSpan := card_sub_one_mul_le_span_of_congr hNe d hCong
          set kMin := Kd.min' hNe
          set kMax := Kd.max' hNe
          have hkMin : kMin ∈ Kd := Finset.min'_mem Kd hNe
          have hkMax : kMax ∈ Kd := Finset.max'_mem Kd hNe
          let zMin : ℤ × ℤ := (v₀.1 + kMin * e.1, v₀.2 + kMin * e.2)
          let zMax : ℤ × ℤ := (v₀.1 + kMax * e.1, v₀.2 + kMax * e.2)
          have hgdMin : gcdVec (zMin.1 - u.1, zMin.2 - u.2) = d := (Finset.mem_filter.mp hkMin).2
          have hgdMax : gcdVec (zMax.1 - u.1, zMax.2 - u.2) = d := (Finset.mem_filter.mp hkMax).2
          have hDistMin : rEuclid (zMin.1 - u.1, zMin.2 - u.2) ≤ (d : ℝ) * R := by
            rw [rEuclid_eq_gcdVec_mul_rPair, hgdMin]
            exact mul_le_mul_of_nonneg_left (hK kMin (Finset.mem_filter.mp hkMin).1) (by positivity)
          have hDistMax : rEuclid (zMax.1 - u.1, zMax.2 - u.2) ≤ (d : ℝ) * R := by
            rw [rEuclid_eq_gcdVec_mul_rPair, hgdMax]
            exact mul_le_mul_of_nonneg_left (hK kMax (Finset.mem_filter.mp hkMax).1) (by positivity)
          have hDiffEq : (zMax.1 - zMin.1, zMax.2 - zMin.2) =
              ((kMax - kMin) * e.1, (kMax - kMin) * e.2) := by
            dsimp only [zMin, zMax]; ext <;> ring
          have hTri : rEuclid (zMax.1 - zMin.1, zMax.2 - zMin.2) ≤ 2 * (d : ℝ) * R := by
            have h1 := rEuclid_sub_le zMax u zMin
            have h2 : rEuclid (u.1 - zMin.1, u.2 - zMin.2) = rEuclid (zMin.1 - u.1, zMin.2 - u.2) := by
              have : (u.1 - zMin.1, u.2 - zMin.2) = (-(zMin.1 - u.1), -(zMin.2 - u.2)) := by ext <;> ring
              rw [this]; exact rEuclid_neg (zMin.1 - u.1, zMin.2 - u.2)
            linarith
          rw [hDiffEq, rEuclid_smul_int] at hTri
          have hMinLeMax : kMin ≤ kMax := Finset.min'_le Kd kMax hkMax
          have hAbsSpan : ((kMax - kMin).natAbs : ℝ) = ((kMax - kMin : ℤ) : ℝ) := by
            have hZ : ((kMax - kMin).natAbs : ℤ) = kMax - kMin := Int.natAbs_of_nonneg (by omega)
            rw [← Int.cast_natCast, hZ]
          rw [hAbsSpan] at hTri
          have hSpanR : ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) ≤ ((kMax - kMin : ℤ) : ℝ) := by
            exact_mod_cast hSpan
          have hFinal : ((Kd.card - 1 : ℕ) : ℝ) * ((d : ℝ) * rEuclid e) ≤ 2 * (d : ℝ) * R := by
            calc ((Kd.card - 1 : ℕ) : ℝ) * ((d : ℝ) * rEuclid e)
                = ((Kd.card - 1 : ℕ) : ℝ) * (d : ℝ) * rEuclid e := by ring
              _ ≤ ((kMax - kMin : ℤ) : ℝ) * rEuclid e :=
                  mul_le_mul_of_nonneg_right hSpanR hePos.le
              _ ≤ 2 * (d : ℝ) * R := hTri
          have hSubLe : ((Kd.card - 1 : ℕ) : ℝ) ≤ 2 * R / rEuclid e := by
            rw [le_div_iff₀ hePos]
            nlinarith
          have hCardPos : 1 ≤ Kd.card := Finset.card_pos.mpr hNe
          have hCastSub : ((Kd.card - 1 : ℕ) : ℝ) = (Kd.card : ℝ) - 1 := by
            rw [Nat.cast_sub hCardPos, Nat.cast_one]
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNe, Finset.card_empty, Nat.cast_zero]
          positivity
    _ = ((P₀.natAbs.divisors.card : ℕ) : ℝ) * (2 * R / rEuclid e + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Sharp Counterexample When `r(L) ≤ R` (`lem_cone_counterexample_rL_le_R`)**:
    For `u = (0, 1)`, horizontal line `L = {(k, 0) : k ∈ ℤ}` (`v₀ = (0, 0)`, `e = (1, 0)`, `r(L) = 1`),
    and `R = 512`, all `512` grid points `k ∈ [0, 512)` satisfy `rPair u (k, 0) ≤ 512`, whereas
    `2 * τ(|det2 (u - v₀) e|) = 2` (and `2 * τ_max(2 * 512²) = 400 < 512`), confirming that the
    hypothesis `R < rEuclid e` in `lem_cone_low_intersect` cannot be omitted. -/
theorem lem_cone_counterexample_rL_le_R :
    let u : ℤ × ℤ := (0, 1)
    let v₀ : ℤ × ℤ := (0, 0)
    let e : ℤ × ℤ := (1, 0)
    let K : Finset ℤ := Finset.Ico 0 512
    IsPrimitiveVec e ∧
    det2 (u.1 - v₀.1, u.2 - v₀.2) e ≠ 0 ∧
    (∀ k ∈ K, rPair u (v₀.1 + k * e.1, v₀.2 + k * e.2) ≤ 512) ∧
    2 * (det2 (u.1 - v₀.1, u.2 - v₀.2) e).natAbs.divisors.card < K.card := by
  dsimp only
  refine ⟨by unfold IsPrimitiveVec; rfl, by unfold det2; omega, ?_, ?_⟩
  · intro k hk
    have hkBounds : 0 ≤ k ∧ k < 512 := Finset.mem_Ico.mp hk
    have hEq : ((0 : ℤ) + k * 1 - 0, (0 : ℤ) + k * 0 - 1) = (k, -1) := by ext <;> ring
    unfold rPair
    rw [hEq]
    have hg1 : gcdVec (k, -1) = 1 := by
      unfold gcdVec; simp
    have hPrimVec : primVec (k, -1) = (k, -1) := by
      have hMul := mul_primVec_eq (k, -1)
      rw [hg1] at hMul
      simpa using hMul
    rw [hPrimVec]
    unfold rEuclid normSq
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hkNat : k.natAbs ≤ 511 := by omega
    have hMulLe : k.natAbs * k.natAbs ≤ 511 * 511 := Nat.mul_le_mul hkNat hkNat
    have hSqNat : k.natAbs ^ 2 + (-1 : ℤ).natAbs ^ 2 ≤ 512 ^ 2 := by
      have hNeg1 : (-1 : ℤ).natAbs = 1 := rfl
      rw [hNeg1]
      simp only [sq]
      omega
    exact_mod_cast hSqNat
  · have hCard : (Finset.Ico (0 : ℤ) 512).card = 512 := by simp
    have hAbs : (det2 ((0 : ℤ) - 0, (1 : ℤ) - 0) (1, 0)).natAbs = 1 := rfl
    rw [hAbs]
    have hDiv : (1 : ℕ).divisors.card = 1 := by simp
    omega

end NoThreeInLine.Geometry
