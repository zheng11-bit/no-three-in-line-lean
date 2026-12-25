import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Sqrt
import NoThreeInLine.Defs

/-!
# Lattice Direction Heights, Primitivity, and the Plücker Divisor Cone Identity

Formalizes the foundational lattice geometry of Sections 3.1--3.2 and 4.4:
- Signed 2D determinant `det2` and exact equivalence with `Collinear`;
- Primitive direction vectors `primVec`, `rInfVec`, and Euclidean height `rEuclid`;
- Exact Plücker determinant identity `(A*k + C)*(A*m + B) = det(e, v0 - x) * det(w0 - x, f)`
  and the divisor bound `|L' ∩ K(x, L)| ≤ 2 * (|P|).divisors.card`.
-/

namespace NoThreeInLine.Geometry

/-- 2D signed integer determinant `det(u, v) = u₁ v₂ - u₂ v₁`. -/
def det2 (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

lemma collinear_iff_det2_eq_zero (p q r : ℤ × ℤ) :
    Collinear p q r ↔ det2 (q.1 - p.1, q.2 - p.2) (r.1 - p.1, r.2 - p.2) = 0 := by
  unfold Collinear det2
  simp only [sub_eq_zero]

lemma det2_antisymm (u v : ℤ × ℤ) : det2 u v = -det2 v u := by
  unfold det2; ring

lemma det2_self (u : ℤ × ℤ) : det2 u u = 0 := by
  unfold det2; ring

lemma det2_add_left (u₁ u₂ v : ℤ × ℤ) :
    det2 (u₁.1 + u₂.1, u₁.2 + u₂.2) v = det2 u₁ v + det2 u₂ v := by
  unfold det2; ring

lemma det2_add_right (u v₁ v₂ : ℤ × ℤ) :
    det2 u (v₁.1 + v₂.1, v₁.2 + v₂.2) = det2 u v₁ + det2 u v₂ := by
  unfold det2; ring

lemma det2_smul_left (c : ℤ) (u v : ℤ × ℤ) :
    det2 (c * u.1, c * u.2) v = c * det2 u v := by
  unfold det2; ring

lemma det2_smul_right (c : ℤ) (u v : ℤ × ℤ) :
    det2 u (c * v.1, c * v.2) = c * det2 u v := by
  unfold det2; ring

/-- Greatest common divisor `gcd(|v₁|, |v₂|)` of an integer vector. -/
def gcdVec (v : ℤ × ℤ) : ℕ :=
  Nat.gcd v.1.natAbs v.2.natAbs

lemma gcdVec_pos_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < gcdVec v := by
  unfold gcdVec
  by_contra h
  have h0 : Nat.gcd v.1.natAbs v.2.natAbs = 0 := Nat.eq_zero_of_not_pos h
  have h1 : v.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
  have h2 : v.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
  apply hv
  ext
  · exact Int.natAbs_eq_zero.mp h1
  · exact Int.natAbs_eq_zero.mp h2

/-- Primitive direction vector obtained by dividing `v` by `gcdVec v`. -/
def primVec (v : ℤ × ℤ) : ℤ × ℤ :=
  let g : ℤ := (gcdVec v : ℤ)
  (v.1 / g, v.2 / g)

lemma gcdVec_dvd_fst (v : ℤ × ℤ) : (gcdVec v : ℤ) ∣ v.1 := by
  rw [← Int.natAbs_dvd_natAbs]
  simpa [gcdVec] using Nat.gcd_dvd_left v.1.natAbs v.2.natAbs

lemma gcdVec_dvd_snd (v : ℤ × ℤ) : (gcdVec v : ℤ) ∣ v.2 := by
  rw [← Int.natAbs_dvd_natAbs]
  simpa [gcdVec] using Nat.gcd_dvd_right v.1.natAbs v.2.natAbs

lemma mul_primVec_eq (v : ℤ × ℤ) :
    ((gcdVec v : ℤ) * (primVec v).1, (gcdVec v : ℤ) * (primVec v).2) = v := by
  unfold primVec
  dsimp only
  ext
  · exact Int.mul_ediv_cancel' (gcdVec_dvd_fst v)
  · exact Int.mul_ediv_cancel' (gcdVec_dvd_snd v)

lemma isPrimitiveVec_primVec {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : IsPrimitiveVec (primVec v) := by
  unfold IsPrimitiveVec primVec
  dsimp only
  have hg : 0 < gcdVec v := gcdVec_pos_of_ne_zero hv
  have h1 : (v.1 / (gcdVec v : ℤ)).natAbs = v.1.natAbs / gcdVec v := by
    rw [Int.natAbs_ediv_of_dvd (gcdVec_dvd_fst v), Int.natAbs_natCast]
  have h2 : (v.2 / (gcdVec v : ℤ)).natAbs = v.2.natAbs / gcdVec v := by
    rw [Int.natAbs_ediv_of_dvd (gcdVec_dvd_snd v), Int.natAbs_natCast]
  rw [h1, h2]
  unfold gcdVec at hg ⊢
  rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
  exact Nat.div_self hg

/-- Squared Euclidean norm `|d₁|² + |d₂|²` of an integer vector. -/
def normSq (d : ℤ × ℤ) : ℕ :=
  d.1.natAbs ^ 2 + d.2.natAbs ^ 2

/-- Euclidean norm `‖d‖₂ = √(d₁² + d₂²)`. -/
noncomputable def rEuclid (d : ℤ × ℤ) : ℝ :=
  Real.sqrt (normSq d : ℝ)

lemma rInfVec_le_rEuclid (d : ℤ × ℤ) : (rInfVec d : ℝ) ≤ rEuclid d := by
  unfold rEuclid rInfVec normSq
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hsq : (max d.1.natAbs d.2.natAbs) ^ 2 ≤ d.1.natAbs ^ 2 + d.2.natAbs ^ 2 := by
    rcases le_total d.1.natAbs d.2.natAbs with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  exact_mod_cast hsq

lemma rEuclid_le_sqrt_two_mul_rInfVec (d : ℤ × ℤ) :
    rEuclid d ≤ Real.sqrt 2 * (rInfVec d : ℝ) := by
  unfold rEuclid rInfVec normSq
  rw [← Real.sqrt_sq (Nat.cast_nonneg (max d.1.natAbs d.2.natAbs))]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  have h1 : d.1.natAbs ^ 2 ≤ (max d.1.natAbs d.2.natAbs) ^ 2 :=
    Nat.pow_le_pow_left (le_max_left _ _) 2
  have h2 : d.2.natAbs ^ 2 ≤ (max d.1.natAbs d.2.natAbs) ^ 2 :=
    Nat.pow_le_pow_left (le_max_right _ _) 2
  have hsum : d.1.natAbs ^ 2 + d.2.natAbs ^ 2 ≤ 2 * (max d.1.natAbs d.2.natAbs) ^ 2 := by omega
  exact_mod_cast hsum

/-! ### Exact Plücker Determinant Identity & Cone-Line Divisor Bound (Section 4.4) -/

/-- Exact Plücker bilinear factorization for collinearity of `x`, `v₀ + k • e`, and `w₀ + m • f`:
    if `A = det(e, f)`, `B = det(e, w₀ - x)`, `C = det(v₀ - x, f)`, `D = det(v₀ - x, w₀ - x)`,
    then `det(v₀ - x + k e, w₀ - x + m f) = A k m + B k + C m + D`, and
    `(A k + C)(A m + B) - A * (A k m + B k + C m + D) = det(e, v₀ - x) * det(w₀ - x, f)`. -/
theorem plucker_bilinear_identity (e f dv dw : ℤ × ℤ) (k m : ℤ) :
    let A := det2 e f
    let B := det2 e dw
    let C := det2 dv f
    let D := det2 dv dw
    det2 (dv.1 + k * e.1, dv.2 + k * e.2) (dw.1 + m * f.1, dw.2 + m * f.2) =
      A * k * m + B * k + C * m + D ∧
    (A * k + C) * (A * m + B) - A * (A * k * m + B * k + C * m + D) =
      det2 e dv * det2 dw f := by
  dsimp only [det2]
  constructor <;> ring

/-- If `x`, `v₀ + k • e`, and `w₀ + m • f` are collinear with `A = det(e, f) ≠ 0`,
    then `(A k + C)` divides the nonzero Plücker integer `P = det(e, v₀ - x) * det(w₀ - x, f)`,
    and moreover `A * k + C` uniquely determines both `k` and `m`! -/
theorem plucker_factor_dvd (e f dv dw : ℤ × ℤ) (k m : ℤ)
    (hCol : det2 (dv.1 + k * e.1, dv.2 + k * e.2) (dw.1 + m * f.1, dw.2 + m * f.2) = 0) :
    let A := det2 e f
    let B := det2 e dw
    let C := det2 dv f
    (A * k + C) * (A * m + B) = det2 e dv * det2 dw f := by
  have ⟨h1, h2⟩ := plucker_bilinear_identity e f dv dw k m
  rw [h1] at hCol
  rw [hCol, mul_zero, sub_zero] at h2
  exact h2

/-- Divisor-counting upper bound on the number of integer solutions `(k, m)` to
    `det(dv + k e, dw + m f) = 0` when `e ∦ f` and `x ∉ L, L'`:
    at most `2 * |P|.divisors.card` solutions, where `P = det(e, dv) * det(dw, f) ≠ 0`! -/
theorem plucker_solutions_card_le (e f dv dw : ℤ × ℤ)
    (hA : det2 e f ≠ 0)
    (hP : det2 e dv * det2 dw f ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S,
      det2 (dv.1 + p.1 * e.1, dv.2 + p.1 * e.2) (dw.1 + p.2 * f.1, dw.2 + p.2 * f.2) = 0) :
    S.card ≤ 2 * (det2 e dv * det2 dw f).natAbs.divisors.card := by
  set A := det2 e f
  set B := det2 e dw
  set C := det2 dv f
  set P := det2 e dv * det2 dw f
  -- Map each solution (k, m) ∈ S to the pair (sign(A*k + C), |A*k + C|) ∈ Bool × P.natAbs.divisors
  let φ : ℤ × ℤ → Bool × ℕ := fun p => (decide (0 ≤ A * p.1 + C), (A * p.1 + C).natAbs)
  have hMap : ∀ p ∈ S, φ p ∈ (Finset.univ : Finset Bool) ×ˢ P.natAbs.divisors := by
    intro p hp
    have hfac : (A * p.1 + C) * (A * p.2 + B) = P := plucker_factor_dvd e f dv dw p.1 p.2 (hS p hp)
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hP⟩
    have hdvd : (A * p.1 + C) ∣ P := ⟨A * p.2 + B, hfac.symm⟩
    exact Int.natAbs_dvd_natAbs.mpr hdvd
  have hInj : Set.InjOn φ S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hfac₁ : (A * p₁.1 + C) * (A * p₁.2 + B) = P :=
      plucker_factor_dvd e f dv dw p₁.1 p₁.2 (hS p₁ hp₁)
    have hfac₂ : (A * p₂.1 + C) * (A * p₂.2 + B) = P :=
      plucker_factor_dvd e f dv dw p₂.1 p₂.2 (hS p₂ hp₂)
    have hSign : decide (0 ≤ A * p₁.1 + C) = decide (0 ≤ A * p₂.1 + C) :=
      congrArg Prod.fst heq
    have hAbs : (A * p₁.1 + C).natAbs = (A * p₂.1 + C).natAbs :=
      congrArg Prod.snd heq
    have hu : A * p₁.1 + C = A * p₂.1 + C := by
      rcases Int.natAbs_eq_natAbs_iff.mp hAbs with h | h
      · exact h
      · by_cases hpos : 0 ≤ A * p₁.1 + C
        · have hpos2 : 0 ≤ A * p₂.1 + C := by
            have : decide (0 ≤ A * p₂.1 + C) = true := hSign ▸ decide_eq_true hpos
            exact of_decide_eq_true this
          omega
        · have hneg2 : ¬ (0 ≤ A * p₂.1 + C) := by
            have : decide (0 ≤ A * p₂.1 + C) = false := hSign ▸ decide_eq_false hpos
            exact of_decide_eq_false this
          omega
    have hk : p₁.1 = p₂.1 := mul_left_cancel₀ hA (by linarith)
    have hu_ne : A * p₁.1 + C ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hfac₁; exact hP hfac₁.symm
    have hv : A * p₁.2 + B = A * p₂.2 + B := by
      rw [hu] at hfac₁
      exact mul_left_cancel₀ (hu ▸ hu_ne) (hfac₁.trans hfac₂.symm)
    have hm : p₁.2 = p₂.2 := mul_left_cancel₀ hA (by linarith)
    exact Prod.ext hk hm
  calc S.card
      = (S.image φ).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ P.natAbs.divisors).card := by
        apply Finset.card_le_card
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        exact hMap p hp
    _ = 2 * P.natAbs.divisors.card := by simp

end NoThreeInLine.Geometry
