import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Geometry.ConeAndFourCycle
import NoThreeInLine.DEM.BlaschkePetkantschin
import NoThreeInLine.DEM.Trend
import NoThreeInLine.Closure.ConcreteStkDischarge
import NoThreeInLine.Closure.ConcreteExtFullWiring
import NoThreeInLine.Closure.ConcreteConFullWiring

/-!
# Concrete `I_stk` Walsh–Fourier Character Energy, Cone Geometry & Composite `I_con`/`I_stk` Wiring (`ConcreteStkFullWiring`)

Completes the concrete mathematical wiring for **Theorem 7.1 / Section 7.2(4) (`I_stk`)**,
**Lemma 3.1 cone geometry**, and the **composite `I_con` / `I_stk` first-failure tails** directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Concrete Cone Geometry Bounds on `Fin n × Fin n` (`Geometry.lem_cone_low_intersect`, `Geometry.lem_cone_sum`)**:
   - `existsUnique_param_of_det2_zero`: unique integer line parameterization `z = v₀ + k • e` for primitive `e`;
   - `concrete_cone_low_card_le`: `|{z ∈ L ∩ [0, n)² : rPair u z ≤ R}| ≤ 2 * τ(|det2 (u - v₀) e|)` (`R < rEuclid e`);
   - `concrete_cone_high_sum_le`: `∑_{z ∈ L ∩ [0, n)², rPair u z > R} 1 / rPair u z ≤ τ(|det2 (u - v₀) e|) * (1/R + (4 ln n + 6) / rEuclid e)`;
   - `concrete_cone_weightSum_le`: weighted collinear-pair cone bound on `Fin n × Fin n`.
2. **Concrete `(ℤ/2ℤ)^D` Walsh–Fourier Characters on `Band1StateSig R0` (`band1Char`)**:
   - `band1Char_sq`, `band1Char_complex_normSq`, `band1Char_mul`;
   - `band1Char_orthog`, `band1Char_inversion`, `band1Char_parseval`: exact Walsh–Hadamard orthogonality,
     inversion, and Parseval identity on `Band1StateSig R0`;
   - `concrete_blaschke_petkantschin_band3`: direct instantiation of `DEM.discrete_blaschke_petkantschin_ge`
     for concrete lattice lines and `band1Char`;
   - `concrete_band3_creation_cancel_exact` & `concrete_band3_creation_cancel_char_exact`: direct bridge
     from `DEM.creation_cancel_TS_exact` / `DEM.creation_cancel_TS_char_exact` to `band3TripleCount` normalization.
3. **Unified Composite `I_stk` & `I_con` First-Failure Tails on `concretePaperSpecFull`**:
   - `concretePaperSpecFull_stk_composite_tail`: combines `concretePaperSpecFull_stk_tail_of_certParams`
     (stacking ensemble `E_stk`) and `concretePaperSpecFull_charEnergy_firstFailure_tail` (`2^D`-state character energy)
     into a single `rStk = orFailureRule rStkEns rChar`;
   - `concretePaperSpecFull_con_composite_tail`: combines `concretePaperSpecFull_frozenWindow_tail_of_rejAug`
     (Theorem 8.5 frozen rejection-sampling windows), `concretePaperSpecFull_conPost_tail_of_certParams`
     (post-activation `E_con` tracking), and `concretePaperSpecFull_econ_upperBarrier_tail` (Theorem 8.3
     three-term upper-barrier Freedman) into a single `rCon`!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process NoThreeInLine.Prob
open NoThreeInLine.Prob.FinProbSpace NoThreeInLine.DEM NoThreeInLine.Geometry

/-! ### 1. Concrete Lemma 3.1 Cone Geometry Bounds on `Fin n × Fin n` -/

/-- For any primitive vector `e` and point `v₀ : ℤ × ℤ`, every integer point `z : ℤ × ℤ`
    satisfying `det2 e (z - v₀) = 0` equals `v₀ + k • e` for a UNIQUE integer `k : ℤ`! -/
lemma existsUnique_param_of_det2_zero {e : ℤ × ℤ} (hPrim : IsPrimitiveVec e)
    (v₀ z : ℤ × ℤ) (hDet : det2 e (z.1 - v₀.1, z.2 - v₀.2) = 0) :
    ∃! k : ℤ, z.1 = v₀.1 + k * e.1 ∧ z.2 = v₀.2 + k * e.2 := by
  have hDet' : e.1 * (z.2 - v₀.2) = e.2 * (z.1 - v₀.1) := by
    unfold det2 at hDet; dsimp only at hDet; linarith
  by_cases he1 : e.1 = 0
  · have he2Abs : e.2.natAbs = 1 := by
      unfold IsPrimitiveVec at hPrim
      rw [he1, Int.natAbs_zero, Nat.gcd_zero_left] at hPrim
      exact hPrim
    have he2Ne : e.2 ≠ 0 := fun h => by rw [h] at he2Abs; simp at he2Abs
    have he2Sq : e.2 * e.2 = 1 := by
      have hSq : e.2 ^ 2 = (e.2.natAbs : ℤ) ^ 2 := (Int.natAbs_sq e.2).symm
      rw [he2Abs, sq] at hSq
      simpa using hSq
    have hMul0 : e.2 * (z.1 - v₀.1) = 0 := by rw [← hDet', he1, zero_mul]
    have hz1 : z.1 = v₀.1 := sub_eq_zero.mp ((mul_eq_zero.mp hMul0).resolve_left he2Ne)
    refine ⟨(z.2 - v₀.2) * e.2, ⟨by rw [he1, mul_zero, add_zero]; exact hz1, ?_⟩, ?_⟩
    · have : ((z.2 - v₀.2) * e.2) * e.2 = (z.2 - v₀.2) * (e.2 * e.2) := by ring
      rw [this, he2Sq, mul_one]; ring
    · intro k' ⟨_, hk2⟩
      have hSub : k' * e.2 = z.2 - v₀.2 := by linarith
      calc k' = k' * (e.2 * e.2) := by rw [he2Sq, mul_one]
        _ = (k' * e.2) * e.2 := by ring
        _ = (z.2 - v₀.2) * e.2 := by rw [hSub]
  · have hCop : IsCoprime e.1 e.2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hPrim
    have hdvd1 : e.1 ∣ (z.1 - v₀.1) := by
      have hMul : e.1 ∣ e.2 * (z.1 - v₀.1) := ⟨z.2 - v₀.2, hDet'.symm⟩
      exact hCop.dvd_of_dvd_mul_left hMul
    rcases hdvd1 with ⟨k, hk⟩
    refine ⟨k, ⟨by linarith, ?_⟩, ?_⟩
    · have hMul : e.1 * (z.2 - v₀.2) = e.1 * (k * e.2) := by
        rw [hDet', hk]; ring
      have hEq2 : z.2 - v₀.2 = k * e.2 := mul_left_cancel₀ he1 hMul
      linarith
    · intro k' ⟨hk1, _⟩
      have : k' * e.1 = k * e.1 := by linarith
      exact mul_right_cancel₀ he1 this

/-- Helper parameter map `lineParamOf e v₀ z` returning the integer `k` with `z = v₀ + k • e`. -/
noncomputable def lineParamOf (e v₀ z : ℤ × ℤ) : ℤ :=
  if h : ∃ k : ℤ, z.1 = v₀.1 + k * e.1 ∧ z.2 = v₀.2 + k * e.2 then Classical.choose h else 0

lemma lineParamOf_spec {e : ℤ × ℤ} (hPrim : IsPrimitiveVec e)
    (v₀ z : ℤ × ℤ) (hDet : det2 e (z.1 - v₀.1, z.2 - v₀.2) = 0) :
    z = (v₀.1 + lineParamOf e v₀ z * e.1, v₀.2 + lineParamOf e v₀ z * e.2) := by
  have hEx : ∃ k : ℤ, z.1 = v₀.1 + k * e.1 ∧ z.2 = v₀.2 + k * e.2 :=
    let ⟨k, hk, _⟩ := existsUnique_param_of_det2_zero hPrim v₀ z hDet; ⟨k, hk⟩
  have hSpec := Classical.choose_spec hEx
  unfold lineParamOf
  rw [dif_pos hEx]
  exact Prod.ext hSpec.1 hSpec.2

/-- **CONCRETE LEMMA 3.1 (ii) LOW-HEIGHT CONE INTERSECTION BOUND ON `Fin n × Fin n`**:
    For any `u : Fin n × Fin n` off a primitive lattice line `L = {z : det2 e (z - v₀) = 0}` with
    `R < rEuclid e`, the number of lattice points `z ∈ [0, n)² ∩ L` with `rPair u z ≤ R` is
    at most `2 * τ(|det2 (u - v₀) e|)`! -/
theorem concrete_cone_low_card_le {n : ℕ} (u : Fin n × Fin n) (v₀ e : ℤ × ℤ) (R : ℝ)
    (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e ≠ 0)
    (hR : R < rEuclid e) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
      det2 e ((z.1 : ℤ) - v₀.1, (z.2 : ℤ) - v₀.2) = 0 ∧
      rPair (Process.toZ u) (Process.toZ z) ≤ R).card ≤
    2 * (det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e).natAbs.divisors.card := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
    det2 e ((z.1 : ℤ) - v₀.1, (z.2 : ℤ) - v₀.2) = 0 ∧
    rPair (Process.toZ u) (Process.toZ z) ≤ R
  let K : Finset ℤ := S.image fun z => lineParamOf e v₀ (Process.toZ z)
  have hInj : Set.InjOn (fun z : Fin n × Fin n => lineParamOf e v₀ (Process.toZ z)) (S : Set (Fin n × Fin n)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hD1 := (Finset.mem_filter.mp hz₁).2.1
    have hD2 := (Finset.mem_filter.mp hz₂).2.1
    have hZ1 := lineParamOf_spec hPrim v₀ (Process.toZ z₁) hD1
    have hZ2 := lineParamOf_spec hPrim v₀ (Process.toZ z₂) hD2
    dsimp only at hEq
    have hZEq : Process.toZ z₁ = Process.toZ z₂ := by rw [hZ1, hZ2, hEq]
    exact toZ_injective hZEq
  have hCardEq : S.card = K.card := (Finset.card_image_of_injOn hInj).symm
  rw [hCardEq]
  refine lem_cone_low_intersect (Process.toZ u) v₀ e R hPrim hP₀ hR K ?_
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨z, hzS, rfl⟩
  have hzD := (Finset.mem_filter.mp hzS).2
  have hEqZ := lineParamOf_spec hPrim v₀ (Process.toZ z) hzD.1
  rw [← hEqZ]
  exact hzD.2

/-- **CONCRETE LEMMA 3.1 (i) HIGH-HEIGHT CONE SUM BOUND ON `Fin n × Fin n`**:
    For any `u : Fin n × Fin n` off a primitive lattice line `L = {z : det2 e (z - v₀) = 0}`,
    `R > 0`, and `1 ≤ n`:
    `∑_{z ∈ L ∩ [0, n)², rPair u z > R} 1 / rPair u z ≤ τ(|det2 (u - v₀) e|) * (1 / R + (4 ln n + 6) / rEuclid e)`! -/
theorem concrete_cone_high_sum_le {n : ℕ} (hn : 1 ≤ n) (u : Fin n × Fin n) (v₀ e : ℤ × ℤ) (R : ℝ)
    (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e ≠ 0)
    (hR : 0 < R) :
    (∑ z ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun z =>
        det2 e ((z.1 : ℤ) - v₀.1, (z.2 : ℤ) - v₀.2) = 0 ∧
        R < rPair (Process.toZ u) (Process.toZ z)),
      (1 : ℝ) / rPair (Process.toZ u) (Process.toZ z)) ≤
    ((det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e).natAbs.divisors.card : ℝ) *
      (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
    det2 e ((z.1 : ℤ) - v₀.1, (z.2 : ℤ) - v₀.2) = 0 ∧
    R < rPair (Process.toZ u) (Process.toZ z)
  let K : Finset ℤ := S.image fun z => lineParamOf e v₀ (Process.toZ z)
  have hInj : Set.InjOn (fun z : Fin n × Fin n => lineParamOf e v₀ (Process.toZ z)) (S : Set (Fin n × Fin n)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hD1 := (Finset.mem_filter.mp hz₁).2.1
    have hD2 := (Finset.mem_filter.mp hz₂).2.1
    have hZ1 := lineParamOf_spec hPrim v₀ (Process.toZ z₁) hD1
    have hZ2 := lineParamOf_spec hPrim v₀ (Process.toZ z₂) hD2
    dsimp only at hEq
    exact toZ_injective (by rw [hZ1, hZ2, hEq])
  have hSumEq :
      (∑ z ∈ S, (1 : ℝ) / rPair (Process.toZ u) (Process.toZ z)) =
      ∑ k ∈ K, (1 : ℝ) / rPair (Process.toZ u) (v₀.1 + k * e.1, v₀.2 + k * e.2) := by
    rw [Finset.sum_image (f := fun k => (1 : ℝ) / rPair (Process.toZ u) (v₀.1 + k * e.1, v₀.2 + k * e.2)) hInj]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hEqZ := lineParamOf_spec hPrim v₀ (Process.toZ z) (Finset.mem_filter.mp hz).2.1
    rw [← hEqZ]
  rw [hSumEq]
  refine lem_cone_sum n hn (Process.toZ u) v₀ e R hPrim hP₀ hR K ?_ ?_
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, hzS, rfl⟩
    have hEqZ := lineParamOf_spec hPrim v₀ (Process.toZ z) (Finset.mem_filter.mp hzS).2.1
    have h1 : v₀.1 + lineParamOf e v₀ (Process.toZ z) * e.1 = (z.1 : ℤ) := (congrArg Prod.fst hEqZ).symm
    have h2 : v₀.2 + lineParamOf e v₀ (Process.toZ z) * e.2 = (z.2 : ℤ) := (congrArg Prod.snd hEqZ).symm
    rw [h1, h2]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr z.1.2, Int.natCast_nonneg _, Int.ofNat_lt.mpr z.2.2⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, hzS, rfl⟩
    have hzD := (Finset.mem_filter.mp hzS).2
    have hEqZ := lineParamOf_spec hPrim v₀ (Process.toZ z) hzD.1
    rw [← hEqZ]
    exact hzD.2

/-- **CONCRETE WEIGHTED CONE REALIZATION BOUND ON `Fin n × Fin n`**:
    For any off-line point `u` and primitive line `L = {v₀ + k • e}` (`R > 0`, `1 ≤ n`), summing
    the collinear-pair weight `(C_pl / n)` over all `(z, p)` with `z ∈ L ∩ [0, n)²`, `rPair u z > R`,
    `p ≠ u`, `Collinear u z p` gives at most
    `2 √2 C_pl * τ(|det2 (u - v₀) e|) * (1 / R + (4 ln n + 6) / rEuclid e)`! -/
theorem concrete_cone_weightSum_le {n : ℕ} (hn : 1 ≤ n) (u : Fin n × Fin n) (v₀ e : ℤ × ℤ)
    {R C_pl : ℝ} (hPrim : IsPrimitiveVec e)
    (hP₀ : det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e ≠ 0)
    (hR : 0 < R) (hC0 : 0 ≤ C_pl) :
    let S_cone := (Finset.univ : Finset (Fin n × Fin n)).filter fun z =>
      det2 e ((z.1 : ℤ) - v₀.1, (z.2 : ℤ) - v₀.2) = 0 ∧ R < rPair (Process.toZ u) (Process.toZ z)
    (∑ z ∈ S_cone,
      ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ z) (Process.toZ p)),
        C_pl / (n : ℝ)) ≤
    2 * Real.sqrt 2 * C_pl *
      ((det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e).natAbs.divisors.card : ℝ) *
      (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e) := by
  intro S_cone
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEach : ∀ z ∈ S_cone,
      (∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p ≠ u ∧ Collinear (Process.toZ u) (Process.toZ z) (Process.toZ p)),
          C_pl / (n : ℝ)) ≤
        (2 * Real.sqrt 2 * C_pl) * ((1 : ℝ) / rPair (Process.toZ u) (Process.toZ z)) := by
    intro z hz
    have hGtR : R < rPair (Process.toZ u) (Process.toZ z) := (Finset.mem_filter.mp hz).2.2
    have huz : u ≠ z := by
      intro hEq; subst hEq
      have hZero : rPair (Process.toZ u) (Process.toZ u) = 0 := by
        unfold rPair primVec rEuclid normSq Process.toZ; simp
      linarith
    rw [Finset.sum_const, nsmul_eq_mul]
    have hC := card_collinear_offcenter_le_sqrt2_div_rPair huz
    have hMul := mul_le_mul_of_nonneg_right hC (div_nonneg hC0 hnPos.le)
    have hEq : (2 * Real.sqrt 2 * (n : ℝ) / rPair (Process.toZ u) (Process.toZ z)) * (C_pl / (n : ℝ)) =
        (2 * Real.sqrt 2 * C_pl) * ((1 : ℝ) / rPair (Process.toZ u) (Process.toZ z)) := by
      field_simp [hnPos.ne']
    exact hMul.trans_eq hEq
  calc _ ≤ ∑ z ∈ S_cone, (2 * Real.sqrt 2 * C_pl) * ((1 : ℝ) / rPair (Process.toZ u) (Process.toZ z)) :=
          Finset.sum_le_sum hEach
    _ = (2 * Real.sqrt 2 * C_pl) * ∑ z ∈ S_cone, (1 : ℝ) / rPair (Process.toZ u) (Process.toZ z) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.sqrt 2 * C_pl) *
          (((det2 ((u.1 : ℤ) - v₀.1, (u.2 : ℤ) - v₀.2) e).natAbs.divisors.card : ℝ) *
            (1 / R + (4 * Real.log (n : ℝ) + 6) / rEuclid e)) :=
          mul_le_mul_of_nonneg_left (concrete_cone_high_sum_le hn u v₀ e R hPrim hP₀ hR) (by positivity)
    _ = _ := by ring

/-! ### 2. Concrete `(ℤ/2ℤ)^D` Walsh–Fourier Characters, Blaschke–Petkantschin & Creation Cancellation -/

/-- Exact real-valued `{±1}` Walsh–Fourier character on `Band1StateSig R0 = PaperBand1DirIdx R0 → Bool`. -/
noncomputable def band1Char {R0 : ℕ} (χ : PaperBand1DirIdx R0 → Bool) (σ : Band1StateSig R0) : ℝ :=
  ∏ d : PaperBand1DirIdx R0, if χ d = true ∧ σ d = true then (-1 : ℝ) else 1

lemma band1Char_sq {R0 : ℕ} (χ : PaperBand1DirIdx R0 → Bool) (σ : Band1StateSig R0) :
    (band1Char χ σ) ^ 2 = 1 := by
  unfold band1Char
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun d _ => by split_ifs <;> norm_num

lemma band1Char_complex_normSq {R0 : ℕ} (χ : PaperBand1DirIdx R0 → Bool) (σ : Band1StateSig R0) :
    Complex.normSq (band1Char χ σ : ℂ) = 1 := by
  rw [Complex.normSq_ofReal, ← sq, band1Char_sq]

lemma band1Char_mul {R0 : ℕ} (χ₁ χ₂ : PaperBand1DirIdx R0 → Bool) (σ : Band1StateSig R0) :
    band1Char χ₁ σ * band1Char χ₂ σ = band1Char (fun d => xor (χ₁ d) (χ₂ d)) σ := by
  unfold band1Char
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  cases h1 : χ₁ d <;> cases h2 : χ₂ d <;> cases h3 : σ d <;> simp [h1, h2, h3]

/-- **EXACT WALSH–HADAMARD ORTHOGONALITY ON `Band1StateSig R0`**:
    `∑ σ, band1Char χ₁ σ * band1Char χ₂ σ = if χ₁ = χ₂ then |Band1StateSig R0| else 0`! -/
theorem band1Char_orthog {R0 : ℕ} (χ₁ χ₂ : PaperBand1DirIdx R0 → Bool) :
    (∑ σ : Band1StateSig R0, band1Char χ₁ σ * band1Char χ₂ σ) =
      if χ₁ = χ₂ then (Fintype.card (Band1StateSig R0) : ℝ) else 0 := by
  by_cases hEq : χ₁ = χ₂
  · subst hEq
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have h1 : ∀ σ : Band1StateSig R0, band1Char χ₁ σ * band1Char χ₁ σ = 1 := fun σ => by
      rw [← sq, band1Char_sq]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hEq]
    simp_rw [band1Char_mul]
    let χ : PaperBand1DirIdx R0 → Bool := fun d => xor (χ₁ d) (χ₂ d)
    have hNonTriv : ∃ d₀ : PaperBand1DirIdx R0, χ d₀ = true := by
      by_contra hAll; push Not at hAll
      apply hEq; funext d
      have hF := hAll d
      dsimp only [χ] at hF
      cases h1 : χ₁ d <;> cases h2 : χ₂ d <;> simp [h1, h2] at hF ⊢
    rcases hNonTriv with ⟨d₀, hd₀⟩
    -- Factor `∑ σ : Band1StateSig R0, ∏ d, f d (σ d) = ∏ d, ∑ b : Bool, f d b`!
    have hProdSum :
        (∑ σ : Band1StateSig R0, band1Char χ σ) =
        ∏ d : PaperBand1DirIdx R0, ∑ b : Bool, (if χ d = true ∧ b = true then (-1 : ℝ) else 1) := by
      unfold band1Char
      exact (Fintype.prod_sum (fun d b => if χ d = true ∧ b = true then (-1 : ℝ) else 1)).symm
    rw [hProdSum]
    refine Finset.prod_eq_zero (Finset.mem_univ d₀) ?_
    rw [Fintype.sum_bool, hd₀]
    norm_num

/-- **EXACT WALSH–HADAMARD PARSEVAL IDENTITY ON `Band1StateSig R0`**:
    `∑ χ, (∑ σ, band1Char χ σ * f σ)² = |Band1StateSig R0| * ∑ σ, (f σ)²`! -/
theorem band1Char_parseval {R0 : ℕ} (f : Band1StateSig R0 → ℝ) :
    (∑ χ : PaperBand1DirIdx R0 → Bool, (∑ σ : Band1StateSig R0, band1Char χ σ * f σ) ^ 2) =
      (Fintype.card (Band1StateSig R0) : ℝ) * ∑ σ : Band1StateSig R0, (f σ) ^ 2 := by
  have hExpand : ∀ χ : PaperBand1DirIdx R0 → Bool,
      (∑ σ : Band1StateSig R0, band1Char χ σ * f σ) ^ 2 =
      ∑ σ₁ : Band1StateSig R0, ∑ σ₂ : Band1StateSig R0,
        (band1Char χ σ₁ * band1Char χ σ₂) * (f σ₁ * f σ₂) := fun χ => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => by ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  have hSwap2 : ∀ σ₁ : Band1StateSig R0,
      (∑ χ : PaperBand1DirIdx R0 → Bool, ∑ σ₂ : Band1StateSig R0,
        (band1Char χ σ₁ * band1Char χ σ₂) * (f σ₁ * f σ₂)) =
      ∑ σ₂ : Band1StateSig R0,
        (∑ χ : PaperBand1DirIdx R0 → Bool, band1Char χ σ₁ * band1Char χ σ₂) * (f σ₁ * f σ₂) := fun σ₁ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₂ _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hSwap2]
  have hSymm : ∀ (χ σ : PaperBand1DirIdx R0 → Bool), band1Char χ σ = band1Char σ χ := fun χ σ => by
    unfold band1Char; refine Finset.prod_congr rfl fun d _ => by
      cases h1 : χ d <;> cases h2 : σ d <;> simp
  have hOrthS : ∀ σ₁ σ₂ : Band1StateSig R0,
      (∑ χ : PaperBand1DirIdx R0 → Bool, band1Char χ σ₁ * band1Char χ σ₂) =
      if σ₁ = σ₂ then (Fintype.card (Band1StateSig R0) : ℝ) else 0 := fun σ₁ σ₂ => by
    simp_rw [hSymm _ σ₁, hSymm _ σ₂]
    exact band1Char_orthog σ₁ σ₂
  simp_rw [hOrthS]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.sum_eq_single σ₁]
  · simp [sq]
  · intro σ₂ _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ σ₁)).elim

/-- Concrete `2^D`-state Walsh–Fourier mode projection of open sites in subset `A`! -/
noncomputable def concreteCharOpenMode {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (χ : PaperBand1DirIdx R0 → Bool) : ℝ :=
  ∑ σ : Band1StateSig R0, band1Char χ σ * ((stateLabeledOpenSet st A σ).card : ℝ)

/-- Concrete weighted stage-wise `L²` character energy over a finite cell set `Cells`! -/
noncomputable def concreteCharEnergy {n R0 : ℕ} {ι : Type*}
    (Cells : Finset ι) (cellPts : ι → Finset (Fin n × Fin n))
    (w_c : ι → ℝ) (refMode : ι → (PaperBand1DirIdx R0 → Bool) → ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (χ : PaperBand1DirIdx R0 → Bool) : ℝ :=
  ∑ c ∈ Cells, w_c c * (concreteCharOpenMode st (cellPts c) χ - refMode c χ) ^ 2

/-- **CONCRETE DISCRETE BLASCHKE–PETKANTSCHIN LOWER BOUND FOR BAND-3 CHARACTER MODES**:
    Directly instantiates `DEM.discrete_blaschke_petkantschin_ge` on `Fin n × Fin n` with
    unit-modulus Walsh–Fourier character `z ↦ (band1Char χ (sigOf z) : ℂ)` and nonnegative
    lattice-line weights `w L ≥ 0`! -/
theorem concrete_blaschke_petkantschin_band3 {n R0 : ℕ} {β : Type*} [DecidableEq β]
    (P : Finset (Fin n × Fin n)) (Lines : Finset β)
    (inc : (Fin n × Fin n) → β → Prop) [∀ z L, Decidable (inc z L)]
    (w : β → ℝ) (hw : ∀ L ∈ Lines, 0 ≤ w L)
    (F : (Fin n × Fin n) → ℝ)
    (sigOf : (Fin n × Fin n) → Band1StateSig R0)
    (χ : PaperBand1DirIdx R0 → Bool) :
    -(∑ z ∈ P, (F z) ^ 2 * ∑ L ∈ Lines, if inc z L then w L else 0) ≤
    ∑ z₂ ∈ P, ∑ z₃ ∈ P,
      if z₂ = z₃ then 0
      else F z₂ * F z₃ * (band1Char χ (sigOf z₃) * band1Char χ (sigOf z₂)) *
        ∑ L ∈ Lines, if inc z₂ L ∧ inc z₃ L then w L else 0 := by
  have hBase := discrete_blaschke_petkantschin_ge P Lines inc w F
    (fun z => (band1Char χ (sigOf z) : ℂ)) hw
    (fun z _ => band1Char_complex_normSq χ (sigOf z))
  have hReEq : ∀ z₂ z₃ : Fin n × Fin n,
      ((band1Char χ (sigOf z₃) : ℂ) * starRingEnd ℂ (band1Char χ (sigOf z₂) : ℂ)).re =
      band1Char χ (sigOf z₃) * band1Char χ (sigOf z₂) := fun z₂ z₃ => by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [hReEq] using hBase

/-- **CONCRETE ZERO-LEAKAGE BAND-3 CREATION CANCELLATION (`χ = 1`, `DEM.creation_cancel_TS_exact`)**:
    Wires `DEM.creation_cancel_TS_exact` directly to `pCell j C₁ / |V_k(C₁)|` normalization! -/
theorem concrete_band3_creation_cancel_exact {n : ℕ} {C L_idx ι₁ ι₂ : Type*}
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx) (C₁ : C)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (N0_glo q1 q2 q3 T3 DQ3 : ℝ) (T1 DQ1 : ι₁ → ℝ) (T2 DQ2 : ι₂ → ℝ) :
    let pC1 := spec.pCell j C₁
    let QkC1 := ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    (pC1 / QkC1) * (N0_glo * q1 + ∑ b1 ∈ S₁, T1 b1 * DQ1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * DQ3 * q2 + ∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q3) =
    (pC1 / QkC1) * (
      N0_glo * q1 * q2 * q3 +
      T3 * DQ3 * q1 * q2 +
      (∑ b2 ∈ S₂, T2 b2 * DQ2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, T1 b1 * DQ1 b1 * q2 * q3)) :=
  creation_cancel_TS_exact S₁ S₂ (spec.pCell j C₁) ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    N0_glo q1 q2 q3 T3 DQ3 T1 DQ1 T2 DQ2

/-- **CONCRETE ZERO-LEAKAGE BAND-3 CHARACTER CREATION CANCELLATION (`χ ≠ 1`, `DEM.creation_cancel_TS_char_exact`)**. -/
theorem concrete_band3_creation_cancel_char_exact {n : ℕ} {C L_idx ι₁ ι₂ : Type*}
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st : FullProcessState n L_idx) (C₁ : C)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (q1 q2 q3 T3 Qhat3 : ℝ) (ReT1 Qhat1 : ι₁ → ℝ) (ReT2 Qhat2 : ι₂ → ℝ) :
    let pC1 := spec.pCell j C₁
    let QkC1 := ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    (pC1 / QkC1) * (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1) * q2 * q3 +
    (pC1 * q1 / QkC1) * (T3 * Qhat3 * q2 + ∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q3) =
    (pC1 / QkC1) * (
      T3 * Qhat3 * q1 * q2 +
      (∑ b2 ∈ S₂, ReT2 b2 * Qhat2 b2 * q1 * q3) +
      (∑ b1 ∈ S₁, ReT1 b1 * Qhat1 b1 * q2 * q3)) :=
  creation_cancel_TS_char_exact S₁ S₂ (spec.pCell j C₁) ((st.openSet ∩ spec.cellPts C₁).card : ℝ)
    q1 q2 q3 T3 Qhat3 ReT1 Qhat1 ReT2 Qhat2

/-! ### 3. Unified Composite `I_stk` & `I_con` First-Failure Tails on `concretePaperSpecFull` -/

/-- **UNIFIED COMPOSITE `I_stk` FIRST-FAILURE TAIL (`rStk = orFailureRule rStkEns rChar`)**:
    Combines `concretePaperSpecFull_stk_tail_of_certParams` (stacking ensemble `E_stk`) and
    `concretePaperSpecFull_charEnergy_firstFailure_tail` (`2^D`-state character energy `Z_{χ, s'}`)
    into ONE first-failure probability bound against ANY global stopping rule `rStop`! -/
theorem concretePaperSpecFull_stk_composite_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0 : 1 ≤ R0) (C0 uMax eta1 Cgeo : ℝ)
    (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    -- Part A: Stacking ensemble `E_stk`
    {ι_stk : Type*} [Fintype ι_stk]
    (Z_stk : ι_stk → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0_stk : ∀ r : ι_stk, ∀ pref0, Z_stk r 0 pref0 = 0)
    (eV oV s1V : ι_stk → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r, oV r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (fV gV Ψ'_stk ln_n θLogDeriv rem : ι_stk → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ω ≤
      (-(0.96 * p.c0 - 2 * q.KC / (q.Bstk : ℝ)) * Ψ'_stk r j ω * ln_n r j ω * fV r j ω +
        (((oV r : ℝ) + 8 * q.KC * Real.exp q.K1 * q.Cstate / (q.Bstk : ℝ) + 0.5) *
            Ψ'_stk r j ω * ln_n r j ω
          - 2 * θLogDeriv r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem r j ω))
    (hTrendHyp : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ'_stk r j ω ∧ Ψ'_stk r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n r j ω ∧ 0 ≤ θLogDeriv r j ω ∧
      rem r j ω ≤ 0.50 * p.c0 * Ψ'_stk r j ω * ln_n r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n r j ω ≤ θLogDeriv r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.20 * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam_stk V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow) (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam_stk = c_lam * gv) (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow) (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapStk : ∀ r : ι_stk, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_stk r (j + 1) ω - liftPrefixProc Z_stk r j ω ≤ M_step)
    (hQuadStk : ∀ r : ι_stk, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_stk r (j + 1) ω' - liftPrefixProc Z_stk r j ω') ^ 2) ω
        else 0) ≤ V_max)
    -- Part B: `2^D`-state character energy `Z_{χ, s'}`
    {ι_char : Type*} [Fintype ι_char]
    (Z_char : ι_char → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0_char : ∀ r : ι_char, ∀ pref0, Z_char r 0 pref0 = 0)
    (c0 CM Cfl Crho cS cQ L : ℝ)
    (hc0 : 0 < c0) (hCMp : 0 < CM) (hRatioCM : 1 ≤ 4 * CM / c0)
    (hCfl : 0 < Cfl) (hCrho : 0 < Crho) (hcS : 0 < cS) (hcQ : 0 < cQ) (hL : 0 < L)
    (stageOf : ι_char → ℕ)
    (ePow Ψ'_ch drift_mig drift_S drift_rho drift_rem barrier_inc :
      ι_char → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hEnergyDecomp : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_char r (j + 1) ω' - liftPrefixProc Z_char r j ω') ω ≤
      drift_mig r j ω + drift_S r j ω + drift_rho r j ω + drift_rem r j ω - barrier_inc r j ω)
    (hEnergyHyp : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let Φ := PhiStage c0 CM Cfl Crho cS cQ L (ePow r j ω) (stageOf r)
      0 < ePow r j ω ∧ 1 ≤ Ψ'_ch r j ω ∧
      drift_mig r j ω ≤ 0.5 * c0 * Ψ'_ch r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      drift_S r j ω ≤ 2 * Cfl * cS * ePow r j ω * Ψ'_ch r j ω * (L ^ 2 / (n : ℝ)) * Φ ∧
      drift_rho r j ω ≤ 2 * (Crho / c0) * cQ * ePow r j ω * (1 / (n : ℝ)) * Φ ∧
      drift_rem r j ω ≤ 0.4 * c0 * Ψ'_ch r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ∧
      2.4 * c0 * Ψ'_ch r j ω * (L ^ 2 / (n : ℝ)) * Φ ^ 2 ≤ barrier_inc r j ω)
    {c_χ C_Vc C_Mc PhiSq n_pow_c lam_ch V_max_c M_step_c : ℝ}
    (hcχ : 0 < c_χ) (hCVc : 0 ≤ C_Vc) (hCMc : 0 ≤ C_Mc) (hDenCc : 0 < C_Vc + C_Mc * c_χ / 3)
    (hPhi : 0 < PhiSq) (hnpc : 0 < n_pow_c) (hMpos_c : 0 < M_step_c) (hVpos_c : 0 < V_max_c)
    (hLamEq_c : lam_ch = c_χ * PhiSq)
    (hVLe_c : V_max_c ≤ C_Vc * PhiSq ^ 2 / n_pow_c)
    (hMLe_c : M_step_c ≤ C_Mc * PhiSq / n_pow_c)
    (hCapChar : ∀ r : ι_char, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_char r (j + 1) ω - liftPrefixProc Z_char r j ω ≤ M_step_c)
    (hQuadChar : ∀ r : ι_char, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_char r (j + 1) ω' - liftPrefixProc Z_char r j ω') ^ 2) ω
        else 0) ≤ V_max_c) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let rStk := orFailureRule (ruleBarrierExceed Z_stk lam_stk) (ruleBarrierExceed Z_char lam_ch)
    let R_stk := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    let R_ch := (c_χ ^ 2 / (2 * (C_Vc + C_Mc * c_χ / 3))) * n_pow_c
    μ.probOf (fun ω => prefixStop rStk ω ≤ N ∧ prefixStop rStk ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_stk : ℝ) * Real.exp (-R_stk) +
      (Fintype.card ι_char : ℝ) * Real.exp (-R_ch) := by
  intro spec μ rStk R_stk R_ch
  have h1 := concretePaperSpecFull_stk_tail_of_certParams hn R0 M_dir RB2 hR0 C0 uMax eta1 Cgeo hCgeo
    rStop Z_stk hZ0_stk eV oV s1V hES hO fV gV Ψ'_stk ln_n θLogDeriv rem hTrendDecomp hTrendHyp
    hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapStk hQuadStk
  have h2 := concretePaperSpecFull_charEnergy_firstFailure_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop Z_char hZ0_char c0 CM Cfl Crho cS cQ L hc0 hCMp hRatioCM hCfl hCrho hcS hcQ hL
    stageOf ePow Ψ'_ch drift_mig drift_S drift_rho drift_rem barrier_inc hEnergyDecomp hEnergyHyp
    hcχ hCVc hCMc hDenCc hPhi hnpc hMpos_c hVpos_c hLamEq_c hVLe_c hMLe_c hCapChar hQuadChar
  exact le_trans
    (probOf_prefixStop_or_firstFailure_le μ (ruleBarrierExceed Z_stk lam_stk) (ruleBarrierExceed Z_char lam_ch) rStop)
    (add_le_add h1 h2)

/-- **UNIFIED COMPOSITE `I_con` FIRST-FAILURE TAIL**:
    Combines:
    1. `rWin` (Theorem 8.5 frozen rejection-sampling activation windows via `concretePaperSpecFull_frozenWindow_tail_of_rejAug`),
    2. `rPost` (post-activation `E_con` tracking via `concretePaperSpecFull_conPost_tail_of_certParams`), and
    3. `rUp` (Theorem 8.3 three-term upper-barrier Freedman via `concretePaperSpecFull_econ_upperBarrier_tail`)
    into ONE composite `rCon = orFailureRule rWin (orFailureRule rPost rUp)`! -/
theorem concretePaperSpecFull_con_composite_tail
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (hR0 : 1 ≤ R0) (C0 uMax eta1 Cgeo : ℝ)
    (hCgeo : 1 ≤ Cgeo)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N)
    -- Part 1: Frozen rejection-sampling activation windows (`rWin`)
    {ι_win : Type*} [Fintype ι_win]
    (k₀ k₁ : ι_win → Fin (N + 1)) (hkLt : ∀ r : ι_win, k₀ r < k₁ r)
    (V_pref : (r : ι_win) → (Fin ((k₁ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (v_ref : ι_win → ℝ)
    (R_rej : ℕ) {ρ_min : ℝ} (hρ0 : 0 ≤ ρ_min) (hρ1 : ρ_min ≤ 1)
    {W_max : ℕ} (hWinLen : ∀ r : ι_win, (k₁ r).1 - (k₀ r).1 ≤ W_max)
    {N_hi N_lo K_loss d : ℕ} {lam_kv p_grid : ℝ}
    (hLamKv : 1 ≤ lam_kv) (hpGrid0 : 0 ≤ p_grid)
    (ε_mean ε_exc ε_D dev : ι_win → ℝ)
    (hRejCoupling : ∀ (r : ι_win)
      (pref₀ : Fin ((k₀ r).1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      (∀ j : Fin (N + 1), (hj : j ≤ k₀ r) →
        ¬ rStop j (fun i => pref₀ ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) (Fin.le_iff_val_le_val.mp hj))⟩)) →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st₀ := pref₀ (Fin.last (k₀ r).1)
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      let m₁ := (k₁ r).1 - (k₀ r).1
      let mFull := N - (k₀ r).1
      let GoodDens : ℕ → FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun t st =>
        st.aborted = false ∧ st.openSet ⊆ st₀.openSet ∧
        ∀ c ∈ spec.A_cur ((k₀ r).1 + t),
          (st.openSet ∩ spec.cellPts c).card ≠ 0 ∧
          ρ_min * ((st₀.openSet ∩ spec.cellPts c).card : ℝ) ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)
      ∀ (_hPos : 0 < prefixFiberProb μ (k₀ r) pref₀),
        ∃ (Ω_coup : Type) (_ : Fintype Ω_coup) (μ_coup : FinProbSpace Ω_coup)
          (π_aug : Ω_coup → (Fin (mFull + 1) → RejAugState n (PaperBand1LineIdx n R0)))
          (FailGrid : Ω_coup → Prop)
          (p_hi : Fin N_hi → ℝ) (hphi0 : ∀ i, 0 ≤ p_hi i) (hphi1 : ∀ i, p_hi i ≤ 1)
          (p_lo : Fin N_lo → ℝ) (hplo0 : ∀ i, 0 ≤ p_lo i) (hplo1 : ∀ i, p_lo i ≤ 1)
          (π_hi : Ω_coup → (Fin N_hi → Bool))
          (π_lo : Ω_coup → (Fin N_lo → Bool))
          (H_hi : Fin 3 → Finset (Finset (Fin N_hi))) (w_hi : Fin 3 → Finset (Fin N_hi) → ℝ)
          (H_lo : Fin (K_loss + 1) → Finset (Finset (Fin N_lo))) (w_lo : Fin (K_loss + 1) → Finset (Fin N_lo) → ℝ)
          (E_hi E'_hi : Fin 3 → ℝ) (E_lo E'_lo : Fin (K_loss + 1) → ℝ),
          let π_traj : Ω_coup → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :=
            fun ω_c => gluePrefixSuffix (k₀ r) pref₀ (fun i => (π_aug ω_c i).st)
          (∀ E, μ_coup.probOf (fun ω_c => E (π_aug ω_c)) =
            (markovPathSpace (rejAugKernel spec st₀ R_rej (k₀ r).1) (initRejAugState st₀) mFull).probOf E) ∧
          μ_coup.probOf FailGrid ≤ p_grid ∧
          (∀ E, μ_coup.probOf (fun ω_c => E (π_hi ω_c)) = (bernProdSpace p_hi hphi0 hphi1).probOf E) ∧
          (∀ E, μ_coup.probOf (fun ω_c => E (π_lo ω_c)) = (bernProdSpace p_lo hplo0 hplo1).probOf E) ∧
          (∀ j, ∀ e ∈ H_hi j, 0 ≤ w_hi j e) ∧ (∀ j, ∀ e ∈ H_hi j, e.card ≤ d) ∧
          (∀ j, ∀ e ∈ H_lo j, 0 ≤ w_lo j e) ∧ (∀ j, ∀ e ∈ H_lo j, e.card ≤ d) ∧
          (∀ j, 0 ≤ E'_hi j) ∧ (∀ j, E'_hi j ≤ E_hi j) ∧
          (∀ j, 0 ≤ E'_lo j) ∧ (∀ j, E'_lo j ≤ E_lo j) ∧
          (∀ j, partialExpect p_hi (H_hi j) (w_hi j) ∅ ≤ E_hi j) ∧
          (∀ j, ∀ A : Finset (Fin N_hi), A.Nonempty → partialExpect p_hi (H_hi j) (w_hi j) A ≤ E'_hi j) ∧
          (∀ j, partialExpect p_lo (H_lo j) (w_lo j) ∅ ≤ E_lo j) ∧
          (∀ j, ∀ A : Finset (Fin N_lo), A.Nonempty → partialExpect p_lo (H_lo j) (w_lo j) A ≤ E'_lo j) ∧
          (∀ j, kvConst d * Real.sqrt (E_hi j * E'_hi j) * lam_kv ^ d ≤ dev r) ∧
          (∀ j, kvConst d * Real.sqrt (E_lo j * E'_lo j) * lam_kv ^ d ≤ dev r) ∧
          (|((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 0) (w_hi 0))) - v_ref r| ≤ ε_mean r) ∧
          ((bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 1) (w_hi 1)) +
           (bernProdSpace p_hi hphi0 hphi1).expect (hypergraphPoly (H_hi 2) (w_hi 2)) ≤ ε_exc r) ∧
          (|((bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo 0) (w_lo 0))) - v_ref r| ≤ ε_mean r) ∧
          ((∑ j : Fin K_loss,
            (bernProdSpace p_lo hplo0 hplo1).expect (hypergraphPoly (H_lo j.succ) (w_lo j.succ))) ≤ ε_D r) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) →
            ∀ t : Fin m₁, GoodDens t.1 (π_aug ω_c ⟨t.1, by have := (k₁ r).2; omega⟩).st) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailGrid ω_c →
            (π_aug ω_c ⟨m₁, by have := (k₁ r).2; omega⟩).anyExhaust = false →
            V_pref r (pathPrefix (π_traj ω_c) (k₁ r)) ≤
              hypergraphPoly (H_hi 0) (w_hi 0) (π_hi ω_c) +
              hypergraphPoly (H_hi 1) (w_hi 1) (π_hi ω_c) +
              hypergraphPoly (H_hi 2) (w_hi 2) (π_hi ω_c)) ∧
          (∀ ω_c, (k₁ r).1 ≤ prefixStop rStop (π_traj ω_c) → ¬ FailGrid ω_c →
            (π_aug ω_c ⟨m₁, by have := (k₁ r).2; omega⟩).anyExhaust = false →
            hypergraphPoly (H_lo 0) (w_lo 0) (π_lo ω_c) -
              (∑ j : Fin K_loss, hypergraphPoly (H_lo j.succ) (w_lo j.succ) (π_lo ω_c)) ≤
              V_pref r (pathPrefix (π_traj ω_c) (k₁ r))))
    -- Part 2: Post-activation `E_con` supermartingale (`rPost`)
    {ι_post : Type*} [Fintype ι_post]
    (Z_post : ι_post → (k : Fin (N + 1)) →
      (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hZ0_post : ∀ r : ι_post, ∀ pref0, Z_post r 0 pref0 = 0)
    (eV oV s1V : ι_post → ℕ)
    (hES : ∀ r, eV r + s1V r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (hO : ∀ r, oV r ≤ (paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo).Mfac)
    (PV : ι_post → ℝ) (hPV : ∀ r, 0 < PV r)
    (fV gV Ψ'_p ln_n_p θLogDeriv_p rem_p : ι_post → ℕ →
      (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ)
    (hTrendDecomp_p : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' => liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ω ≤
      (-(PV r * p.c0) * Ψ'_p r j ω * ln_n_p r j ω * fV r j ω +
        (((oV r : ℝ) + 1) * Ψ'_p r j ω * ln_n_p r j ω
          - 2 * θLogDeriv_p r j ω
          - (2 * q.K2 - 2 * (s1V r : ℝ) * p.Cdir)
          + 2 * ((eV r : ℝ) * q.Cstate * p.uMax + (s1V r : ℝ) * p.Cdir)) * gV r j ω +
        rem_p r j ω))
    (hTrendHyp_p : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      let p := certScheduleBase
      let q := paperDEMParams hn R0 M_dir hR0 Cgeo hCgeo
      0 ≤ fV r j ω ∧ 0 ≤ gV r j ω ∧ 1 ≤ Ψ'_p r j ω ∧ Ψ'_p r j ω ≤ p.maxPsiDeriv ∧
      1 ≤ ln_n_p r j ω ∧ 0 ≤ θLogDeriv_p r j ω ∧
      rem_p r j ω ≤ 0.60 * PV r * p.c0 * Ψ'_p r j ω * ln_n_p r j ω * fV r j ω ∧
      (20 * (q.Mfac : ℝ) * (p.maxPsiDeriv + p.uMax + p.Cdir) * ln_n_p r j ω ≤ θLogDeriv_p r j ω ∨
       ((oV r : ℝ) + 1) * gV r j ω ≤ 0.25 * PV r * p.c0 * fV r j ω))
    {c_lam C_V C_M gv n_pow lam_post V_max M_step : ℝ}
    (hcLam : 0 < c_lam) (hCV : 0 ≤ C_V) (hCM : 0 ≤ C_M) (hDenC : 0 < C_V + C_M * c_lam / 3)
    (hgv : 0 < gv) (hnp : 0 < n_pow) (hMpos : 0 < M_step) (hVpos : 0 < V_max)
    (hLamEq : lam_post = c_lam * gv) (hVLe : V_max ≤ C_V * gv ^ 2 / n_pow) (hMLe : M_step ≤ C_M * gv / n_pow)
    (hCapPost : ∀ r : ι_post, ∀ j < N, ∀ ω, j < prefixStop rStop ω →
      liftPrefixProc Z_post r (j + 1) ω - liftPrefixProc Z_post r j ω ≤ M_step)
    (hQuadPost : ∀ r : ι_post, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j
            (fun ω' => (liftPrefixProc Z_post r (j + 1) ω' - liftPrefixProc Z_post r j ω') ^ 2) ω
        else 0) ≤ V_max)
    -- Part 3: Three-term upper-barrier `E_con^+` (`rUp`)
    {ι_up F_up : Type*} [Fintype ι_up]
    (U_up : ι_up → Finset F_up) (w_up : ι_up → F_up → ℝ) (hw_up : ∀ r, ∀ f ∈ U_up r, 0 ≤ w_up r f)
    (plOf_up opOf_up : ι_up → F_up → Finset (Fin n × Fin n))
    (B_up : ι_up → ℕ → ℝ)
    (hZ0_up : ∀ r : ι_up, ∀ pref0 : Fin 1 → FullProcessState n (PaperBand1LineIdx n R0),
      weightedRealizationCount (U_up r) (w_up r) (plOf_up r) (opOf_up r) (pref0 0) - B_up r 0 = 0)
    {B_in B_comp ν_in ν_comp ν_out lam_up R_up : ℝ}
    (hB_in0 : 0 ≤ B_in) (hB_comp0 : 0 ≤ B_comp)
    (hBpos : 0 < B_in + B_comp) (hνPos : 0 < 3 * (ν_in + ν_comp + ν_out)) (hLamUpPos : 0 < lam_up)
    (hRatioUp : R_up * (2 * (3 * (ν_in + ν_comp + ν_out) + (B_in + B_comp) * lam_up / 3)) ≤ lam_up ^ 2)
    (hInCapUp : ∀ r : ι_up, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω →
      (∑ f ∈ U_up r,
        if ¬ (plOf_up r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
              opOf_up r f ⊆ (ω ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
            (plOf_up r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
              opOf_up r f ⊆ (ω ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
        then w_up r f else 0) ≤ B_in)
    (hCompCapUp : ∀ r : ι_up, ∀ j < N, |B_up r (j + 1) - B_up r j| ≤ B_comp)
    (hSuperUp : ∀ r : ι_up, ∀ (j : ℕ) (hj : j < N),
      ∀ ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0),
      j < prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      μ.condExp (pathFiltration _ N) j
        (fun ω' =>
          (weightedRealizationCount (U_up r) (w_up r) (plOf_up r) (opOf_up r) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - B_up r (j + 1)) -
          (weightedRealizationCount (U_up r) (w_up r) (plOf_up r) (opOf_up r) (ω' ⟨j, Nat.lt_succ_of_lt hj⟩) - B_up r j)) ω ≤ 0)
    (hQuadInUp : ∀ r : ι_up, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U_up r,
                if ¬ (plOf_up r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                      opOf_up r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                    (plOf_up r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                      opOf_up r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w_up r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_in)
    (hQuadCompUp : ∀ r : ι_up, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun _ => (B_up r (j + 1) - B_up r j) ^ 2) ω else 0) ≤ ν_comp)
    (hQuadOutUp : ∀ r : ι_up, ∀ k ≤ N, ∀ ω, k ≤ prefixStop rStop ω →
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
      (∑ j ∈ Finset.range k,
        if j < prefixStop rStop ω then
          μ.condExp (pathFiltration _ N) j (fun ω' =>
            (if hj : j < N then
              ∑ f ∈ U_up r,
                if (plOf_up r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).placed ∧
                    opOf_up r f ⊆ (ω' ⟨j, Nat.lt_succ_of_lt hj⟩).openSet) ∧
                  ¬ (plOf_up r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).placed ∧
                    opOf_up r f ⊆ (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).openSet)
                then w_up r f else 0
            else 0) ^ 2) ω else 0) ≤ ν_out) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let tol : ι_win → ℝ := fun r =>
      ε_mean r + max (ε_exc r) (ε_D r) + max 3 ((K_loss : ℝ) + 1) * dev r
    let rWin := ruleFrozenWindow k₁ V_pref v_ref tol
    let rPost := ruleBarrierExceed Z_post lam_post
    let Z_up : ι_up → (k : Fin (N + 1)) →
        (Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
      fun r k pref =>
        weightedRealizationCount (U_up r) (w_up r) (plOf_up r) (opOf_up r) (pref (Fin.last k.1)) - B_up r k.1
    let rUp := ruleBarrierExceed Z_up lam_up
    let rCon := orFailureRule rWin (orFailureRule rPost rUp)
    let p_coup : ℝ := p_grid + (W_max : ℝ) * (1 - ρ_min) ^ R_rej
    let R_post := (c_lam ^ 2 / (2 * (C_V + C_M * c_lam / 3))) * n_pow
    μ.probOf (fun ω => prefixStop rCon ω ≤ N ∧ prefixStop rCon ω ≤ prefixStop rStop ω) ≤
      (Fintype.card ι_win : ℝ) *
        (p_coup +
         6 * ((N_hi + 2 : ℝ) ^ d) * Real.exp (-lam_kv) +
         2 * ((K_loss : ℝ) + 1) * ((N_lo + 2 : ℝ) ^ d) * Real.exp (-lam_kv)) +
      (Fintype.card ι_post : ℝ) * Real.exp (-R_post) +
      (Fintype.card ι_up : ℝ) * Real.exp (-R_up) := by
  intro spec μ tol rWin rPost Z_up rUp rCon p_coup R_post
  have h1 := concretePaperSpecFull_frozenWindow_tail_of_rejAug hn R0 M_dir RB2 C0 uMax eta1
    rStop k₀ k₁ hkLt V_pref v_ref R_rej hρ0 hρ1 hWinLen hLamKv hpGrid0 ε_mean ε_exc ε_D dev hRejCoupling
  have h2 := concretePaperSpecFull_conPost_tail_of_certParams hn R0 M_dir RB2 hR0 C0 uMax eta1 Cgeo hCgeo
    rStop Z_post hZ0_post eV oV s1V hES hO PV hPV fV gV Ψ'_p ln_n_p θLogDeriv_p rem_p
    hTrendDecomp_p hTrendHyp_p hcLam hCV hCM hDenC hgv hnp hMpos hVpos hLamEq hVLe hMLe hCapPost hQuadPost
  have h3 := concretePaperSpecFull_econ_upperBarrier_tail hn R0 M_dir RB2 C0 uMax eta1
    rStop U_up w_up hw_up plOf_up opOf_up B_up hZ0_up hB_in0 hB_comp0 hBpos hνPos hLamUpPos hRatioUp
    hInCapUp hCompCapUp hSuperUp hQuadInUp hQuadCompUp hQuadOutUp
  have h23 := le_trans
    (probOf_prefixStop_or_firstFailure_le μ rPost rUp rStop)
    (add_le_add h2 h3)
  have h123 := le_trans
    (probOf_prefixStop_or_firstFailure_le μ rWin (orFailureRule rPost rUp) rStop)
    (add_le_add h1 h23)
  linarith

end NoThreeInLine.Closure
