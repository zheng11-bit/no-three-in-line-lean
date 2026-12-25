import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NoThreeInLine.Defs

/-!
# Continuum Density Schedules, Monotonicity, Homogeneity, and Universal Height Bounds

Formalizes the structural properties of the continuum Radon-blocking functional `alphaRho`
and rational-direction line load `lambdaLine` from Section 2.1 and Proposition 2.4(ii):
- Pointwise monotonicity of `pH`, `pV`, and `alphaRho` for nonnegative integrable densities;
- Degree-1 homogeneity of `pH`, `pV`, `pChord`, `lambdaLine` and degree-2 homogeneity of `alphaRho`;
- Transpose symmetry `alphaRho (ρ ∘ Prod.swap) x y = alphaRho ρ y x`;
- Universal all-height directional capacity domination:
  if `0 ≤ ρ ≤ M_max` on `[0, 1]²`, then `lambdaLine ρ d x y ≤ M_max / rInfVec d` for EVERY
  primitive integer direction `d` and EVERY `(x, y) ∈ ℝ²`!
-/

namespace NoThreeInLine.Continuum

open MeasureTheory intervalIntegral

lemma extendZero_nonneg {ρ : ℝ × ℝ → ℝ} (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → 0 ≤ ρ p)
    (p : ℝ × ℝ) : 0 ≤ extendZero ρ p := by
  unfold extendZero
  split_ifs with h
  · exact hρ p h
  · exact le_rfl

lemma extendZero_le_bound {ρ : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ p ≤ M) (p : ℝ × ℝ) :
    extendZero ρ p ≤ M := by
  unfold extendZero
  split_ifs with h
  · exact hρ p h
  · exact hM

lemma extendZero_mono {ρ₁ ρ₂ : ℝ × ℝ → ℝ}
    (hLe : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ₁ p ≤ ρ₂ p) (p : ℝ × ℝ) :
    extendZero ρ₁ p ≤ extendZero ρ₂ p := by
  unfold extendZero
  split_ifs with h
  · exact hLe p h
  · exact le_rfl

lemma extendZero_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extendZero (fun q => c * ρ q) p = c * extendZero ρ p := by
  unfold extendZero
  split_ifs <;> ring

lemma extendZero_swap (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    extendZero (fun p => ρ (p.2, p.1)) (x, y) = extendZero ρ (y, x) := by
  unfold extendZero
  dsimp only
  by_cases h : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
  · have h' : 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    simp [h, h']
  · have h' : ¬ (0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1) := fun ⟨a, b, c, d⟩ => h ⟨c, d, a, b⟩
    rw [if_neg h, if_neg h']

/-- Degree-1 homogeneity of `pH` in the density `ρ`. -/
lemma pH_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pH (fun p => c * ρ p) x y s = c * pH ρ x y s := by
  unfold pH
  simp_rw [extendZero_smul]
  exact intervalIntegral.integral_const_mul c _

/-- Degree-1 homogeneity of `pV` in the density `ρ`. -/
lemma pV_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pV (fun p => c * ρ p) x y s = c * pV ρ x y s := by
  unfold pV
  simp_rw [extendZero_smul]
  exact intervalIntegral.integral_const_mul c _

/-- Degree-2 homogeneity of `alphaRho` in the density `ρ`:
    `α_{c ρ}(x, y) = c² · α_ρ(x, y)`. -/
theorem alphaRho_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    alphaRho (fun p => c * ρ p) x y = c ^ 2 * alphaRho ρ x y := by
  unfold alphaRho
  have hFun : (fun s => pH (fun p => c * ρ p) x y s ^ 2 + pV (fun p => c * ρ p) x y s ^ 2) =
      (fun s => c ^ 2 * (pH ρ x y s ^ 2 + pV ρ x y s ^ 2)) := by
    ext s
    rw [pH_smul, pV_smul]
    ring
  rw [hFun, intervalIntegral.integral_const_mul]
  ring

/-- Degree-1 homogeneity of `pChord` in `ρ`. -/
lemma pChord_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (d : ℤ × ℤ) (x y : ℝ) :
    pChord (fun p => c * ρ p) d x y = c * pChord ρ d x y := by
  unfold pChord
  split_ifs
  · exact pH_smul c ρ x y _
  · exact pV_smul c ρ x y _

/-- Degree-1 homogeneity of `lambdaLine` in `ρ`. -/
theorem lambdaLine_smul (c : ℝ) (ρ : ℝ × ℝ → ℝ) (d : ℤ × ℤ) (x y : ℝ) :
    lambdaLine (fun p => c * ρ p) d x y = c * lambdaLine ρ d x y := by
  unfold lambdaLine
  rw [pChord_smul, mul_div_assoc]

/-- Transpose symmetry: swapping coordinates `(x, y) ↦ (y, x)` swaps `pH ↔ pV` and leaves `alphaRho` invariant! -/
lemma pH_swap (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pH (fun p => ρ (p.2, p.1)) x y s = pV ρ y x s := by
  unfold pH pV
  congr 1; ext t; exact extendZero_swap ρ t (y + s * (t - x))

lemma pV_swap (ρ : ℝ × ℝ → ℝ) (x y s : ℝ) :
    pV (fun p => ρ (p.2, p.1)) x y s = pH ρ y x s := by
  unfold pH pV
  congr 1; ext t; exact extendZero_swap ρ (x + s * (t - y)) t

theorem alphaRho_swap (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    alphaRho (fun p => ρ (p.2, p.1)) x y = alphaRho ρ y x := by
  unfold alphaRho
  congr 1
  congr 1
  ext s
  rw [pH_swap, pV_swap, add_comm]

/-- Nonnegativity of `pH` and `pV` for nonnegative densities. -/
lemma pH_nonneg {ρ : ℝ × ℝ → ℝ}
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → 0 ≤ ρ p) (x y s : ℝ) :
    0 ≤ pH ρ x y s :=
  intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (fun t _ => extendZero_nonneg hρ _)

lemma pV_nonneg {ρ : ℝ × ℝ → ℝ}
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → 0 ≤ ρ p) (x y s : ℝ) :
    0 ≤ pV ρ x y s :=
  intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (fun t _ => extendZero_nonneg hρ _)

/-- Pointwise monotonicity of `pH` and `pV` for interval-integrable densities. -/
lemma pH_mono {ρ₁ ρ₂ : ℝ × ℝ → ℝ} {x y s : ℝ}
    (hLe : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ₁ p ≤ ρ₂ p)
    (hInt1 : IntervalIntegrable (fun t => extendZero ρ₁ (t, y + s * (t - x))) volume 0 1)
    (hInt2 : IntervalIntegrable (fun t => extendZero ρ₂ (t, y + s * (t - x))) volume 0 1) :
    pH ρ₁ x y s ≤ pH ρ₂ x y s :=
  intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt1 hInt2
    (fun t _ => extendZero_mono hLe _)

lemma pV_mono {ρ₁ ρ₂ : ℝ × ℝ → ℝ} {x y s : ℝ}
    (hLe : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ₁ p ≤ ρ₂ p)
    (hInt1 : IntervalIntegrable (fun t => extendZero ρ₁ (x + s * (t - y), t)) volume 0 1)
    (hInt2 : IntervalIntegrable (fun t => extendZero ρ₂ (x + s * (t - y), t)) volume 0 1) :
    pV ρ₁ x y s ≤ pV ρ₂ x y s :=
  intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt1 hInt2
    (fun t _ => extendZero_mono hLe _)

/-- Pointwise monotonicity of `alphaRho` (Lemma 2.2 / Exit-Stage Monotonicity in real analysis). -/
theorem alphaRho_mono {ρ₁ ρ₂ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hNN : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → 0 ≤ ρ₁ p)
    (hLe : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ₁ p ≤ ρ₂ p)
    (hIntH1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => extendZero ρ₁ (t, y + s * (t - x))) volume 0 1)
    (hIntH2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => extendZero ρ₂ (t, y + s * (t - x))) volume 0 1)
    (hIntV1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => extendZero ρ₁ (x + s * (t - y), t)) volume 0 1)
    (hIntV2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => extendZero ρ₂ (x + s * (t - y), t)) volume 0 1)
    (hIntS1 : IntervalIntegrable (fun s => pH ρ₁ x y s ^ 2 + pV ρ₁ x y s ^ 2) volume (-1) 1)
    (hIntS2 : IntervalIntegrable (fun s => pH ρ₂ x y s ^ 2 + pV ρ₂ x y s ^ 2) volume (-1) 1) :
    alphaRho ρ₁ x y ≤ alphaRho ρ₂ x y := by
  unfold alphaRho
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hIntS1 hIntS2
  intro s hs
  have hH := pH_mono hLe (hIntH1 s hs) (hIntH2 s hs)
  have hV := pV_mono hLe (hIntV1 s hs) (hIntV2 s hs)
  have hH0 := pH_nonneg hNN x y s
  have hV0 := pV_nonneg hNN x y s
  have hHsq : pH ρ₁ x y s ^ 2 ≤ pH ρ₂ x y s ^ 2 := by nlinarith
  have hVsq : pV ρ₁ x y s ^ 2 ≤ pV ρ₂ x y s ^ 2 := by nlinarith
  linarith

/-- **Proposition 2.4 (ii) (Universal All-Height Directional Capacity Domination)**:
    If `0 ≤ ρ ≤ M_max` on `[0, 1]²` and chord slices are interval-integrable, then
    `pChord ρ d x y ≤ M_max` and hence `lambdaLine ρ d x y ≤ M_max / rInfVec d` for EVERY
    primitive direction `d` and EVERY `(x, y) ∈ ℝ²`! -/
theorem pH_le_bound {ρ : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ p ≤ M)
    {x y s : ℝ}
    (hInt : IntervalIntegrable (fun t => extendZero ρ (t, y + s * (t - x))) volume 0 1) :
    pH ρ x y s ≤ M := by
  unfold pH
  calc ∫ t in (0 : ℝ)..1, extendZero ρ (t, y + s * (t - x))
      ≤ ∫ _t in (0 : ℝ)..1, M :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt
          intervalIntegrable_const (fun t _ => extendZero_le_bound hM hρ _)
    _ = M := by simp

theorem pV_le_bound {ρ : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ p ≤ M)
    {x y s : ℝ}
    (hInt : IntervalIntegrable (fun t => extendZero ρ (x + s * (t - y), t)) volume 0 1) :
    pV ρ x y s ≤ M := by
  unfold pV
  calc ∫ t in (0 : ℝ)..1, extendZero ρ (x + s * (t - y), t)
      ≤ ∫ _t in (0 : ℝ)..1, M :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt
          intervalIntegrable_const (fun t _ => extendZero_le_bound hM hρ _)
    _ = M := by simp

theorem lambdaLine_le_bound_div_rInfVec {ρ : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ p, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 → ρ p ≤ M)
    (d : ℤ × ℤ) (x y : ℝ)
    (hIntH : IntervalIntegrable (fun t => extendZero ρ (t, y + ((d.2 : ℝ) / (d.1 : ℝ)) * (t - x))) volume 0 1)
    (hIntV : IntervalIntegrable (fun t => extendZero ρ (x + ((d.1 : ℝ) / (d.2 : ℝ)) * (t - y), t)) volume 0 1) :
    lambdaLine ρ d x y ≤ M / (rInfVec d : ℝ) := by
  unfold lambdaLine pChord
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  split_ifs
  · exact pH_le_bound hM hρ hIntH
  · exact pV_le_bound hM hρ hIntV

/-! ### Piecewise-Constant `M × M` Rational Grid Density -/

/-- Exact piecewise-constant density on `[0, 1]²` induced by a flat `M × M` nonnegative integer
    grid `grid` (row-major: `grid[u * M + v]!` on `[u/M, (u+1)/M) × [v/M, (v+1)/M)`) divided by `B`.
    This matches the exact indexing convention of `NoThreeInLineCert.exactSubcellSupAlphaInt`. -/
noncomputable def gridDensity (M B : ℕ) (grid : Array ℕ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 then
    ((grid[Nat.floor (p.1 * (M : ℝ)) * M + Nat.floor (p.2 * (M : ℝ))]! : ℕ) : ℝ) / (B : ℝ)
  else
    0

lemma gridDensity_nonneg (M B : ℕ) (grid : Array ℕ) (p : ℝ × ℝ) :
    0 ≤ gridDensity M B grid p := by
  unfold gridDensity
  split_ifs
  · positivity
  · exact le_rfl

lemma gridDensity_le_max {M : ℕ} (hM : 0 < M) (B maxVal : ℕ) (grid : Array ℕ)
    (hMax : ∀ i < M * M, grid[i]! ≤ maxVal) (p : ℝ × ℝ) :
    gridDensity M B grid p ≤ (maxVal : ℝ) / (B : ℝ) := by
  unfold gridDensity
  split_ifs with h
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hu : Nat.floor (p.1 * (M : ℝ)) < M := by
      rw [Nat.floor_lt (mul_nonneg h.1 hMpos.le)]
      nlinarith [h.2.1]
    have hv : Nat.floor (p.2 * (M : ℝ)) < M := by
      rw [Nat.floor_lt (mul_nonneg h.2.2.1 hMpos.le)]
      nlinarith [h.2.2.2]
    have hIdx : Nat.floor (p.1 * (M : ℝ)) * M + Nat.floor (p.2 * (M : ℝ)) < M * M := by
      calc Nat.floor (p.1 * (M : ℝ)) * M + Nat.floor (p.2 * (M : ℝ))
          < Nat.floor (p.1 * (M : ℝ)) * M + M := Nat.add_lt_add_left hv _
        _ = (Nat.floor (p.1 * (M : ℝ)) + 1) * M := by ring
        _ ≤ M * M := Nat.mul_le_mul_right M hu
    exact div_le_div_of_nonneg_right (by exact_mod_cast hMax _ hIdx) (Nat.cast_nonneg B)
  · positivity

end NoThreeInLine.Continuum
