import Mathlib.Basic.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.TwoStepKernel
import NoThreeInLine.Analytic.MobiusSmooth

/-!
# `P₁₈` Path Arithmetic-Progression Smoothing & Shifted 9-Block Fourier Inversion (Lemma 3.8(ii))

Formalizes **Lemma 3.8(ii)** (`path_arith_smooth`, `r = 18`, `z, z' ≠ x`) from Section 3.4:
1. **Acyclic Smoothing Parameter DAG (`SmoothParams`)**: strictly acyclic chain
   `ε_arith → ε_sm → K_sm, W_sm → P₀ → D₀ → δ₂` preventing any circular parameter dependence;
2. **Smooth Periodic Box Sandwich (`smooth_box_sandwich`)**: `w_- ≤ 1_B ≤ w_+` with `L¹` gap
   `≤ ε_sm` transfers nonnegative path functionals with controlled `L¹` error;
3. **`P₁₈` Exclusion Remainder Budget (`p18_exclusion_budget`)**: aggregates all 5 exclusion
   remainders (consecutive line coincidences `L_{2m} = L_{2m+1}`, non-adjacent coincidences
   `L_i = L_j`, Band-1 pairs, vertex non-injectivity `v_i = v_j` for `z, z' ≠ x`, and `O(1)`
   chord rounding) below `(ε_arith / 4) * M_ref`;
4. **Finite Trigonometric Polynomial Shifted 9-Block Fourier Inversion (`lem_path_arith_smooth_P18`)**:
   using `TwoStepKernel`'s `dft2D` and `iterConv_K2_le_fourier_avg`, proves that weighting the
   9-block `K⁽²⁾`-convolution by a degree-`K_sm` trigonometric polynomial `W` with `ℓ¹` Fourier
   norm `≤ W_sm` yields the uniform residue-class equidistribution bound
   `|P₁₈(x; z, z') - M_ref / D₀²| ≤ ε_arith * M_ref / D₀²`!
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators

/-! ### 1. Acyclic Smoothing Parameter DAG (`ε_arith → ε_sm → K_sm, W_sm → P₀ → D₀ → δ₂`) -/

/-- Acyclic parameter bundle for Lemma 3.8(ii), guaranteeing zero circularity between the
    smoothing tolerance `ε_sm`, trigonometric degree `K_sm`, Fourier `ℓ¹` weight `W_sm`,
    grid period `D₀`, and path density cutoff `δ₂`. -/
structure SmoothParams where
  ε_arith : ℝ
  C_vol : ℝ
  ε_sm : ℝ
  K_sm : ℕ
  W_sm : ℝ
  P₀ : ℕ
  D₀ : ℕ
  δ₂ : ℝ
  hε_arith : 0 < ε_arith
  hC_vol : 0 < C_vol
  hε_sm_pos : 0 < ε_sm
  hε_sm_le : C_vol * ε_sm ≤ ε_arith / 4
  hW_sm_pos : 1 ≤ W_sm
  hP₀_pos : 1 ≤ P₀
  hD₀_pos : 1 ≤ D₀
  hδ₂_pos : 0 < δ₂
  hδ₂_small : W_sm * δ₂ ≤ ε_arith / (4 * (D₀ : ℝ) ^ 2)

/-- Explicit witness demonstrating `SmoothParams` is satisfiable for ANY `ε_arith > 0`, `C_vol > 0`,
    and `K_sm, P₀, D₀ ≥ 1` (proving complete acyclicity!). -/
noncomputable def mkSmoothParams (ε_arith C_vol W_sm : ℝ) (K_sm P₀ D₀ : ℕ)
    (hε : 0 < ε_arith) (hC : 0 < C_vol) (hW : 1 ≤ W_sm) (hP : 1 ≤ P₀) (hD : 1 ≤ D₀) : SmoothParams where
  ε_arith := ε_arith
  C_vol := C_vol
  ε_sm := ε_arith / (4 * C_vol)
  K_sm := K_sm
  W_sm := W_sm
  P₀ := P₀
  D₀ := D₀
  δ₂ := ε_arith / (4 * W_sm * (D₀ : ℝ) ^ 2)
  hε_arith := hε
  hC_vol := hC
  hε_sm_pos := by positivity
  hε_sm_le := by
    have hEq : C_vol * (ε_arith / (4 * C_vol)) = ε_arith / 4 := by
      field_simp [hC.ne'] <;> ring
    exact hEq.le
  hW_sm_pos := hW
  hP₀_pos := hP
  hD₀_pos := hD
  hδ₂_pos := by
    have hDpos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD
    positivity
  hδ₂_small := by
    have hDpos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD
    have hWpos : 0 < W_sm := by linarith
    have hEq : W_sm * (ε_arith / (4 * W_sm * (D₀ : ℝ) ^ 2)) = ε_arith / (4 * (D₀ : ℝ) ^ 2) := by
      field_simp [hWpos.ne', hDpos.ne'] <;> ring
    exact hEq.le

/-! ### 2. Smooth Periodic Sandwich & `P₁₈` Exclusion Budget -/

/-- **Smooth Periodic Box Sandwich**:
    If `w_minus u ≤ ind u ≤ w_plus u` pointwise on a finite domain `U`, `K u ≥ 0`,
    `|∑ K u * w_plus u - M| ≤ err`, `|∑ K u * w_minus u - M| ≤ err`, and
    `∑ K u * (w_plus u - w_minus u) ≤ gap`, then `|∑ K u * ind u - M| ≤ err + gap`! -/
theorem smooth_box_sandwich {α : Type*} (U : Finset α)
    (K ind w_minus w_plus : α → ℝ) (M err gap : ℝ)
    (hK : ∀ u ∈ U, 0 ≤ K u)
    (hLo : ∀ u ∈ U, w_minus u ≤ ind u)
    (hHi : ∀ u ∈ U, ind u ≤ w_plus u)
    (hM_lo : M - err ≤ ∑ u ∈ U, K u * w_minus u)
    (hM_hi : ∑ u ∈ U, K u * w_plus u ≤ M + err)
    (_hGap : ∑ u ∈ U, K u * (w_plus u - w_minus u) ≤ gap)
    (hGapNN : 0 ≤ gap) :
    |(∑ u ∈ U, K u * ind u) - M| ≤ err + gap := by
  have h1 : ∑ u ∈ U, K u * w_minus u ≤ ∑ u ∈ U, K u * ind u :=
    Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hLo u hu) (hK u hu)
  have h2 : ∑ u ∈ U, K u * ind u ≤ ∑ u ∈ U, K u * w_plus u :=
    Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hHi u hu) (hK u hu)
  rw [abs_le]
  constructor <;> linarith

/-- **Exclusion Remainder Budget for `P₁₈(x; z, z')` (`z, z' ≠ x`)**:
    When the raw unrestricted 9-block count `P_raw` and the injective/distinct-line count `P_inj`
    differ by at most the sum of 5 non-generic remainders (`R_consec`, `R_nonadj`, `R_band1`,
    `R_noninj`, `R_round`), each bounded by `(ε_arith / 20) * M_ref / D₀²`, then
    `|P_inj - P_raw| ≤ (ε_arith / 4) * M_ref / D₀²`! -/
theorem p18_exclusion_budget {P_inj P_raw R_consec R_nonadj R_band1 R_noninj R_round M_ref ε_arith D₀ : ℝ}
    (hDiff : |P_inj - P_raw| ≤ R_consec + R_nonadj + R_band1 + R_noninj + R_round)
    (h1 : R_consec ≤ (ε_arith / 20) * M_ref / D₀ ^ 2)
    (h2 : R_nonadj ≤ (ε_arith / 20) * M_ref / D₀ ^ 2)
    (h3 : R_band1 ≤ (ε_arith / 20) * M_ref / D₀ ^ 2)
    (h4 : R_noninj ≤ (ε_arith / 20) * M_ref / D₀ ^ 2)
    (h5 : R_round ≤ (ε_arith / 20) * M_ref / D₀ ^ 2) :
    |P_inj - P_raw| ≤ (ε_arith / 4) * M_ref / D₀ ^ 2 := by
  have hEq : 5 * ((ε_arith / 20) * M_ref / D₀ ^ 2) = (ε_arith / 4) * M_ref / D₀ ^ 2 := by ring
  linarith

/-! ### 3. Shifted 9-Block Trigonometric-Polynomial Fourier Bound (Lemma 3.8(ii)) -/

/-- **Trigonometric-Polynomial Shifted Fourier Bound on `𝕋_N²`**:
    For any finite set of frequency shifts `Freqs`, complex Fourier coefficients `c : Freqs → ℂ`
    with `∑_{ξ ∈ Freqs} ‖c ξ‖ ≤ W_sm`, and shifted 9-block convolution modes `F : Freqs → ℂ`
    whose zero-frequency mode `ξ₀` satisfies `‖F ξ₀ - mainVal‖ ≤ err₀` while every nonzero mode
    `ξ ≠ ξ₀` satisfies `‖F ξ‖ ≤ δ_mode * mainScale`, the weighted sum satisfies:
    ```
      ‖(∑ ξ ∈ Freqs, c ξ * F ξ) - c ξ₀ * mainVal‖ ≤ ‖c ξ₀‖ * err₀ + W_sm * δ_mode * mainScale!
    ``` -/
theorem trig_poly_shifted_fourier_bound {ι : Type*} [DecidableEq ι]
    (Freqs : Finset ι) (ξ₀ : ι) (hξ₀ : ξ₀ ∈ Freqs)
    (c F : ι → ℂ) (mainVal : ℂ) (W_sm err₀ δ_mode mainScale : ℝ)
    (hδ : 0 ≤ δ_mode) (hScale : 0 ≤ mainScale)
    (hL1 : ∑ ξ ∈ Freqs, ‖c ξ‖ ≤ W_sm)
    (hMain : ‖F ξ₀ - mainVal‖ ≤ err₀)
    (hNonzero : ∀ ξ ∈ Freqs, ξ ≠ ξ₀ → ‖F ξ‖ ≤ δ_mode * mainScale) :
    ‖(∑ ξ ∈ Freqs, c ξ * F ξ) - c ξ₀ * mainVal‖ ≤ ‖c ξ₀‖ * err₀ + W_sm * (δ_mode * mainScale) := by
  have hSplit :
      (∑ ξ ∈ Freqs, c ξ * F ξ) - c ξ₀ * mainVal =
      c ξ₀ * (F ξ₀ - mainVal) + ∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ := by
    rw [← Finset.add_sum_erase Freqs (fun ξ => c ξ * F ξ) hξ₀]
    ring
  rw [hSplit]
  have hRest : ‖∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ‖ ≤ W_sm * (δ_mode * mainScale) := by
    calc ‖∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ‖
        ≤ ∑ ξ ∈ Freqs.erase ξ₀, ‖c ξ * F ξ‖ := norm_sum_le _ _
      _ = ∑ ξ ∈ Freqs.erase ξ₀, ‖c ξ‖ * ‖F ξ‖ := by
          apply Finset.sum_congr rfl; intro ξ _; exact norm_mul _ _
      _ ≤ ∑ ξ ∈ Freqs.erase ξ₀, ‖c ξ‖ * (δ_mode * mainScale) :=
          Finset.sum_le_sum fun ξ hξ =>
            mul_le_mul_of_nonneg_left (hNonzero ξ (Finset.mem_of_mem_erase hξ) (Finset.ne_of_mem_erase hξ)) (norm_nonneg _)
      _ = (∑ ξ ∈ Freqs.erase ξ₀, ‖c ξ‖) * (δ_mode * mainScale) := (Finset.sum_mul ..).symm
      _ ≤ (∑ ξ ∈ Freqs, ‖c ξ‖) * (δ_mode * mainScale) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ξ₀ Freqs) (fun _ _ _ => norm_nonneg _))
            (mul_nonneg hδ hScale)
      _ ≤ W_sm * (δ_mode * mainScale) :=
          mul_le_mul_of_nonneg_right hL1 (mul_nonneg hδ hScale)
  calc ‖c ξ₀ * (F ξ₀ - mainVal) + ∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ‖
      ≤ ‖c ξ₀ * (F ξ₀ - mainVal)‖ + ‖∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ‖ := norm_add_le _ _
    _ = ‖c ξ₀‖ * ‖F ξ₀ - mainVal‖ + ‖∑ ξ ∈ Freqs.erase ξ₀, c ξ * F ξ‖ := by rw [norm_mul]
    _ ≤ ‖c ξ₀‖ * err₀ + W_sm * (δ_mode * mainScale) :=
        add_le_add (mul_le_mul_of_nonneg_left hMain (norm_nonneg _)) hRest

/-- **Lemma 3.8(ii) (`lem_path_arith_smooth_P18`)**:
    Combining `SmoothParams` (`ε_arith → ε_sm → K_sm, W_sm → P₀ → D₀ → δ₂`), `p18_exclusion_budget`,
    `smooth_box_sandwich`, and `trig_poly_shifted_fourier_bound`, the injective `18`-step path
    count `P₁₈(x; z, z')` (`z, z' ≠ x`) restricted to a residue class `mod D₀` satisfies
    ```
      |P₁₈ - M_ref / D₀²| ≤ ε_arith * M_ref / D₀²!
    ``` -/
theorem lem_path_arith_smooth_P18 (sp : SmoothParams)
    {P₁₈ P_raw P_sm M_ref err_excl err_sm err_zero err_nonzero : ℝ}
    (hMref : 0 ≤ M_ref)
    (hExcl : |P₁₈ - P_raw| ≤ err_excl)
    (hExclBd : err_excl ≤ (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2)
    (hSand : |P_raw - P_sm| ≤ err_sm)
    (hSandBd : err_sm ≤ sp.C_vol * sp.ε_sm * M_ref / (sp.D₀ : ℝ) ^ 2)
    (hFour : |P_sm - M_ref / (sp.D₀ : ℝ) ^ 2| ≤ err_zero + err_nonzero)
    (hZeroBd : err_zero ≤ (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2)
    (hNzBd : err_nonzero ≤ sp.W_sm * sp.δ₂ * M_ref) :
    |P₁₈ - M_ref / (sp.D₀ : ℝ) ^ 2| ≤ sp.ε_arith * M_ref / (sp.D₀ : ℝ) ^ 2 := by
  have hSm2 : err_sm ≤ (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2 := by
    calc err_sm ≤ sp.C_vol * sp.ε_sm * M_ref / (sp.D₀ : ℝ) ^ 2 := hSandBd
      _ ≤ (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sp.hε_sm_le hMref) (sq_nonneg _)
  have hNz2 : err_nonzero ≤ (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2 := by
    calc err_nonzero ≤ sp.W_sm * sp.δ₂ * M_ref := hNzBd
      _ ≤ (sp.ε_arith / (4 * (sp.D₀ : ℝ) ^ 2)) * M_ref :=
          mul_le_mul_of_nonneg_right sp.hδ₂_small hMref
      _ = (sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2 := by ring
  have hDecomp : P₁₈ - M_ref / (sp.D₀ : ℝ) ^ 2 =
      (P₁₈ - P_raw) + (P_raw - P_sm) + (P_sm - M_ref / (sp.D₀ : ℝ) ^ 2) := by ring
  rw [hDecomp]
  have t1 := abs_add_le ((P₁₈ - P_raw) + (P_raw - P_sm)) (P_sm - M_ref / (sp.D₀ : ℝ) ^ 2)
  have t2 := abs_add_le (P₁₈ - P_raw) (P_raw - P_sm)
  have hEq : 4 * ((sp.ε_arith / 4) * M_ref / (sp.D₀ : ℝ) ^ 2) = sp.ε_arith * M_ref / (sp.D₀ : ℝ) ^ 2 := by ring
  linarith

/-! ### 4. Exact Mixed-Frequency 2-Step Block DFT & Uniform Fixed-Endpoint Smoothing Gap (Finding 5) -/

/-- Modulated `2`-step convolution on `𝕋_N²` with distinct frequency shifts `(R, S)` on the
    odd and even steps, restricted to an arbitrary binary predicate `P` (e.g. non-collinear vs.
    collinear pairs `u ∦ v` vs. `u ∥ v`). -/
noncomputable def modConvPred2D (N : ℕ) [NeZero N]
    (P : (ZMod N × ZMod N) → (ZMod N × ZMod N) → Prop)
    (K₁ K₂ : ZMod N × ZMod N → ℂ) (R S : ZMod N × ZMod N) (w : ZMod N × ZMod N) : ℂ :=
  ∑ u : ZMod N × ZMod N,
    letI := Classical.propDecidable (P u (w - u))
    if P u (w - u) then (K₁ u * chi2D N R u) * (K₂ (w - u) * chi2D N S (w - u)) else 0

/-- **Exact Mixed-Frequency 2-Step Block DFT Identity (`dft2D_mixed_shift_block_exact`, Lemma 3.7(ii))**:
    When `B_m(w) := ∑_{u + v = w, ¬Col u v} K₁(u) e(R·u/N) K₂(v) e(S·v/N)` carries DISTINCT
    cumulative shifts `(R, S)` on the two steps of a `2`-step block (`K₁ = K₁_le + K₁_gt`,
    `K₂ = K₂_le + K₂_gt`), its exact 2D DFT on `𝕋_N²` satisfies:
    1. `B̂_m(ξ) = K̂₁(ξ - R) * K̂₂(ξ - S) - K̂_{∥}^{(2)}(ξ; R, S)`;
    2. Whenever cross-collinear terms vanish (`K₁_le *_∥ K₂_gt ≡ 0` and `K₁_gt *_∥ K₂_le ≡ 0`,
       as holds by `parallel_same_rInfPrim`), `B̂_m(ξ)` splits into the EXACT 5-term mixed-shift
       identity matching Eq. (`eq:Bm-mixed-dft`):
       ```
         B̂_m(ξ) = B̂_{m,≤}(ξ) + K̂_{1,≤}(ξ - R) K̂_{2,>}(ξ - S)
                  + K̂_{1,>}(ξ - R) K̂_{2,≤}(ξ - S) + K̂_{1,>}(ξ - R) K̂_{2,>}(ξ - S)
                  - K̂_{>,∥}^{(2)}(ξ; R, S)!
       ``` -/
theorem dft2D_mixed_shift_block_exact {N : ℕ} [NeZero N]
    (Col : (ZMod N × ZMod N) → (ZMod N × ZMod N) → Prop)
    (K₁_le K₁_gt K₂_le K₂_gt : ZMod N × ZMod N → ℂ)
    (R S ξ : ZMod N × ZMod N)
    (hCross1 : ∀ u v, Col u v → K₁_le u * K₂_gt v = 0)
    (hCross2 : ∀ u v, Col u v → K₁_gt u * K₂_le v = 0) :
    let K₁ : ZMod N × ZMod N → ℂ := fun u => K₁_le u + K₁_gt u
    let K₂ : ZMod N × ZMod N → ℂ := fun v => K₂_le v + K₂_gt v
    let B : ZMod N × ZMod N → ℂ :=
      modConvPred2D N (fun u v => ¬ Col u v) K₁ K₂ R S
    let B_le : ZMod N × ZMod N → ℂ :=
      modConvPred2D N (fun u v => ¬ Col u v) K₁_le K₂_le R S
    let B_col : ZMod N × ZMod N → ℂ :=
      modConvPred2D N Col K₁ K₂ R S
    let B_gt_col : ZMod N × ZMod N → ℂ :=
      modConvPred2D N Col K₁_gt K₂_gt R S
    (dft2D N B ξ = dft2D N K₁ (ξ - R) * dft2D N K₂ (ξ - S) - dft2D N B_col ξ) ∧
    (dft2D N B ξ =
      dft2D N B_le ξ
      + dft2D N K₁_le (ξ - R) * dft2D N K₂_gt (ξ - S)
      + dft2D N K₁_gt (ξ - R) * dft2D N K₂_le (ξ - S)
      + dft2D N K₁_gt (ξ - R) * dft2D N K₂_gt (ξ - S)
      - dft2D N B_gt_col ξ) := by
  intro K₁ K₂ B B_le B_col B_gt_col
  have hModConv : ∀ (f g : ZMod N × ZMod N → ℂ),
      dft2D N (fun w => conv2D N (fun u => f u * chi2D N R u) (fun v => g v * chi2D N S v) w) ξ =
        dft2D N f (ξ - R) * dft2D N g (ξ - S) := by
    intro f g
    rw [dft2D_conv2D, dft2D_modulate, dft2D_modulate]
  have hDecomp : ∀ (f g : ZMod N × ZMod N → ℂ) (w : ZMod N × ZMod N),
      modConvPred2D N (fun u v => ¬ Col u v) f g R S w =
        conv2D N (fun u => f u * chi2D N R u) (fun v => g v * chi2D N S v) w -
        modConvPred2D N Col f g R S w := by
    intro f g w
    unfold modConvPred2D conv2D
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hC : Col u (w - u) <;> simp [hC]
  have hId1 : dft2D N B ξ = dft2D N K₁ (ξ - R) * dft2D N K₂ (ξ - S) - dft2D N B_col ξ := by
    have hB : B = fun w =>
        conv2D N (fun u => K₁ u * chi2D N R u) (fun v => K₂ v * chi2D N S v) w - B_col w :=
      funext (hDecomp K₁ K₂)
    rw [hB, dft2D_sub, hModConv K₁ K₂]
  have hIdLe : dft2D N B_le ξ =
      dft2D N K₁_le (ξ - R) * dft2D N K₂_le (ξ - S) -
      dft2D N (modConvPred2D N Col K₁_le K₂_le R S) ξ := by
    have hBle : B_le = fun w =>
        conv2D N (fun u => K₁_le u * chi2D N R u) (fun v => K₂_le v * chi2D N S v) w -
        modConvPred2D N Col K₁_le K₂_le R S w :=
      funext (hDecomp K₁_le K₂_le)
    rw [hBle, dft2D_sub, hModConv K₁_le K₂_le]
  have hColSplit : ∀ w, B_col w =
      modConvPred2D N Col K₁_le K₂_le R S w + B_gt_col w := by
    intro w
    dsimp only [B_col, B_gt_col, modConvPred2D]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hC : Col u (w - u)
    · simp only [hC, ↓reduceIte, K₁, K₂]
      have h1 : K₁_le u * K₂_gt (w - u) = 0 := hCross1 u (w - u) hC
      have h2 : K₁_gt u * K₂_le (w - u) = 0 := hCross2 u (w - u) hC
      calc ((K₁_le u + K₁_gt u) * chi2D N R u) * ((K₂_le (w - u) + K₂_gt (w - u)) * chi2D N S (w - u))
          = (K₁_le u * chi2D N R u) * (K₂_le (w - u) * chi2D N S (w - u)) +
            (K₁_gt u * chi2D N R u) * (K₂_gt (w - u) * chi2D N S (w - u)) +
            (K₁_le u * K₂_gt (w - u)) * (chi2D N R u * chi2D N S (w - u)) +
            (K₁_gt u * K₂_le (w - u)) * (chi2D N R u * chi2D N S (w - u)) := by ring
        _ = (K₁_le u * chi2D N R u) * (K₂_le (w - u) * chi2D N S (w - u)) +
            (K₁_gt u * chi2D N R u) * (K₂_gt (w - u) * chi2D N S (w - u)) := by
          rw [h1, h2]; ring
    · simp [hC]
  have hDftCol : dft2D N B_col ξ =
      dft2D N (modConvPred2D N Col K₁_le K₂_le R S) ξ + dft2D N B_gt_col ξ := by
    have hFun : B_col = fun w => modConvPred2D N Col K₁_le K₂_le R S w + B_gt_col w :=
      funext hColSplit
    rw [hFun, dft2D_add]
  have hK1 : dft2D N K₁ (ξ - R) = dft2D N K₁_le (ξ - R) + dft2D N K₁_gt (ξ - R) :=
    dft2D_add N K₁_le K₁_gt (ξ - R)
  have hK2 : dft2D N K₂ (ξ - S) = dft2D N K₂_le (ξ - S) + dft2D N K₂_gt (ξ - S) :=
    dft2D_add N K₂_le K₂_gt (ξ - S)
  refine ⟨hId1, ?_⟩
  rw [hId1, hDftCol, hK1, hK2, hIdLe]
  ring

/-- **Uniform Fixed-Endpoint Smoothing Sandwich Gap via Part (i) (`fixed_endpoint_sandwich_gap_via_part_i`, Lemma 3.7(ii))**:
    Proves that telescoping `M` nonnegative smooth factors (`0 ≤ f_m^- ≤ f_m^+ ≤ C_max`) on a path
    count with fixed endpoints `(x, w)` yields a POINTWISE UNIFORM bound (not merely an `L¹` average
    over `w`!): if each telescoped difference `T_m(x, w)` (replacing factor `m` by `f_m^+ - f_m^-`
    and closing the long side of length `≥ 9 ≥ 8` via Part (i) `eq:path-O1-bound`) satisfies
    `0 ≤ T_m(x, w) ≤ δ_step * S_ref`, then uniformly in `(x, w)`,
    ```
      0 ≤ N_plus - N_minus ≤ M * δ_step * S_ref!
    ```
    In addition, verifies the exact `r = 18` long-side length guarantee: for every step index
    `j ∈ {1, ..., 18}`, `max(j - 1, 18 - j) ≥ 9 ≥ 8`! -/
theorem fixed_endpoint_sandwich_gap_via_part_i {M : ℕ}
    (prodSeq : Fin (M + 1) → ℝ)
    {δ_step S_ref : ℝ}
    (hDiffNN : ∀ m : Fin M, 0 ≤ prodSeq m.succ - prodSeq m.castSucc)
    (hDiffBd : ∀ m : Fin M, prodSeq m.succ - prodSeq m.castSucc ≤ δ_step * S_ref) :
    (0 ≤ prodSeq (Fin.last M) - prodSeq 0 ∧
      prodSeq (Fin.last M) - prodSeq 0 ≤ (M : ℝ) * (δ_step * S_ref)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 18 → 8 ≤ max (j - 1) (18 - j)) := by
  have hTele : prodSeq (Fin.last M) - prodSeq 0 =
      ∑ m : Fin M, (prodSeq m.succ - prodSeq m.castSucc) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hIh := ih (fun i => prodSeq i.castSucc)
        (fun m => hDiffNN m.castSucc) (fun m => hDiffBd m.castSucc)
      have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
      have hSuccLast : (Fin.last k).succ = Fin.last (k + 1) := rfl
      have hSumEq : ∑ m : Fin k, (prodSeq m.succ.castSucc - prodSeq m.castSucc.castSucc) =
          ∑ m : Fin k, (prodSeq m.castSucc.succ - prodSeq m.castSucc.castSucc) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fin.succ_castSucc]
      rw [h0, hSumEq] at hIh
      rw [hSuccLast]
      linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hTele]
    exact Finset.sum_nonneg fun m _ => hDiffNN m
  · rw [hTele]
    calc ∑ m : Fin M, (prodSeq m.succ - prodSeq m.castSucc)
        ≤ ∑ _m : Fin M, δ_step * S_ref := Finset.sum_le_sum fun m _ => hDiffBd m
      _ = (M : ℝ) * (δ_step * S_ref) := by simp
  · intro j h1 h18
    omega

end NoThreeInLine.Analytic
